import GradedSynthesis.Phys.CallSize
import GradedSynthesis.Gen.BankBatch
import GradedSynthesis.Gen.PrgLegal
import GradedSynthesis.Gen.PrgMap
import GradedSynthesis.Level.ELoad
import GradedSynthesis.Micro.Interp

/-!
# Operations apart from the binary linear maps (Section 7.4)

The instructions of a program are read and erased by binary linear maps, circuits of CNOT gates
that add `B x` to a register `y` for a fixed binary matrix `B`. Lemma 7.4 counts the bits these
maps read and, separately, all other operations. Both numbers are properties of the circuit:

* `ReadsBits I O gs b`: the CNOT list `gs` is a binary linear map with `b` output bits, which reads
  qubits of the set `I` and writes to qubits of the set `O`: for all contents of the qubits it adds
  `B x` to the `b` output qubits and changes no other qubit, and with `a` input bits it has at most
  `3 a b` CNOT gates in total;
* `CostApart I O c n K`: on every measurement record the circuit `c` consists of binary linear maps
  with `K` output bits altogether and of at most `n` other operations. Every gate that is not part
  of such a map is counted in `n`, in particular every gate on a qubit that is neither in `I` nor in
  `O` (`CostApart.outside_le`), such as a CNOT gate on a data qubit (`CostApart.data_cnot`). A map
  is counted by its output bits, not by its CNOT gates; `CostApart.opCount_le` bounds these gates as
  well;
* closure under composition, injective relabellings and the rewriting in elementary gates, and the
  three kinds of linear maps in the circuits: the table reads (`readsBits_readMap`), their inverses
  (`ReadsBits.reverse`) and the loads of the routing settings (`readsBits_fanIn`).
-/

set_option linter.unusedSectionVars false

namespace Graded.Paper.SingleProgram

open Gray (matVec listDot listDot_cons listDot_append listDot_nil xorMap tree tree_spec blocks
  flatten_blocks)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {I O : Set ι}
  {I' O' : Set κ}

/-- **A binary linear map with `b` output bits**, which reads qubits in `I` and writes to qubits in
`O`. The list `gs` consists of CNOT gates with controls in `I` and targets in `I` or `O`. For a
fixed binary matrix `B` it adds `B x` to the `b` distinct output qubits `y` and leaves every other
qubit unchanged, for all contents of all qubits: nothing is assumed about work qubits, and every
qubit that the gates use for partial sums and restore lies in `I` or `O`. The `a` inputs `x` are
distinct, and they are distinct from the outputs. There are at most `3 a b` gates in total, so that
a map without output bits has no gates; how the gates are distributed over the inputs and outputs is
not stated.
For an instruction lookup, `x` holds the indicators and the auxiliary qubit, and `y` receives the
`b` bits. -/
def ReadsBits (I O : Set ι) (gs : List (Gate ι)) (b : ℕ) : Prop :=
  (∀ g ∈ gs, ∃ u v, u ≠ v ∧ u ∈ I ∧ (v ∈ I ∨ v ∈ O) ∧ g = Gate.cnot u v) ∧
    ∃ (a : ℕ) (x : Fin a → ι) (y : Fin b → ι) (B : Fin b → Fin a → Bool),
      Function.Injective x ∧ Function.Injective y ∧ (∀ i j, x j ≠ y i) ∧
        (∀ j, x j ∈ I) ∧ (∀ i, y i ∈ O) ∧ gs.length ≤ 3 * (a * b) ∧
          ∀ z : Bits ι, Circ.listFn gs z = regSet y (bxor (z ∘ y) (matVec B (z ∘ x))) z

namespace ReadsBits

/-- **Erasing** the bits, by the same gates in reverse order, is the same linear map. -/
lemma reverse {gs : List (Gate ι)} {b : ℕ} (h : ReadsBits I O gs b) :
    ReadsBits I O gs.reverse b := by
  obtain ⟨hc, a, x, y, B, hx, hy, hxy, hI, hO, hl, hf⟩ := h
  refine ⟨fun g hg => hc g (List.mem_reverse.1 hg), a, x, y, B, hx, hy, hxy, hI, hO,
    (List.length_reverse ..).trans_le hl, fun z => ?_⟩
  set w := regSet y (bxor (z ∘ y) (matVec B (z ∘ x))) z with hw
  have off : ∀ v, (∀ i, y i ≠ v) → w v = z v := fun v hv =>
    Gray.regSet_apply_of_not_mem' _ _ _ fun ⟨i, hi⟩ => hv i hi
  have hwx : w ∘ x = z ∘ x := funext fun j => off _ fun i hi => hxy i j hi.symm
  have hwy : w ∘ y = bxor (z ∘ y) (matVec B (z ∘ x)) :=
    funext fun i => Gray.regSet_apply_image' hy _ _ i
  have hback : Circ.listFn gs w = z := by
    rw [hf w, hwx, hwy]
    funext v
    by_cases hv : ∃ i, y i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [Gray.regSet_apply_image' hy]
      simp [bxor]
    · rw [Gray.regSet_apply_of_not_mem' _ _ _ hv, off v fun i hi => hv ⟨i, hi⟩]
  calc Circ.listFn gs.reverse z = Circ.listFn gs.reverse (Circ.listFn gs w) := by rw [hback]
    _ = w := Circ.listFn_reverse_apply gs w

/-- A linear map placed on other qubits is a linear map. -/
lemma map {gs : List (Gate ι)} {b : ℕ} (h : ReadsBits I O gs b) {f : ι → κ}
    (hf : Function.Injective f) (hI : ∀ v ∈ I, f v ∈ I') (hO : ∀ v ∈ O, f v ∈ O') :
    ReadsBits I' O' (gs.map (Gate.map f)) b := by
  obtain ⟨hc, a, x, y, B, hx, hy, hxy, hxI, hyO, hl, hfn⟩ := h
  refine ⟨fun g hg => ?_, a, f ∘ x, f ∘ y, B, hf.comp hx, hf.comp hy, fun i j e => hxy i j (hf e),
    fun j => hI _ (hxI j), fun i => hO _ (hyO i), (List.length_map ..).trans_le hl, fun z => ?_⟩
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    obtain ⟨u, v, huv, hu, hv, rfl⟩ := hc g' hg'
    exact ⟨f u, f v, hf.ne huv, hI u hu, hv.imp (hI v) (hO v), rfl⟩
  · rw [Micro.listFn_mapG hf, hfn (z ∘ f)]
    funext v
    by_cases hv : ∃ a, f a = v
    · obtain ⟨u, rfl⟩ := hv
      rw [hf.extend_apply]
      by_cases hu : ∃ i, y i = u
      · obtain ⟨i, rfl⟩ := hu
        rw [Gray.regSet_apply_image' hy]
        exact (Gray.regSet_apply_image' (hf.comp hy) _ z i).symm
      · rw [Gray.regSet_apply_of_not_mem' _ _ _ hu]
        exact (Gray.regSet_apply_of_not_mem' _ _ _ fun ⟨i, hi⟩ => hu ⟨i, hf hi⟩).symm
    · rw [Function.extend_apply' _ _ _ hv]
      exact (Gray.regSet_apply_of_not_mem' _ _ _ fun ⟨i, hi⟩ => hv ⟨_, hi⟩).symm

/-- The gates of a linear map are elementary already. -/
lemma legal {gs : List (Gate ι)} {b : ℕ} (h : ReadsBits I O gs b) :
    gs.flatMap Gate.legal = gs := by
  have : ∀ gs : List (Gate ι), (∀ g ∈ gs, ∃ u v, u ≠ v ∧ g = Gate.cnot u v) →
      gs.flatMap Gate.legal = gs := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
      intro hc
      obtain ⟨u, v, huv, rfl⟩ := hc g List.mem_cons_self
      rw [List.flatMap_cons, ih fun g' hg' => hc g' (List.mem_cons_of_mem _ hg')]
      simp [Gate.legal, huv]
  exact this gs fun g hg =>
    let ⟨u, v, huv, _, _, e⟩ := h.1 g hg
    ⟨u, v, huv, e⟩

/-- **The gates of a linear map**: at most `3 b` times the number of qubits in total. -/
lemma length_le {gs : List (Gate ι)} {b : ℕ} (h : ReadsBits I O gs b) :
    gs.length ≤ 3 * (Fintype.card ι * b) := by
  obtain ⟨-, a, x, -, -, hx, -, -, -, -, hl, -⟩ := h
  have ha : a ≤ Fintype.card ι := by simpa using Fintype.card_le_of_injective x hx
  exact hl.trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right b ha))

/-- A linear map that reads from a set of `m` qubits has at most `3 m b` gates. -/
lemma length_le_card {I : Finset ι} {gs : List (Gate ι)} {b : ℕ}
    (h : ReadsBits (I : Set ι) O gs b) : gs.length ≤ 3 * (I.card * b) := by
  obtain ⟨-, a, x, -, -, hx, -, -, hI, -, hl, -⟩ := h
  have ha : a ≤ I.card := by
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ) x (fun j _ => hI j) hx.injOn
  exact hl.trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right b ha))

/-- A linear map changes no qubit outside `O`. -/
lemma unchanged {gs : List (Gate ι)} {b : ℕ} (h : ReadsBits I O gs b) {v : ι} (hv : v ∉ O)
    (z : Bits ι) : Circ.listFn gs z v = z v := by
  obtain ⟨-, a, x, y, B, -, -, -, -, hO, -, hf⟩ := h
  rw [hf z]
  exact Gray.regSet_apply_of_not_mem' _ _ _ fun ⟨i, hi⟩ => hv (hi ▸ hO i)

end ReadsBits

omit [Fintype ι] [DecidableEq ι] in
lemma listDot_map_succ {a : ℕ} (u v : Fin (a + 1) → Bool) : ∀ l : List (Fin a),
    listDot (l.map Fin.succ) u v = listDot l (u ∘ Fin.succ) (v ∘ Fin.succ)
  | [] => rfl
  | j :: l => by rw [List.map_cons, listDot_cons, listDot_cons, listDot_map_succ u v l]; rfl

/-- **The linear map circuit of the lookups**, for all contents of its auxiliary qubit `c`: `c` is
one more input, which every block of columns adds to every output. -/
lemma readsBits_xorMap {r a b : ℕ} {B : Fin b → Fin a → Bool} {x : Fin a → ι} {y : Fin b → ι}
    {c : ι} (hr : 0 < r) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x j ≠ y i) (hxc : ∀ j, x j ≠ c) (hyc : ∀ i, y i ≠ c)
    (hxI : ∀ j, x j ∈ I) (hcI : c ∈ I) (hyO : ∀ i, y i ∈ O)
    (hl : (xorMap r B x y c).length ≤ 3 * ((a + 1) * b)) :
    ReadsBits I O (xorMap r B x y c) b := by
  have key : ∀ (jss : List (List (Fin a))) (z : Bits ι),
      (∀ i, Circ.listFn (jss.flatMap fun js => tree B x y c js (List.finRange b)) z (y i) =
        xor (z (y i)) (xor (decide (jss.length % 2 = 1) && z c)
          (listDot jss.flatten (B i) (z ∘ x)))) ∧
      (∀ v, (∀ i, y i ≠ v) →
        Circ.listFn (jss.flatMap fun js => tree B x y c js (List.finRange b)) z v = z v) := by
    intro jss
    induction jss with
    | nil => exact fun z => ⟨fun i => by simp [Gray.listFn_nil_apply], fun v _ => rfl⟩
    | cons js jss ih =>
      intro z
      rw [List.flatMap_cons, List.flatten_cons]
      obtain ⟨h₁, h₂⟩ := tree_spec (B := B) hy hxy hxc hyc js _ (List.nodup_finRange b) z
      simp only [Gray.listFn_append_apply]
      generalize Circ.listFn (tree B x y c js (List.finRange b)) z = z' at h₁ h₂ ⊢
      have hz'c : z' c = z c := h₂ c fun i _ => hyc i
      have hz'x : z' ∘ x = z ∘ x := funext fun k => h₂ _ fun i _ => (hxy i k).symm
      obtain ⟨g₁, g₂⟩ := ih z'
      rw [hz'x, hz'c] at g₁
      refine ⟨fun i => ?_, fun v hv => by rw [g₂ v hv, h₂ v fun i _ => hv i]⟩
      rw [g₁ i, h₁ i (List.mem_finRange i), listDot_append, List.length_cons]
      have e : decide ((jss.length + 1) % 2 = 1) = !decide (jss.length % 2 = 1) := by
        rcases Nat.mod_two_eq_zero_or_one jss.length with h | h <;> simp [h, Nat.add_mod]
      rw [e]
      generalize decide (jss.length % 2 = 1) = p
      generalize z c = q
      generalize z (y i) = s
      generalize listDot js _ _ = t
      generalize listDot jss.flatten _ _ = w
      revert p q s t w; decide
  have hgs : ∀ g ∈ xorMap r B x y c,
      ∃ u v, u ≠ v ∧ u ∈ I ∧ (v ∈ I ∨ v ∈ O) ∧ g = Gate.cnot u v := fun g hg => by
    rcases Gray.mem_xorMap _ _ _ _ _ g hg with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨_, _, hxc j, hxI j, .inl hcI, rfl⟩
    · exact ⟨_, _, (hyc i).symm, hcI, .inr (hyO i), rfl⟩
  refine ⟨hgs, a + 1, Fin.cons c x, y,
    fun i => Fin.cons (decide ((blocks r a (List.finRange a)).length % 2 = 1)) (B i),
    Fin.cons_injective_iff.2 ⟨fun ⟨j, hj⟩ => hxc j hj, hx⟩, hy, fun i j => ?_,
    fun j => Fin.cases hcI hxI j, hyO, hl, fun z => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa using (hyc i).symm
    · simpa using hxy i j
  · obtain ⟨h₁, h₂⟩ := key (blocks r a (List.finRange a)) z
    rw [flatten_blocks hr _ _ (by simp)] at h₁
    refine Gray.eq_regSet_bxor hy (fun i => (h₁ i).trans ?_) h₂
    congr 1
    unfold matVec Gray.dot
    rw [List.finRange_succ, listDot_cons, listDot_map_succ]
    rfl

/-- **The linear map of a table read** (Section 7.4): from the indicators to the `2^{L_c} n` bits
of the words of all columns, for all contents of the auxiliary qubit. -/
lemma readsBits_readMap {Lr Lc Li n : ℕ}
    {T : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin n)}
    {g : Bits (Fin Lr) × Bits (Fin Li) → ι} {C : Bits (Fin Lc) → ι}
    {wd : Bits (Fin Lc) × Fin n → ι} {aux : ι} {tg : Fin n → ι}
    (h : Ext.ReadOK g C wd aux tg) (hg : Function.Injective g) (hgI : ∀ p, g p ∈ I)
    (haI : aux ∈ I) (hwO : ∀ q, wd q ∈ O) :
    ReadsBits I O (Ext.readMap T g wd aux) (2 ^ Lc * n) := by
  have hr : 0 < max 1 (Nat.log 2 (2 ^ Lc * n)) := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  refine readsBits_xorMap hr (hg.comp (Ext.pairIdx Lr Li).injective)
    (h.wd_inj.comp (LeafCall.rIdx Lc n).injective) (fun _ _ => h.g_wd _ _) (fun _ => h.g_aux _)
    (fun _ => h.wd_aux _) (fun _ => hgI _) haI (fun _ => hwO _)
    ((Ext.length_readMap_le T g wd aux).trans ?_)
  have hd : ∀ A r : ℕ, 0 < r → (A + r - 1) / r ≤ A + 1 := fun A r hr =>
    Nat.div_le_of_le_mul (by
      have := Nat.le_mul_of_pos_left A hr
      rw [Nat.mul_add, Nat.mul_one]
      omega)
  calc _ ≤ (2 ^ Lr * 2 ^ Li + 1) * (3 * (2 ^ Lc * n)) :=
        Nat.mul_le_mul_right _ (hd _ _ (Gray.blockLen_pos _))
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
lemma xorList_filter {a : ℕ} (x : Fin a → ι) (p : Fin a → Bool) (z : Bits ι) :
    ∀ l : List (Fin a), Circ.xorList z ((l.filter p).map x) = listDot l p (z ∘ x)
  | [] => rfl
  | j :: l => by
    rw [Gray.listDot_cons, ← xorList_filter x p z l, List.filter_cons]
    cases hp : p j <;> simp [Circ.xorList]

/-- **The CNOT layer that loads the routing settings**: output `y i` receives the parity of the
inputs `x j` with `B i j`. -/
lemma readsBits_fanIn {a b : ℕ} {x : Fin a → ι} {y : Fin b → ι} (B : Fin b → Fin a → Bool)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x j ≠ y i)
    (cs : ι → List ι)
    (hcy : ∀ i, cs (y i) = ((List.finRange a).filter (B i)).map x)
    (hcs : ∀ v, ∀ c ∈ cs v, cs c = []) (hxI : ∀ j, x j ∈ I) (hyO : ∀ i, y i ∈ O) :
    ReadsBits I O (Circ.xorInto ((List.finRange b).map y) cs) b := by
  have hl : ∀ L : List (Fin b), (Circ.xorInto (L.map y) cs).length ≤ a * L.length := by
    intro L
    induction L with
    | nil => simp [Circ.xorInto]
    | cons i L ih =>
      have := List.length_filter_le (B i) (List.finRange a)
      rw [List.length_finRange] at this
      rw [List.map_cons, Circ.xorInto_cons, List.length_append, List.length_map, hcy,
        List.length_map, List.length_cons, Nat.mul_succ]
      omega
  refine ⟨fun g hg => ?_, a, x, y, B, hx, hy, hxy, hxI, hyO, ?_, fun z => ?_⟩
  · simp only [Circ.xorInto, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨_, ⟨i, rfl⟩, c, hc, rfl⟩ := hg
    rw [hcy] at hc
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
    exact ⟨_, _, hxy i j, hxI j, .inr (hyO i), rfl⟩
  · have := hl (List.finRange b)
    rw [List.length_finRange] at this
    omega
  · funext v
    rw [Circ.listFn_xorInto cs hcs _ ((List.nodup_finRange b).map hy)]
    by_cases hv : ∃ i, y i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [if_pos (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩), hcy, xorList_filter,
        Gray.regSet_apply_image' hy]
      rfl
    · rw [if_neg fun hm => hv (by obtain ⟨i, -, hi⟩ := List.mem_map.1 hm; exact ⟨i, hi⟩),
        Gray.regSet_apply_of_not_mem' _ _ _ hv]

/-! ### Operations apart from the linear maps -/

/-- **Operations apart from binary linear maps.** `CostApart I O c n K` holds when `c` can be read,
from its first gate on, as a sequence of single operations (gates and measurements), at most `n` on
every measurement record, and of binary linear maps from qubits in `I` to qubits in `O` with `K`
output bits altogether on every record. The lookups that erase bits count their output bits again.

A linear map contributes its number of output bits to `K` and nothing to `n`; its number of CNOT
gates also depends on its number of inputs and is counted separately in the paper (Lemma 7.5). It
is at most `3 b` times the number of qubits in total, which gives `CostApart.opCount_le`; without
output bits, `K = 0`, all operations are counted in `n`. -/
inductive CostApart (I O : Set ι) : Circ ι → ℕ → ℕ → Prop
  /-- The empty circuit. -/
  | stop : CostApart I O .stop 0 0
  /-- One gate is one operation. -/
  | gate (g : Gate ι) {c : Circ ι} {n K : ℕ} (hc : CostApart I O c n K) :
      CostApart I O (.gate g c) (n + 1) K
  /-- One measurement is one operation, whatever the outcome. -/
  | meas (i : ι) {c₀ c₁ : Circ ι} {n K : ℕ} (h₀ : CostApart I O c₀ n K)
      (h₁ : CostApart I O c₁ n K) : CostApart I O (.meas i c₀ c₁) (n + 1) K
  /-- A binary linear map contributes its output bits only. -/
  | reads {gs : List (Gate ι)} {b : ℕ} (hg : ReadsBits I O gs b) {c : Circ ι} {n K : ℕ}
      (hc : CostApart I O c n K) : CostApart I O ((Circ.ofList gs).seq c) n (K + b)
  /-- The number of operations is an upper bound; the number of output bits is not. -/
  | more {c : Circ ι} {n n' K : ℕ} (hc : CostApart I O c n K) (hn : n ≤ n') :
      CostApart I O c n' K

namespace CostApart

variable {c d : Circ ι} {n m K L : ℕ}

/-- A larger bound on the operations and the same number of output bits. -/
lemma mono (hc : CostApart I O c n K) (hn : n ≤ m) (hK : K = L) : CostApart I O c m L :=
  hK ▸ hc.more hn

/-- More qubits allowed as inputs and outputs. -/
lemma subset {I₁ O₁ : Set ι} (hI : I ⊆ I₁) (hO : O ⊆ O₁) (hc : CostApart I O c n K) :
    CostApart I₁ O₁ c n K := by
  induction hc with
  | stop => exact stop
  | gate g _ ih => exact gate g ih
  | meas i _ _ ih₀ ih₁ => exact meas i ih₀ ih₁
  | reads hg _ ih =>
    obtain ⟨hc, a, x, y, B, hx, hy, hxy, hxI, hyO, hl, hf⟩ := hg
    refine reads ⟨fun g hg => ?_, a, x, y, B, hx, hy, hxy, fun j => hI (hxI j), fun i => hO (hyO i),
      hl, hf⟩ ih
    obtain ⟨u, v, huv, hu, hv, rfl⟩ := hc g hg
    exact ⟨u, v, huv, hI hu, hv.imp (@hI v) (@hO v), rfl⟩
  | more _ hn ih => exact ih.more hn

/-- Every circuit uses at most `opCount` operations and possibly no linear map. -/
lemma ofCount : ∀ c : Circ ι, CostApart I O c c.opCount 0
  | .stop => stop
  | .gate g c => (gate g (ofCount c)).more (by simp [Circ.opCount, Nat.add_comm])
  | .meas i c₀ c₁ =>
    (meas i ((ofCount c₀).more (le_max_left _ _)) ((ofCount c₁).more (le_max_right _ _))).more
      (by simp [Circ.opCount, Nat.add_comm])

/-- **All operations**: those apart from the linear maps, and the CNOT gates of the maps, which are
at most `3 K` times the number of qubits in total. -/
lemma opCount_le (hc : CostApart I O c n K) : c.opCount ≤ n + 3 * (Fintype.card ι * K) := by
  induction hc with
  | stop => simp [Circ.opCount]
  | gate g _ ih => simp only [Circ.opCount]; omega
  | meas i _ _ ih₀ ih₁ => simp only [Circ.opCount]; omega
  | reads hg _ ih =>
    have := hg.length_le
    rw [Circ.opCount_seq, Circ.opCount_ofList, Nat.mul_add]
    omega
  | more _ hn ih => exact ih.trans (Nat.add_le_add_right hn _)

/-- A gate list uses its number of gates. -/
lemma gates (gs : List (Gate ι)) : CostApart I O (Circ.ofList gs) gs.length 0 := by
  simpa using ofCount (I := I) (O := O) (Circ.ofList gs)

/-- One circuit after another. -/
lemma seq (hc : CostApart I O c n K) (hd : CostApart I O d m L) :
    CostApart I O (c.seq d) (n + m) (K + L) := by
  induction hc with
  | stop => simpa [Circ.seq] using hd
  | gate g _ ih => exact (gate g ih).mono (by omega) rfl
  | meas i _ _ ih₀ ih₁ => exact (meas i ih₀ ih₁).mono (by omega) rfl
  | reads hg _ ih => rw [Circ.seq_assoc]; exact (reads hg ih).mono le_rfl (by omega)
  | more _ hn ih => exact ih.more (by omega)

/-- A binary linear map alone. -/
lemma linear {gs : List (Gate ι)} {b : ℕ} (hg : ReadsBits I O gs b) :
    CostApart I O (Circ.ofList gs) 0 b := by
  have := reads hg stop
  rwa [show (Circ.ofList gs).seq .stop = Circ.ofList gs by
    rw [show (Circ.stop : Circ ι) = Circ.ofList [] from rfl, ← Circ.ofList_append, List.append_nil],
    Nat.zero_add] at this

/-- Two gate lists, one after another. -/
lemma append {gs hs : List (Gate ι)} (hg : CostApart I O (Circ.ofList gs) n K)
    (hh : CostApart I O (Circ.ofList hs) m L) :
    CostApart I O (Circ.ofList (gs ++ hs)) (n + m) (K + L) := by
  rw [Circ.ofList_append]
  exact hg.seq hh

/-- A relabelling of the qubits by an injective map keeps both numbers. -/
lemma map {f : ι → κ} (hf : Function.Injective f) (hI : ∀ v ∈ I, f v ∈ I') (hO : ∀ v ∈ O, f v ∈ O')
    (hc : CostApart I O c n K) : CostApart I' O' (c.map f) n K := by
  induction hc with
  | stop => exact stop
  | gate g _ ih => exact gate _ ih
  | meas i _ _ ih₀ ih₁ => exact meas _ ih₀ ih₁
  | reads hg _ ih => rw [Circ.map_seq, Circ.map_ofList]; exact reads (hg.map hf hI hO) ih
  | more _ hn ih => exact ih.more hn

/-- In elementary gates there are at most three times as many operations, and the linear maps are
unchanged. -/
lemma legal (hc : CostApart I O c n K) : CostApart I O c.legal (3 * n) K := by
  induction hc with
  | stop => exact stop
  | gate g _ ih =>
    refine ((gates g.legal).seq ih).mono ?_ (Nat.zero_add _)
    have := g.length_legal_le
    omega
  | meas i _ _ ih₀ ih₁ => exact (meas i ih₀ ih₁).more (by omega)
  | reads hg _ ih =>
    rw [Circ.legal_seq, Circ.legal_ofList, hg.legal]
    exact reads hg ih
  | more _ hn ih => exact ih.more (by omega)

omit [Fintype ι] [DecidableEq ι] in
/-- What follows a gate list in a gate list is a gate list. -/
lemma ofList_eq_seq : ∀ (hs gs : List (Gate ι)) (c : Circ ι),
    Circ.ofList gs = (Circ.ofList hs).seq c → ∃ gs', c = Circ.ofList gs' ∧ gs = hs ++ gs'
  | [], gs, _, h => ⟨gs, h.symm, rfl⟩
  | _ :: _, [], _, h => by simp [Circ.ofList, Circ.seq] at h
  | g :: hs, g' :: gs, c, h => by
    simp only [Circ.ofList, Circ.seq, Circ.gate.injEq] at h
    obtain ⟨gs', hc, hgs⟩ := ofList_eq_seq hs gs c h.2
    exact ⟨gs', hc, by rw [h.1, hgs, List.cons_append]⟩

/-- **Every gate outside the linear maps is counted**: of the gates of a list that act on a qubit
that is neither in `I` nor in `O`, there are at most `n`, whatever the list does as a whole. -/
theorem outside_le {gs : List (Gate ι)} (h : CostApart I O (Circ.ofList gs) n K)
    (p : Gate ι → Bool) (hp : ∀ g, p g = true → ∃ v ∈ g.wires, v ∉ I ∧ v ∉ O) :
    gs.countP p ≤ n := by
  generalize hc : Circ.ofList gs = c at h
  induction h generalizing gs with
  | stop =>
    cases gs with
    | nil => simp
    | cons g gs => simp [Circ.ofList] at hc
  | gate g _ ih =>
    cases gs with
    | nil => simp
    | cons g' gs =>
      simp only [Circ.ofList, Circ.gate.injEq] at hc
      have := ih hc.2
      rw [List.countP_cons]
      split_ifs <;> omega
  | meas i _ _ _ _ => cases gs <;> simp [Circ.ofList] at hc
  | reads hg _ ih =>
    obtain ⟨gs', rfl, rfl⟩ := ofList_eq_seq _ _ _ hc
    rw [List.countP_append, List.countP_eq_zero.2 fun g hg' hpg => ?_, Nat.zero_add]
    · exact ih rfl
    obtain ⟨u, v, -, hu, hv, rfl⟩ := hg.1 g hg'
    obtain ⟨w, hw, hwI, hwO⟩ := hp _ hpg
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hwI hu
    · exact hv.elim hwI hwO
  | more _ hn ih => exact (ih hc).trans hn

/-- A gate list without operations apart from its linear maps changes no qubit outside `O`. -/
theorem unchanged {gs : List (Gate ι)} (h : CostApart I O (Circ.ofList gs) 0 K) {v : ι}
    (hv : v ∉ O) (z : Bits ι) : Circ.listFn gs z v = z v := by
  generalize hc : Circ.ofList gs = c at h
  generalize hn : 0 = n at h
  induction h generalizing gs z with
  | stop =>
    cases gs with
    | nil => rfl
    | cons g gs => simp [Circ.ofList] at hc
  | gate g _ _ => omega
  | meas i _ _ _ _ => omega
  | reads hg _ ih =>
    obtain ⟨gs', rfl, rfl⟩ := ofList_eq_seq _ _ _ hc
    rw [Gray.listFn_append_apply, ih _ rfl hn, hg.unchanged hv]
  | more _ hle ih => exact ih z hc (by omega)

/-- **A single CNOT gate on a data qubit costs one operation**: by itself it is not a linear map
with outputs in `O` when its target is not in `O`. For gates within a longer list see
`outside_le`. -/
theorem data_cnot {u v : ι} (huv : u ≠ v) (hv : v ∉ O)
    (h : CostApart I O (Circ.ofList [Gate.cnot u v]) n K) : 1 ≤ n := by
  by_contra h0
  obtain rfl : n = 0 := by omega
  have := h.unchanged hv (fun w => decide (w = u))
  simp [Circ.listFn, Gate.fn, cnotFun, huv, huv.symm] at this

/-- Measuring and resetting `m` qubits takes at most `2 m` operations. -/
lemma measRegReset : ∀ (m : ℕ) (r : Fin m → ι) (k : Bits (Fin m) → Circ ι),
    (∀ o, CostApart I O (k o) n K) → CostApart I O (Circ.measRegReset m r k) (2 * m + n) K
  | 0, _, _, hk => (hk _).more (by omega)
  | m + 1, r, k, hk => by
    refine (meas (r 0) (n := 2 * m + n + 1)
      ((measRegReset m _ _ fun _ => hk _).more (by omega))
      (gate _ (measRegReset m _ _ fun _ => hk _))).more (by omega)

/-- **Consuming a phase state** on `m` qubits takes at most `3 m` operations besides those of its
correction. -/
lemma feedWith {m : ℕ} (r o : Fin m → ι) (corr : Bits (Fin m) → List (Gate ι))
    (h : ∀ s, CostApart I O (Circ.ofList (corr s)) n K) :
    CostApart I O (Circ.feedWith r o corr) (3 * m + n) K := by
  unfold Circ.feedWith
  refine ((gates _).seq (measRegReset m r _ h)).mono ?_ (Nat.zero_add _)
  rw [length_cxReg]
  omega

end CostApart

/-! ### Table reads and corrections -/

section Reads

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Lr Lc Li n : ℕ}
  {g : Bits (Fin Lr) × Bits (Fin Li) → ι} {C : Bits (Fin Lc) → ι}
  {aux : ι} {I O : Set ι}

/-- **A table read** of `n` bits: two linear maps with `2^{L_c} n` output bits each, and
`2^{L_c} n` Toffoli gates selecting the column. -/
lemma costApart_extRead {wd : Bits (Fin Lc) × Fin n → ι} {tg : Fin n → ι}
    (h : Ext.ReadOK g C wd aux tg) (hg : Function.Injective g) (hgI : ∀ p, g p ∈ I)
    (haI : aux ∈ I) (hwO : ∀ q, wd q ∈ O)
    (T : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin n)) :
    CostApart I O (Circ.ofList (Ext.extRead T g C wd aux tg)) (2 ^ Lc * n) (2 * (2 ^ Lc * n)) ∧
      CostApart I O (Circ.ofList (Ext.extRead T g C wd aux tg).reverse) (2 ^ Lc * n)
        (2 * (2 ^ Lc * n)) := by
  have hm := readsBits_readMap (T := T) h hg hgI haI hwO
  have hl : (Ext.selLayer C wd tg).length = 2 ^ Lc * n := by
    have h1 := Ext.length_extRead T g C wd aux tg
    have h2 : (Ext.extRead T g C wd aux tg).length =
      (Ext.readMap T g wd aux).length + (Ext.selLayer C wd tg).length +
        (Ext.readMap T g wd aux).length := by simp [Ext.extRead, Nat.add_assoc]
    omega
  constructor
  · exact (((CostApart.linear hm).append (CostApart.gates _)).append (CostApart.linear hm)).mono
      (by omega) (by omega)
  · rw [Ext.extRead, List.reverse_append, List.reverse_append]
    refine ((CostApart.linear hm.reverse).append ((CostApart.gates _).append
      (CostApart.linear hm.reverse))).mono ?_ (by omega)
    rw [List.length_reverse]
    omega

/-- **A correction** for an outcome of `m` bits reads and erases `m + 1` bits: four linear maps
with `2^{L_c} (m + 1)` output bits each. -/
lemma costApart_wordCorr {m : ℕ} {wd : Bits (Fin Lc) × Fin (m + 1) → ι} {c : Fin m → ι} {c₀ : ι}
    (h : Ext.ReadOK g C wd aux (Fin.append c fun _ : Fin 1 => c₀)) (hg : Function.Injective g)
    (hgI : ∀ p, g p ∈ I) (haI : aux ∈ I) (hwO : ∀ q, wd q ∈ O)
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    (o : Fin m → ι) (s : Bits (Fin m)) :
    CostApart I O (Circ.ofList (Circ.wordCorr (Ext.corrLoad Q g C wd aux c c₀) c c₀ o s))
      (2 * (2 ^ Lc * (m + 1)) + (m + 1)) (4 * (2 ^ Lc * (m + 1))) := by
  obtain ⟨h₁, h₂⟩ := costApart_extRead h hg hgI haI hwO (Ext.corrTab Q s)
  refine ((h₁.append (CostApart.gates (Circ.wordApply c c₀ o))).append h₂).mono ?_ (by omega)
  rw [length_wordApply]
  omega

end Reads

end Graded.Paper.SingleProgram
