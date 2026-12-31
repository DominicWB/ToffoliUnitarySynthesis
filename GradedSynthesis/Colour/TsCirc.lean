import GradedSynthesis.Prog.Node
import GradedSynthesis.Semantics.Elementary
import GradedSynthesis.Semantics.RkList

/-!
# The controlled timestamp transposition as a classical gate list

Wires `ι` carry a timestamp register `ts : Fin (n + 1) → ι` (bit `0` is the leading bit `b`, the
bits `i.succ` form `y`), a signal-work register `wk : Wt → ι`, two mode wires `wa, we` (direction
`a`, enable `e`) and clean ancillas `anc : Fin (n + |Wt| + 2) → ι`. For colours `t₀, t₁` and a
condition `P` on `(a, e)` write `t_a = if a then t₁ else t₀`. The gate list

  `tsC = M ++ F ++ M`

consists of
* `M` (`mBlk`, ancilla `0` is `q`): `q ← q ⊕ (b ∧ a)`, then
  `y_i ← y_i ⊕ [t₀ i] b ⊕ [t₀ i ≠ t₁ i] q`, then `q ← q ⊕ (b ∧ a)` again; on a clean `q` this is
  `y ← y ⊕ b · t_a`, and every other wire is fixed;
* `F` (`fBlk`, ancillas `1, 2, …` are `c_0, c_1, …`): `c_0 ← c_0 ⊕ P(a, e)` (algebraic normal
  form, at most one Toffoli), a NOR-ladder `c_{k+1} ← c_k ∧ ¬x_k` over the inputs
  `x = (y, work)`, the two CNOTs `b ← b ⊕ c_n ⊕ c_{n+|Wt|}` (so that
  `b ← b ⊕ (P(a, e) ∧ [y = 0] ∧ [work ≠ 0])`), and the reversed computation.

On inputs with clean ancillas the timestamp values `0` and `κ = 1·t_a = kap t_a` are exchanged
when `P(a, e)` holds and the work is not clean; every other timestamp value is fixed
(`listFn_tsC_ts`, pointwise `listFn_tsC`). Every wire outside the timestamp register (ancillas,
mode wires, work, all other wires) keeps its value on every input (`listFn_tsC_of_not_ts`,
`listFn_tsC_anc`). On the layout `Fin (n + 1) ⊕ (W ⊕ D)` of `Logical.tsSwapFn` this is the
basis map of `tsSwap κ` when `P(a, e)` holds, and the identity otherwise (`listFn_tsC_emb`).

Every gate is classical (`classical_tsC`, so `listOp_tsC`), all gates act inside the timestamp,
the ancillas, the mode wires and the work (`frame_tsC`), the circuit is elementary (`elem_tsC`),
and it uses at most `2 (n + |Wt|) + 6` Toffoli gates (`tof_tsC_le`, `tofCount_tsC_le`) and at
most `8 (n + |Wt|) + 14` gates (`length_tsC_le`, `opCount_tsC_le`).
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace TsCirc

open Logical Prog

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Single gates -/

lemma cnotFun_eq {c t : ι} (h : c ≠ t) (z : Bits ι) :
    cnotFun c t z = Function.update z t (xor (z t) (z c)) := by
  simp [cnotFun, h]

lemma tofFun_eq {c₁ c₂ t : ι} (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (z : Bits ι) :
    tofFun c₁ c₂ t z = Function.update z t (xor (z t) (z c₁ && z c₂)) := by
  simp [tofFun, h₁, h₂]

lemma cnotFun_ne {c t v : ι} (h : v ≠ t) (z : Bits ι) : cnotFun c t z v = z v := by
  unfold cnotFun
  split_ifs
  · rfl
  · exact Function.update_of_ne h _ _

lemma tofFun_ne {c₁ c₂ t v : ι} (h : v ≠ t) (z : Bits ι) : tofFun c₁ c₂ t z v = z v := by
  unfold tofFun
  split_ifs
  · rfl
  · exact Function.update_of_ne h _ _

/-! ### Compute, act, uncompute -/

/-- **Compute, act, uncompute.** If `C` acts off `T` and `mid` changes only wires in `T`, then
`C ++ mid ++ C.reverse` acts on `T` as `mid` after `C`, and fixes every other wire, on every
input. -/
lemma listFn_conj {C mid : List (Gate ι)} {T : ι → Prop} (hC : Circ.Frame C fun v => ¬ T v)
    (hmid : ∀ y v, ¬ T v → Circ.listFn mid y v = y v) (z : Bits ι) :
    (∀ v, T v → Circ.listFn (C ++ mid ++ C.reverse) z v =
      Circ.listFn mid (Circ.listFn C z) v) ∧
    (∀ v, ¬ T v → Circ.listFn (C ++ mid ++ C.reverse) z v = z v) := by
  classical
  set z₂ := Circ.listFn mid (Circ.listFn C z) with hz₂
  let z' : Bits ι := fun v => if T v then z₂ v else z v
  have key : Circ.listFn C z' = z₂ := by
    funext v
    by_cases hT : T v
    · rw [Circ.listFn_apply_of_frame hC z' v (not_not.2 hT)]
      simp only [z', if_pos hT]
    · rw [Circ.listFn_congr_of_frame hC z' z (fun w hw => by simp only [z', if_neg hw]) v hT,
        hz₂, hmid _ v hT]
  have hfull : Circ.listFn (C ++ mid ++ C.reverse) z = z' := by
    rw [Circ.listFn_append, Circ.listFn_append, Function.comp_apply, Function.comp_apply,
      ← hz₂, ← key, Circ.listFn_reverse_apply]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rw [hfull]; simp only [z', if_pos hv]
  · rw [hfull]; simp only [z', if_neg hv]

/-! ### Blocks XORing into distinct wires -/

/-- Blocks `g i` for `i` in a duplicate-free list, block `i` XORing `f i z` into the wire `y i`,
where `f i` does not read the wires `y j`. -/
lemma listFn_flatMap_xor {α : Type*} (y : α → ι) (hy : Function.Injective y)
    (g : α → List (Gate ι)) (f : α → Bits ι → Bool)
    (hg : ∀ i z, Circ.listFn (g i) z = Function.update z (y i) (xor (z (y i)) (f i z)))
    (hf : ∀ i j z c, f i (Function.update z (y j) c) = f i z) :
    ∀ (L : List α), L.Nodup → ∀ z : Bits ι,
      (∀ i ∈ L, Circ.listFn (L.flatMap g) z (y i) = xor (z (y i)) (f i z)) ∧
      (∀ v, (∀ i ∈ L, y i ≠ v) → Circ.listFn (L.flatMap g) z v = z v)
  | [], _, z => ⟨fun i hi => by simp at hi, fun v _ => rfl⟩
  | i₀ :: L, hnd, z => by
    have hnd' := List.nodup_cons.1 hnd
    have hS : Circ.listFn ((i₀ :: L).flatMap g) z =
        Circ.listFn (L.flatMap g) (Function.update z (y i₀) (xor (z (y i₀)) (f i₀ z))) := by
      rw [List.flatMap_cons, Circ.listFn_append, Function.comp_apply, hg]
    obtain ⟨ih1, ih2⟩ := listFn_flatMap_xor y hy g f hg hf L hnd'.2
      (Function.update z (y i₀) (xor (z (y i₀)) (f i₀ z)))
    refine ⟨fun i hi => ?_, fun v hv => ?_⟩
    · rw [hS]
      rcases List.mem_cons.1 hi with h | hi
      · subst h
        rw [ih2 _ (fun j hj h => hnd'.1 (by rw [← hy h]; exact hj)), Function.update_self]
      · have hne : y i ≠ y i₀ := fun h => hnd'.1 (by rw [← hy h]; exact hi)
        rw [ih1 i hi, hf, Function.update_of_ne hne]
    · rw [hS, ih2 v (fun j hj => hv j (List.mem_cons_of_mem _ hj)),
        Function.update_of_ne (fun h => hv i₀ List.mem_cons_self h.symm)]

/-! ### The colour block `y ← y ⊕ b · t_a` -/

section MBlk

variable {n : ℕ}

/-- Bit `i` of the CNOT layer: `y_i ← y_i ⊕ [t₀ i] b ⊕ [t₀ i ≠ t₁ i] q`. -/
def mBit (b q : ι) (y : Fin n → ι) (t₀ t₁ : Fin n → Bool) (i : Fin n) : List (Gate ι) :=
  (if t₀ i then [Gate.cnot b (y i)] else []) ++
    (if xor (t₀ i) (t₁ i) then [Gate.cnot q (y i)] else [])

/-- The CNOT layer of the colour block. -/
def mMid (b q : ι) (y : Fin n → ι) (t₀ t₁ : Fin n → Bool) : List (Gate ι) :=
  (List.finRange n).flatMap (mBit b q y t₀ t₁)

/-- **The colour block**: `q ← q ⊕ (b ∧ a)`, the CNOT layer, `q ← q ⊕ (b ∧ a)`. -/
def mBlk (b a q : ι) (y : Fin n → ι) (t₀ t₁ : Fin n → Bool) : List (Gate ι) :=
  [Gate.toffoli b a q] ++ mMid b q y t₀ t₁ ++ [Gate.toffoli b a q].reverse

lemma listFn_mBit (b q : ι) (y : Fin n → ι) (t₀ t₁ : Fin n → Bool) (i : Fin n)
    (hb : b ≠ y i) (hq : q ≠ y i) (z : Bits ι) :
    Circ.listFn (mBit b q y t₀ t₁ i) z = Function.update z (y i)
      (xor (z (y i)) (xor (t₀ i && z b) (xor (t₀ i) (t₁ i) && z q))) := by
  have e1 : ∀ w : Bits ι, Circ.listFn [Gate.cnot b (y i)] w =
      Function.update w (y i) (xor (w (y i)) (w b)) := fun w => cnotFun_eq hb w
  have e2 : ∀ w : Bits ι, Circ.listFn [Gate.cnot q (y i)] w =
      Function.update w (y i) (xor (w (y i)) (w q)) := fun w => cnotFun_eq hq w
  unfold mBit
  rw [Circ.listFn_append, Function.comp_apply]
  cases h0 : t₀ i <;> cases h1 : t₁ i <;>
    simp [e1, e2, Function.update_of_ne hq]

lemma mem_mBlk {b a q : ι} {y : Fin n → ι} {t₀ t₁ : Fin n → Bool} {g : Gate ι}
    (hg : g ∈ mBlk b a q y t₀ t₁) :
    g = Gate.toffoli b a q ∨ ∃ i, g = Gate.cnot b (y i) ∨ g = Gate.cnot q (y i) := by
  unfold mBlk mMid at hg
  simp only [List.reverse_singleton, List.mem_append, List.mem_singleton, List.mem_flatMap] at hg
  rcases hg with (h | ⟨i, -, hi⟩) | h
  · exact Or.inl h
  · right
    refine ⟨i, ?_⟩
    unfold mBit at hi
    rw [List.mem_append] at hi
    rcases hi with h | h <;> split_ifs at h <;>
      simp only [List.mem_singleton, List.not_mem_nil] at h
    · exact Or.inl h
    · exact Or.inr h
  · exact Or.inl h

/-- **The colour block** XORs `[t₀ i] b ⊕ [t₀ i ≠ t₁ i] (q ⊕ b a)` into `y_i` and fixes every other
wire, on every input. -/
lemma listFn_mBlk (b a q : ι) (y : Fin n → ι) (hy : Function.Injective y)
    (t₀ t₁ : Fin n → Bool) (hb : ∀ i, b ≠ y i) (ha : ∀ i, a ≠ y i) (hq : ∀ i, q ≠ y i)
    (hbq : b ≠ q) (haq : a ≠ q) (z : Bits ι) :
    (∀ i, Circ.listFn (mBlk b a q y t₀ t₁) z (y i) =
      xor (z (y i)) (xor (t₀ i && z b) (xor (t₀ i) (t₁ i) && xor (z q) (z b && z a)))) ∧
    (∀ v, (∀ i, y i ≠ v) → Circ.listFn (mBlk b a q y t₀ t₁) z v = z v) := by
  have hX := fun w => listFn_flatMap_xor y hy (mBit b q y t₀ t₁)
    (fun i w => xor (t₀ i && w b) (xor (t₀ i) (t₁ i) && w q))
    (fun i w => listFn_mBit b q y t₀ t₁ i (hb i) (hq i) w)
    (fun i j w c => by simp only [Function.update_of_ne (hb j), Function.update_of_ne (hq j)])
    (List.finRange n) (List.nodup_finRange n) w
  have hC : Circ.Frame [Gate.toffoli b a q] fun v => ¬ ∃ i, y i = v := by
    intro g hg w hw
    rw [List.mem_singleton] at hg
    subst hg
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rintro ⟨i, hi⟩
    rcases hw with rfl | rfl | rfl
    · exact hb i hi.symm
    · exact ha i hi.symm
    · exact hq i hi.symm
  have hmid : ∀ w v, (¬ ∃ i, y i = v) → Circ.listFn (mMid b q y t₀ t₁) w v = w v :=
    fun w v hv => (hX w).2 v (fun i _ h => hv ⟨i, h⟩)
  obtain ⟨h1, h2⟩ := listFn_conj hC hmid z
  refine ⟨fun i => ?_, fun v hv => h2 v (fun ⟨i, h⟩ => hv i h)⟩
  rw [mBlk, h1 _ ⟨i, rfl⟩]
  have ht : Circ.listFn [Gate.toffoli b a q] z = Function.update z q (xor (z q) (z b && z a)) :=
    tofFun_eq hbq haq z
  rw [mMid, (hX _).1 i (List.mem_finRange i), ht, Function.update_of_ne (hq i).symm,
    Function.update_of_ne hbq, Function.update_self]

end MBlk

/-! ### The condition `P(a, e)` -/

section PGates

/-- `c ← c ⊕ P(a, e)`, through the algebraic normal form of `P` (at most one Toffoli). -/
def pGates (P : Bool → Bool → Bool) (wa we c : ι) : List (Gate ι) :=
  (if P false false then [Gate.x c] else []) ++
  (if xor (P false false) (P true false) then [Gate.cnot wa c] else []) ++
  (if xor (P false false) (P false true) then [Gate.cnot we c] else []) ++
  (if xor (xor (P false false) (P true false)) (xor (P false true) (P true true)) then
    [Gate.toffoli wa we c] else [])

/-- The algebraic normal form of a function of two bits. -/
lemma anf (P : Bool → Bool → Bool) (a e : Bool) :
    xor (xor (xor (P false false) (xor (P false false) (P true false) && a))
      (xor (P false false) (P false true) && e))
      (xor (xor (P false false) (P true false)) (xor (P false true) (P true true)) && (a && e)) =
    P a e := by
  cases a <;> cases e <;> cases P false false <;> cases P true false <;> cases P false true <;>
    cases P true true <;> rfl

lemma listFn_pGates (P : Bool → Bool → Bool) (wa we c : ι) (ha : wa ≠ c) (he : we ≠ c)
    (z : Bits ι) :
    Circ.listFn (pGates P wa we c) z = Function.update z c (xor (z c) (P (z wa) (z we))) := by
  have g1 : ∀ (β : Bool) (w : Bits ι), Circ.listFn (if β then [Gate.x c] else []) w =
      Function.update w c (xor (w c) β) := by
    intro β w
    cases β
    · simp
    · simp [Gate.fn, xFun]
  have g2 : ∀ (u : ι), u ≠ c → ∀ (β : Bool) (w : Bits ι),
      Circ.listFn (if β then [Gate.cnot u c] else []) w =
        Function.update w c (xor (w c) (β && w u)) := by
    intro u hu β w
    cases β
    · simp
    · simp [Gate.fn, cnotFun_eq hu]
  have g3 : ∀ (β : Bool) (w : Bits ι),
      Circ.listFn (if β then [Gate.toffoli wa we c] else []) w =
        Function.update w c (xor (w c) (β && (w wa && w we))) := by
    intro β w
    cases β
    · simp
    · simp [Gate.fn, tofFun_eq ha he]
  unfold pGates
  rw [Circ.listFn_append, Circ.listFn_append, Circ.listFn_append]
  simp only [Function.comp_apply, g1, g2 wa ha, g2 we he, g3, Function.update_self,
    Function.update_idem, Function.update_of_ne ha, Function.update_of_ne he]
  congr 1
  rw [← anf P (z wa) (z we)]
  simp only [Bool.xor_assoc]

lemma mem_pGates {P : Bool → Bool → Bool} {wa we c : ι} {g : Gate ι}
    (hg : g ∈ pGates P wa we c) :
    g = Gate.x c ∨ g = Gate.cnot wa c ∨ g = Gate.cnot we c ∨ g = Gate.toffoli wa we c := by
  unfold pGates at hg
  simp only [List.mem_append] at hg
  rcases hg with ((h | h) | h) | h <;> split_ifs at h <;>
    simp only [List.mem_singleton, List.not_mem_nil] at h <;> simp [h]

lemma tof_pGates_le (P : Bool → Bool → Bool) (wa we c : ι) :
    ((pGates P wa we c).map Gate.tof).sum ≤ 1 := by
  unfold pGates
  split_ifs <;> simp [Gate.tof]

lemma length_pGates_le (P : Bool → Bool → Bool) (wa we c : ι) :
    (pGates P wa we c).length ≤ 4 := by
  unfold pGates
  split_ifs <;> simp

end PGates

/-! ### The NOR-ladder -/

section NorChain

/-- The NOR-ladder: `a₁ ← p ∧ ¬x₁`, `a₂ ← a₁ ∧ ¬x₂`, … (one Toffoli and one CNOT per step, on
clean accumulators `aₖ`). -/
def norChain : ι → List ι → List ι → List (Gate ι)
  | p, x :: xs, a :: as => Gate.toffoli p x a :: Gate.cnot p a :: norChain a xs as
  | _, _, _ => []

lemma norChain_classical (p : ι) (xs as : List ι) :
    ∀ g ∈ norChain p xs as, Circ.Classical g := by
  induction xs generalizing p as with
  | nil => intro g hg; cases as <;> simp [norChain] at hg
  | cons x xs ih =>
    cases as with
    | nil => intro g hg; simp [norChain] at hg
    | cons a as =>
      intro g hg
      simp only [norChain, List.mem_cons] at hg
      rcases hg with rfl | rfl | hg
      · trivial
      · trivial
      · exact ih a as g hg

lemma norChain_wires (p : ι) (xs as : List ι) :
    ∀ g ∈ norChain p xs as, ∀ w ∈ g.wires, w = p ∨ w ∈ xs ∨ w ∈ as := by
  induction xs generalizing p as with
  | nil => intro g hg; cases as <;> simp [norChain] at hg
  | cons x xs ih =>
    cases as with
    | nil => intro g hg; simp [norChain] at hg
    | cons a as =>
      intro g hg w hw
      simp only [norChain, List.mem_cons] at hg
      rcases hg with rfl | rfl | hg
      · simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> simp
      · simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> simp
      · rcases ih a as g hg w hw with h | h | h
        · subst h; simp
        · simp [h]
        · simp [h]

lemma norChain_elem (p : ι) (xs as : List ι) (hp : p ∉ as) (hpx : p ∉ xs)
    (hxs : ∀ x ∈ xs, x ∉ as) (has : as.Nodup) : ∀ g ∈ norChain p xs as, g.Elem := by
  induction xs generalizing p as with
  | nil => intro g hg; cases as <;> simp [norChain] at hg
  | cons x xs ih =>
    cases as with
    | nil => intro g hg; simp [norChain] at hg
    | cons a as =>
      intro g hg
      have hpa : p ≠ a := fun h => hp (h ▸ List.mem_cons_self)
      have hpx' : p ≠ x := fun h => hpx (h ▸ List.mem_cons_self)
      have hxa : x ≠ a := fun h => hxs x List.mem_cons_self (h ▸ List.mem_cons_self)
      simp only [norChain, List.mem_cons] at hg
      rcases hg with rfl | rfl | hg
      · exact ⟨hpx', hpa, hxa⟩
      · exact hpa
      · refine ih a as (List.nodup_cons.1 has).1 ?_ ?_ (List.nodup_cons.1 has).2 g hg
        · intro ha
          exact hxs a (List.mem_cons_of_mem _ ha) List.mem_cons_self
        · intro y hy hya
          exact hxs y (List.mem_cons_of_mem _ hy) (List.mem_cons_of_mem _ hya)

lemma length_norChain (p : ι) (xs as : List ι) (h : xs.length = as.length) :
    (norChain p xs as).length = 2 * xs.length := by
  induction xs generalizing p as with
  | nil => cases as <;> simp [norChain]
  | cons x xs ih =>
    cases as with
    | nil => simp at h
    | cons a as =>
      simp only [norChain, List.length_cons]
      rw [ih a as (by simpa using h)]
      omega

lemma tof_norChain (p : ι) (xs as : List ι) (h : xs.length = as.length) :
    ((norChain p xs as).map Gate.tof).sum = xs.length := by
  induction xs generalizing p as with
  | nil => cases as <;> simp [norChain]
  | cons x xs ih =>
    cases as with
    | nil => simp at h
    | cons a as =>
      simp only [norChain, List.map_cons, List.sum_cons, List.length_cons]
      rw [ih a as (by simpa using h)]
      simp only [Gate.tof]
      omega

/-- Wires off the accumulators are not changed by the ladder. -/
lemma norChain_apply_of_not_mem (p : ι) (xs as : List ι) (z : Bits ι) (v : ι)
    (hv : v ∉ as) : Circ.listFn (norChain p xs as) z v = z v := by
  induction xs generalizing p as z with
  | nil => cases as <;> rfl
  | cons x xs ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      have hva : v ≠ a := fun h => hv (h ▸ List.mem_cons_self)
      simp only [norChain, Circ.listFn_cons, Function.comp_apply]
      rw [ih a as _ (fun h => hv (List.mem_cons_of_mem _ h))]
      simp only [Gate.fn]
      rw [cnotFun_ne hva, tofFun_ne hva]

/-- **The NOR-ladder.** On clean accumulators, the `k`-th wire of `p :: as` ends up holding
`p ∧ ¬x₁ ∧ ⋯ ∧ ¬xₖ`. -/
lemma norChain_apply (p : ι) (xs as : List ι) (hlen : xs.length = as.length) (hp : p ∉ as)
    (hxs : ∀ x ∈ xs, x ∉ as) (has : as.Nodup) (z : Bits ι) (hz : ∀ a ∈ as, z a = false)
    (k : ℕ) (hk : k < (p :: as).length) :
    Circ.listFn (norChain p xs as) z ((p :: as)[k]) =
      (z p && (xs.take k).all fun x => !z x) := by
  induction xs generalizing p as z k with
  | nil =>
    cases as with
    | nil =>
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp [norChain]
    | cons a as => simp at hlen
  | cons x xs ih =>
    cases as with
    | nil => simp at hlen
    | cons a as =>
      have hpa : p ≠ a := fun h => hp (h ▸ List.mem_cons_self)
      have hxa : x ≠ a := fun h => hxs x List.mem_cons_self (h ▸ List.mem_cons_self)
      have haas : a ∉ as := (List.nodup_cons.1 has).1
      have hpas : p ∉ as := fun h => hp (List.mem_cons_of_mem _ h)
      have hza : z a = false := hz a List.mem_cons_self
      set z₁ := Function.update z a (z p && !z x) with hz₁
      have hg : cnotFun p a (tofFun p x a z) = z₁ := by
        rw [tofFun_eq hpa hxa, cnotFun_eq hpa, Function.update_self, Function.update_of_ne hpa,
          Function.update_idem, hz₁, hza]
        congr 1
        cases z p <;> cases z x <;> rfl
      have hstep : Circ.listFn (norChain p (x :: xs) (a :: as)) z =
          Circ.listFn (norChain a xs as) z₁ := by
        show Circ.listFn (norChain a xs as) (cnotFun p a (tofFun p x a z)) = _
        rw [hg]
      rw [hstep]
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.take_zero, List.all_nil, Bool.and_true]
        rw [norChain_apply_of_not_mem _ _ _ _ _ hpas, hz₁, Function.update_of_ne hpa]
      | succ k =>
        rw [List.getElem_cons_succ]
        rw [ih a as (by simpa using hlen) haas
          (fun y hy h => hxs y (List.mem_cons_of_mem _ hy) (List.mem_cons_of_mem _ h))
          (List.nodup_cons.1 has).2 z₁
          (fun a' ha' => by
            have hne : a' ≠ a := fun h => haas (h ▸ ha')
            rw [hz₁, Function.update_of_ne hne]
            exact hz a' (List.mem_cons_of_mem _ ha'))
          k (by simpa using hk)]
        have hall : ((xs.take k).all fun y => !z₁ y) = (xs.take k).all fun y => !z y := by
          apply Circ.all_congr_of_mem
          intro y hy
          have hya : y ≠ a := fun h =>
            hxs y (List.mem_cons_of_mem _ (List.mem_of_mem_take hy)) (h ▸ List.mem_cons_self)
          rw [hz₁, Function.update_of_ne hya]
        rw [hall, hz₁, Function.update_self, List.take_succ_cons, List.all_cons, Bool.and_assoc]

end NorChain

/-! ### The flip block `b ← b ⊕ (P(a, e) ∧ [y = 0] ∧ [work ≠ 0])` -/

section FBlk

/-- **The flip block**: `p ← p ⊕ P(a, e)`, the NOR-ladder over `ys ++ ws` from `p` into `as`, the
CNOTs `b ← b ⊕ u₁ ⊕ u₂` (`u₁`, `u₂` the ladder wires after `ys` and after `ys ++ ws`), and the
reversed computation. -/
def fBlk (P : Bool → Bool → Bool) (b wa we p u₁ u₂ : ι) (as ys ws : List ι) : List (Gate ι) :=
  (pGates P wa we p ++ norChain p (ys ++ ws) as) ++ [Gate.cnot u₁ b, Gate.cnot u₂ b] ++
    (pGates P wa we p ++ norChain p (ys ++ ws) as).reverse

lemma mem_fBlk {P : Bool → Bool → Bool} {b wa we p u₁ u₂ : ι} {as ys ws : List ι} {g : Gate ι}
    (hg : g ∈ fBlk P b wa we p u₁ u₂ as ys ws) :
    g ∈ pGates P wa we p ∨ g ∈ norChain p (ys ++ ws) as ∨ g = Gate.cnot u₁ b ∨
      g = Gate.cnot u₂ b := by
  unfold fBlk at hg
  simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hg
  tauto

lemma pGates_wires {P : Bool → Bool → Bool} {wa we c : ι} {g : Gate ι}
    (hg : g ∈ pGates P wa we c) : ∀ w ∈ g.wires, w = wa ∨ w = we ∨ w = c := by
  intro w hw
  rcases mem_pGates hg with rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;> tauto

lemma frame_fBlk_C {P : Bool → Bool → Bool} {b wa we p : ι} {as ys ws : List ι}
    (hbwa : b ≠ wa) (hbwe : b ≠ we) (hbp : b ≠ p) (hbx : b ∉ ys ++ ws) (hbas : b ∉ as) :
    Circ.Frame (pGates P wa we p ++ norChain p (ys ++ ws) as) fun v => ¬ v = b := by
  intro g hg w hw
  rcases List.mem_append.1 hg with hg | hg
  · rcases pGates_wires hg w hw with rfl | rfl | rfl
    · exact fun h => hbwa h.symm
    · exact fun h => hbwe h.symm
    · exact fun h => hbp h.symm
  · rcases norChain_wires p (ys ++ ws) as g hg w hw with rfl | h | h
    · exact fun h => hbp h.symm
    · exact fun h' => hbx (h' ▸ h)
    · exact fun h' => hbas (h' ▸ h)

/-- The flip block fixes every wire other than `b`, on every input. -/
lemma listFn_fBlk_of_ne (P : Bool → Bool → Bool) (b wa we p u₁ u₂ : ι) (as ys ws : List ι)
    (hbwa : b ≠ wa) (hbwe : b ≠ we) (hbp : b ≠ p) (hbx : b ∉ ys ++ ws) (hbas : b ∉ as)
    (z : Bits ι) (v : ι) (hv : v ≠ b) :
    Circ.listFn (fBlk P b wa we p u₁ u₂ as ys ws) z v = z v :=
  (listFn_conj (mid := [Gate.cnot u₁ b, Gate.cnot u₂ b])
    (frame_fBlk_C (P := P) hbwa hbwe hbp hbx hbas)
    (fun y v hv => by
      show cnotFun u₂ b (cnotFun u₁ b y) v = y v
      rw [cnotFun_ne hv, cnotFun_ne hv]) z).2 v hv

lemma flip_val (b P Y Z : Bool) :
    xor (xor b (P && Y)) (P && (Y && Z)) = xor b (P && Y && !Z) := by
  cases b <;> cases P <;> cases Y <;> cases Z <;> rfl

/-- **The flip block** on clean ladder wires: `b ← b ⊕ (P(a, e) ∧ [ys = 0] ∧ [ws ≠ 0])`. -/
lemma listFn_fBlk_b (P : Bool → Bool → Bool) (b wa we p u₁ u₂ : ι) (as ys ws : List ι)
    (hlen : ys.length + ws.length = as.length) (hnd : (p :: as).Nodup)
    (hxs : ∀ x ∈ ys ++ ws, x ∉ p :: as) (hwa : wa ≠ p) (hwe : we ≠ p)
    (hbwa : b ≠ wa) (hbwe : b ≠ we) (hbx : b ∉ ys ++ ws) (hbpa : b ∉ p :: as)
    (h₁ : ys.length < (p :: as).length) (hu₁ : (p :: as)[ys.length] = u₁)
    (h₂ : ys.length + ws.length < (p :: as).length)
    (hu₂ : (p :: as)[ys.length + ws.length] = u₂)
    (z : Bits ι) (hz : ∀ c ∈ p :: as, z c = false) :
    Circ.listFn (fBlk P b wa we p u₁ u₂ as ys ws) z b =
      xor (z b) (P (z wa) (z we) && (ys.all fun x => !z x) && !(ws.all fun x => !z x)) := by
  have hbp : b ≠ p := fun h => hbpa (h ▸ List.mem_cons_self)
  have hbas : b ∉ as := fun h => hbpa (List.mem_cons_of_mem _ h)
  have hC := frame_fBlk_C (P := P) hbwa hbwe hbp hbx hbas
  obtain ⟨h1, -⟩ := listFn_conj (mid := [Gate.cnot u₁ b, Gate.cnot u₂ b]) hC
    (fun y v hv => by
      show cnotFun u₂ b (cnotFun u₁ b y) v = y v
      rw [cnotFun_ne hv, cnotFun_ne hv]) z
  have hu₁b : u₁ ≠ b := fun h => hbpa (by rw [← h, ← hu₁]; exact List.getElem_mem _)
  have hu₂b : u₂ ≠ b := fun h => hbpa (by rw [← h, ← hu₂]; exact List.getElem_mem _)
  rw [fBlk, h1 b rfl]
  set C := pGates P wa we p ++ norChain p (ys ++ ws) as with hCdef
  have hmidb : ∀ w : Bits ι, Circ.listFn [Gate.cnot u₁ b, Gate.cnot u₂ b] w b =
      xor (xor (w b) (w u₁)) (w u₂) := by
    intro w
    show cnotFun u₂ b (cnotFun u₁ b w) b = _
    rw [cnotFun_eq hu₂b, Function.update_self, cnotFun_ne hu₂b, cnotFun_eq hu₁b,
      Function.update_self]
  rw [hmidb]
  have hpas : p ∉ as := (List.nodup_cons.1 hnd).1
  have has : as.Nodup := (List.nodup_cons.1 hnd).2
  set z₀ := Function.update z p (xor (z p) (P (z wa) (z we))) with hz₀
  have hCz : Circ.listFn C z = Circ.listFn (norChain p (ys ++ ws) as) z₀ := by
    rw [hCdef, Circ.listFn_append, Function.comp_apply, listFn_pGates P wa we p hwa hwe]
  have hz₀as : ∀ a ∈ as, z₀ a = false := by
    intro a ha
    have hap : a ≠ p := fun h => hpas (h ▸ ha)
    rw [hz₀, Function.update_of_ne hap]
    exact hz a (List.mem_cons_of_mem _ ha)
  have hz₀p : z₀ p = P (z wa) (z we) := by
    rw [hz₀, Function.update_self, hz p List.mem_cons_self, Bool.false_xor]
  have hall : ∀ l : List ι, (∀ x ∈ l, x ≠ p) →
      (l.all fun x => !z₀ x) = l.all fun x => !z x := by
    intro l hl
    apply Circ.all_congr_of_mem
    intro x hx
    rw [hz₀, Function.update_of_ne (hl x hx)]
  have hxp : ∀ x ∈ ys ++ ws, x ≠ p := fun x hx h => hxs x hx (h ▸ List.mem_cons_self)
  have hxas : ∀ x ∈ ys ++ ws, x ∉ as := fun x hx h => hxs x hx (List.mem_cons_of_mem _ h)
  have hlen' : (ys ++ ws).length = as.length := by rw [List.length_append, hlen]
  have hv₁ : Circ.listFn C z u₁ = (P (z wa) (z we) && ys.all fun x => !z x) := by
    rw [hCz, ← hu₁, norChain_apply p (ys ++ ws) as hlen' hpas hxas has z₀ hz₀as _ h₁,
      List.take_left' rfl, hz₀p, hall ys (fun x hx => hxp x (List.mem_append_left _ hx))]
  have hv₂ : Circ.listFn C z u₂ =
      (P (z wa) (z we) && ((ys.all fun x => !z x) && ws.all fun x => !z x)) := by
    rw [hCz, ← hu₂, norChain_apply p (ys ++ ws) as hlen' hpas hxas has z₀ hz₀as _ h₂,
      ← List.length_append, List.take_length, hz₀p, hall _ hxp, List.all_append]
  have hvb : Circ.listFn C z b = z b :=
    Circ.listFn_apply_of_frame hC z b (not_not.2 rfl)
  rw [hvb, hv₁, hv₂, flip_val]

lemma classical_fBlk (P : Bool → Bool → Bool) (b wa we p u₁ u₂ : ι) (as ys ws : List ι) :
    ∀ g ∈ fBlk P b wa we p u₁ u₂ as ys ws, Circ.Classical g := by
  intro g hg
  rcases mem_fBlk hg with hg | hg | rfl | rfl
  · rcases mem_pGates hg with rfl | rfl | rfl | rfl <;> trivial
  · exact norChain_classical p _ as g hg
  · trivial
  · trivial

lemma elem_fBlk {P : Bool → Bool → Bool} {b wa we p u₁ u₂ : ι} {as ys ws : List ι}
    (hae : wa ≠ we) (hwa : wa ≠ p) (hwe : we ≠ p) (hnd : (p :: as).Nodup)
    (hxs : ∀ x ∈ ys ++ ws, x ∉ p :: as) (hu₁ : u₁ ≠ b) (hu₂ : u₂ ≠ b) :
    ∀ g ∈ fBlk P b wa we p u₁ u₂ as ys ws, g.Elem := by
  have hp : p ∉ as := (List.nodup_cons.1 hnd).1
  have has : as.Nodup := (List.nodup_cons.1 hnd).2
  have hpx : p ∉ ys ++ ws := fun h => hxs p h List.mem_cons_self
  have hxs' : ∀ x ∈ ys ++ ws, x ∉ as := fun x hx h => hxs x hx (List.mem_cons_of_mem _ h)
  intro g hg
  rcases mem_fBlk hg with hg | hg | rfl | rfl
  · rcases mem_pGates hg with rfl | rfl | rfl | rfl
    · trivial
    · exact hwa
    · exact hwe
    · exact ⟨hae, hwa, hwe⟩
  · exact norChain_elem p (ys ++ ws) as hp hpx hxs' has g hg
  · exact hu₁
  · exact hu₂

lemma tof_fBlk_le (P : Bool → Bool → Bool) (b wa we p u₁ u₂ : ι) (as ys ws : List ι)
    (hlen : ys.length + ws.length = as.length) :
    ((fBlk P b wa we p u₁ u₂ as ys ws).map Gate.tof).sum ≤ 2 * (ys.length + ws.length) + 2 := by
  have h1 := tof_pGates_le P wa we p
  have h2 := tof_norChain p (ys ++ ws) as (by rw [List.length_append, hlen])
  rw [List.length_append] at h2
  simp only [fBlk, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.tof]
  omega

lemma length_fBlk_le (P : Bool → Bool → Bool) (b wa we p u₁ u₂ : ι) (as ys ws : List ι)
    (hlen : ys.length + ws.length = as.length) :
    (fBlk P b wa we p u₁ u₂ as ys ws).length ≤ 4 * (ys.length + ws.length) + 10 := by
  have h1 := length_pGates_le P wa we p
  have h2 := length_norChain p (ys ++ ws) as (by rw [List.length_append, hlen])
  rw [List.length_append] at h2
  simp only [fBlk, List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  omega

end FBlk

/-! ### Counts of the colour block -/

section MCount

variable {n : ℕ}

lemma tof_mBlk (b a q : ι) (y : Fin n → ι) (t₀ t₁ : Fin n → Bool) :
    ((mBlk b a q y t₀ t₁).map Gate.tof).sum = 2 := by
  have h0 : ((mMid b q y t₀ t₁).map Gate.tof).sum = 0 := by
    apply List.sum_eq_zero
    intro k hk
    rw [List.mem_map] at hk
    obtain ⟨g, hg, rfl⟩ := hk
    unfold mMid at hg
    rw [List.mem_flatMap] at hg
    obtain ⟨i, -, hi⟩ := hg
    unfold mBit at hi
    rw [List.mem_append] at hi
    rcases hi with h | h <;> split_ifs at h <;>
      simp only [List.mem_singleton, List.not_mem_nil] at h <;> subst h <;> rfl
  simp only [mBlk, List.map_append, List.sum_append, h0, List.reverse_singleton, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Gate.tof]
  rfl

lemma length_mBlk_le (b a q : ι) (y : Fin n → ι) (t₀ t₁ : Fin n → Bool) :
    (mBlk b a q y t₀ t₁).length ≤ 2 * n + 2 := by
  have hle : ∀ x ∈ (List.finRange n).map (fun i => (mBit b q y t₀ t₁ i).length), x ≤ 2 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    unfold mBit
    split_ifs <;> simp
  have h := List.sum_le_card_nsmul _ 2 hle
  simp only [List.length_map, List.length_finRange, smul_eq_mul] at h
  simp only [mBlk, mMid, List.length_append, List.length_flatMap, List.length_reverse,
    List.length_cons, List.length_nil]
  omega

end MCount

/-! ### The circuit -/

section Main

variable {n : ℕ} {Wt : Type*} [Fintype Wt] [DecidableEq Wt] [Rk Wt]

/-- The `y` wires of the timestamp, listed. -/
def ysL (ts : Fin (n + 1) → ι) : List ι := List.ofFn fun i : Fin n => ts i.succ

/-- The work wires, listed. -/
def wkL (wk : Wt → ι) : List ι := (Rk.elems Wt).map wk

/-- The ladder wires after the condition wire: the ancillas `2, …, n + |Wt| + 1`. -/
def accL (anc : Fin (n + Fintype.card Wt + 2) → ι) : List ι :=
  List.ofFn fun k : Fin (n + Fintype.card Wt) => anc k.succ.succ

/-- The colour block of `tsC`: ancilla `0` holds `b ∧ a`. -/
def mT (ts : Fin (n + 1) → ι) (wa : ι) (anc : Fin (n + Fintype.card Wt + 2) → ι)
    (t₀ t₁ : Fin n → Bool) : List (Gate ι) :=
  mBlk (ts 0) wa (anc 0) (fun i => ts i.succ) t₀ t₁

/-- The flip block of `tsC`: ancilla `1` holds `P(a, e)`, ancillas `2, …` are the ladder; the
ladder wires after `y` and after `(y, work)` are the ancillas `n + 1` and `n + |Wt| + 1`. -/
noncomputable def fT (ts : Fin (n + 1) → ι) (wk : Wt → ι) (wa we : ι)
    (anc : Fin (n + Fintype.card Wt + 2) → ι) (P : Bool → Bool → Bool) : List (Gate ι) :=
  fBlk P (ts 0) wa we (anc (Fin.succ 0)) (anc ⟨n + 1, by omega⟩)
    (anc ⟨n + Fintype.card Wt + 1, by omega⟩) (accL anc) (ysL ts) (wkL wk)

/-- **The controlled timestamp transposition** as a classical gate list: `M ++ F ++ M`. -/
noncomputable def tsC (ts : Fin (n + 1) → ι) (wk : Wt → ι) (wa we : ι)
    (anc : Fin (n + Fintype.card Wt + 2) → ι) (t₀ t₁ : Fin n → Bool)
    (P : Bool → Bool → Bool) : List (Gate ι) :=
  mT ts wa anc t₀ t₁ ++ fT ts wk wa we anc P ++ mT ts wa anc t₀ t₁

/-- The registers of `tsC` are injective and pairwise disjoint (the work register need not be
injective, and `wa ≠ we` is only needed for `elem_tsC`). -/
structure Disj (ts : Fin (n + 1) → ι) (wk : Wt → ι) (wa we : ι)
    (anc : Fin (n + Fintype.card Wt + 2) → ι) : Prop where
  ts_inj : Function.Injective ts
  anc_inj : Function.Injective anc
  ts_wk : ∀ j w, ts j ≠ wk w
  ts_wa : ∀ j, ts j ≠ wa
  ts_we : ∀ j, ts j ≠ we
  ts_anc : ∀ j k, ts j ≠ anc k
  wk_anc : ∀ w k, wk w ≠ anc k
  wa_anc : ∀ k, wa ≠ anc k
  we_anc : ∀ k, we ≠ anc k

variable {ts : Fin (n + 1) → ι} {wk : Wt → ι} {wa we : ι}
  {anc : Fin (n + Fintype.card Wt + 2) → ι} {t₀ t₁ : Fin n → Bool} {P : Bool → Bool → Bool}

/-! #### The layout -/

lemma length_ysL (ts : Fin (n + 1) → ι) : (ysL ts).length = n := by simp [ysL]

lemma length_wkL (wk : Wt → ι) : (wkL wk).length = Fintype.card Wt := by
  simp [wkL, Rk.length_elems]

lemma length_accL (anc : Fin (n + Fintype.card Wt + 2) → ι) :
    (accL anc).length = n + Fintype.card Wt := by simp [accL]

lemma accL_cons (anc : Fin (n + Fintype.card Wt + 2) → ι) :
    anc (Fin.succ 0) :: accL anc =
      List.ofFn fun k : Fin (n + Fintype.card Wt + 1) => anc k.succ := by
  rw [List.ofFn_succ]
  rfl

lemma accL_getElem (anc : Fin (n + Fintype.card Wt + 2) → ι) (k : ℕ)
    (hk : k < (anc (Fin.succ 0) :: accL anc).length) :
    (anc (Fin.succ 0) :: accL anc)[k] =
      anc ⟨k + 1, by simp only [List.length_cons, length_accL] at hk; omega⟩ := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [List.getElem_cons_succ]
    simp only [accL, List.getElem_ofFn]
    rfl

lemma all_ysL (ts : Fin (n + 1) → ι) (z : Bits ι) :
    ((ysL ts).all fun x => !z x) = decide (∀ i : Fin n, z (ts i.succ) = false) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, ysL, List.forall_mem_ofFn_iff]
  simp

lemma all_wkL (wk : Wt → ι) (z : Bits ι) :
    ((wkL wk).all fun x => !z x) = decide (∀ w, z (wk w) = false) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, wkL]
  simp [Rk.mem_elems]

lemma Disj.nodup_acc (hD : Disj ts wk wa we anc) : (anc (Fin.succ 0) :: accL anc).Nodup := by
  rw [accL_cons]
  exact List.nodup_ofFn.2 (hD.anc_inj.comp (Fin.succ_injective _))

lemma Disj.xs_not_acc (hD : Disj ts wk wa we anc) :
    ∀ x ∈ ysL ts ++ wkL wk, x ∉ anc (Fin.succ 0) :: accL anc := by
  intro x hx hxa
  rw [accL_cons, List.mem_ofFn] at hxa
  obtain ⟨k, rfl⟩ := hxa
  rcases List.mem_append.1 hx with hx | hx
  · rw [ysL, List.mem_ofFn] at hx
    obtain ⟨i, hi⟩ := hx
    exact hD.ts_anc _ _ hi
  · rw [wkL, List.mem_map] at hx
    obtain ⟨w, -, hw⟩ := hx
    exact hD.wk_anc _ _ hw

lemma Disj.b_not_xs (hD : Disj ts wk wa we anc) : ts 0 ∉ ysL ts ++ wkL wk := by
  intro h
  rcases List.mem_append.1 h with h | h
  · rw [ysL, List.mem_ofFn] at h
    obtain ⟨i, hi⟩ := h
    exact Fin.succ_ne_zero i (hD.ts_inj hi)
  · rw [wkL, List.mem_map] at h
    obtain ⟨w, -, hw⟩ := h
    exact hD.ts_wk 0 w hw.symm

lemma Disj.b_not_acc (hD : Disj ts wk wa we anc) : ts 0 ∉ anc (Fin.succ 0) :: accL anc := by
  intro h
  rw [accL_cons, List.mem_ofFn] at h
  obtain ⟨k, hk⟩ := h
  exact hD.ts_anc 0 _ hk.symm

lemma len_acc₁ : (ysL ts).length < (anc (Fin.succ 0) :: accL anc).length := by
  simp only [length_ysL, List.length_cons, length_accL]
  omega

lemma len_acc₂ :
    (ysL ts).length + (wkL wk).length < (anc (Fin.succ 0) :: accL anc).length := by
  simp only [length_ysL, length_wkL, List.length_cons, length_accL]
  omega

lemma getElem_acc₁ :
    (anc (Fin.succ 0) :: accL anc)[(ysL ts).length]'len_acc₁ = anc ⟨n + 1, by omega⟩ := by
  rw [accL_getElem]
  congr 1
  ext
  simp [length_ysL]

lemma getElem_acc₂ :
    (anc (Fin.succ 0) :: accL anc)[(ysL ts).length + (wkL wk).length]'len_acc₂ =
      anc ⟨n + Fintype.card Wt + 1, by omega⟩ := by
  rw [accL_getElem]
  congr 1
  ext
  simp [length_ysL, length_wkL]

/-! #### The two blocks on the layout -/

lemma mval (a b : Bool) (t₀ t₁ : Fin n → Bool) (i : Fin n) :
    xor (t₀ i && b) (xor (t₀ i) (t₁ i) && xor false (b && a)) =
      (b && (if a then t₁ else t₀) i) := by
  cases a <;> simp <;> cases b <;> cases t₀ i <;> cases t₁ i <;> rfl

lemma Disj.mT (hD : Disj ts wk wa we anc) (z : Bits ι) :
    (∀ i : Fin n, Circ.listFn (mT ts wa anc t₀ t₁) z (ts i.succ) =
      xor (z (ts i.succ))
        (xor (t₀ i && z (ts 0)) (xor (t₀ i) (t₁ i) && xor (z (anc 0)) (z (ts 0) && z wa)))) ∧
    (∀ v, (∀ i : Fin n, ts i.succ ≠ v) → Circ.listFn (mT ts wa anc t₀ t₁) z v = z v) :=
  listFn_mBlk (ts 0) wa (anc 0) (fun i => ts i.succ) (hD.ts_inj.comp (Fin.succ_injective _))
    t₀ t₁ (fun i h => Fin.succ_ne_zero i (hD.ts_inj h).symm) (fun _ h => hD.ts_wa _ h.symm)
    (fun _ h => hD.ts_anc _ _ h.symm) (hD.ts_anc _ _) (hD.wa_anc _) z

lemma Disj.fT_of_ne (hD : Disj ts wk wa we anc) (z : Bits ι) (v : ι) (hv : v ≠ ts 0) :
    Circ.listFn (fT ts wk wa we anc P) z v = z v :=
  listFn_fBlk_of_ne P _ _ _ _ _ _ _ _ _ (hD.ts_wa 0) (hD.ts_we 0) (hD.ts_anc 0 _) hD.b_not_xs
    (fun h => hD.b_not_acc (List.mem_cons_of_mem _ h)) z v hv

lemma Disj.fT_b (hD : Disj ts wk wa we anc) (z : Bits ι) (hz : ∀ k, z (anc k) = false) :
    Circ.listFn (fT ts wk wa we anc P) z (ts 0) =
      xor (z (ts 0)) (P (z wa) (z we) && decide (∀ i : Fin n, z (ts i.succ) = false) &&
        !decide (∀ w, z (wk w) = false)) := by
  have hlen : (ysL ts).length + (wkL wk).length = (accL anc).length := by
    rw [length_ysL, length_wkL, length_accL]
  have hz' : ∀ c ∈ anc (Fin.succ 0) :: accL anc, z c = false := by
    intro c hc
    rw [accL_cons, List.mem_ofFn] at hc
    obtain ⟨k, rfl⟩ := hc
    exact hz _
  rw [fT, listFn_fBlk_b P _ _ _ _ _ _ _ _ _ hlen hD.nodup_acc hD.xs_not_acc (hD.wa_anc _)
    (hD.we_anc _) (hD.ts_wa 0) (hD.ts_we 0) hD.b_not_xs hD.b_not_acc len_acc₁ getElem_acc₁
    len_acc₂ getElem_acc₂ z hz', all_ysL, all_wkL]

/-! #### The transposition of two timestamp values -/

lemma and_rc (a b c : Bool) : (a && b && c) = (a && c && b) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **The timestamp algebra.** Let `y` arise from `x` by `y ← y ⊕ b·τ`, then
`b ← b ⊕ (c ∧ [y = 0])` (`d` is `[y = 0]` after the first step), then `y ← y ⊕ b·τ`. Then `y` is
`x` with the values `0` and `1·τ` exchanged when `c`, and `y = x` otherwise. -/
lemma swap_core (x y : Bits (Fin (n + 1))) (τ : Fin n → Bool) (c d : Bool)
    (hd : d = true ↔ ∀ i : Fin n, xor (x i.succ) (x 0 && τ i) = false)
    (h0 : y 0 = xor (x 0) (c && d))
    (hs : ∀ i : Fin n, y i.succ = xor (xor (x i.succ) (x 0 && τ i)) (y 0 && τ i)) :
    y = if c then Equiv.swap zb (kap τ) x else x := by
  have hnf : (c && d) = false → y = x := by
    intro hcd
    rw [hcd, Bool.xor_false] at h0
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact h0
    · rw [hs i, h0, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  cases c
  · rw [if_neg (by decide)]
    exact hnf (Bool.false_and d)
  · rw [if_pos rfl]
    by_cases hD : ∀ i : Fin n, xor (x i.succ) (x 0 && τ i) = false
    · rw [hd.2 hD, Bool.true_and] at h0
      have hsi : ∀ i : Fin n, x i.succ = (x 0 && τ i) := by
        intro i
        have := hD i
        revert this
        cases x i.succ <;> cases (x 0 && τ i) <;> simp
      cases hx0 : x 0
      · -- `x = 0`, and `y = 1·τ`
        have hxz : x = zb := by
          funext j
          refine Fin.cases ?_ (fun i => ?_) j
          · exact hx0
          · rw [hsi i, hx0, Bool.false_and]
            rfl
        rw [hxz, Equiv.swap_apply_left]
        rw [hx0, Bool.false_xor] at h0
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · exact h0
        · rw [hs i, h0, hsi i, hx0, Bool.false_and, Bool.xor_false, Bool.true_and,
            Bool.false_xor]
          rfl
      · -- `x = 1·τ`, and `y = 0`
        have hxk : x = kap τ := by
          funext j
          refine Fin.cases ?_ (fun i => ?_) j
          · exact hx0
          · rw [hsi i, hx0, Bool.true_and]
            rfl
        rw [hxk, Equiv.swap_apply_right]
        rw [hx0, Bool.true_xor] at h0
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · exact h0
        · rw [hs i, h0, hsi i, hx0, Bool.true_and, Bool.xor_self, Bool.not_true,
            Bool.false_and, Bool.xor_false]
          rfl
    · have hdf : d = false := by
        cases d
        · rfl
        · exact absurd (hd.1 rfl) hD
      have hxz : x ≠ zb := by
        intro h
        apply hD
        intro i
        rw [h]
        rfl
      have hxk : x ≠ kap τ := by
        intro h
        apply hD
        intro i
        rw [h]
        show xor (τ i) (true && τ i) = false
        rw [Bool.true_and, Bool.xor_self]
      rw [Equiv.swap_apply_of_ne_of_ne hxz hxk]
      exact hnf (by rw [hdf, Bool.and_false])

/-! #### The semantics of `tsC` -/

/-- **The controlled timestamp transposition.** On inputs with clean ancillas the timestamp
values `0` and `kap t_a` (`t_a = if a then t₁ else t₀`) are exchanged if `P(a, e)` holds and the
signal work is not clean; otherwise the timestamp is unchanged. -/
theorem listFn_tsC_ts (hD : Disj ts wk wa we anc) (z : Bits ι) (hz : ∀ k, z (anc k) = false) :
    Circ.listFn (tsC ts wk wa we anc t₀ t₁ P) z ∘ ts =
      if P (z wa) (z we) = true ∧ ∃ w, z (wk w) = true then
        Equiv.swap zb (kap (if z wa then t₁ else t₀)) (z ∘ ts)
      else z ∘ ts := by
  set z₁ := Circ.listFn (mT ts wa anc t₀ t₁) z with hz₁
  set z₂ := Circ.listFn (fT ts wk wa we anc P) z₁ with hz₂
  have hsplit : Circ.listFn (tsC ts wk wa we anc t₀ t₁ P) z =
      Circ.listFn (mT ts wa anc t₀ t₁) z₂ := by
    rw [tsC, Circ.listFn_append, Circ.listFn_append]
    rfl
  obtain ⟨hM1, hM2⟩ := hD.mT (t₀ := t₀) (t₁ := t₁) z
  obtain ⟨hM1', hM2'⟩ := hD.mT (t₀ := t₀) (t₁ := t₁) z₂
  have hy0 : ∀ i : Fin n, ts i.succ ≠ ts 0 := fun i h => Fin.succ_ne_zero i (hD.ts_inj h)
  have h1y : ∀ v, (∀ i : Fin n, ts i.succ ≠ v) → z₁ v = z v := hM2
  have h1anc : ∀ k, z₁ (anc k) = false := fun k => by
    rw [h1y _ (fun _ h => hD.ts_anc _ _ h)]
    exact hz k
  have h1b : z₁ (ts 0) = z (ts 0) := h1y _ hy0
  have h1a : z₁ wa = z wa := h1y _ (fun _ h => hD.ts_wa _ h)
  have h1e : z₁ we = z we := h1y _ (fun _ h => hD.ts_we _ h)
  have h1w : ∀ w, z₁ (wk w) = z (wk w) := fun w => h1y _ (fun _ h => hD.ts_wk _ _ h)
  have h1s : ∀ i : Fin n, z₁ (ts i.succ) =
      xor (z (ts i.succ)) (z (ts 0) && (if z wa then t₁ else t₀) i) := by
    intro i
    rw [hz₁, hM1 i, hz 0, mval]
  have h2ne : ∀ v, v ≠ ts 0 → z₂ v = z₁ v := fun v hv => hD.fT_of_ne z₁ v hv
  have h2b : z₂ (ts 0) = xor (z (ts 0)) (P (z wa) (z we) &&
      decide (∀ i : Fin n, z₁ (ts i.succ) = false) && !decide (∀ w, z₁ (wk w) = false)) := by
    rw [hz₂, hD.fT_b z₁ h1anc, h1b, h1a, h1e]
  have h2anc0 : z₂ (anc 0) = false := by
    rw [h2ne _ (fun h => hD.ts_anc 0 0 h.symm)]
    exact h1anc 0
  have h2a : z₂ wa = z wa := by rw [h2ne _ (fun h => hD.ts_wa 0 h.symm), h1a]
  have h2s : ∀ i : Fin n, z₂ (ts i.succ) = z₁ (ts i.succ) := fun i => h2ne _ (hy0 i)
  have h3b : Circ.listFn (mT ts wa anc t₀ t₁) z₂ (ts 0) = z₂ (ts 0) := hM2' _ hy0
  have h3s : ∀ i : Fin n, Circ.listFn (mT ts wa anc t₀ t₁) z₂ (ts i.succ) =
      xor (z₂ (ts i.succ)) (z₂ (ts 0) && (if z wa then t₁ else t₀) i) := by
    intro i
    rw [hM1' i, h2anc0, h2a, mval]
  rw [hsplit]
  refine (swap_core (z ∘ ts) (Circ.listFn (mT ts wa anc t₀ t₁) z₂ ∘ ts)
    (if z wa then t₁ else t₀) (P (z wa) (z we) && !decide (∀ w, z₁ (wk w) = false))
    (decide (∀ i : Fin n, z₁ (ts i.succ) = false)) ?_ ?_ ?_).trans ?_
  · rw [decide_eq_true_iff]
    simp only [Function.comp_apply, h1s]
  · simp only [Function.comp_apply]
    rw [h3b, h2b, and_rc]
  · intro i
    simp only [Function.comp_apply]
    rw [h3s i, h3b, h2s i, h1s i]
  · have hc : ((P (z wa) (z we) && !decide (∀ w, z₁ (wk w) = false)) = true) ↔
        (P (z wa) (z we) = true ∧ ∃ w, z (wk w) = true) := by
      simp [h1w]
    exact if_congr hc rfl rfl

/-- Every wire outside the timestamp register keeps its value, on every input (in particular
the ancillas, the mode wires and the signal work). -/
theorem listFn_tsC_of_not_ts (hD : Disj ts wk wa we anc) (z : Bits ι) (v : ι)
    (hv : ∀ j, ts j ≠ v) : Circ.listFn (tsC ts wk wa we anc t₀ t₁ P) z v = z v := by
  rw [tsC, Circ.listFn_append, Circ.listFn_append]
  simp only [Function.comp_apply]
  rw [(hD.mT _).2 v (fun i => hv i.succ), hD.fT_of_ne _ v (fun h => hv 0 h.symm),
    (hD.mT z).2 v (fun i => hv i.succ)]

/-- **The controlled timestamp transposition, pointwise.** For an input with clean ancillas:
on the timestamp, the values `0` and `kap t_a` are exchanged when `P(a, e)` holds and the work is
not clean (and nothing happens otherwise); every other wire keeps its value, so the ancillas are
returned clean. -/
theorem listFn_tsC (hD : Disj ts wk wa we anc) (z : Bits ι) (hz : ∀ k, z (anc k) = false) :
    (∀ j, Circ.listFn (tsC ts wk wa we anc t₀ t₁ P) z (ts j) =
      (if P (z wa) (z we) = true ∧ ∃ w, z (wk w) = true then
        Equiv.swap zb (kap (if z wa then t₁ else t₀)) (z ∘ ts) else z ∘ ts) j) ∧
    (∀ v, (∀ j, ts j ≠ v) → Circ.listFn (tsC ts wk wa we anc t₀ t₁ P) z v = z v) :=
  ⟨fun j => congrFun (listFn_tsC_ts hD z hz) j, listFn_tsC_of_not_ts hD z⟩

/-- The ancillas are returned in their input state (clean if clean), on every input. -/
theorem listFn_tsC_anc (hD : Disj ts wk wa we anc) (z : Bits ι)
    (k : Fin (n + Fintype.card Wt + 2)) :
    Circ.listFn (tsC ts wk wa we anc t₀ t₁ P) z (anc k) = z (anc k) :=
  listFn_tsC_of_not_ts hD z _ (fun j => hD.ts_anc j k)

/-! #### Classicality, frame, elementarity and counts -/

/-- Every gate of `tsC` is an `X`, a CNOT or a Toffoli gate. -/
theorem classical_tsC : ∀ g ∈ tsC ts wk wa we anc t₀ t₁ P, Circ.Classical g := by
  have hM : ∀ g ∈ mT ts wa anc t₀ t₁, Circ.Classical g := by
    intro g hg
    rcases mem_mBlk hg with rfl | ⟨i, rfl | rfl⟩ <;> trivial
  intro g hg
  simp only [tsC, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact hM g hg
  · exact classical_fBlk _ _ _ _ _ _ _ _ _ _ g hg
  · exact hM g hg

/-- The matrix of `tsC` is the permutation matrix of its basis map. -/
theorem listOp_tsC : Circ.listOp (tsC ts wk wa we anc t₀ t₁ P) =
    mono (Circ.listFn (tsC ts wk wa we anc t₀ t₁ P)) (fun _ => 1) :=
  Circ.listOp_classical _ classical_tsC

/-- The gates of `tsC` act only on the timestamp, the ancillas, the mode wires and the work. -/
theorem frame_tsC : Circ.Frame (tsC ts wk wa we anc t₀ t₁ P) fun v =>
    (∃ j, ts j = v) ∨ (∃ k, anc k = v) ∨ v = wa ∨ v = we ∨ ∃ w, wk w = v := by
  have hM : Circ.Frame (mT ts wa anc t₀ t₁) fun v =>
      (∃ j, ts j = v) ∨ (∃ k, anc k = v) ∨ v = wa ∨ v = we ∨ ∃ w, wk w = v := by
    intro g hg w hw
    rcases mem_mBlk hg with rfl | ⟨i, rfl | rfl⟩ <;>
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    · rcases hw with rfl | rfl | rfl
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl ⟨0, rfl⟩)
    · rcases hw with rfl | rfl
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨i.succ, rfl⟩
    · rcases hw with rfl | rfl
      · exact Or.inr (Or.inl ⟨0, rfl⟩)
      · exact Or.inl ⟨i.succ, rfl⟩
  have hF : Circ.Frame (fT ts wk wa we anc P) fun v =>
      (∃ j, ts j = v) ∨ (∃ k, anc k = v) ∨ v = wa ∨ v = we ∨ ∃ w, wk w = v := by
    intro g hg w hw
    rcases mem_fBlk hg with hg | hg | rfl | rfl
    · rcases pGates_wires hg w hw with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · rcases norChain_wires _ _ _ g hg w hw with rfl | h | h
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · rcases List.mem_append.1 h with h | h
        · rw [ysL, List.mem_ofFn] at h
          obtain ⟨i, rfl⟩ := h
          exact Or.inl ⟨_, rfl⟩
        · rw [wkL, List.mem_map] at h
          obtain ⟨u, -, rfl⟩ := h
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, rfl⟩)))
      · rw [accL, List.mem_ofFn] at h
        obtain ⟨k, rfl⟩ := h
        exact Or.inr (Or.inl ⟨_, rfl⟩)
    · simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inl ⟨0, rfl⟩
    · simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inl ⟨0, rfl⟩
  exact (hM.append hF).append hM

/-- `tsC` is an elementary circuit (CNOT and Toffoli gates on distinct wires). -/
theorem elem_tsC (hD : Disj ts wk wa we anc) (hae : wa ≠ we) :
    (Circ.ofList (tsC ts wk wa we anc t₀ t₁ P)).Elem := by
  have hM : ∀ g ∈ mT ts wa anc t₀ t₁, g.Elem := by
    intro g hg
    rcases mem_mBlk hg with rfl | ⟨i, rfl | rfl⟩
    · exact ⟨hD.ts_wa 0, hD.ts_anc 0 0, hD.wa_anc 0⟩
    · exact fun h => Fin.succ_ne_zero i (hD.ts_inj h).symm
    · exact fun h => hD.ts_anc _ _ h.symm
  have hF : ∀ g ∈ fT ts wk wa we anc P, g.Elem :=
    elem_fBlk hae (hD.wa_anc _) (hD.we_anc _) hD.nodup_acc hD.xs_not_acc
      (fun h => hD.ts_anc 0 _ h.symm) (fun h => hD.ts_anc 0 _ h.symm)
  apply Circ.elem_ofList
  intro g hg
  simp only [tsC, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact hM g hg
  · exact hF g hg
  · exact hM g hg

/-- **Toffoli count**: at most `2 (n + |Wt|) + 6`. -/
theorem tof_tsC_le :
    ((tsC ts wk wa we anc t₀ t₁ P).map Gate.tof).sum ≤ 2 * (n + Fintype.card Wt) + 6 := by
  have hM := tof_mBlk (ts 0) wa (anc 0) (fun i => ts i.succ) t₀ t₁
  have hF := tof_fBlk_le P (ts 0) wa we (anc (Fin.succ 0)) (anc ⟨n + 1, by omega⟩)
    (anc ⟨n + Fintype.card Wt + 1, by omega⟩) (accL anc) (ysL ts) (wkL wk)
    (by rw [length_ysL, length_wkL, length_accL])
  rw [length_ysL, length_wkL] at hF
  simp only [tsC, mT, fT, List.map_append, List.sum_append]
  omega

/-- **Gate count**: at most `8 (n + |Wt|) + 14`. -/
theorem length_tsC_le :
    (tsC ts wk wa we anc t₀ t₁ P).length ≤ 8 * (n + Fintype.card Wt) + 14 := by
  have hM := length_mBlk_le (ts 0) wa (anc 0) (fun i => ts i.succ) t₀ t₁
  have hF := length_fBlk_le P (ts 0) wa we (anc (Fin.succ 0)) (anc ⟨n + 1, by omega⟩)
    (anc ⟨n + Fintype.card Wt + 1, by omega⟩) (accL anc) (ysL ts) (wkL wk)
    (by rw [length_ysL, length_wkL, length_accL])
  rw [length_ysL, length_wkL] at hF
  simp only [tsC, mT, fT, List.length_append]
  omega

theorem tofCount_tsC_le :
    (Circ.ofList (tsC ts wk wa we anc t₀ t₁ P)).tofCount ≤ 2 * (n + Fintype.card Wt) + 6 := by
  rw [Circ.tofCount_ofList]
  exact tof_tsC_le

theorem opCount_tsC_le :
    (Circ.ofList (tsC ts wk wa we anc t₀ t₁ P)).opCount ≤ 8 * (n + Fintype.card Wt) + 14 := by
  rw [Circ.opCount_ofList]
  exact length_tsC_le

/-! #### The layout of `Logical.tsSwapFn` -/

section Emb

variable {W D : Type*} [Fintype W] [DecidableEq W] [Rk W] [Fintype D] [DecidableEq D]

lemma tsSwapFn_inl {t : ℕ} (κ : Bits (Fin t)) (x : Bits (Fin t ⊕ (W ⊕ D))) (j : Fin t) :
    tsSwapFn κ x (Sum.inl j) = (if x ∘ Sum.inr ∘ Sum.inl = zb then x ∘ Sum.inl
      else Equiv.swap zb κ (x ∘ Sum.inl)) j := by
  unfold tsSwapFn
  rw [Equiv.swap_apply_def]
  split_ifs <;> rfl

lemma tsSwapFn_inr {t : ℕ} (κ : Bits (Fin t)) (x : Bits (Fin t ⊕ (W ⊕ D))) (r : W ⊕ D) :
    tsSwapFn κ x (Sum.inr r) = x (Sum.inr r) := by
  unfold tsSwapFn
  split_ifs <;> rfl

/-- **On the layout of `Logical.tsSwapFn`.** If the timestamp and the signal work (and the data)
are placed by an injective `e : Fin (n + 1) ⊕ (W ⊕ D) → ι`, then on inputs with clean ancillas
`tsC` acts on these wires as the basis map of `tsSwap (kap t_a)` when `P(a, e)` holds, and as
the identity otherwise. -/
theorem listFn_tsC_emb {e : Fin (n + 1) ⊕ (W ⊕ D) → ι} (he : Function.Injective e)
    {wa we : ι} {anc : Fin (n + Fintype.card W + 2) → ι}
    (hD : Disj (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) wa we anc)
    (z : Bits ι) (hz : ∀ k, z (anc k) = false) :
    Circ.listFn (tsC (e ∘ Sum.inl) (e ∘ Sum.inr ∘ Sum.inl) wa we anc t₀ t₁ P) z ∘ e =
      if P (z wa) (z we) then tsSwapFn (kap (if z wa then t₁ else t₀)) (z ∘ e)
      else z ∘ e := by
  have hts := listFn_tsC_ts (t₀ := t₀) (t₁ := t₁) (P := P) hD z hz
  funext u
  rcases u with j | r
  · refine (congrFun hts j).trans ?_
    by_cases hP : P (z wa) (z we) = true
    · rw [if_pos hP, tsSwapFn_inl]
      by_cases hw : ∃ w, z ((e ∘ Sum.inr ∘ Sum.inl) w) = true
      · have hnc : ¬ ((z ∘ e) ∘ Sum.inr ∘ Sum.inl = zb) := by
          intro h
          obtain ⟨w, hw⟩ := hw
          have h' : z (e (Sum.inr (Sum.inl w))) = false := congrFun h w
          exact Bool.false_ne_true (h'.symm.trans hw)
        rw [if_pos ⟨hP, hw⟩, if_neg hnc]
        rfl
      · have hc : (z ∘ e) ∘ Sum.inr ∘ Sum.inl = zb := by
          funext w
          show z (e (Sum.inr (Sum.inl w))) = false
          cases h : z (e (Sum.inr (Sum.inl w)))
          · rfl
          · exact absurd ⟨w, h⟩ hw
        rw [if_neg (fun h => hw h.2), if_pos hc]
        rfl
    · rw [if_neg (fun h => hP h.1), if_neg hP]
      rfl
  · rw [Function.comp_apply, listFn_tsC_of_not_ts hD z _ (fun j h => by cases he h)]
    by_cases hP : P (z wa) (z we) = true
    · rw [if_pos hP, tsSwapFn_inr]
      rfl
    · rw [if_neg hP]
      rfl

end Emb

end Main

end TsCirc

end Graded
