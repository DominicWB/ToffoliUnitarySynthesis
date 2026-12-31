import GradedSynthesis.Precision.Selection
import GradedSynthesis.Semantics.Hadamard
import GradedSynthesis.Semantics.Control

/-!
# The two-coin preparation (Section 9.2, Lemma 9.1)

The weights `2^{−j−1}` of Eq. (257) are prepared with a register of `k` index bits and two coins,
where `P = 2^{k+1}` is the number of programs. The circuit is a binary tree of height `k` whose
`2^k` leaves are the pair indices in order.

* Wires (`CW k`): the persistent index bits `ix i` and coins `z0, z1`, and the temporaries: the
  enable stack `sk i`, the top enable `eT`, the zero-test qubit `t0` and the Bell pair `b0, b1`.
* `leaf w`: `H ⊗ H` on the coins controlled by the enable `w`, through the Bell pair: two
  controlled swaps (one Toffoli and two CNOTs each), `H ⊗ H` on the Bell pair, and the swaps again.
* `tree h w`: at an internal vertex with enable `w` and next index bit `b`, run the left subtree,
  flip `b` if `w = 1` and the coins are `00` (`zflip`), run the right subtree with enable `w ∧ b`
  computed into `sk` and erased afterwards, and flip `b` again.
* `prep`: set the top enable, prepare the Bell pair, run the tree of height `k`, unprepare the
  Bell pair and reset the top enable.

The analysis replaces the leaves by the ideal controlled `H ⊗ H` (`ideal`), using the Bell-pair
identity `leaf_bell`, and proves by induction on the height `h ≤ k` with a valid enable wire and clean temporaries:

* `ideal_supp`: on clean temporaries the subtree changes only the index bits below its height and
  the coins, and restores its temporaries exactly, for arbitrary index and coin inputs;
* `ideal_off`: a disabled subtree is the identity;
* `ideal_on`: an enabled subtree started from zero index bits and coins gives each `(J, c)`,
  `c ≠ 00`, the amplitude `2^{−J−1}`, and the all-zero string the amplitude `2^{−2^h}`.

`prep_implements`: the preparation implements a unitary `Rlog` on the index and coins with clean
temporaries on arbitrary persistent inputs; `Rlog_col` gives its column at zero.
-/

open Matrix

namespace Graded

namespace Coins

/-! ### Local operator identities -/

section Local

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma oneQ_entry (i : ι) (g : Matrix Bool Bool ℂ) (z u : Bits ι) :
    oneQ i g z u = ∑ c : Bool, if u = Function.update z i c then g (z i) c else 0 := by
  rw [oneQ_apply, Finset.sum_eq_single (u i)]
  · by_cases h : u = Function.update z i (u i)
    · rw [if_pos h, if_pos (update_eq_symm.2 h)]
    · rw [if_neg h, if_neg (fun h' => h (update_eq_symm.1 h'))]
  · intro c _ hc
    rw [if_neg]
    intro h
    apply hc
    rw [h, Function.update_self]
  · simp

lemma oneQ_entry' (i : ι) (g : Matrix Bool Bool ℂ) (u y : Bits ι) :
    oneQ i g u y = ∑ c : Bool, if u = Function.update y i c then g c (y i) else 0 := by
  rw [oneQ_apply, Finset.sum_eq_single (u i)]
  · intro c _ hc
    rw [if_neg]
    intro h
    apply hc
    rw [h, Function.update_self]
  · simp

lemma oneQ_mul_entry (i : ι) (g : Matrix Bool Bool ℂ) (M : Op ι) (z y : Bits ι) :
    (oneQ i g * M) z y = ∑ c : Bool, g (z i) c * M (Function.update z i c) y := by
  rw [Matrix.mul_apply]
  simp_rw [oneQ_entry, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma mul_oneQ_entry (M : Op ι) (i : ι) (g : Matrix Bool Bool ℂ) (z y : Bits ι) :
    (M * oneQ i g) z y = ∑ c : Bool, M z (Function.update y i c) * g c (y i) := by
  rw [Matrix.mul_apply]
  simp_rw [oneQ_entry', Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma oneQ_comm_oneQ {i j : ι} (hij : i ≠ j) (g g' : Matrix Bool Bool ℂ) :
    oneQ i g * oneQ j g' = oneQ j g' * oneQ i g := by
  ext z y
  rw [oneQ_mul_entry, oneQ_mul_entry]
  simp_rw [oneQ_entry, Function.update_of_ne hij.symm, Function.update_of_ne hij,
    Function.update_comm hij, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  split_ifs <;> ring

lemma bemb_mul_entry_of_inv {β : Type*} {φ ψ : Bits ι → Bits ι} (h1 : ∀ x, ψ (φ x) = x)
    (h2 : ∀ x, φ (ψ x) = x) (M : Matrix (Bits ι) β ℂ) (z : Bits ι) (y : β) :
    (bemb φ * M) z y = M (ψ z) y := by
  rw [bemb_mul_apply, Finset.sum_eq_single (ψ z)]
  · rw [if_pos (h2 z).symm]
  · intro b _ hb
    rw [if_neg]
    rintro rfl
    exact hb (h1 b).symm
  · simp

omit [DecidableEq ι] in
lemma proj_entry (c : ι) (b : Bool) (z y : Bits ι) :
    Circ.proj c b z y = if z = y then (if y c = b then 1 else 0) else 0 := by
  simp [Circ.proj, mono_apply]

lemma proj_mul_entry {β : Type*} (c : ι) (b : Bool) (M : Matrix (Bits ι) β ℂ) (z : Bits ι)
    (y : β) : (Circ.proj c b * M) z y = (if z c = b then 1 else 0) * M z y := by
  rw [Circ.proj, mono_mul_apply, Finset.sum_eq_single z]
  · simp
  · intro u _ hu
    rw [if_neg (fun h => hu (by simpa using h.symm))]
  · simp

lemma ctrlOp_entry (c : ι) (M : Op ι) (z y : Bits ι) :
    ctrlOp c M z y = (if z = y then (if y c = false then 1 else 0) else 0) +
      (if z c = true then 1 else 0) * M z y := by
  rw [ctrlOp, Matrix.add_apply, proj_entry, proj_mul_entry]

/-- A classical gate list acting inside `U` commutes with a single-qubit operator outside `U`. -/
lemma listFn_update_of_frame {gs : List (Gate ι)} {U : ι → Prop} (h : Circ.Frame gs U) {b : ι}
    (hb : ¬U b) (z : Bits ι) (c : Bool) :
    Circ.listFn gs (Function.update z b c) = Function.update (Circ.listFn gs z) b c := by
  funext v
  by_cases hv : U v
  · have hvb : v ≠ b := fun e => hb (by rw [← e]; exact hv)
    rw [Function.update_of_ne hvb]
    apply Circ.listFn_congr_of_frame h _ _ _ v hv
    intro u hu
    rw [Function.update_of_ne (fun e => hb (by rw [← e]; exact hu))]
  · rw [Circ.listFn_apply_of_frame h _ v hv]
    by_cases hvb : v = b
    · subst hvb; simp
    · rw [Function.update_of_ne hvb, Function.update_of_ne hvb,
        Circ.listFn_apply_of_frame h _ v hv]

lemma classical_comm_oneQ {gs : List (Gate ι)} (hc : ∀ g ∈ gs, Circ.Classical g) {U : ι → Prop}
    (h : Circ.Frame gs U) {b : ι} (hb : ¬U b) (g : Matrix Bool Bool ℂ) :
    Circ.listOp gs * oneQ b g = oneQ b g * Circ.listOp gs := by
  have h1 : ∀ x, Circ.listFn gs.reverse (Circ.listFn gs x) = x := Circ.listFn_reverse_apply gs
  have h2 : ∀ x, Circ.listFn gs (Circ.listFn gs.reverse x) = x := by
    intro x; simpa using Circ.listFn_reverse_apply gs.reverse x
  have hr : Circ.Frame gs.reverse U := h.reverse
  rw [Circ.listOp_classical gs hc]
  ext z y
  rw [show mono (Circ.listFn gs) (fun _ => (1:ℂ)) = bemb (Circ.listFn gs) from rfl,
    bemb_mul_entry_of_inv h1 h2, mul_bemb_apply, oneQ_apply, oneQ_apply,
    Circ.listFn_apply_of_frame hr _ b hb, Circ.listFn_apply_of_frame h _ b hb]
  have key := listFn_update_of_frame h hb y (z b)
  by_cases e : Circ.listFn gs.reverse z = Function.update y b (z b)
  · have e' : z = Function.update (Circ.listFn gs y) b (z b) := by
      rw [← key, ← e, h2]
    rw [if_pos e, if_pos e']
  · have e' : ¬ z = Function.update (Circ.listFn gs y) b (z b) := by
      intro e'
      apply e
      calc Circ.listFn gs.reverse z
          = Circ.listFn gs.reverse (Function.update (Circ.listFn gs y) b (z b)) := congrArg _ e'
        _ = Circ.listFn gs.reverse (Circ.listFn gs (Function.update y b (z b))) := by rw [key]
        _ = Function.update y b (z b) := h1 _
    rw [if_neg e, if_neg e']

/-- Classical gate lists in disjoint frames commute. -/
lemma classical_comm_classical {gs hs : List (Gate ι)} (hgc : ∀ g ∈ gs, Circ.Classical g)
    (hhc : ∀ g ∈ hs, Circ.Classical g) {U V : ι → Prop} (hg : Circ.Frame gs U)
    (hh : Circ.Frame hs V) (hUV : ∀ v, U v → ¬V v) :
    Circ.listOp gs * Circ.listOp hs = Circ.listOp hs * Circ.listOp gs := by
  rw [Circ.listOp_classical gs hgc, Circ.listOp_classical hs hhc, mono_mul_mono, mono_mul_mono]
  congr 1
  funext z
  funext v
  simp only [Function.comp_apply]
  by_cases hu : U v
  · rw [Circ.listFn_apply_of_frame hh _ v (hUV v hu)]
    apply Circ.listFn_congr_of_frame hg _ _ _ v hu
    intro u hu'
    exact Circ.listFn_apply_of_frame hh _ u (hUV u hu')
  · rw [Circ.listFn_apply_of_frame hg _ v hu]
    by_cases hv : V v
    · symm
      apply Circ.listFn_congr_of_frame hh _ _ _ v hv
      intro u hu'
      exact Circ.listFn_apply_of_frame hg _ u (fun e => hUV u e hu')
    · rw [Circ.listFn_apply_of_frame hh _ v hv, Circ.listFn_apply_of_frame hh _ v hv,
        Circ.listFn_apply_of_frame hg _ v hu]

end Local

/-! ### Wires and gate lists -/

/-- Persistent wires: `k` index bits and two coins. -/
abbrev Pers (k : ℕ) := Fin k ⊕ Fin 2

/-- Temporaries: the enable stack, the top enable, the zero-test qubit and the Bell pair. -/
abbrev Tmp (k : ℕ) := Fin k ⊕ Fin 4

/-- All wires of the preparation. -/
abbrev CW (k : ℕ) := Pers k ⊕ Tmp k

variable {k : ℕ}

/-- Index bit `i`. -/
abbrev ix (i : Fin k) : CW k := Sum.inl (Sum.inl i)
/-- The first coin. -/
abbrev z0 : CW k := Sum.inl (Sum.inr 0)
/-- The second coin. -/
abbrev z1 : CW k := Sum.inl (Sum.inr 1)
/-- Enable-stack qubit `i`. -/
abbrev sk (i : Fin k) : CW k := Sum.inr (Sum.inl i)
/-- The top enable. -/
abbrev eT : CW k := Sum.inr (Sum.inr 0)
/-- The zero-test qubit. -/
abbrev t0 : CW k := Sum.inr (Sum.inr 1)
/-- The Bell pair. -/
abbrev b0 : CW k := Sum.inr (Sum.inr 2)
/-- The Bell pair. -/
abbrev b1 : CW k := Sum.inr (Sum.inr 3)

/-- Swap `a, b` controlled by `c`: one Toffoli and two CNOTs. -/
def cswap (c a b : CW k) : List (Gate (CW k)) := [Gate.cnot b a, Gate.toffoli c a b, Gate.cnot b a]

/-- Both controlled swaps of the coins with the Bell pair. -/
def cswaps (w : CW k) : List (Gate (CW k)) := cswap w z0 b0 ++ cswap w z1 b1

/-- A leaf: controlled `H ⊗ H` on the coins through the Bell pair. -/
def leaf (w : CW k) : List (Gate (CW k)) := cswaps w ++ Circ.hLayer [b0, b1] ++ cswaps w

/-- Flip `t0` if both coins are zero. -/
def zeroTest : List (Gate (CW k)) :=
  [Gate.x z0, Gate.x z1, Gate.toffoli z0 z1 t0, Gate.x z0, Gate.x z1]

/-- Flip index bit `i` if the enable `w` is set and both coins are zero. -/
def zflip (w : CW k) (i : Fin k) : List (Gate (CW k)) :=
  zeroTest ++ [Gate.toffoli w t0 (ix i)] ++ zeroTest

/-- The Toffoli computing (and erasing) the enable `w ∧ b_i` of a right subtree. -/
def enab (w : CW k) (i : Fin k) : Gate (CW k) := Gate.toffoli w (ix i) (sk i)

/-- The subtree of height `h` with enable `w`. -/
def tree : (h : ℕ) → h ≤ k → CW k → List (Gate (CW k))
  | 0, _, w => leaf w
  | h + 1, hh, w =>
    tree h (Nat.le_of_succ_le hh) w ++ zflip w ⟨h, Nat.lt_of_succ_le hh⟩ ++ [enab w ⟨h, Nat.lt_of_succ_le hh⟩] ++
      tree h (Nat.le_of_succ_le hh) (sk ⟨h, Nat.lt_of_succ_le hh⟩) ++ [enab w ⟨h, Nat.lt_of_succ_le hh⟩] ++ zflip w ⟨h, Nat.lt_of_succ_le hh⟩

/-- Preparation of the Bell pair `(|00⟩ + |11⟩)/√2`. -/
def bellPrep : List (Gate (CW k)) := [Gate.h b0, Gate.cnot b0 b1]

/-- The two-coin preparation `R` with the top enable set to one. -/
def prep (k : ℕ) : List (Gate (CW k)) :=
  [Gate.x eT] ++ bellPrep ++ tree k le_rfl eT ++ bellPrep.reverse ++ [Gate.x eT]

/-! ### Classical closed forms -/

/-- The zero test as a basis map. -/
def fzt (z : Bits (CW k)) : Bits (CW k) :=
  Function.update z t0 (xor (z t0) (!(z z0) && !(z z1)))

lemma listFn_zeroTest : Circ.listFn (zeroTest (k := k)) = fzt := by
  funext z v
  simp only [zeroTest, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, xFun,
    tofFun, fzt]
  by_cases h0 : v = z0
  · subst h0; simp
  by_cases h1 : v = z1
  · subst h1; simp
  by_cases ht : v = t0
  · subst ht; simp
  · simp [h0, h1, ht]

/-- The flip of index bit `i` as a basis map. -/
def fzf (w : CW k) (i : Fin k) (z : Bits (CW k)) : Bits (CW k) :=
  Function.update z (ix i) (xor (z (ix i)) (z w && xor (z t0) (!(z z0) && !(z z1))))

lemma listFn_zflip {w : CW k} {i : Fin k} (hwt : w ≠ t0) (hwi : w ≠ ix i) :
    Circ.listFn (zflip w i) = fzf w i := by
  funext z
  simp only [zflip, Circ.listFn_append, listFn_zeroTest, Circ.listFn_cons, Circ.listFn_nil,
    Function.comp_apply, id, Gate.fn, tofFun]
  rw [if_neg (by simp [hwi])]
  funext v
  simp only [fzt, fzf]
  by_cases hv : v = ix i
  · subst hv; simp [hwt]
  by_cases ht : v = t0
  · subst ht; simp
  · simp [Function.update_apply, hv, ht]

lemma fzf_involutive {w : CW k} {i : Fin k} (hwi : w ≠ ix i) : Function.Involutive (fzf w i) := by
  intro z
  funext v
  simp only [fzf]
  by_cases hv : v = ix i
  · subst hv; simp [hwi]
  · simp [Function.update_apply, hv]

/-- The enable Toffoli as a basis map. -/
lemma enab_fn {w : CW k} {i : Fin k} (hws : w ≠ sk i) (z : Bits (CW k)) :
    (enab w i).fn z = Function.update z (sk i) (xor (z (sk i)) (z w && z (ix i))) := by
  simp [enab, Gate.fn, tofFun, hws]

lemma enab_op (w : CW k) (i : Fin k) : (enab w i).op = bemb (enab w i).fn := by
  rw [Gate.op_eq_mono _ rfl]
  rfl

lemma zflip_classical (w : CW k) (i : Fin k) : ∀ g ∈ zflip w i, Circ.Classical g := by
  simp [zflip, zeroTest, Circ.Classical]

lemma zflip_op {w : CW k} {i : Fin k} (hwt : w ≠ t0) (hwi : w ≠ ix i) :
    Circ.listOp (zflip w i) = bemb (fzf w i) := by
  rw [Circ.listOp_classical _ (zflip_classical w i), listFn_zflip hwt hwi]
  rfl

/-! ### The ideal tree -/

/-- `H ⊗ H` on the coins. -/
noncomputable def HH : Op (CW k) := Circ.listOp (Circ.hLayer [z0, z1])

/-- The tree with each leaf replaced by the controlled `H ⊗ H` on the coins. -/
noncomputable def ideal : (h : ℕ) → h ≤ k → CW k → Op (CW k)
  | 0, _, w => ctrlOp w HH
  | h + 1, hh, w =>
    Circ.listOp (zflip w ⟨h, Nat.lt_of_succ_le hh⟩) * (enab w ⟨h, Nat.lt_of_succ_le hh⟩).op *
      ideal h (Nat.le_of_succ_le hh) (sk ⟨h, Nat.lt_of_succ_le hh⟩) * (enab w ⟨h, Nat.lt_of_succ_le hh⟩).op *
      Circ.listOp (zflip w ⟨h, Nat.lt_of_succ_le hh⟩) * ideal h (Nat.le_of_succ_le hh) w

/-- Valid enables at height `h`: the top enable, or a stack qubit at height at least `h`. -/
def Valid (h : ℕ) (w : CW k) : Prop := w = eT ∨ ∃ i : Fin k, h ≤ i.val ∧ w = sk i

/-- The wires a subtree of height `h` may change: the index bits below `h` and the coins. -/
def Low (h : ℕ) : CW k → Prop
  | Sum.inl (Sum.inl i) => i.val < h
  | Sum.inl (Sum.inr _) => True
  | Sum.inr _ => False

/-- Clean temporaries of a subtree of height `h`: the zero test and the stack below `h`. -/
def Clean (h : ℕ) (y : Bits (CW k)) : Prop :=
  y t0 = false ∧ ∀ i : Fin k, i.val < h → y (sk i) = false

lemma Clean.mono {h h' : ℕ} {y : Bits (CW k)} (hy : Clean h y) (hh : h' ≤ h) : Clean h' y :=
  ⟨hy.1, fun i hi => hy.2 i (lt_of_lt_of_le hi hh)⟩

namespace Valid

variable {h : ℕ} {w : CW k}

lemma ne_ix (hw : Valid h w) (i : Fin k) : w ≠ ix i := by
  rcases hw with rfl | ⟨j, _, rfl⟩ <;> simp

lemma ne_t0 (hw : Valid h w) : w ≠ t0 := by
  rcases hw with rfl | ⟨j, _, rfl⟩ <;> simp

lemma ne_z0 (hw : Valid h w) : w ≠ z0 := by
  rcases hw with rfl | ⟨j, _, rfl⟩ <;> simp

lemma ne_z1 (hw : Valid h w) : w ≠ z1 := by
  rcases hw with rfl | ⟨j, _, rfl⟩ <;> simp

lemma ne_b0 (hw : Valid h w) : w ≠ b0 := by
  rcases hw with rfl | ⟨j, _, rfl⟩ <;> simp

lemma ne_b1 (hw : Valid h w) : w ≠ b1 := by
  rcases hw with rfl | ⟨j, _, rfl⟩ <;> simp

lemma ne_sk (hw : Valid h w) {i : Fin k} (hi : i.val < h) : w ≠ sk i := by
  rcases hw with rfl | ⟨j, hj, rfl⟩
  · simp
  · intro e
    simp only [Sum.inr.injEq, Sum.inl.injEq] at e
    subst e
    omega

lemma not_low (hw : Valid h w) : ¬ Low h w := by
  rcases hw with rfl | ⟨j, _, rfl⟩ <;> simp [Low]

lemma mono (hw : Valid h w) {h' : ℕ} (hh : h' ≤ h) : Valid h' w := by
  rcases hw with rfl | ⟨j, hj, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, le_trans hh hj, rfl⟩

end Valid

lemma valid_sk (i : Fin k) : Valid i.val (sk i) := Or.inr ⟨i, le_rfl, rfl⟩

lemma valid_eT : Valid k (eT : CW k) := Or.inl rfl

/-- The basis map conjugating the right subtree at an internal vertex. -/
def rho (w : CW k) (i : Fin k) (z : Bits (CW k)) : Bits (CW k) := (enab w i).fn (fzf w i z)

lemma rho_eq {w : CW k} {i : Fin k} (hws : w ≠ sk i) (hwi : w ≠ ix i) (z : Bits (CW k)) :
    rho w i z = Function.update (Function.update z (ix i)
        (xor (z (ix i)) (z w && xor (z t0) (!(z z0) && !(z z1)))))
      (sk i) (xor (z (sk i)) (z w && xor (z (ix i)) (z w && xor (z t0) (!(z z0) && !(z z1))))) := by
  rw [rho, enab_fn hws, fzf]
  simp [Function.update_of_ne hwi]

lemma rho_injective {w : CW k} {i : Fin k} (hwi : w ≠ ix i) : Function.Injective (rho w i) := by
  intro a b hab
  have h1 := congrArg (fzf w i) ((enab w i).fn_involutive.injective hab)
  rwa [fzf_involutive hwi, fzf_involutive hwi] at h1

lemma ideal_succ_apply {h : ℕ} (hh : h + 1 ≤ k) {w : CW k} (hwt : w ≠ t0)
    (hwi : w ≠ ix ⟨h, Nat.lt_of_succ_le hh⟩) (z y : Bits (CW k)) :
    ideal (h + 1) hh w z y = ∑ u, ideal h (Nat.le_of_succ_le hh) (sk ⟨h, Nat.lt_of_succ_le hh⟩)
        (rho w ⟨h, Nat.lt_of_succ_le hh⟩ z) (rho w ⟨h, Nat.lt_of_succ_le hh⟩ u) * ideal h (Nat.le_of_succ_le hh) w u y := by
  have e1 : ideal (h + 1) hh w =
      bemb (fzf w ⟨h, Nat.lt_of_succ_le hh⟩ ∘ (enab w ⟨h, Nat.lt_of_succ_le hh⟩).fn) *
        ideal h (Nat.le_of_succ_le hh) (sk ⟨h, Nat.lt_of_succ_le hh⟩) * bemb (rho w ⟨h, Nat.lt_of_succ_le hh⟩) *
        ideal h (Nat.le_of_succ_le hh) w := by
    rw [ideal, zflip_op hwt hwi, enab_op, show rho w ⟨h, Nat.lt_of_succ_le hh⟩ = (enab w ⟨h, Nat.lt_of_succ_le hh⟩).fn ∘ fzf w ⟨h, Nat.lt_of_succ_le hh⟩
      from rfl, ← bemb_mul_bemb, ← bemb_mul_bemb]
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_bemb_apply, bemb_mul_entry_of_inv (ψ := rho w ⟨h, Nat.lt_of_succ_le hh⟩)]
  · intro x
    simp only [rho, Function.comp_apply]
    rw [fzf_involutive hwi, (enab w ⟨h, Nat.lt_of_succ_le hh⟩).fn_involutive]
  · intro x
    simp only [rho, Function.comp_apply]
    rw [(enab w ⟨h, Nat.lt_of_succ_le hh⟩).fn_involutive, fzf_involutive hwi]

lemma rho_ix {w : CW k} {i : Fin k} (hws : w ≠ sk i) (hwi : w ≠ ix i) (z : Bits (CW k)) :
    rho w i z (ix i) = xor (z (ix i)) (z w && xor (z t0) (!(z z0) && !(z z1))) := by
  rw [rho_eq hws hwi]
  simp

lemma rho_sk {w : CW k} {i : Fin k} (hws : w ≠ sk i) (hwi : w ≠ ix i) (z : Bits (CW k)) :
    rho w i z (sk i) = xor (z (sk i)) (z w && rho w i z (ix i)) := by
  rw [rho_ix hws hwi, rho_eq hws hwi]
  simp

lemma rho_of_ne {w : CW k} {i : Fin k} (hws : w ≠ sk i) (hwi : w ≠ ix i) {v : CW k}
    (h1 : v ≠ ix i) (h2 : v ≠ sk i) (z : Bits (CW k)) : rho w i z v = z v := by
  rw [rho_eq hws hwi, Function.update_of_ne h2, Function.update_of_ne h1]

lemma Low.mono {h h' : ℕ} {v : CW k} (hv : Low h v) (hh : h ≤ h') : Low h' v := by
  rcases v with (i | j) | t
  · exact lt_of_lt_of_le hv hh
  · trivial
  · exact hv

lemma coins_nodup : ([z0, z1] : List (CW k)).Nodup := by simp

/-- **Support and exact restoration**: for `h ≤ k` and a valid enable wire, on clean temporaries, for arbitrary index and coin inputs,
the subtree of height `h` changes only the index bits below `h` and the coins. -/
theorem ideal_supp : ∀ (h : ℕ) (hh : h ≤ k) {w : CW k}, Valid h w → ∀ {y : Bits (CW k)},
    Clean h y → ∀ {z : Bits (CW k)}, ideal h hh w z y ≠ 0 → ∀ v, ¬ Low h v → z v = y v
  | 0, hh, w, hw, y, hy, z, hz => by
    intro v hv
    rw [ideal, ctrlOp_entry] at hz
    by_cases hzy : z = y
    · rw [hzy]
    · rw [if_neg hzy, zero_add] at hz
      have hH : HH z y ≠ 0 := right_ne_zero_of_mul hz
      rw [HH, Circ.listOp_hLayer _ coins_nodup] at hH
      by_cases hag : ∀ u : CW k, u ∉ ([z0, z1] : List (CW k)) → z u = y u
      · apply hag
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> exact hv trivial
      · rw [if_neg hag] at hH
        exact absurd rfl hH
  | h + 1, hh, w, hw, y, hy, z, hz => by
    set i : Fin k := ⟨h, Nat.lt_of_succ_le hh⟩ with hi_def
    have hws : w ≠ sk i := hw.ne_sk (by simp [i])
    have hwi : w ≠ ix i := hw.ne_ix i
    rw [ideal_succ_apply hh hw.ne_t0 hwi] at hz
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have hA' := left_ne_zero_of_mul hu
    have hA := right_ne_zero_of_mul hu
    have huy := ideal_supp h (Nat.le_of_succ_le hh) (hw.mono (Nat.le_succ h))
      (hy.mono (Nat.le_succ h)) hA
    have hru : Clean h (rho w i u) := by
      refine ⟨?_, fun l hl => ?_⟩
      · rw [rho_of_ne hws hwi (by simp) (by simp)]
        exact (huy t0 (by simp [Low])).trans hy.1
      · have hl1 : sk l ≠ sk i := by
          intro e
          simp only [Sum.inr.injEq, Sum.inl.injEq] at e
          subst e
          simp [i] at hl
        rw [rho_of_ne hws hwi (by simp) hl1]
        exact (huy (sk l) (by simp [Low])).trans (hy.2 l (by omega))
    have hrz := ideal_supp h (Nat.le_of_succ_le hh) (valid_sk i) hru hA'
    intro v hv
    have hvi : v ≠ ix i := by
      rintro rfl
      exact hv (by simp [Low, i])
    by_cases hvs : v = sk i
    · subst hvs
      have e1 := hrz (sk i) (by simp [Low])
      have e2 := hrz (ix i) (by simp [Low, i])
      have e3 := hrz w ((hw.mono (Nat.le_succ h)).not_low)
      rw [rho_of_ne hws hwi hwi hws, rho_of_ne hws hwi hwi hws] at e3
      rw [rho_sk hws hwi, rho_sk hws hwi, e2, e3] at e1
      rw [← huy (sk i) (by simp [Low])]
      have := congrArg (fun t => xor t (u w && rho w i u (ix i))) e1
      simpa using this
    · have hv' : ¬ Low h v := fun h' => hv (h'.mono (Nat.le_succ h))
      have := hrz v hv'
      rw [rho_of_ne hws hwi hvi hvs, rho_of_ne hws hwi hvi hvs] at this
      exact this.trans (huy v hv')

/-- **A disabled subtree is the identity** for `h ≤ k` and a valid enable wire on clean temporaries, for arbitrary index and coin
inputs. -/
theorem ideal_off : ∀ (h : ℕ) (hh : h ≤ k) {w : CW k}, Valid h w → ∀ {y : Bits (CW k)},
    Clean h y → y w = false → ∀ z, ideal h hh w z y = if z = y then 1 else 0
  | 0, hh, w, hw, y, hy, hyw, z => by
    rw [ideal, ctrlOp_entry]
    by_cases hzy : z = y
    · subst hzy; simp [hyw]
    · rw [if_neg hzy, if_neg hzy, zero_add]
      by_cases hzw : z w = true
      · rw [if_pos hzw, one_mul, HH, Circ.listOp_hLayer _ coins_nodup, if_neg]
        intro hag
        have := hag w (by simp [hw.ne_z0, hw.ne_z1])
        rw [hzw, hyw] at this
        exact Bool.noConfusion this
      · simp [hzw]
  | h + 1, hh, w, hw, y, hy, hyw, z => by
    set i : Fin k := ⟨h, Nat.lt_of_succ_le hh⟩ with hi_def
    have hws : w ≠ sk i := hw.ne_sk (by simp [i])
    have hwi : w ≠ ix i := hw.ne_ix i
    have hry : rho w i y = y := by
      rw [rho_eq hws hwi]
      simp [hyw]
    rw [ideal_succ_apply hh hw.ne_t0 hwi, Finset.sum_eq_single y]
    · rw [ideal_off h _ (hw.mono (Nat.le_succ h)) (hy.mono (Nat.le_succ h)) hyw y, if_pos rfl,
        mul_one, hry, ideal_off h _ (valid_sk i) (hy.mono (Nat.le_succ h))
          (hy.2 i (by simp [i])) (rho w i z)]
      have : rho w i z = y ↔ z = y := by
        constructor
        · intro e
          apply rho_injective hwi
          rw [e, hry]
        · intro e
          rw [e, hry]
      simp only [this]
    · intro u _ hu
      rw [ideal_off h _ (hw.mono (Nat.le_succ h)) (hy.mono (Nat.le_succ h)) hyw u, if_neg hu,
        mul_zero]
    · simp

/-! ### Amplitudes of an enabled subtree -/

/-- The basis state `y` with the index bits below `h` set to the binary digits of `J` and the coins
set to `c`. -/
def emb (h J : ℕ) (c : Bool × Bool) (y : Bits (CW k)) : Bits (CW k)
  | Sum.inl (Sum.inl i) => if i.val < h then J.testBit i.val else y (Sum.inl (Sum.inl i))
  | Sum.inl (Sum.inr j) => if j = 0 then c.1 else c.2
  | Sum.inr t => y (Sum.inr t)

@[simp] lemma emb_ix (h J : ℕ) (c : Bool × Bool) (y : Bits (CW k)) (i : Fin k) :
    emb h J c y (ix i) = if i.val < h then J.testBit i.val else y (ix i) := rfl

@[simp] lemma emb_z0 (h J : ℕ) (c : Bool × Bool) (y : Bits (CW k)) : emb h J c y z0 = c.1 := rfl

@[simp] lemma emb_z1 (h J : ℕ) (c : Bool × Bool) (y : Bits (CW k)) : emb h J c y z1 = c.2 := rfl

@[simp] lemma emb_inr (h J : ℕ) (c : Bool × Bool) (y : Bits (CW k)) (t : Tmp k) :
    emb h J c y (Sum.inr t) = y (Sum.inr t) := rfl

/-- The column of an enabled subtree of height `h` started from zero index bits and coins: the
amplitude `2^{−J−1}` for each `J < 2^h` and coins `c ≠ 00`, and `2^{−2^h}` for the input. -/
noncomputable def colAmp (h : ℕ) (y z : Bits (CW k)) : ℂ :=
  (∑ J ∈ Finset.range (2 ^ h), ∑ c : Bool × Bool,
      if (c.1 || c.2) = true ∧ z = emb h J c y then (2⁻¹ : ℂ) ^ (J + 1) else 0) +
    if z = y then (2⁻¹ : ℂ) ^ (2 ^ h) else 0

lemma sum_mul_colAmp (h : ℕ) (y : Bits (CW k)) (f : Bits (CW k) → ℂ) :
    ∑ u, f u * colAmp h y u =
      (∑ J ∈ Finset.range (2 ^ h), ∑ c : Bool × Bool,
        if (c.1 || c.2) = true then (2⁻¹ : ℂ) ^ (J + 1) * f (emb h J c y) else 0) +
      (2⁻¹ : ℂ) ^ (2 ^ h) * f y := by
  simp only [colAmp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : (c.1 || c.2) = true
    · simp only [hc, true_and, if_true, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']
      simp [mul_comm]
    · simp [hc]
  · simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [mul_comm]

lemma emb_eq_iff_zero {y z : Bits (CW k)} (hag : ∀ u : CW k, u ∉ ([z0, z1] : List (CW k)) → z u = y u)
    (c : Bool × Bool) : z = emb 0 0 c y ↔ c = (z z0, z z1) := by
  constructor
  · rintro rfl
    simp
  · rintro rfl
    funext v
    rcases v with (i | j) | t
    · simpa using hag (ix i) (by simp)
    · fin_cases j <;> simp
    · simpa using hag (Sum.inr t) (by simp)

theorem ideal_on_zero (hh : 0 ≤ k) {w : CW k} (hw : Valid 0 w) {y : Bits (CW k)}
    (hyw : y w = true) (hy0 : y z0 = false) (hy1 : y z1 = false) (z : Bits (CW k)) :
    ideal 0 hh w z y = colAmp 0 y z := by
  rw [ideal, ctrlOp_entry]
  simp only [hyw, Bool.true_eq_false, if_false, ite_self, zero_add]
  rw [HH, Circ.listOp_hLayer_zero_right _ coins_nodup _ _ (by simp [hy0, hy1])]
  simp only [colAmp, pow_zero, Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
  by_cases hag : ∀ u : CW k, u ∉ ([z0, z1] : List (CW k)) → z u = y u
  · have hzw : z w = true := (hag w (by simp [hw.ne_z0, hw.ne_z1])).trans hyw
    rw [if_pos hag, if_pos hzw, one_mul]
    simp_rw [emb_eq_iff_zero hag, ite_and]
    rw [Finset.sum_eq_single (z z0, z z1) (fun c _ hc => by simp [hc]) (by simp)]
    have hzy : z = y ↔ (z z0, z z1) = (false, false) := by
      constructor
      · rintro rfl
        simp [hy0, hy1]
      · intro e
        simp only [Prod.mk.injEq] at e
        funext v
        by_cases hv : v ∈ ([z0, z1] : List (CW k))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · rw [e.1, hy0]
          · rw [e.2, hy1]
        · exact hag v hv
    simp only [if_true, hzy]
    have h2 := invSqrt2_mul_self
    rcases hz0 : z z0 <;> rcases hz1 : z z1 <;> simp [pow_two, h2]
  · rw [if_neg hag, mul_zero]
    have hne : ∀ c : Bool × Bool, ¬ z = emb 0 0 c y := by
      intro c e
      apply hag
      intro u hu
      rw [e]
      rcases u with (i | j) | t
      · simp
      · fin_cases j <;> simp at hu
      · simp
    have hzy : ¬ z = y := by
      rintro rfl
      exact hag fun _ _ => rfl
    simp [hne, hzy]

lemma emb_succ_low {h J : ℕ} (hh : h + 1 ≤ k) (hJ : J < 2 ^ h) (c : Bool × Bool)
    {y : Bits (CW k)} (hyi : y (ix ⟨h, Nat.lt_of_succ_le hh⟩) = false) :
    emb (h + 1) J c y = emb h J c y := by
  funext v
  rcases v with (l | j) | t
  · show (if l.val < h + 1 then _ else _) = (if l.val < h then _ else _)
    by_cases hl : l.val < h
    · rw [if_pos (by omega), if_pos hl]
    · rw [if_neg hl]
      by_cases hl' : l.val = h
      · rw [if_pos (by omega)]
        have : l = ⟨h, Nat.lt_of_succ_le hh⟩ := Fin.ext hl'
        subst this
        rw [hyi]
        exact Nat.testBit_lt_two_pow hJ
      · rw [if_neg (by omega)]
  · rfl
  · rfl

section Step

variable {h : ℕ} (hh : h + 1 ≤ k) {w : CW k}

/-- The state reached by a failed left subtree: index bit `h` and the stack bit `h` set. -/
def yR (y : Bits (CW k)) : Bits (CW k) :=
  Function.update (Function.update y (ix ⟨h, Nat.lt_of_succ_le hh⟩) true)
    (sk ⟨h, Nat.lt_of_succ_le hh⟩) true

lemma rho_emb_low (hws : w ≠ sk ⟨h, Nat.lt_of_succ_le hh⟩) (hwi : w ≠ ix ⟨h, Nat.lt_of_succ_le hh⟩)
    {J : ℕ} {c : Bool × Bool} (hc : (c.1 || c.2) = true) {y : Bits (CW k)}
    (hyi : y (ix ⟨h, Nat.lt_of_succ_le hh⟩) = false) (hyt : y t0 = false) :
    rho w ⟨h, Nat.lt_of_succ_le hh⟩ (emb h J c y) = emb h J c y := by
  have e1 : emb h J c y (ix ⟨h, Nat.lt_of_succ_le hh⟩) = false := by simp [hyi]
  have e2 : emb h J c y t0 = false := hyt
  have e3 : (!c.1 && !c.2) = false := by
    rcases c with ⟨_ | _, _ | _⟩ <;> simp_all
  funext v
  rw [rho_eq hws hwi]
  by_cases h1 : v = sk ⟨h, Nat.lt_of_succ_le hh⟩
  · subst h1
    simp [e1, e2, e3]
  by_cases h2 : v = ix ⟨h, Nat.lt_of_succ_le hh⟩
  · subst h2
    simp [e1, e2, e3]
  · rw [Function.update_of_ne h1, Function.update_of_ne h2]

lemma rho_y (hws : w ≠ sk ⟨h, Nat.lt_of_succ_le hh⟩) (hwi : w ≠ ix ⟨h, Nat.lt_of_succ_le hh⟩)
    {y : Bits (CW k)} (hyw : y w = true) (hyt : y t0 = false) (hy0 : y z0 = false)
    (hy1 : y z1 = false) (hyi : y (ix ⟨h, Nat.lt_of_succ_le hh⟩) = false)
    (hys : y (sk ⟨h, Nat.lt_of_succ_le hh⟩) = false) :
    rho w ⟨h, Nat.lt_of_succ_le hh⟩ y = yR hh y := by
  rw [rho_eq hws hwi, yR]
  simp [hyw, hyt, hy0, hy1, hyi, hys]

lemma rho_emb_high (hws : w ≠ sk ⟨h, Nat.lt_of_succ_le hh⟩) (hwi : w ≠ ix ⟨h, Nat.lt_of_succ_le hh⟩)
    (hwinr : ∃ t, w = Sum.inr t) {J : ℕ} (hJ : J < 2 ^ h) {c : Bool × Bool}
    (hc : (c.1 || c.2) = true) {y : Bits (CW k)} (hyw : y w = true) (hyt : y t0 = false)
    (hys : y (sk ⟨h, Nat.lt_of_succ_le hh⟩) = false) :
    rho w ⟨h, Nat.lt_of_succ_le hh⟩ (emb (h + 1) (2 ^ h + J) c y) = emb h J c (yR hh y) := by
  obtain ⟨t, rfl⟩ := hwinr
  have e3 : (!c.1 && !c.2) = false := by
    rcases c with ⟨_ | _, _ | _⟩ <;> simp_all
  have eb : (2 ^ h + J).testBit h = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hJ]
    rfl
  funext v
  rw [rho_eq hws hwi]
  by_cases h1 : v = sk ⟨h, Nat.lt_of_succ_le hh⟩
  · subst h1
    simp [yR, eb, hyw, hyt, hys, e3]
  by_cases h2 : v = ix ⟨h, Nat.lt_of_succ_le hh⟩
  · subst h2
    simp [yR, eb, hyw, hyt, e3]
  · rw [Function.update_of_ne h1, Function.update_of_ne h2]
    rcases v with (l | j) | t'
    · have hl : l.val ≠ h := fun e => h2 (by rw [show l = ⟨h, Nat.lt_of_succ_le hh⟩ from Fin.ext e])
      show (if l.val < h + 1 then _ else _) = (if l.val < h then _ else _)
      by_cases hlt : l.val < h
      · rw [if_pos (by omega), if_pos hlt]
        exact Nat.testBit_two_pow_add_gt hlt J
      · rw [if_neg (by omega), if_neg hlt, yR, Function.update_of_ne (by simp),
          Function.update_of_ne h2]
    · rfl
    · show y (Sum.inr t') = yR hh y (Sum.inr t')
      rw [yR, Function.update_of_ne h1, Function.update_of_ne (by simp)]

end Step

/-- **Amplitudes of an enabled subtree**: for `h ≤ k` and a valid enable wire, started from zero index bits below `h` and zero coins,
with clean temporaries, the subtree of height `h` gives each `(J, c)` with `J < 2^h` and coins
`c ≠ 00` the amplitude `2^{−J−1}`, and leaves the input with amplitude `2^{−2^h}`. -/
theorem ideal_on : ∀ (h : ℕ) (hh : h ≤ k) {w : CW k}, Valid h w → ∀ {y : Bits (CW k)},
    Clean h y → y w = true → (∀ v, Low h v → y v = false) → ∀ z,
      ideal h hh w z y = colAmp h y z
  | 0, hh, w, hw, y, _, hyw, hlow, z =>
    ideal_on_zero hh hw hyw (hlow z0 trivial) (hlow z1 trivial) z
  | h + 1, hh, w, hw, y, hy, hyw, hlow, z => by
    set i : Fin k := ⟨h, Nat.lt_of_succ_le hh⟩ with hi_def
    have hws : w ≠ sk i := hw.ne_sk (by simp [i])
    have hwi : w ≠ ix i := hw.ne_ix i
    have hwinr : ∃ t, w = Sum.inr t := by
      rcases hw with rfl | ⟨j, _, rfl⟩ <;> exact ⟨_, rfl⟩
    have hw' : Valid h w := hw.mono (Nat.le_succ h)
    have hy' : Clean h y := hy.mono (Nat.le_succ h)
    have hlow' : ∀ v, Low h v → y v = false := fun v hv => hlow v (hv.mono (Nat.le_succ h))
    have hyi : y (ix i) = false := hlow (ix i) (by simp [Low, i])
    have hys : y (sk i) = false := hy.2 i (by simp [i])
    have hy0 : y z0 = false := hlow z0 trivial
    have hy1 : y z1 = false := hlow z1 trivial
    rw [ideal_succ_apply hh hw.ne_t0 hwi]
    simp_rw [ideal_on h (Nat.le_of_succ_le hh) hw' hy' hyw hlow']
    rw [sum_mul_colAmp]
    -- the right subtree after a success of the left subtree is disabled
    have hT1 : ∀ J (c : Bool × Bool), (c.1 || c.2) = true →
        ideal h (Nat.le_of_succ_le hh) (sk i) (rho w i z) (rho w i (emb h J c y)) =
          if z = emb h J c y then 1 else 0 := by
      intro J c hc
      rw [rho_emb_low hh hws hwi hc hyi hy.1]
      have hcl : Clean h (emb h J c y) := ⟨hy.1, fun l hl => hy.2 l (by omega)⟩
      rw [ideal_off h _ (valid_sk i) hcl (by simpa using hys) (rho w i z)]
      have hfix := rho_emb_low hh hws hwi (J := J) hc hyi hy.1
      have : rho w i z = emb h J c y ↔ z = emb h J c y := by
        constructor
        · intro e
          apply rho_injective hwi
          rw [e, hfix]
        · intro e
          rw [e, hfix]
      simp only [this]
    -- the right subtree after the failure of the left subtree is enabled
    have hT2 : ideal h (Nat.le_of_succ_le hh) (sk i) (rho w i z) (rho w i y) =
        (∑ J ∈ Finset.range (2 ^ h), ∑ c : Bool × Bool,
          if (c.1 || c.2) = true ∧ z = emb (h + 1) (2 ^ h + J) c y then
            (2⁻¹ : ℂ) ^ (J + 1) else 0) +
        if z = y then (2⁻¹ : ℂ) ^ (2 ^ h) else 0 := by
      rw [rho_y hh hws hwi hyw hy.1 hy0 hy1 hyi hys]
      have hcl : Clean h (yR hh y) := by
        refine ⟨?_, fun l hl => ?_⟩
        · simp [yR, hy.1]
        · have hl1 : sk l ≠ sk i := by
            intro e
            simp only [Sum.inr.injEq, Sum.inl.injEq] at e
            subst e
            simp [i] at hl
          rw [yR, Function.update_of_ne hl1, Function.update_of_ne (by simp)]
          exact hy.2 l (by omega)
      have hlowR : ∀ v, Low h v → yR hh y v = false := by
        intro v hv
        have hv1 : v ≠ sk i := by rintro rfl; exact hv
        have hv2 : v ≠ ix i := by rintro rfl; simp [Low, i] at hv
        rw [yR, Function.update_of_ne hv1, Function.update_of_ne hv2]
        exact hlow' v hv
      rw [ideal_on h _ (valid_sk i) hcl (by rw [yR]; exact Function.update_self _ _ _) hlowR
        (rho w i z), colAmp]
      congr 1
      · refine Finset.sum_congr rfl fun J hJ => Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : (c.1 || c.2) = true
        · have : rho w i z = emb h J c (yR hh y) ↔ z = emb (h + 1) (2 ^ h + J) c y := by
            rw [← rho_emb_high hh hws hwi hwinr (Finset.mem_range.1 hJ) hc hyw hy.1 hys]
            exact (rho_injective hwi).eq_iff
          simp only [hc, true_and, this]
        · simp [hc]
      · have : rho w i z = yR hh y ↔ z = y := by
          rw [← rho_y hh hws hwi hyw hy.1 hy0 hy1 hyi hys]
          exact (rho_injective hwi).eq_iff
        simp only [this]
    have hL : ∀ J ∈ Finset.range (2 ^ h), ∀ c : Bool × Bool,
        (if (c.1 || c.2) = true then (2⁻¹ : ℂ) ^ (J + 1) *
            ideal h (Nat.le_of_succ_le hh) (sk i) (rho w i z) (rho w i (emb h J c y)) else 0) =
          if (c.1 || c.2) = true ∧ z = emb (h + 1) J c y then (2⁻¹ : ℂ) ^ (J + 1) else 0 := by
      intro J hJ c
      rw [emb_succ_low hh (Finset.mem_range.1 hJ) c hyi]
      by_cases hc : (c.1 || c.2) = true
      · rw [hT1 J c hc]
        simp [hc]
      · simp [hc]
    rw [Finset.sum_congr rfl fun J hJ => Finset.sum_congr rfl fun c _ => hL J hJ c, hT2, colAmp]
    have e2 : (2 : ℕ) ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    have hp : ∀ J : ℕ, (2⁻¹ : ℂ) ^ (2 ^ h + J + 1) = (2⁻¹ : ℂ) ^ (2 ^ h) * (2⁻¹ : ℂ) ^ (J + 1) :=
      fun J => by rw [add_assoc, pow_add]
    rw [e2, Finset.sum_range_add, pow_add]
    simp only [hp, mul_add, Finset.mul_sum, mul_ite, mul_zero]
    ring

/-! ### The Bell pair and the controlled `H ⊗ H` -/

/-- The Bell-pair preparation applied to the zero component of the pair. -/
noncomputable def bellOp : Op (CW k) :=
  Circ.listOp bellPrep * Circ.proj b0 false * Circ.proj b1 false

/-- `H ⊗ H` on the Bell pair. -/
noncomputable def Hb : Op (CW k) := Circ.listOp (Circ.hLayer [b0, b1])

lemma gate_op_self_mul {g : Gate (CW k)} (hg : g.isH = false) (hph : ∀ x, g.ph x = 1) :
    g.op * g.op = 1 := by
  rw [Gate.op_eq_mono g hg, mono_mul_mono]
  have : (g.fn ∘ g.fn) = id := funext fun x => g.fn_involutive x
  rw [this]
  simp only [hph, mul_one]
  exact mono_id_one

lemma h_op_self_mul (v : CW k) : (Gate.h v).op * (Gate.h v).op = 1 := by
  rw [Gate.op_h, oneQ_mul, hadamardMat_mul_self, oneQ_one]

lemma bellPrep_reverse_mul : Circ.listOp (bellPrep (k := k)).reverse * Circ.listOp bellPrep = 1 := by
  simp only [bellPrep, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Circ.listOp, Matrix.one_mul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Gate.cnot b0 b1).op,
    gate_op_self_mul rfl (fun _ => rfl), Matrix.one_mul, h_op_self_mul]

/-- Agreement away from the Bell pair. -/
def AgreeB (z y : Bits (CW k)) : Prop := ∀ v, v ≠ b0 → v ≠ b1 → z v = y v

instance (z y : Bits (CW k)) : Decidable (AgreeB z y) := by
  unfold AgreeB
  infer_instance

lemma upd2_eq_iff (z y : Bits (CW k)) (x c : Bool) :
    Function.update (Function.update z b1 x) b0 c = y ↔
      c = y b0 ∧ x = y b1 ∧ AgreeB z y := by
  rw [Function.update_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, fun v hv0 hv1 => ?_⟩
    · have := h2 b1 (by simp)
      rwa [Function.update_self] at this
    · have := h2 v hv0
      rwa [Function.update_of_ne hv1] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun v hv => ?_⟩
    by_cases hv1 : v = b1
    · subst hv1
      rw [Function.update_self, h2]
    · rw [Function.update_of_ne hv1]
      exact h3 v hv hv1

lemma bellOp_apply (z y : Bits (CW k)) :
    bellOp z y = if AgreeB z y ∧ z b0 = z b1 ∧ y b0 = false ∧ y b1 = false then invSqrt2
      else 0 := by
  have e : bellOp (k := k) = bemb (Gate.cnot b0 b1).fn *
      (oneQ b0 hadamardMat * (Circ.proj b0 false * Circ.proj b1 false)) := by
    rw [bellOp, bellPrep]
    simp only [Circ.listOp, Matrix.one_mul, Matrix.mul_assoc]
    rw [Gate.op_eq_mono _ rfl, Gate.op_h]
    rfl
  have hb : (b0 : CW k) ≠ b1 := by simp
  rw [e, bemb_mul_entry_of_inv (Gate.fn_involutive _) (Gate.fn_involutive _), oneQ_mul_entry,
    Fintype.sum_bool]
  simp only [Circ.proj, mono_mul_mono, mono_apply, id, Function.comp_apply, Gate.fn, cnotFun, hb,
    if_false, Function.update_of_ne hb, upd2_eq_iff]
  by_cases hag : AgreeB z y
  · rcases Bool.eq_false_or_eq_true (y b0) with hy0 | hy0 <;>
    rcases Bool.eq_false_or_eq_true (y b1) with hy1 | hy1 <;>
    rcases Bool.eq_false_or_eq_true (z b0) with hz0 | hz0 <;>
    rcases Bool.eq_false_or_eq_true (z b1) with hz1 | hz1 <;>
      simp [hag, hy0, hy1, hz0, hz1, hadamardMat]
  · simp only [hag, and_false, false_and, if_false, mul_zero, add_zero]

lemma agree_upd2 (z y : Bits (CW k)) (c1 c0 : Bool) :
    AgreeB (Function.update (Function.update z b1 c1) b0 c0) y ↔ AgreeB z y := by
  constructor
  · intro h v h0 h1
    have := h v h0 h1
    rwa [Function.update_of_ne h0, Function.update_of_ne h1] at this
  · intro h v h0 h1
    rw [Function.update_of_ne h0, Function.update_of_ne h1]
    exact h v h0 h1

lemma Hb_eq : Hb (k := k) = oneQ b1 hadamardMat * oneQ b0 hadamardMat := by
  simp [Hb, Circ.hLayer, Circ.listOp, Gate.op_h]

lemma HH_eq : HH (k := k) = oneQ z1 hadamardMat * oneQ z0 hadamardMat := by
  simp [HH, Circ.hLayer, Circ.listOp, Gate.op_h]

/-- `H ⊗ H` leaves the Bell state invariant. -/
lemma Hb_mul_bellOp : Hb (k := k) * bellOp = bellOp := by
  have h2 := invSqrt2_mul_self
  ext z y
  rw [Hb_eq, Matrix.mul_assoc, oneQ_mul_entry, Fintype.sum_bool, oneQ_mul_entry, oneQ_mul_entry,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [bellOp_apply, agree_upd2, Function.update_self,
    Function.update_of_ne (show (b0 : CW k) ≠ b1 by simp),
    Function.update_of_ne (show (b1 : CW k) ≠ b0 by simp)]
  by_cases hag : AgreeB z y
  · simp only [hag, true_and]
    rcases Bool.eq_false_or_eq_true (y b0) with hy0 | hy0 <;>
    rcases Bool.eq_false_or_eq_true (y b1) with hy1 | hy1 <;>
    rcases Bool.eq_false_or_eq_true (z b0) with hz0 | hz0 <;>
    rcases Bool.eq_false_or_eq_true (z b1) with hz1 | hz1 <;>
      simp [hy0, hy1, hz0, hz1, hadamardMat] <;>
      first
        | ring1
        | linear_combination (2 * invSqrt2) * h2
  · simp only [hag, false_and, if_false, mul_zero, add_zero]

lemma oneQ_comm_bellOp {v : CW k} (h0 : v ≠ b0) (h1 : v ≠ b1) (g : Matrix Bool Bool ℂ) :
    Commute (oneQ v g) bellOp := by
  have hc : Commute (oneQ v g) (Circ.listOp [Gate.cnot b0 b1]) := by
    refine (classical_comm_oneQ (U := fun u => u = b0 ∨ u = b1) (by simp [Circ.Classical])
      ?_ ?_ g).symm
    · intro g' hg' u hu
      simp only [List.mem_singleton] at hg'
      subst hg'
      simpa [Gate.wires] using hu
    · rintro (e | e) <;> contradiction
  have hh : Commute (oneQ v g) (Gate.h b0).op := by
    rw [Gate.op_h]
    exact oneQ_comm_oneQ h0 g hadamardMat
  have hp0 : Commute (oneQ v g) (Circ.proj b0 false) := (proj_comm_oneQ h0.symm false g).symm
  have hp1 : Commute (oneQ v g) (Circ.proj b1 false) := (proj_comm_oneQ h1.symm false g).symm
  rw [bellOp, show Circ.listOp (bellPrep (k := k)) =
    Circ.listOp [Gate.cnot b0 b1] * (Gate.h b0).op from rfl]
  exact ((hc.mul_right hh).mul_right hp0).mul_right hp1

lemma HH_comm_bellOp : Commute (HH (k := k)) bellOp := by
  rw [HH_eq]
  exact (oneQ_comm_bellOp (by simp) (by simp) _).mul_left (oneQ_comm_bellOp (by simp) (by simp) _)

lemma proj_comm_bellOp {w : CW k} (h0 : w ≠ b0) (h1 : w ≠ b1) (c : Bool) :
    Commute (Circ.proj w c) bellOp := by
  have hl : Commute (Circ.proj w c) (Circ.listOp bellPrep) := by
    apply proj_comm_listOp
    intro g hg
    simp only [bellPrep, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp [Gate.wires, h0, h1]
  rw [bellOp]
  exact (hl.mul_right (proj_comm_proj w b0 c false)).mul_right (proj_comm_proj w b1 c false)

/-- A classical gate list away from the Bell pair commutes with its preparation. -/
lemma classical_comm_bellOp {gs : List (Gate (CW k))} (hc : ∀ g ∈ gs, Circ.Classical g)
    (hb : ∀ g ∈ gs, ∀ v ∈ g.wires, v ≠ b0 ∧ v ≠ b1) : Commute (Circ.listOp gs) bellOp := by
  have hF : Circ.Frame gs (fun v => v ≠ b0 ∧ v ≠ b1) := hb
  have hcn : Commute (Circ.listOp gs) (Circ.listOp [Gate.cnot b0 b1]) := by
    refine classical_comm_classical hc (by simp [Circ.Classical]) hF
      (V := fun u => u = b0 ∨ u = b1) ?_ ?_
    · intro g' hg' u hu
      simp only [List.mem_singleton] at hg'
      subst hg'
      simpa [Gate.wires] using hu
    · rintro v ⟨h0, h1⟩ (e | e) <;> contradiction
  have hh : Commute (Circ.listOp gs) (Gate.h b0).op := by
    rw [Gate.op_h]
    exact classical_comm_oneQ hc hF (by simp) hadamardMat
  have hp0 : Commute (Circ.listOp gs) (Circ.proj b0 false) :=
    (proj_comm_listOp gs (fun g hg h => (hb g hg b0 h).1 rfl) false).symm
  have hp1 : Commute (Circ.listOp gs) (Circ.proj b1 false) :=
    (proj_comm_listOp gs (fun g hg h => (hb g hg b1 h).2 rfl) false).symm
  rw [bellOp, show Circ.listOp (bellPrep (k := k)) =
    Circ.listOp [Gate.cnot b0 b1] * (Gate.h b0).op from rfl]
  exact ((hcn.mul_right hh).mul_right hp0).mul_right hp1

/-! ### The leaves -/

lemma listFn_cswap {c a b : CW k} (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) (z : Bits (CW k)) :
    Circ.listFn (cswap c a b) z =
      if z c then Function.update (Function.update z a (z b)) b (z a) else z := by
  simp only [cswap, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, cnotFun,
    tofFun, if_neg hab.symm, if_neg (show ¬(c = b ∨ a = b) by tauto)]
  funext v
  by_cases hva : v = a
  · subst hva
    rcases Bool.eq_false_or_eq_true (z c) with h | h <;>
    rcases Bool.eq_false_or_eq_true (z v) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (z b) with h2 | h2 <;>
      simp [hab, hab.symm, hca, h, h1, h2]
  by_cases hvb : v = b
  · subst hvb
    rcases Bool.eq_false_or_eq_true (z c) with h | h <;>
    rcases Bool.eq_false_or_eq_true (z a) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (z v) with h2 | h2 <;>
      simp [hab, hab.symm, hca, h, h1, h2]
  · rcases Bool.eq_false_or_eq_true (z c) with h | h <;>
      simp [Function.update_apply, hva, hvb, h]

/-- Exchange of the coins with the Bell pair. -/
def swp (z : Bits (CW k)) : Bits (CW k) :=
  Function.update (Function.update (Function.update (Function.update z z0 (z b0)) b0 (z z0))
    z1 (z b1)) b1 (z z1)

@[simp] lemma swp_b0 (z : Bits (CW k)) : swp z b0 = z z0 := by simp [swp]
@[simp] lemma swp_b1 (z : Bits (CW k)) : swp z b1 = z z1 := by simp [swp]
@[simp] lemma swp_z0 (z : Bits (CW k)) : swp z z0 = z b0 := by simp [swp]
@[simp] lemma swp_z1 (z : Bits (CW k)) : swp z z1 = z b1 := by simp [swp]

lemma swp_of {v : CW k} (h0 : v ≠ z0) (h1 : v ≠ z1) (h2 : v ≠ b0) (h3 : v ≠ b1)
    (z : Bits (CW k)) : swp z v = z v := by
  simp [swp, Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h3]

/-- The controlled exchange. -/
def sig (w : CW k) (z : Bits (CW k)) : Bits (CW k) := if z w then swp z else z

lemma listFn_cswaps {w : CW k} (hw0 : w ≠ z0) (hw1 : w ≠ z1) (hwb0 : w ≠ b0) (hwb1 : w ≠ b1) :
    Circ.listFn (cswaps w) = sig w := by
  funext z
  rw [cswaps, Circ.listFn_append, Function.comp_apply, listFn_cswap hw0 hwb0 (by simp),
    listFn_cswap hw1 hwb1 (by simp)]
  rcases Bool.eq_false_or_eq_true (z w) with h | h
  · have hw' : Function.update (Function.update z z0 (z b0)) b0 (z z0) w = true := by
      rw [Function.update_of_ne hwb0, Function.update_of_ne hw0, h]
    rw [if_pos h, if_pos hw', sig, if_pos h, swp]
    simp
  · rw [if_neg (by simp [h]), if_neg (by simp [h]), sig, if_neg (by simp [h])]

lemma sig_w {w : CW k} (hw0 : w ≠ z0) (hw1 : w ≠ z1) (hwb0 : w ≠ b0) (hwb1 : w ≠ b1)
    (z : Bits (CW k)) : sig w z w = z w := by
  unfold sig
  split_ifs
  · exact swp_of hw0 hw1 hwb0 hwb1 z
  · rfl

lemma sig_involutive {w : CW k} (hw0 : w ≠ z0) (hw1 : w ≠ z1) (hwb0 : w ≠ b0) (hwb1 : w ≠ b1) :
    Function.Involutive (sig w) := by
  intro z
  have hs := sig_w hw0 hw1 hwb0 hwb1 z
  unfold sig at hs ⊢
  by_cases h : z w = true
  · rw [if_pos h] at hs ⊢
    rw [if_pos (hs.trans h)]
    funext v
    by_cases h0 : v = z0
    · subst h0; simp
    by_cases h1 : v = z1
    · subst h1; simp
    by_cases h2 : v = b0
    · subst h2; simp
    by_cases h3 : v = b1
    · subst h3; simp
    rw [swp_of h0 h1 h2 h3, swp_of h0 h1 h2 h3]
  · rw [if_neg h, if_neg h]

lemma cswaps_classical (w : CW k) : ∀ g ∈ cswaps w, Circ.Classical g := by
  simp [cswaps, cswap, Circ.Classical]

lemma bell_nodup : ([b0, b1] : List (CW k)).Nodup := by simp

/-- A leaf applies `H ⊗ H` to the Bell pair if the enable is `0` and to the coins if it is
`1`. -/
lemma listOp_leaf {w : CW k} (hw0 : w ≠ z0) (hw1 : w ≠ z1) (hwb0 : w ≠ b0) (hwb1 : w ≠ b1) :
    Circ.listOp (leaf w) = Circ.proj w false * Hb + Circ.proj w true * HH := by
  have hcs : Circ.listOp (cswaps w) = bemb (sig w) := by
    rw [Circ.listOp_classical _ (cswaps_classical w), listFn_cswaps hw0 hw1 hwb0 hwb1]
    rfl
  have hinv := sig_involutive hw0 hw1 hwb0 hwb1
  ext z y
  rw [leaf, Circ.listOp_append, Circ.listOp_append, hcs, bemb_mul_entry_of_inv hinv hinv,
    mul_bemb_apply, ← Hb, Matrix.add_apply, proj_mul_entry, proj_mul_entry, Hb, HH,
    Circ.listOp_hLayer _ bell_nodup, Circ.listOp_hLayer _ bell_nodup,
    Circ.listOp_hLayer _ coins_nodup]
  have hwb : w ∉ ([b0, b1] : List (CW k)) := by simp [hwb0, hwb1]
  have hwz : w ∉ ([z0, z1] : List (CW k)) := by simp [hw0, hw1]
  by_cases hzy : z w = y w
  · rcases Bool.eq_false_or_eq_true (z w) with h | h
    · have hy : y w = true := hzy ▸ h
      have hsz : sig w z = swp z := by rw [sig, if_pos h]
      have hsy : sig w y = swp y := by rw [sig, if_pos hy]
      rw [hsz, hsy]
      simp only [h, Bool.true_eq_false, if_false, zero_mul, if_true, one_mul, zero_add]
      have hiff : (∀ v, v ∉ ([b0, b1] : List (CW k)) → swp z v = swp y v) ↔
          (∀ v, v ∉ ([z0, z1] : List (CW k)) → z v = y v) := by
        constructor
        · intro hag v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
          by_cases h2 : v = b0
          · subst h2
            simpa using hag z0 (by simp)
          by_cases h3 : v = b1
          · subst h3
            simpa using hag z1 (by simp)
          · have := hag v (by simp [h2, h3])
            rwa [swp_of hv.1 hv.2 h2 h3, swp_of hv.1 hv.2 h2 h3] at this
        · intro hag v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
          by_cases h0 : v = z0
          · subst h0
            simpa using hag b0 (by simp)
          by_cases h1 : v = z1
          · subst h1
            simpa using hag b1 (by simp)
          · rw [swp_of h0 h1 hv.1 hv.2, swp_of h0 h1 hv.1 hv.2]
            exact hag v (by simp [h0, h1])
      by_cases hag : ∀ v, v ∉ ([z0, z1] : List (CW k)) → z v = y v
      · rw [if_pos (hiff.2 hag), if_pos hag]
        simp
      · rw [if_neg (fun h' => hag (hiff.1 h')), if_neg hag]
    · have hy : y w = false := hzy ▸ h
      have hsz : sig w z = z := by rw [sig, if_neg (by simp [h])]
      have hsy : sig w y = y := by rw [sig, if_neg (by simp [hy])]
      rw [hsz, hsy]
      simp [h]
  · have hne : ∀ a b : Bits (CW k), a w = z w → b w = y w →
        ¬ ∀ v, v ∉ ([b0, b1] : List (CW k)) → a v = b v := by
      intro a b ha hb hag
      exact hzy (ha ▸ hb ▸ hag w hwb)
    have h1 : ¬ ∀ v, v ∉ ([b0, b1] : List (CW k)) → sig w z v = sig w y v :=
      hne _ _ (sig_w hw0 hw1 hwb0 hwb1 z) (sig_w hw0 hw1 hwb0 hwb1 y)
    have h2 : ¬ ∀ v, v ∉ ([b0, b1] : List (CW k)) → z v = y v := hne _ _ rfl rfl
    have h3 : ¬ ∀ v, v ∉ ([z0, z1] : List (CW k)) → z v = y v := fun hag => hzy (hag w hwz)
    rw [if_neg h1, if_neg h2, if_neg h3]
    simp

/-- **The Bell-pair implementation of the controlled `H ⊗ H`** (the leaf case of Appendix E.1,
where Eq. (E2) is used instead): with the Bell pair prepared, a leaf acts as `H ⊗ H` on the coins
controlled by its enable and leaves the pair unchanged. -/
theorem leaf_bell {w : CW k} (hw0 : w ≠ z0) (hw1 : w ≠ z1) (hwb0 : w ≠ b0) (hwb1 : w ≠ b1) :
    Circ.listOp (leaf w) * bellOp = bellOp * ctrlOp w HH := by
  rw [listOp_leaf hw0 hw1 hwb0 hwb1, Matrix.add_mul, Matrix.mul_assoc, Hb_mul_bellOp,
    Matrix.mul_assoc, HH_comm_bellOp.eq, ← Matrix.mul_assoc,
    (proj_comm_bellOp hwb0 hwb1 false).eq, (proj_comm_bellOp hwb0 hwb1 true).eq, Matrix.mul_assoc,
    ← Matrix.mul_add, ctrlOp]

lemma zflip_wires (w : CW k) (i : Fin k) : ∀ g ∈ zflip w i, ∀ v ∈ g.wires,
    v = z0 ∨ v = z1 ∨ v = t0 ∨ v = w ∨ v = ix i := by
  intro g hg v hv
  simp only [zflip, zeroTest, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv <;> tauto

/-- **The tree with the Bell pair**: with the pair prepared, the tree acts as the ideal tree and
leaves the pair unchanged. -/
theorem tree_bell : ∀ (h : ℕ) (hh : h ≤ k) {w : CW k}, Valid h w →
    Circ.listOp (tree h hh w) * bellOp = bellOp * ideal h hh w
  | 0, hh, w, hw => by
    rw [tree, ideal]
    exact leaf_bell hw.ne_z0 hw.ne_z1 hw.ne_b0 hw.ne_b1
  | h + 1, hh, w, hw => by
    have inter : ∀ {X1 X2 Y1 Y2 : Op (CW k)}, X1 * bellOp = bellOp * Y1 →
        X2 * bellOp = bellOp * Y2 → X1 * X2 * bellOp = bellOp * (Y1 * Y2) := by
      intro X1 X2 Y1 Y2 h1 h2
      rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
    set i : Fin k := ⟨h, Nat.lt_of_succ_le hh⟩ with hi_def
    have hF : Circ.listOp (zflip w i) * bellOp = bellOp * Circ.listOp (zflip w i) := by
      refine (classical_comm_bellOp (zflip_classical w i) fun g hg v hv => ?_).eq
      rcases zflip_wires w i g hg v hv with rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exact ⟨hw.ne_b0, hw.ne_b1⟩
      · simp
    have hT : (enab w i).op * bellOp = bellOp * (enab w i).op := by
      have := (classical_comm_bellOp (gs := [enab w i]) (by simp [enab, Circ.Classical])
        (by
          intro g hg v hv
          simp only [List.mem_singleton] at hg
          subst hg
          simp only [enab, Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨hw.ne_b0, hw.ne_b1⟩
          · simp
          · simp)).eq
      simpa [Circ.listOp] using this
    have h1 := tree_bell h (Nat.le_of_succ_le hh) (hw.mono (Nat.le_succ h))
    have h2 := tree_bell h (Nat.le_of_succ_le hh) (valid_sk i)
    have e : Circ.listOp (tree (h + 1) hh w) = Circ.listOp (zflip w i) * (enab w i).op *
        Circ.listOp (tree h (Nat.le_of_succ_le hh) (sk i)) * (enab w i).op *
        Circ.listOp (zflip w i) * Circ.listOp (tree h (Nat.le_of_succ_le hh) w) := by
      simp only [tree, Circ.listOp_append, Circ.listOp, Matrix.one_mul, Matrix.mul_assoc]
      rfl
    rw [e, ideal]
    exact inter (inter (inter (inter (inter hF hT) h2) hT) hF) h1

/-! ### The preparation -/

/-- A matrix whose columns on the range of an injective basis embedding stay in that range
factors through the embedding. -/
lemma bembH_mul_apply {α β γ : Type*} [Fintype α] [DecidableEq α] (g : β → α)
    (N : Matrix α γ ℂ) (x : β) (c : γ) : ((bemb g)ᴴ * N) x c = N (g x) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (g x)]
  · simp
  · intro a _ ha
    simp [Matrix.conjTranspose_apply, bemb_apply, ha]
  · simp

lemma mul_bemb_eq_of_support {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {M : Matrix α α ℂ} {g : β → α} (hg : Function.Injective g)
    (h : ∀ z x, (M * bemb g) z x ≠ 0 → ∃ x', z = g x') :
    M * bemb g = bemb g * ((bemb g)ᴴ * M * bemb g) := by
  ext z x
  rw [bemb_mul_apply]
  by_cases hz : ∃ x', z = g x'
  · obtain ⟨x', rfl⟩ := hz
    rw [Finset.sum_eq_single x']
    · rw [if_pos rfl, Matrix.mul_assoc, bembH_mul_apply]
    · intro b _ hb
      rw [if_neg (fun e => hb (hg e).symm)]
    · simp
  · rw [Finset.sum_eq_zero (fun b _ => if_neg (fun e => hz ⟨b, e⟩))]
    by_contra hne
    exact hz (h z x hne)

/-- The clean embedding of the index and coins. -/
noncomputable abbrev Ec (k : ℕ) := cleanEmb (Pers k) (Tmp k)

/-- The basis state with persistent value `x`, clean temporaries and the top enable set. -/
def yx (x : Bits (Pers k)) : Bits (CW k) :=
  Function.update (Sum.elim x fun _ => false) eT true

@[simp] lemma yx_b0 (x : Bits (Pers k)) : yx x b0 = false := by simp [yx]

@[simp] lemma yx_b1 (x : Bits (Pers k)) : yx x b1 = false := by simp [yx]

@[simp] lemma yx_eT (x : Bits (Pers k)) : yx x eT = true := by simp [yx]

@[simp] lemma yx_inl (x : Bits (Pers k)) (p : Pers k) : yx x (Sum.inl p) = x p := by simp [yx]

lemma yx_clean (x : Bits (Pers k)) : Clean k (yx x) := by
  refine ⟨by simp [yx], fun i _ => by simp [yx]⟩

lemma listOp_prep_mul_Ec :
    Circ.listOp (prep k) * Ec k = bemb (xFun (eT : CW k)) * (Circ.proj (b0 : CW k) false *
      (Circ.proj (b1 : CW k) false * (ideal k le_rfl (eT : CW k) *
        bemb (fun x : Bits (Pers k) => (yx x : Bits (CW k)))))) := by
  have hX : (Gate.x (eT : CW k)).op = bemb (xFun eT) := by
    rw [Gate.op_eq_mono _ rfl]
    rfl
  have hXE : (Gate.x (eT : CW k)).op * Ec k =
      bemb (fun x : Bits (Pers k) => (yx x : Bits (CW k))) := by
    rw [hX]
    simp only [Ec, cleanEmb]
    rw [bemb_mul_bemb]
    rfl
  have hPE : Circ.proj b0 false * (Circ.proj b1 false * bemb (fun x : Bits (Pers k) => (yx x : Bits (CW k)))) =
      bemb (fun x : Bits (Pers k) => (yx x : Bits (CW k))) := by
    ext z x
    rw [proj_mul_entry, proj_mul_entry, bemb_apply]
    by_cases hz : z = yx x
    · rw [hz]
      simp
    · simp [hz]
  have e : Circ.listOp (prep k) = (Gate.x eT).op * Circ.listOp bellPrep.reverse *
      Circ.listOp (tree k le_rfl eT) * Circ.listOp bellPrep * (Gate.x eT).op := by
    simp only [prep, Circ.listOp_append, Circ.listOp, Matrix.one_mul, Matrix.mul_assoc]
  have hbell : Circ.listOp bellPrep * bemb (fun x : Bits (Pers k) => (yx x : Bits (CW k))) =
      bellOp * bemb (fun x : Bits (Pers k) => (yx x : Bits (CW k))) := by
    rw [bellOp, Matrix.mul_assoc, Matrix.mul_assoc, hPE]
  rw [e]
  simp only [Matrix.mul_assoc]
  rw [hXE, hbell, ← Matrix.mul_assoc (Circ.listOp (tree k le_rfl eT)),
    tree_bell k le_rfl valid_eT, bellOp]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Circ.listOp bellPrep.reverse), bellPrep_reverse_mul, Matrix.one_mul, hX]

lemma Ec_eq (k : ℕ) : Ec k = bemb (fun x : Bits (Pers k) => (Sum.elim x fun _ => false : Bits (CW k))) :=
  rfl

lemma elim_injective : Function.Injective
    (fun x : Bits (Pers k) => (Sum.elim x fun _ => false : Bits (CW k))) := by
  intro x x' h
  funext p
  exact congrFun h (Sum.inl p)

lemma yx_injective : Function.Injective (yx (k := k)) := by
  intro x x' h
  funext p
  have := congrFun h (Sum.inl p)
  simpa using this

lemma prep_entry (z : Bits (CW k)) (x : Bits (Pers k)) :
    (Circ.listOp (prep k) * Ec k) z x =
      (if xFun eT z b0 = false then 1 else 0) * ((if xFun eT z b1 = false then 1 else 0) *
        ideal k le_rfl eT (xFun eT z) (yx x)) := by
  rw [listOp_prep_mul_Ec, bemb_mul_entry_of_inv (xFun_involutive eT) (xFun_involutive eT),
    proj_mul_entry, proj_mul_entry, mul_bemb_apply]

/-- The logical operator of the preparation on the index and coins. -/
noncomputable def Rlog (k : ℕ) : Op (Pers k) := (Ec k)ᴴ * Circ.listOp (prep k) * Ec k

/-- **Exact restoration of the temporaries**: for arbitrary inputs on the index and coins, the
preparation returns the enable stack, the top enable, the zero test and the Bell pair to zero. -/
theorem prep_mul_Ec : Circ.listOp (prep k) * Ec k = Ec k * Rlog k := by
  rw [Rlog, Ec_eq]
  refine mul_bemb_eq_of_support elim_injective fun z x hz => ⟨z ∘ Sum.inl, ?_⟩
  rw [← Ec_eq, prep_entry] at hz
  have hI : ideal k le_rfl eT (xFun eT z) (yx x) ≠ 0 := by
    intro h0
    apply hz
    rw [h0, mul_zero, mul_zero]
  have hsup := ideal_supp k le_rfl valid_eT (yx_clean x) hI
  funext v
  rcases v with p | t
  · rfl
  · have h := hsup (Sum.inr t) (by simp [Low])
    show z (Sum.inr t) = false
    by_cases ht : (Sum.inr t : CW k) = eT
    · rw [ht] at h ⊢
      simpa [xFun] using h
    · simpa [xFun, Function.update_of_ne ht, yx, ht] using h

/-- **The two-coin preparation is a circuit** implementing `Rlog` with clean temporaries on
arbitrary persistent inputs (Eq. (38) with a single record). -/
theorem prep_implements : Implements (Circ.ofList (prep k)) (Ec k) (Rlog k) :=
  implements_of_recs (Circ.recs_ofList _) prep_mul_Ec

lemma Rlog_apply (x' x : Bits (Pers k)) : Rlog k x' x = ideal k le_rfl eT (yx x') (yx x) := by
  rw [Rlog, Matrix.mul_assoc, Ec_eq, bembH_mul_apply, ← Ec_eq, prep_entry]
  have : xFun eT (Sum.elim x' fun _ => false : Bits (CW k)) = yx x' := rfl
  rw [this]
  simp

/-- The bits of a pair index and two coins. -/
def enc (J : ℕ) (c : Bool × Bool) : Bits (Pers k) :=
  Sum.elim (fun i => J.testBit i.val) fun j => if j = 0 then c.1 else c.2

lemma yx_eq_emb_iff (x : Bits (Pers k)) (J : ℕ) (c : Bool × Bool) :
    yx x = emb k J c (yx (fun _ => false)) ↔ x = enc J c := by
  constructor
  · intro h
    funext p
    rcases p with i | j
    · have := congrFun h (ix i)
      simpa [enc, i.isLt] using this
    · have := congrFun h (Sum.inl (Sum.inr j))
      fin_cases j
      · simpa [enc] using this
      · simpa [enc] using this
  · rintro rfl
    funext v
    rcases v with (i | j) | t
    · simp [enc, i.isLt]
    · fin_cases j <;> simp [enc]
    · simp [yx]

/-- **The column of the preparation at zero** (Eq. (267)): each pair index `J < 2^k` with coins
`c ≠ 00` has amplitude `2^{−J−1}`, and the all-zero string has amplitude `2^{−2^k}`. -/
theorem Rlog_col (x : Bits (Pers k)) :
    Rlog k x (fun _ => false) =
      (∑ J ∈ Finset.range (2 ^ k), ∑ c : Bool × Bool,
        if (c.1 || c.2) = true ∧ x = enc J c then (2⁻¹ : ℂ) ^ (J + 1) else 0) +
      if x = (fun _ => false) then (2⁻¹ : ℂ) ^ (2 ^ k) else 0 := by
  have hlow : ∀ v, Low k v → yx (fun _ => false : Bits (Pers k)) v = false := by
    intro v hv
    rcases v with p | t
    · simp
    · simp [Low] at hv
  rw [Rlog_apply, ideal_on k le_rfl valid_eT (yx_clean _) (yx_eT _) hlow, colAmp]
  simp only [yx_eq_emb_iff, yx_injective.eq_iff]

/-- **A disabled tree is the identity** with the Bell pair prepared: with the top enable at zero,
the tree acts trivially on arbitrary index and coin inputs. -/
theorem tree_disabled :
    Circ.listOp (tree k le_rfl eT) * bellOp * Ec k = bellOp * Ec k := by
  rw [tree_bell k le_rfl valid_eT, Matrix.mul_assoc]
  congr 1
  ext z x
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.elim x fun _ => false)]
  · rw [Ec_eq, bemb_apply, if_pos rfl, mul_one,
      ideal_off k le_rfl valid_eT ⟨rfl, fun _ _ => rfl⟩ rfl, bemb_apply]
  · intro b _ hb
    rw [Ec_eq, bemb_apply, if_neg hb, mul_zero]
  · simp

/-! ### Resources -/

lemma leaf_elem {w : CW k} (hw0 : w ≠ z0) (hw1 : w ≠ z1) (hwb0 : w ≠ b0) (hwb1 : w ≠ b1) :
    ∀ g ∈ leaf w, g.Elem := by
  simp [leaf, cswaps, cswap, Circ.hLayer, Gate.Elem, hw0, hw1, hwb0, hwb1]

lemma zflip_elem {w : CW k} {i : Fin k} (hwt : w ≠ t0) (hwi : w ≠ ix i) :
    ∀ g ∈ zflip w i, g.Elem := by
  simp [zflip, zeroTest, Gate.Elem, hwt, hwi]

lemma tree_elem : ∀ (h : ℕ) (hh : h ≤ k) {w : CW k}, Valid h w → ∀ g ∈ tree h hh w, g.Elem
  | 0, hh, w, hw => by
    rw [tree]
    exact leaf_elem hw.ne_z0 hw.ne_z1 hw.ne_b0 hw.ne_b1
  | h + 1, hh, w, hw => by
    have hws : w ≠ sk ⟨h, Nat.lt_of_succ_le hh⟩ := hw.ne_sk (by simp)
    have hwi := hw.ne_ix ⟨h, Nat.lt_of_succ_le hh⟩
    have he : (enab w ⟨h, Nat.lt_of_succ_le hh⟩).Elem := by
      simp [enab, Gate.Elem, hwi, hws]
    intro g hg
    simp only [tree, List.mem_append, List.mem_singleton] at hg
    rcases hg with ((((hg | hg) | rfl) | hg) | rfl) | hg
    · exact tree_elem h _ (hw.mono (Nat.le_succ h)) g hg
    · exact zflip_elem hw.ne_t0 hwi g hg
    · exact he
    · exact tree_elem h _ (valid_sk _) g hg
    · exact he
    · exact zflip_elem hw.ne_t0 hwi g hg

lemma prep_elem : (Circ.ofList (prep k)).Elem := by
  apply Circ.elem_ofList
  intro g hg
  simp only [prep, bellPrep, List.mem_append, List.mem_cons, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | (hg | rfl | rfl) | rfl
  · trivial
  · trivial
  · simp [Gate.Elem]
  · exact tree_elem k le_rfl valid_eT g hg
  · simp [Gate.Elem]
  · trivial
  · trivial

lemma length_leaf (w : CW k) : (leaf w).length = 14 := by
  simp [leaf, cswaps, cswap, Circ.hLayer]

lemma length_zflip (w : CW k) (i : Fin k) : (zflip w i).length = 11 := by
  simp [zflip, zeroTest]

lemma length_tree : ∀ (h : ℕ) (hh : h ≤ k) (w : CW k), (tree h hh w).length + 24 = 38 * 2 ^ h
  | 0, hh, w => by rw [tree, length_leaf]; norm_num
  | h + 1, hh, w => by
    have h1 := length_tree h (Nat.le_of_succ_le hh) w
    have h2 := length_tree h (Nat.le_of_succ_le hh) (sk ⟨h, Nat.lt_of_succ_le hh⟩)
    simp only [tree, List.length_append, List.length_singleton, length_zflip, pow_succ]
    omega

lemma tof_leaf (w : CW k) : ((leaf w).map Gate.tof).sum = 4 := by
  simp [leaf, cswaps, cswap, Circ.hLayer, Gate.tof]

lemma tof_zflip (w : CW k) (i : Fin k) : ((zflip w i).map Gate.tof).sum = 3 := by
  simp [zflip, zeroTest, Gate.tof]

lemma tof_tree : ∀ (h : ℕ) (hh : h ≤ k) (w : CW k),
    ((tree h hh w).map Gate.tof).sum + 8 = 12 * 2 ^ h
  | 0, hh, w => by rw [tree, tof_leaf]; norm_num
  | h + 1, hh, w => by
    have h1 := tof_tree h (Nat.le_of_succ_le hh) w
    have h2 := tof_tree h (Nat.le_of_succ_le hh) (sk ⟨h, Nat.lt_of_succ_le hh⟩)
    simp only [tree, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      tof_zflip, enab, Gate.tof, pow_succ]
    omega

/-- **Gate count of the preparation**: `38·2^k − 18 = 19P − 18` operations for `P = 2^{k+1}`. -/
theorem opCount_prep : (Circ.ofList (prep k)).opCount + 18 = 38 * 2 ^ k := by
  rw [Circ.opCount_ofList]
  have := length_tree k le_rfl (eT : CW k)
  simp only [prep, bellPrep, List.length_append, List.length_cons, List.length_nil,
    List.length_reverse]
  omega

/-- **Toffoli count of the preparation**: `12·2^k − 8 = 6P − 8`. -/
theorem tofCount_prep : (Circ.ofList (prep k)).tofCount + 8 = 12 * 2 ^ k := by
  rw [Circ.tofCount_ofList]
  have := tof_tree k le_rfl (eT : CW k)
  simp only [prep, bellPrep, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_reverse, List.sum_reverse, Gate.tof]
  omega

/-- **Width of the preparation**: `2k + 6 = 2 log₂ P + 4` qubits. -/
theorem card_CW : Fintype.card (CW k) = 2 * k + 6 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring

end Coins

end Graded
