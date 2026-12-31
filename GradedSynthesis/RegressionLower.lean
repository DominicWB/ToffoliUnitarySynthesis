import GradedSynthesis.Lower.GoodInput

/-!
# Regression cases for discards in the lower-bound model

The data output channel of an adaptive circuit (`AdaptiveCircuit.Approximates`, Section 10) has as
Kraus operators the refined branches `AdaptiveCircuit.branch i v`: one per complete record `i` and
per value `v` of the wires other than the data, measured in the computational basis before they
are discarded.

* **A discard entangled with a kept qubit** (`entAC`): one data qubit (`N = 2`) and one temporary;
  a CNOT from the data qubit into the temporary, after which the temporary is discarded. Its
  single record is the CNOT (`entAC_recs`), and its refined branches are `|v⟩⟨v|` for the value
  `v` of the temporary (`entAC_branch`): the model treats the discard as the partial trace over
  the temporary, so the data output channel is the complete dephasing of the data qubit
  (`entAC_channel`). On the input `|+⟩` each branch has squared norm `1/2` and squared overlap
  `1/4` with the ideal output, so the circuit approximates the identity to no diamond error below
  `1` (`entAC_not_approx`, through `Lower.exists_good_branch_input`), although it returns every
  basis input unchanged.
* **The same circuit with the temporary uncomputed** (`cleanAC`, the CNOT applied twice): the only
  nonzero refined branch is the binary embedding of `ℂ²`, at the clean value of the temporary
  (`cleanAC_branch`), and the circuit approximates the identity with diamond error `0`
  (`cleanAC_approx`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace Graded

namespace Regression

open Lower

section Discard

/-- The wires of the example: data qubit `(Sum.inl (Sum.inl 0))`, no persistent work, one
temporary `(Sum.inr 0)`. -/
abbrev DiscW : Type := (Fin 1 ⊕ Empty) ⊕ Fin 1

/-- **A discard entangled with the output**: one data qubit (`N = 2`) and one temporary; a CNOT
from the data qubit into the temporary entangles them, and the temporary is discarded at the end.
On every basis input the data qubit returns its input value. -/
abbrev entAC : AdaptiveCircuit 2 where
  n := 1
  A := Empty
  T := Fin 1
  circ := Circ.gate (Gate.cnot (Sum.inl (Sum.inl 0)) (Sum.inr 0)) Circ.stop
  dim_le := by norm_num

/-- One record: the CNOT. -/
lemma entAC_recs :
    entAC.circ.recs = [1 * (Gate.cnot (Sum.inl (Sum.inl 0)) (Sum.inr 0) : Gate DiscW).op] := rfl

/-- The bit of an index of `ℂ²` on the data qubit. -/
def dBit (j : Fin 2) : Bool := Nat.testBit j 0

/-- The input state of the index `j`: its bit on the data qubit, the temporary clean. -/
def sIn (j : Fin 2) : Bits DiscW :=
  Sum.elim (Sum.elim (fun _ => dBit j) Empty.elim) (fun _ => false)

/-- The state after the CNOT: the bit of `j` on both qubits. -/
def sOut (j : Fin 2) : Bits DiscW :=
  Sum.elim (Sum.elim (fun _ => dBit j) Empty.elim) (fun _ => dBit j)

/-- The input embedding of the example: the bit of the index on the data qubit, the temporary
clean. -/
lemma inEmb_entAC (z : Bits DiscW) (j : Fin 2) :
    entAC.inEmb z j = if z = sIn j then 1 else 0 := by
  rw [AdaptiveCircuit.inEmb, cleanEmb, dataEmb, bemb_mul_bemb, bemb_apply]
  congr 1
  apply propext
  constructor <;> rintro rfl <;> funext w <;> rcases w with (i | e) | t
  all_goals first | exact e.elim | simp [sIn, binEnc, dBit, Fin.fin_one_eq_zero]

/-- **The refined branches of the example**: for the value `v` of the discarded temporary, the
branch maps the index `j` to the data value `x` exactly when `x` and `v` both equal the bit of
`j`: the branch of `v` is `|v⟩⟨v|` in the computational basis. -/
theorem entAC_branch (i : Fin entAC.circ.recs.length) (v : Bits (entAC.A ⊕ entAC.T))
    (x : Bits (Fin entAC.n)) (j : Fin 2) :
    entAC.branch i v x j = if x 0 = dBit j ∧ v (Sum.inr 0) = dBit j then 1 else 0 := by
  have hi : entAC.circ.recs.get i =
      1 * (Gate.cnot (Sum.inl (Sum.inl 0)) (Sum.inr 0) : Gate DiscW).op := by
    have hlen : entAC.circ.recs.length = 1 := rfl
    have h1 : i.val = 0 := by have := i.2; omega
    have : i = ⟨0, by rw [hlen]; norm_num⟩ := Fin.ext h1
    subst this
    rfl
  have hE : entAC.inEmb = bemb sIn := by
    ext z j
    rw [inEmb_entAC, bemb_apply]
  have hc : cnotFun (Sum.inl (Sum.inl 0) : DiscW) (Sum.inr 0) ∘ sIn = sOut := by
    funext j w
    rcases w with (k | e) | t
    · simp [cnotFun, sIn, sOut]
    · exact e.elim
    · rw [Fin.fin_one_eq_zero t]
      simp [cnotFun, sIn, sOut]
  have hj : (entAC.joinBits x v = sOut j) ↔ (x 0 = dBit j ∧ v (Sum.inr 0) = dBit j) := by
    constructor
    · intro h
      exact ⟨congrFun h (Sum.inl (Sum.inl 0)), congrFun h (Sum.inr 0)⟩
    · rintro ⟨h1, h2⟩
      funext w
      rcases w with (k | e) | t
      · rw [Fin.fin_one_eq_zero k]; exact h1
      · exact e.elim
      · rw [Fin.fin_one_eq_zero t]; exact h2
  rw [AdaptiveCircuit.branch, Matrix.of_apply, hi, Matrix.one_mul, hE, mul_bemb_apply,
    Gate.op_eq_mono _ rfl, mono_apply]
  simp only [Gate.fn, Gate.ph]
  rw [show cnotFun (Sum.inl (Sum.inl 0) : DiscW) (Sum.inr 0) (sIn j) = sOut j from congrFun hc j]
  by_cases h : x 0 = dBit j ∧ v (Sum.inr 0) = dBit j
  · rw [if_pos (hj.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hj.1 h')), if_neg h]

/-- A sum over the basis of one qubit. -/
lemma sum_bits1 {M : Type*} [AddCommMonoid M] (f : Bits (Fin 1) → M) :
    ∑ x, f x = f (fun _ => true) + f (fun _ => false) := by
  rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm (fun b => f (fun _ => b)) f
    (fun b => by congr 1)]
  rw [Fintype.sum_bool]

/-- `1/√2`. -/
noncomputable def cInv : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma normSq_cInv : ‖cInv‖ ^ 2 = 1 / 2 := by
  rw [cInv, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma star_cInv_mul : star cInv * cInv = 1 / 2 := by
  rw [cInv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
    Real.sq_sqrt (by norm_num)]
  push_cast
  norm_num

lemma conj_cInv_mul : (starRingEnd ℂ) cInv * cInv = 2⁻¹ := by
  rw [← Complex.star_def, star_cInv_mul]
  norm_num

/-- The input `|+⟩` on the data with a one-dimensional reference. -/
noncomputable def uPlus : Fin 2 × Fin 1 → ℂ := fun _ => cInv

lemma nsq_uPlus : nsq uPlus = 1 := by
  simp only [nsq, uPlus, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    normSq_cInv, nsmul_eq_mul]
  norm_num

/-- The output of a branch on `|+⟩`: amplitude `1/√2` on the data value `v` of the temporary. -/
lemma branch_uPlus (i : Fin entAC.circ.recs.length) (v : Bits (entAC.A ⊕ entAC.T))
    (x : Bits (Fin 1)) (r : Fin 1) :
    ((entAC.branch i v ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ uPlus) (x, r) =
      if x 0 = v (Sum.inr 0) then cInv else 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
    kroneckerMap_apply, entAC_branch, uPlus, Fin.fin_one_eq_zero r, Matrix.one_apply_eq, mul_one]
  have h0 : dBit 0 = false := rfl
  have h1 : dBit 1 = true := rfl
  rw [h0, h1]
  cases x 0 <;> cases v (Sum.inr 0) <;> simp

/-- The ideal output on `|+⟩`: amplitude `1/√2` on both data values. -/
lemma ideal_uPlus (x : Bits (Fin 1)) (r : Fin 1) :
    ((entAC.ideal 1 ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ uPlus) (x, r) = cInv := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
    kroneckerMap_apply, AdaptiveCircuit.ideal, Matrix.mul_one, bemb_apply, uPlus,
    Fin.fin_one_eq_zero r, Matrix.one_apply_eq, mul_one]
  have e0 : binEnc entAC.n ((0 : Fin 2) : ℕ) = fun _ => false := by
    funext k; simp [binEnc]
  have e1 : binEnc entAC.n ((1 : Fin 2) : ℕ) = fun _ => true := by
    funext k; rw [Fin.fin_one_eq_zero k]; simp [binEnc]
  rw [e0, e1]
  have hne : (fun _ : Fin 1 => true) ≠ fun _ => false := fun h => by
    simpa using congrFun h 0
  have hx : x = fun _ => x 0 := by funext k; rw [Fin.fin_one_eq_zero k]
  rcases Bool.eq_false_or_eq_true (x 0) with h | h <;> rw [hx, h] <;> simp [hne, hne.symm]

/-- **The model's treatment of the entangled discard.** The refined branches are the Kraus
operators `|v⟩⟨v|` of the partial trace over the temporary, so the data output channel dephases
the data qubit: on `|+⟩` every branch keeps squared norm `1/2` and squared overlap `1/4` with the
ideal output. Hence the circuit does not approximate the identity to any diamond error below `1`,
although it returns every basis input unchanged (`exists_good_branch_input`). -/
theorem entAC_not_approx {ε : ℝ} (hε : ε < 1) : ¬ entAC.Approximates 1 ε := by
  intro h
  obtain ⟨i, v, -, hle⟩ := exists_good_branch_input entAC (one_mem _) h uPlus nsq_uPlus
  have hn : nsq ((entAC.branch i v ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ uPlus) = 1 / 2 := by
    rw [nsq, Fintype.sum_prod_type, sum_bits1]
    simp only [Fin.sum_univ_one]
    rw [branch_uPlus, branch_uPlus]
    rcases Bool.eq_false_or_eq_true (v (Sum.inr 0)) with hv | hv <;> rw [hv] <;>
      simp [normSq_cInv]
  have hip : ip ((entAC.ideal 1 ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ uPlus)
      ((entAC.branch i v ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ uPlus) = 1 / 2 := by
    rw [ip, Fintype.sum_prod_type, sum_bits1]
    simp only [Fin.sum_univ_one]
    rw [branch_uPlus, branch_uPlus, ideal_uPlus, ideal_uPlus]
    rcases Bool.eq_false_or_eq_true (v (Sum.inr 0)) with hv | hv <;> rw [hv] <;>
      simp [conj_cInv_mul]
  rw [hn, hip] at hle
  have : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [this] at hle
  linarith

/-- A sum over the values of the discarded wires (the temporary alone). -/
lemma sum_disc {M : Type*} [AddCommMonoid M] (f : Bits (Empty ⊕ Fin 1) → M) :
    ∑ v, f v = f (Sum.elim Empty.elim fun _ => true) + f (Sum.elim Empty.elim fun _ => false) := by
  let e : Bool ≃ Bits (Empty ⊕ Fin 1) :=
    { toFun := fun b => Sum.elim Empty.elim fun _ => b
      invFun := fun v => v (Sum.inr 0)
      left_inv := fun b => rfl
      right_inv := fun v => by
        funext w
        rcases w with e | t
        · exact e.elim
        · rw [Fin.fin_one_eq_zero t]; rfl }
  rw [← Fintype.sum_equiv e (fun b => f (e b)) f (fun _ => rfl), Fintype.sum_bool]
  rfl

lemma sum_recs_entAC {M : Type*} [AddCommMonoid M] (f : Fin entAC.circ.recs.length → M) :
    ∑ i, f i = f ⟨0, Nat.one_pos⟩ := by
  refine Finset.sum_eq_single _ (fun i _ hi => absurd (Fin.ext ?_) hi) (by simp)
  have : i.val < 1 := i.2
  simp only
  omega

/-- The index of `ℂ²` written on the data qubit `x`. -/
def jOf (x : Bits (Fin 1)) : Fin 2 := if x 0 then 1 else 0

/-- **The data output channel of the example is complete dephasing**: the sum of `K X Kᴴ` over
the refined branches keeps the diagonal of the input in the computational basis and erases its
coherences, which is the partial trace over the temporary of the state after the CNOT. -/
theorem entAC_channel (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i, ∑ v, entAC.branch i v * X * (entAC.branch i v)ᴴ =
      Matrix.of fun x y => if x = y then X (jOf x) (jOf x) else 0 := by
  ext x y
  rw [sum_recs_entAC, sum_disc, Matrix.add_apply, Matrix.of_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, entAC_branch]
  have h0 : dBit 0 = false := rfl
  have h1 : dBit 1 = true := rfl
  rw [h0, h1]
  have hx : x = fun _ => x 0 := by funext k; rw [Fin.fin_one_eq_zero k]
  have hy : y = fun _ => y 0 := by funext k; rw [Fin.fin_one_eq_zero k]
  have hne : (fun _ : Fin 1 => true) ≠ fun _ => false := fun h => by
    simpa using congrFun h 0
  rcases Bool.eq_false_or_eq_true (x 0) with h | h <;>
    rcases Bool.eq_false_or_eq_true (y 0) with h' | h' <;>
    rw [hx, hy, h, h'] <;> simp [hne, hne.symm, jOf]

/-! #### The same circuit with the temporary uncomputed -/

/-- The CNOT applied twice: the temporary returns clean before it is discarded. -/
abbrev cleanAC : AdaptiveCircuit 2 where
  n := 1
  A := Empty
  T := Fin 1
  circ := Circ.gate (Gate.cnot (Sum.inl (Sum.inl 0)) (Sum.inr 0))
    (Circ.gate (Gate.cnot (Sum.inl (Sum.inl 0)) (Sum.inr 0)) Circ.stop)
  dim_le := by norm_num

/-- Its refined branches: the binary embedding of `ℂ²` when the temporary is clean, zero
otherwise. -/
theorem cleanAC_branch (i : Fin cleanAC.circ.recs.length) (v : Bits (cleanAC.A ⊕ cleanAC.T)) :
    cleanAC.branch i v = if v (Sum.inr 0) = false then Lower.Jn 1 2 else 0 := by
  have hR : cleanAC.circ.recs.get i = 1 := by
    have hlen : cleanAC.circ.recs.length = 1 := rfl
    have h1 : i.val = 0 := by have := i.2; omega
    have : i = ⟨0, by rw [hlen]; norm_num⟩ := Fin.ext h1
    subst this
    show 1 * (Gate.cnot (Sum.inl (Sum.inl 0)) (Sum.inr 0) : Gate DiscW).op *
      (Gate.cnot (Sum.inl (Sum.inl 0)) (Sum.inr 0) : Gate DiscW).op = 1
    rw [Matrix.one_mul, Gate.op_eq_mono _ rfl, mono_mul_mono]
    simp only [Gate.fn, Gate.ph, mul_one]
    have hc : cnotFun (Sum.inl (Sum.inl 0) : DiscW) (Sum.inr 0) ∘
        cnotFun (Sum.inl (Sum.inl 0) : DiscW) (Sum.inr 0) = id := by
      funext z w
      simp only [Function.comp_apply, cnotFun, id]
      by_cases hw : w = Sum.inr 0
      · subst hw
        simp
      · simp [Function.update_of_ne hw]
    rw [hc, mono_id_one]
  have hE : cleanAC.inEmb = bemb sIn := by
    ext z j
    rw [bemb_apply]
    exact inEmb_entAC z j
  ext x j
  rw [AdaptiveCircuit.branch, Matrix.of_apply, hR, Matrix.one_mul, hE, bemb_apply]
  have hj : (cleanAC.joinBits x v = sIn j) ↔ (x 0 = dBit j ∧ v (Sum.inr 0) = false) := by
    constructor
    · intro h
      exact ⟨congrFun h (Sum.inl (Sum.inl 0)), congrFun h (Sum.inr 0)⟩
    · rintro ⟨h1, h2⟩
      funext w
      rcases w with (k | e) | t
      · rw [Fin.fin_one_eq_zero k]; exact h1
      · exact e.elim
      · rw [Fin.fin_one_eq_zero t]; exact h2
  have hJ : Lower.Jn 1 2 x j = if x 0 = dBit j then 1 else 0 := by
    rw [Lower.Jn, bemb_apply]
    congr 1
    apply propext
    constructor
    · intro h; rw [h]; rfl
    · intro h; funext k; rw [Fin.fin_one_eq_zero k, h]; rfl
  by_cases hv : v (Sum.inr 0) = false
  · rw [if_pos hv, hJ]
    by_cases hx : x 0 = dBit j
    · rw [if_pos (hj.2 ⟨hx, hv⟩), if_pos hx]
    · rw [if_neg (fun h => hx (hj.1 h).1), if_neg hx]
  · rw [if_neg hv, if_neg (fun h => hv (hj.1 h).2), Matrix.zero_apply]

/-- **Discarding a clean temporary loses nothing**: the circuit approximates the identity with
diamond error `0`. -/
theorem cleanAC_approx : cleanAC.Approximates 1 0 := by
  intro k X _
  have hs : (∑ i, ∑ v, (cleanAC.branch i v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
      (cleanAC.branch i v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ) =
      (cleanAC.ideal 1 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
        (cleanAC.ideal 1 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ := by
    have hl : cleanAC.circ.recs.length = 1 := rfl
    rw [Finset.sum_eq_single (⟨0, by rw [hl]; norm_num⟩ : Fin cleanAC.circ.recs.length)
      (fun i _ hi => absurd (Fin.ext (by have := i.2; simp only; omega)) hi) (by simp),
      sum_disc, cleanAC_branch, cleanAC_branch]
    simp only [Sum.elim_inr, if_true, Bool.true_eq_false, if_false, zero_kronecker,
      Matrix.zero_mul, zero_add, AdaptiveCircuit.ideal, Matrix.mul_one]
    rfl
  rw [hs, sub_self]
  intro Z _
  simp

end Discard

end Regression

end Graded
