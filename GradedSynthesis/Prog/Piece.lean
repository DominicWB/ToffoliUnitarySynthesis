import GradedSynthesis.Prog.Timestamp
import GradedSynthesis.Analysis.Amplifier
import GradedSynthesis.Analysis.Dilation
import GradedSynthesis.Semantics.Hadamard

/-!
# Three calls for one colour (Lemma 2.2)

`Λ` is the four-branch average of `I, I, iQ, X_f` (two branch qubits in uniform superposition,
`X_f` flips a separate clean flag). If `Jᴴ Q J = 2Y` with `Y` Hermitian then the clean block of
`Λ` is `F = (I + iY)/2`, and the cubic word `-Λ R Λᴴ R Λ` has clean block
`3F - 4FFᴴF = (I + iY)(I - Y²/2) = P(Y)`.
-/

open Matrix

namespace Graded

namespace Logical

variable {P : ℕ} {R : Type*} [Fintype R] [DecidableEq R]

/-! ### A general Hadamard sandwich -/

/-- The coin wires of `Fin P ⊕ R`. -/
def coinW (P : ℕ) (R : Type*) : List (Fin P ⊕ R) := (List.finRange P).map Sum.inl

lemma coinW_nodup : (coinW P R).Nodup := (List.nodup_finRange P).map Sum.inl_injective

lemma coinW_length : (coinW P R).length = P := by simp [coinW]

lemma not_mem_coinW_iff (v : Fin P ⊕ R) : v ∉ coinW P R ↔ ∃ q, v = .inr q := by
  rcases v with i | q <;> simp [coinW]

/-- Hadamards on all coins. -/
noncomputable def HcG (P : ℕ) (R : Type*) [Fintype R] [DecidableEq R] : Op (Fin P ⊕ R) :=
  Circ.listOp (Circ.hLayer (coinW P R))

lemma HcG_apply_zero_left (u : Bits R) (z : Bits (Fin P ⊕ R)) :
    HcG P R (zeroExt Sum.inr u) z = if z ∘ Sum.inr = u then invSqrt2 ^ P else 0 := by
  rw [HcG, Circ.listOp_hLayer_zero_left _ coinW_nodup]
  · rw [coinW_length]
    congr 1
    apply propext
    constructor
    · intro h; funext q
      have := h (.inr q) (by rw [not_mem_coinW_iff]; exact ⟨q, rfl⟩)
      rw [zeroExt_apply_image Sum.inr_injective] at this
      exact this.symm
    · intro h v hv
      rw [not_mem_coinW_iff] at hv
      obtain ⟨q, rfl⟩ := hv
      rw [zeroExt_apply_image Sum.inr_injective, ← h]; rfl
  · intro w hw
    simp only [coinW, List.mem_map] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨q, hq⟩; cases hq)

lemma HcG_apply_zero_right (v : Bits R) (w : Bits (Fin P ⊕ R)) :
    HcG P R w (zeroExt Sum.inr v) = if w ∘ Sum.inr = v then invSqrt2 ^ P else 0 := by
  rw [HcG, Circ.listOp_hLayer_zero_right _ coinW_nodup]
  · rw [coinW_length]
    congr 1
    apply propext
    constructor
    · intro h; funext q
      have := h (.inr q) (by rw [not_mem_coinW_iff]; exact ⟨q, rfl⟩)
      rw [zeroExt_apply_image Sum.inr_injective] at this
      exact this
    · intro h u hu
      rw [not_mem_coinW_iff] at hu
      obtain ⟨q, rfl⟩ := hu
      rw [zeroExt_apply_image Sum.inr_injective, ← h]; rfl
  · intro u hu
    simp only [coinW, List.mem_map] at hu
    obtain ⟨i, -, rfl⟩ := hu
    exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨q, hq⟩; cases hq)

/-- **The Hadamard sandwich** (general form). -/
theorem sandwichG (Ms : Bits (Fin P) → Op R) :
    (bemb (zeroExt (Sum.inr : R → Fin P ⊕ R)))ᴴ * (HcG P R * selectOp Ms * HcG P R) *
        bemb (zeroExt Sum.inr) = ((1 / 2 : ℂ) ^ P) • ∑ s, Ms s := by
  ext u v
  rw [compress_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul, HcG_apply_zero_left, HcG_apply_zero_right]
  rw [Finset.sum_comm, sum_bits_sum]
  simp_rw [sum_bits_sum]
  simp only [selectOp, Matrix.of_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  apply Finset.sum_congr rfl
  intro s _
  have hc : invSqrt2 ^ P * invSqrt2 ^ P = (1 / 2 : ℂ) ^ P := by
    rw [← mul_pow, invSqrt2_mul_self]
  linear_combination (Ms s u v) * hc

/-- A gate list acts unitarily. -/
lemma listOp_mem_unitaryGroup' {ι : Type*} [Fintype ι] [DecidableEq ι] (gs : List (Gate ι)) :
    Circ.listOp gs ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  induction gs with
  | nil => exact one_mem _
  | cons g gs ih => exact mul_mem ih g.op_mem_unitaryGroup

lemma HcG_mem_unitaryGroup : HcG P R ∈ Matrix.unitaryGroup (Bits (Fin P ⊕ R)) ℂ :=
  listOp_mem_unitaryGroup' _

/-! ### The four-branch average -/

variable {X : Type*} [Fintype X] [DecidableEq X] {K : Type*} [Fintype K] [DecidableEq K]

/-- Flip of the flag wire. -/
noncomputable def flagFlip : Op (Unit ⊕ X) := (Gate.x (Sum.inl () : Unit ⊕ X)).op

/-- The four branch operators: `I, I, iQ, X_f` (branch bit `0` selects `I`). -/
noncomputable def branchOps (Q : Op X) (b : Bits (Fin 2)) : Op (Unit ⊕ X) :=
  if b 0 = false then 1
  else if b 1 = false then Complex.I • liftOp Sum.inr Q
  else flagFlip

/-- The four-branch average `Λ`. -/
noncomputable def avgOp (Q : Op X) : Op (Fin 2 ⊕ (Unit ⊕ X)) :=
  HcG 2 (Unit ⊕ X) * selectOp (branchOps Q) * HcG 2 (Unit ⊕ X)

/-- The zero-flag embedding. -/
noncomputable def fEmb (X : Type*) [Fintype X] [DecidableEq X] :
    Matrix (Bits (Unit ⊕ X)) (Bits X) ℂ := bemb (zeroExt (Sum.inr : X → Unit ⊕ X))

/-- The zero-branch embedding. -/
noncomputable def bEmb (X : Type*) [Fintype X] [DecidableEq X] :
    Matrix (Bits (Fin 2 ⊕ (Unit ⊕ X))) (Bits (Unit ⊕ X)) ℂ :=
  bemb (zeroExt (Sum.inr : (Unit ⊕ X) → Fin 2 ⊕ (Unit ⊕ X)))

/-- The clean embedding of `Λ`: branches and flag zero, then `J`. -/
noncomputable def avgEmb (J : Matrix (Bits X) K ℂ) : Matrix (Bits (Fin 2 ⊕ (Unit ⊕ X))) K ℂ :=
  bEmb X * (fEmb X * J)

lemma sum_bits_two (f : Bits (Fin 2) → Op (Unit ⊕ X)) :
    ∑ b, f b = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  have e : (Finset.univ : Finset (Bits (Fin 2))) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h0 : b = ![b 0, b 1] := by funext i; fin_cases i <;> rfl
    rw [h0]
    cases b 0 <;> cases b 1 <;> simp
  rw [e]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  abel

lemma flagCompress_one : (fEmb X)ᴴ * (1 : Op (Unit ⊕ X)) * fEmb X = 1 := by
  rw [Matrix.mul_one]
  exact conjTranspose_bemb_mul_bemb (zeroExt_injective Sum.inr_injective)

lemma flagCompress_lift (Q : Op X) : (fEmb X)ᴴ * liftOp Sum.inr Q * fEmb X = Q := by
  unfold fEmb
  rw [Matrix.mul_assoc, liftOp_mul_bemb_zeroExt Sum.inr_injective, ← Matrix.mul_assoc,
    conjTranspose_bemb_mul_bemb (zeroExt_injective Sum.inr_injective), Matrix.one_mul]

lemma flagCompress_flip : (fEmb X)ᴴ * (flagFlip : Op (Unit ⊕ X)) * fEmb X = 0 := by
  ext u v
  unfold fEmb
  rw [compress_apply]
  simp only [flagFlip, Gate.op, Gate.fn, Gate.ph, xFun, mono_apply, Matrix.zero_apply]
  rw [if_neg]
  intro h
  have := congrFun h (Sum.inl ())
  rw [Function.update_self, zeroExt_apply_of_not_mem _ _ (by rintro ⟨q, hq⟩; cases hq),
    zeroExt_apply_of_not_mem _ _ (by rintro ⟨q, hq⟩; cases hq)] at this
  exact Bool.false_ne_true this

/-- The clean block of the four-branch average. -/
theorem avgOp_block (Q : Op X) (J : Matrix (Bits X) K ℂ) (hJ : Jᴴ * J = 1) :
    (avgEmb J)ᴴ * avgOp Q * avgEmb J = (1 / 2 : ℂ) • (1 + (Complex.I / 2) • (Jᴴ * Q * J)) := by
  have hs := sandwichG (P := 2) (R := Unit ⊕ X) (branchOps Q)
  rw [sum_bits_two] at hs
  simp only [branchOps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    if_true, Bool.true_eq_false, if_false] at hs
  have h1 : (avgEmb J)ᴴ * avgOp Q * avgEmb J =
      Jᴴ * ((fEmb X)ᴴ * ((bEmb X)ᴴ * avgOp Q * bEmb X) * fEmb X) * J := by
    simp only [avgEmb, conjTranspose_mul, Matrix.mul_assoc]
  rw [h1]
  unfold avgOp
  rw [show bEmb X = bemb (zeroExt (Sum.inr : (Unit ⊕ X) → Fin 2 ⊕ (Unit ⊕ X))) from rfl, hs]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  rw [flagCompress_lift, flagCompress_flip, flagCompress_one]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, hJ]
  module

/-- The cubic identity `3F - 4FFᴴF = (I + iY)(I - Y²/2)` for `F = (I + iY)/2`, `Y` Hermitian. -/
theorem cubic_identity {n : Type*} [Fintype n] [DecidableEq n] (Y : Matrix n n ℂ) (hY : Yᴴ = Y) :
    (3 : ℂ) • ((1 / 2 : ℂ) • (1 + Complex.I • Y)) -
        (4 : ℂ) • ((1 / 2 : ℂ) • (1 + Complex.I • Y) * ((1 / 2 : ℂ) • (1 + Complex.I • Y))ᴴ *
          ((1 / 2 : ℂ) • (1 + Complex.I • Y))) =
      (1 + Complex.I • Y) * (1 - (1 / 2 : ℂ) • (Y * Y)) := by
  set Z := Complex.I • Y with hZ
  have hstar : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have hZh : Zᴴ = -Z := by
    rw [hZ, conjTranspose_smul, hY, Complex.star_def, Complex.conj_I, neg_smul]
  have hZZ : Y * Y = -(Z * Z) := by
    rw [hZ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hF : ((1 / 2 : ℂ) • (1 + Z))ᴴ = (1 / 2 : ℂ) • (1 - Z) := by
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, hZh, hstar, sub_eq_add_neg]
  rw [hF, hZZ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, smul_add, smul_sub, smul_smul, smul_neg]
  module

lemma avgOp_mem_unitaryGroup (Q : Op X) (hQ : Q ∈ Matrix.unitaryGroup (Bits X) ℂ) :
    avgOp Q ∈ Matrix.unitaryGroup _ ℂ := by
  unfold avgOp
  refine mul_mem (mul_mem HcG_mem_unitaryGroup ?_) HcG_mem_unitaryGroup
  apply selectOp_mem_unitaryGroup'
  intro b
  unfold branchOps
  split_ifs
  · exact one_mem _
  · have hL : liftOp (Sum.inr : X → Unit ⊕ X) Q ∈ Matrix.unitaryGroup _ ℂ :=
      liftOp_mem_unitaryGroup Sum.inr_injective hQ
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← star_eq_conjTranspose,
      (Matrix.mem_unitaryGroup_iff).1 hL]
    rw [show Complex.I * star Complex.I = 1 by
      rw [Complex.star_def, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring, one_smul]
  · exact Gate.op_mem_unitaryGroup _

lemma avgEmb_isometry (J : Matrix (Bits X) K ℂ) (hJ : Jᴴ * J = 1) :
    (avgEmb J)ᴴ * avgEmb J = 1 := by
  simp only [avgEmb, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (bEmb X)ᴴ, show (bEmb X)ᴴ * bEmb X = 1 from
    conjTranspose_bemb_mul_bemb (zeroExt_injective Sum.inr_injective), Matrix.one_mul,
    ← Matrix.mul_assoc (fEmb X)ᴴ, show (fEmb X)ᴴ * fEmb X = 1 from
    conjTranspose_bemb_mul_bemb (zeroExt_injective Sum.inr_injective), Matrix.one_mul, hJ]

/-- **Lemma 2.2.** If `Jᴴ Q J = 2Y` with `Y` Hermitian and `Q` unitary, the cubic word on the
four-branch average has clean block `(I + iY)(I - Y²/2)`. -/
theorem piece_block (Q : Op X) (hQ : Q ∈ Matrix.unitaryGroup (Bits X) ℂ)
    (J : Matrix (Bits X) K ℂ) (hJ : Jᴴ * J = 1) (Y : Matrix K K ℂ) (hY : Yᴴ = Y)
    (hQY : Jᴴ * Q * J = (2 : ℂ) • Y) :
    (avgEmb J)ᴴ * ampWord (avgOp Q) (avgEmb J) * avgEmb J =
      (1 + Complex.I • Y) * (1 - (1 / 2 : ℂ) • (Y * Y)) := by
  have hU : avgOp Q ∈ Matrix.unitaryGroup _ ℂ := by
    unfold avgOp
    refine mul_mem (mul_mem HcG_mem_unitaryGroup ?_) HcG_mem_unitaryGroup
    apply selectOp_mem_unitaryGroup'
    intro b
    unfold branchOps
    split_ifs
    · exact one_mem _
    · have hL : liftOp (Sum.inr : X → Unit ⊕ X) Q ∈ Matrix.unitaryGroup _ ℂ :=
        liftOp_mem_unitaryGroup Sum.inr_injective hQ
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← star_eq_conjTranspose,
        (Matrix.mem_unitaryGroup_iff).1 hL]
      rw [show Complex.I * star Complex.I = 1 by
        rw [Complex.star_def, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring, one_smul]
    · exact Gate.op_mem_unitaryGroup _
  have hEmb : (avgEmb J)ᴴ * avgEmb J = 1 := by
    simp only [avgEmb, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (bEmb X)ᴴ, show (bEmb X)ᴴ * bEmb X = 1 from
      conjTranspose_bemb_mul_bemb (zeroExt_injective Sum.inr_injective), Matrix.one_mul,
      ← Matrix.mul_assoc (fEmb X)ᴴ, show (fEmb X)ᴴ * fEmb X = 1 from
      conjTranspose_bemb_mul_bemb (zeroExt_injective Sum.inr_injective), Matrix.one_mul, hJ]
  have hb : (avgEmb J)ᴴ * avgOp Q * avgEmb J = (1 / 2 : ℂ) • (1 + Complex.I • Y) := by
    rw [avgOp_block Q J hJ, hQY, smul_smul, show Complex.I / 2 * 2 = Complex.I by ring]
  have hUU := (Matrix.mem_unitaryGroup_iff).1 hU
  have hUU' := (Matrix.mem_unitaryGroup_iff').1 hU
  rw [star_eq_conjTranspose] at hUU hUU'
  rw [ampWord_block _ hUU hUU' _ hEmb, hb]
  exact cubic_identity Y hY

end Logical

end Graded
