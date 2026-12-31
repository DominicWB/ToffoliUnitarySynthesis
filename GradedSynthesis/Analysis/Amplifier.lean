import GradedSynthesis.Analysis.Dilation

/-!
# Cubic amplification with leakage included

Let `V` be a unitary on the persistent space, `J` an isometric clean embedding, `Π = J Jᴴ`,
`R = 1 - 2Π` and `F = Jᴴ V J` the projected block. The amplified word is
`𝒜 = -V R Vᴴ R V`. Then

* `Jᴴ 𝒜 J = 3F - 4 F Fᴴ F` (`ampWord_block`; as in Eq. (58)), and
* if `‖F - U/2‖ ≤ δ ≤ 1` for a unitary `U`, then `‖𝒜 J - J U‖ ≤ 8δ` (`ampWord_close`; the
  amplification step of the construction with a cubic amplification step,
  docs/CUBIC_CONSTRUCTION.md).

The second statement is an estimate on the full output isometry, so leakage of the persistent
work registers out of the clean subspace is included.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- The reflection `R = 1 - 2 J Jᴴ` about the clean subspace. -/
noncomputable def cleanRefl (J : Matrix m k ℂ) : Matrix m m ℂ := 1 - (2 : ℂ) • (J * Jᴴ)

/-- The cubic amplifier word `𝒜 = -V R Vᴴ R V`. -/
noncomputable def ampWord (V : Matrix m m ℂ) (J : Matrix m k ℂ) : Matrix m m ℂ :=
  -(V * cleanRefl J * Vᴴ * cleanRefl J * V)

lemma cleanRefl_conjTranspose (J : Matrix m k ℂ) : (cleanRefl J)ᴴ = cleanRefl J := by
  simp [cleanRefl, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul]

lemma cleanRefl_mul_self (J : Matrix m k ℂ) (hJ : Jᴴ * J = 1) :
    cleanRefl J * cleanRefl J = 1 := by
  have hP : (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  simp only [cleanRefl, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP]
  module

lemma cleanRefl_mul_emb (J : Matrix m k ℂ) (hJ : Jᴴ * J = 1) : cleanRefl J * J = -J := by
  simp only [cleanRefl, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hJ,
    Matrix.mul_one]
  module

lemma emb_conjTranspose_mul_cleanRefl (J : Matrix m k ℂ) (hJ : Jᴴ * J = 1) :
    Jᴴ * cleanRefl J = -Jᴴ := by
  simp only [cleanRefl, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hJ,
    Matrix.one_mul]
  module

lemma ampWord_block (V : Matrix m m ℂ) (hV : V * Vᴴ = 1) (hV2 : Vᴴ * V = 1)
    (J : Matrix m k ℂ) (hJ : Jᴴ * J = 1) :
    Jᴴ * ampWord V J * J =
      (3 : ℂ) • (Jᴴ * V * J) - (4 : ℂ) • (Jᴴ * V * J * (Jᴴ * V * J)ᴴ * (Jᴴ * V * J)) := by
  have hV1' : ∀ X : Matrix m k ℂ, V * (Vᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hV2' : ∀ X : Matrix m k ℂ, Vᴴ * (V * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV2, Matrix.one_mul]
  have hJ' : ∀ X : Matrix k k ℂ, Jᴴ * (J * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  simp only [ampWord, cleanRefl, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hV1', hV2', hJ', hJ, smul_sub, smul_smul]
  module

lemma ampWord_mem_unitaryGroup (V : Matrix m m ℂ) (hV : V ∈ Matrix.unitaryGroup m ℂ)
    (J : Matrix m k ℂ) (hJ : Jᴴ * J = 1) : ampWord V J ∈ Matrix.unitaryGroup m ℂ := by
  have hR : cleanRefl J ∈ Matrix.unitaryGroup m ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    rw [star_eq_conjTranspose, cleanRefl_conjTranspose, cleanRefl_mul_self J hJ]
  have hVs : star V ∈ Matrix.unitaryGroup m ℂ := Unitary.star_mem hV
  have hneg : (-1 : Matrix m m ℂ) ∈ Matrix.unitaryGroup m ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']; simp
  have : ampWord V J = (-1) * (V * cleanRefl J * star V * cleanRefl J * V) := by
    rw [ampWord, star_eq_conjTranspose]; simp
  rw [this]
  exact mul_mem hneg (mul_mem (mul_mem (mul_mem (mul_mem hV hR) hVs) hR) hV)

/-- The amplified word is within `8δ` of `J U` on the full output, when the projected block is
within `δ ≤ 1` of `U/2`. -/
theorem ampWord_close (V : Matrix m m ℂ) (hV : V ∈ Matrix.unitaryGroup m ℂ) (J : Matrix m k ℂ)
    (hJ : Jᴴ * J = 1) (U : Matrix k k ℂ) (hU : U ∈ Matrix.unitaryGroup k ℂ) {δ : ℝ}
    (hδ1 : δ ≤ 1) (hF : ‖Jᴴ * V * J - (1 / 2 : ℂ) • U‖ ≤ δ) :
    ‖ampWord V J * J - J * U‖ ≤ 8 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hF
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').1 hU
  have hUU' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).1 hU
  have hUU'' : ∀ X : Matrix k k ℂ, U * (Uᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hVV : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).1 hV
  have hVV' : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').1 hV
  set A := ampWord V J with hAdef
  have hAA : Aᴴ * A = 1 := (Matrix.mem_unitaryGroup_iff').1 (ampWord_mem_unitaryGroup V hV J hJ)
  set F := Jᴴ * V * J with hFdef
  set G := Jᴴ * A * J with hGdef
  have hG : G = (3 : ℂ) • F - (4 : ℂ) • (F * Fᴴ * F) := ampWord_block V hVV hVV' J hJ
  -- The Gram matrix of the error.
  set E := A * J - J * U with hEdef
  have hEE : Eᴴ * E = (2 : ℂ) • (1 : Matrix k k ℂ) - Gᴴ * U - Uᴴ * G := by
    have h1 : Jᴴ * Aᴴ * (A * J) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hAA, Matrix.one_mul, hJ]
    have h2 : Uᴴ * Jᴴ * (J * U) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul, hUU]
    have h3 : Jᴴ * Aᴴ * (J * U) = Gᴴ * U := by
      rw [hGdef, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have h4 : Uᴴ * Jᴴ * (A * J) = Uᴴ * G := by
      rw [hGdef]; simp only [Matrix.mul_assoc]
    rw [hEdef, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, h1, h2, h3, h4]
    module
  -- Rewrite in terms of `L = 2 Uᴴ F - 1`.
  set L : Matrix k k ℂ := (2 : ℂ) • (Uᴴ * F) - 1 with hLdef
  have hLnorm : ‖L‖ ≤ 2 * δ := by
    have : L = (2 : ℂ) • (Uᴴ * (F - (1 / 2 : ℂ) • U)) := by
      rw [hLdef, Matrix.mul_sub, Matrix.mul_smul, hUU, smul_sub, smul_smul]
      norm_num
    rw [this, norm_smul]
    calc ‖(2 : ℂ)‖ * ‖Uᴴ * (F - (1 / 2 : ℂ) • U)‖ ≤ 2 * (1 * δ) := by
          rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact l2_opNorm_conjTranspose_le_one_of_unitary hU
      _ = 2 * δ := by ring
  have hUF : 1 + L = (2 : ℂ) • (Uᴴ * F) := by rw [hLdef]; abel
  have hUFc : 1 + Lᴴ = (2 : ℂ) • (Fᴴ * U) := by
    rw [show (1 : Matrix k k ℂ) + Lᴴ = (1 + L)ᴴ by simp, hUF]
    simp [conjTranspose_smul, conjTranspose_mul]
  have hmid : Uᴴ * (F * Fᴴ * F) = Uᴴ * F * (Fᴴ * U) * (Uᴴ * F) := by
    simp only [Matrix.mul_assoc, hUU'']
  have h2UG : (2 : ℂ) • (Uᴴ * G) = (3 : ℂ) • (1 + L) - (1 + L) * (1 + Lᴴ) * (1 + L) := by
    rw [hUF, hUFc, hG, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hmid]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
    module
  clear_value L G F A E
  have key : (2 : ℂ) • (Eᴴ * E) =
      (2 : ℂ) • (L * Lᴴ + Lᴴ * L) + (L * L + Lᴴ * Lᴴ) + (L * Lᴴ * L + Lᴴ * L * Lᴴ) := by
    have hc : (2 : ℂ) • (Eᴴ * E) =
        (4 : ℂ) • (1 : Matrix k k ℂ) - ((2 : ℂ) • (Uᴴ * G))ᴴ - (2 : ℂ) • (Uᴴ * G) := by
      have hstar : ((2 : ℂ) • (Uᴴ * G))ᴴ = (2 : ℂ) • (Gᴴ * U) := by
        rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_ofNat]
      rw [hstar, hEE]
      module
    rw [hc, h2UG]
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_add,
      conjTranspose_one, conjTranspose_conjTranspose, star_ofNat]
    simp only [mul_add, add_mul, mul_one, one_mul, smul_add, Matrix.mul_assoc]
    module
  have hn1 : ‖Lᴴ‖ = ‖L‖ := Matrix.l2_opNorm_conjTranspose L
  have bound : ‖(2 : ℂ) • (Eᴴ * E)‖ ≤ 6 * ‖L‖ ^ 2 + 2 * ‖L‖ ^ 3 := by
    rw [key]
    have t1 : ‖L * Lᴴ‖ ≤ ‖L‖ ^ 2 := by
      refine (norm_mul_le _ _).trans ?_; rw [hn1]; nlinarith [norm_nonneg L]
    have t2 : ‖Lᴴ * L‖ ≤ ‖L‖ ^ 2 := by
      refine (norm_mul_le _ _).trans ?_; rw [hn1]; nlinarith [norm_nonneg L]
    have t3 : ‖L * L‖ ≤ ‖L‖ ^ 2 := by
      refine (norm_mul_le _ _).trans ?_; nlinarith [norm_nonneg L]
    have t4 : ‖Lᴴ * Lᴴ‖ ≤ ‖L‖ ^ 2 := by
      refine (norm_mul_le _ _).trans ?_; rw [hn1]; nlinarith [norm_nonneg L]
    have t5 : ‖L * Lᴴ * L‖ ≤ ‖L‖ ^ 3 := by
      refine (norm_mul_le _ _).trans ?_
      have := mul_le_mul_of_nonneg_right t1 (norm_nonneg L)
      nlinarith [norm_nonneg L]
    have t6 : ‖Lᴴ * L * Lᴴ‖ ≤ ‖L‖ ^ 3 := by
      refine (norm_mul_le _ _).trans ?_
      have := mul_le_mul_of_nonneg_right t2 (norm_nonneg Lᴴ)
      rw [hn1] at this
      nlinarith [norm_nonneg L]
    calc ‖(2 : ℂ) • (L * Lᴴ + Lᴴ * L) + (L * L + Lᴴ * Lᴴ) + (L * Lᴴ * L + Lᴴ * L * Lᴴ)‖
        ≤ ‖(2 : ℂ) • (L * Lᴴ + Lᴴ * L)‖ + ‖L * L + Lᴴ * Lᴴ‖ + ‖L * Lᴴ * L + Lᴴ * L * Lᴴ‖ :=
          norm_add₃_le
      _ ≤ 2 * (‖L * Lᴴ‖ + ‖Lᴴ * L‖) + (‖L * L‖ + ‖Lᴴ * Lᴴ‖) +
            (‖L * Lᴴ * L‖ + ‖Lᴴ * L * Lᴴ‖) := by
          gcongr
          · rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
            gcongr
            exact norm_add_le _ _
          · exact norm_add_le _ _
          · exact norm_add_le _ _
      _ ≤ 2 * (‖L‖ ^ 2 + ‖L‖ ^ 2) + (‖L‖ ^ 2 + ‖L‖ ^ 2) + (‖L‖ ^ 3 + ‖L‖ ^ 3) := by
          gcongr
      _ = 6 * ‖L‖ ^ 2 + 2 * ‖L‖ ^ 3 := by ring
  have hEsq : ‖E‖ * ‖E‖ ≤ (8 * δ) * (8 * δ) := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
    have h2 : ‖(2 : ℂ) • (Eᴴ * E)‖ = 2 * ‖Eᴴ * E‖ := by
      rw [norm_smul]; norm_num
    rw [h2] at bound
    have hL0 := norm_nonneg L
    have hL3 : ‖L‖ ^ 3 ≤ (2 * δ) ^ 3 := pow_le_pow_left₀ hL0 hLnorm 3
    have hL2 : ‖L‖ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ hL0 hLnorm 2
    nlinarith
  have h8 : 0 ≤ 8 * δ := by linarith
  nlinarith [norm_nonneg E]

end Graded
