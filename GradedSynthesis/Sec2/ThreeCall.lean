import GradedSynthesis.Sec2.Poly

/-!
# The algebra of Lemma 2.2 (three calls for one colour)

Let `V` be a unitary on `K` and `J : L → K` an isometry (the clean embedding, including the branch
qubits and the flag). Put `F = Jᴴ V J` and `S = I − 2JJᴴ`. Then

`Jᴴ (−V S Vᴴ S V) J = 3F − 4 F Fᴴ F` (`threeCall_block`).

The middle occurrence is the actual adjoint `Vᴴ`. For `F = (I + iY)/2` with `Y` Hermitian,
`F Fᴴ = (I + Y²)/4`, and so `3F − 4FFᴴF = (I + iY)(I − Y²/2) = P(Y)` (`threeCall_poly`).
-/

open Matrix

namespace Graded.Sec2

variable {K L : Type*} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- **Three calls**: `Jᴴ(−V S Vᴴ S V)J = 3F − 4FFᴴF`. -/
theorem threeCall_block (V : Matrix K K ℂ) (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (J : Matrix K L ℂ) (hJ : Jᴴ * J = 1) :
    Jᴴ * (-(V * (1 - (2 : ℂ) • (J * Jᴴ)) * Vᴴ * (1 - (2 : ℂ) • (J * Jᴴ)) * V)) * J =
      (3 : ℂ) • (Jᴴ * V * J) - (4 : ℂ) • ((Jᴴ * V * J) * (Jᴴ * V * J)ᴴ * (Jᴴ * V * J)) := by
  have e : V * (1 - (2 : ℂ) • (J * Jᴴ)) * Vᴴ * (1 - (2 : ℂ) • (J * Jᴴ)) * V =
      V - (2 : ℂ) • (J * Jᴴ * V) - (2 : ℂ) • (V * J * Jᴴ) +
        (4 : ℂ) • (V * J * Jᴴ * Vᴴ * J * Jᴴ * V) := by
    have h1 : V * (1 - (2 : ℂ) • (J * Jᴴ)) * Vᴴ = 1 - (2 : ℂ) • (V * J * Jᴴ * Vᴴ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV', Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hV]
    module
  rw [e]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, conjTranspose_mul,
    conjTranspose_conjTranspose]
  have hJ' : ∀ X : Matrix L L ℂ, Jᴴ * (J * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have hJ'' : ∀ X : Matrix L K ℂ, Jᴴ * (J * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  simp only [hJ', hJ'', hJ, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  module

/-- `3F − 4FFᴴF = P(Y)` for `F = (I + iY)/2`, `Y` Hermitian. -/
theorem threeCall_poly (Y : Matrix L L ℂ) (hY : Yᴴ = Y) :
    (3 : ℂ) • ((1 / 2 : ℂ) • (1 + Complex.I • Y)) -
      (4 : ℂ) • (((1 / 2 : ℂ) • (1 + Complex.I • Y)) * ((1 / 2 : ℂ) • (1 + Complex.I • Y))ᴴ *
        ((1 / 2 : ℂ) • (1 + Complex.I • Y))) = Pp Y := by
  have hc : ((1 / 2 : ℂ) • (1 + Complex.I • Y))ᴴ = (1 / 2 : ℂ) • (1 - Complex.I • Y) := by
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hY]
    simp only [Complex.star_def, map_div₀, map_one, map_ofNat, Complex.conj_I, neg_smul]
    rw [sub_eq_add_neg]
  have h1 : (1 + Complex.I • Y) * (1 - Complex.I • Y) = 1 + Y * Y := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    match_scalars <;> (try simp [Complex.I_sq]) <;> (try ring)
  rw [hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_smul, h1, Pp]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_add, smul_sub,
    Matrix.mul_assoc]
  module
