import GradedSynthesis.Semantics.Channel
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Frobenius norm
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Frobenius norm. -/
noncomputable def fnorm (A : Matrix n n ℂ) : ℝ := Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)

lemma fnorm_nonneg (A : Matrix n n ℂ) : 0 ≤ fnorm A := Real.sqrt_nonneg _

@[simp] lemma fnorm_zero : fnorm (0 : Matrix n n ℂ) = 0 := by simp [fnorm]

lemma fnorm_sq (A : Matrix n n ℂ) : fnorm A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [fnorm, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The matrix as a Euclidean vector indexed by `n × n`. -/
noncomputable def fvec (A : Matrix n n ℂ) : EuclideanSpace ℂ (n × n) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

lemma fnorm_eq_norm_fvec (A : Matrix n n ℂ) : fnorm A = ‖fvec A‖ := by
  rw [EuclideanSpace.norm_eq, fnorm, Fintype.sum_prod_type]
  rfl

/-- Column `j` of a matrix as a Euclidean vector. -/
noncomputable def colVec (M : Matrix n n ℂ) (j : n) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 (fun i => M i j)

lemma fnorm_sq_cols (A : Matrix n n ℂ) : fnorm A ^ 2 = ∑ j, ‖colVec A j‖ ^ 2 := by
  rw [fnorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma colVec_mul (A B : Matrix n n ℂ) (j : n) :
    colVec (A * B) j = (EuclideanSpace.equiv n ℂ).symm (A *ᵥ (colVec B j).ofLp) := by
  ext i
  simp [colVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma fnorm_mul_le_left (A B : Matrix n n ℂ) : fnorm (A * B) ≤ ‖A‖ * fnorm B := by
  have key : fnorm (A * B) ^ 2 ≤ (‖A‖ * fnorm B) ^ 2 := by
    rw [fnorm_sq_cols, mul_pow, fnorm_sq_cols, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow, colVec_mul]
    have := Matrix.l2_opNorm_mulVec A (colVec B j)
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  exact (pow_le_pow_iff_left₀ (fnorm_nonneg _)
    (mul_nonneg (norm_nonneg _) (fnorm_nonneg _)) two_ne_zero).mp key

lemma fnorm_conjTranspose (A : Matrix n n ℂ) : fnorm Aᴴ = fnorm A := by
  unfold fnorm
  congr 1
  rw [Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]

lemma fnorm_mul_le_right (A B : Matrix n n ℂ) : fnorm (A * B) ≤ fnorm A * ‖B‖ := by
  rw [← fnorm_conjTranspose, Matrix.conjTranspose_mul, mul_comm (fnorm A),
    ← Matrix.l2_opNorm_conjTranspose B, ← fnorm_conjTranspose A]
  exact fnorm_mul_le_left _ _

lemma fnorm_add_le (A B : Matrix n n ℂ) : fnorm (A + B) ≤ fnorm A + fnorm B := by
  rw [fnorm_eq_norm_fvec, fnorm_eq_norm_fvec, fnorm_eq_norm_fvec]
  have : fvec (A + B) = fvec A + fvec B := rfl
  rw [this]
  exact norm_add_le _ _

lemma fnorm_smul (c : ℂ) (A : Matrix n n ℂ) : fnorm (c • A) = ‖c‖ * fnorm A := by
  rw [fnorm_eq_norm_fvec, fnorm_eq_norm_fvec]
  have : fvec (c • A) = c • fvec A := rfl
  rw [this, norm_smul]

lemma continuous_fnorm : Continuous (fnorm : Matrix n n ℂ → ℝ) := by
  have : (fnorm : Matrix n n ℂ → ℝ) = fun A => ‖fvec A‖ := funext fnorm_eq_norm_fvec
  rw [this]
  refine continuous_norm.comp ?_
  refine (PiLp.continuous_toLp 2 _).comp ?_
  exact continuous_pi fun p => continuous_id.matrix_elem p.1 p.2

end Graded
