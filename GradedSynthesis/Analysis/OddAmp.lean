import GradedSynthesis.Analysis.Amplifier
import GradedSynthesis.Analysis.Dilation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Amplification of a small block with an odd number of calls (Lemma 9.2)

Let `J` be an isometry (the embedding with zero persistent work), `V` a unitary and
`F = Jᴴ V J`. If `‖F − sU‖ ≤ s δ` for a unitary `U`, with `s = sin(π/(2r))`, `r = 2q + 1 ≥ 9`
odd and `0 ≤ δ ≤ 1`, then `r` calls to `V` or `Vᴴ` and `r − 1` reflections about the clean
subspace give an isometry within `2δ` of `JU` (`oddAmp_close`), and hence a channel within
diamond distance `4δ` of the ideal one (`oddAmp_diamond`).

* `oddAmp q V J = (−V R Vᴴ R)^q V` with `R = 1 − 2JJᴴ` (`cleanRefl`). With `X = VJ`,
  `oddAmp q V J * J = G_X^q X` for `G_X = (2XXᴴ − 1)(1 − 2JJᴴ)` (`oddAmp_mul_emb`).
* `norm_proj_sub_le`: for isometries, `‖XXᴴ − YYᴴ‖ ≤ ‖X − Y‖`.
* The comparison isometry `Y = sJU + cD` has the same normalised failure component
  `D = (1 − JJᴴ) X (1 − FᴴF)^{−1/2}` as `X` (`Comparison`), and `G_Y^q Y = JU` by the plane
  rotation (`rot_pow`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded

namespace OddAmp

/-! ### Quadratic forms of vectors -/

section Quad

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- `∑ ‖v_i‖²`. -/
noncomputable def nsq (v : k → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- The real part of `vᴴ M v`. -/
noncomputable def qf (M : Matrix k k ℂ) (v : k → ℂ) : ℝ := (star v ⬝ᵥ (M *ᵥ v)).re

lemma nsq_eq (v : k → ℂ) : nsq v = (star v ⬝ᵥ v).re := by
  simp only [nsq, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma nsq_mulVec (M : Matrix m k ℂ) (v : k → ℂ) : nsq (M *ᵥ v) = qf (Mᴴ * M) v := by
  rw [nsq_eq, qf, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

lemma qf_add (M N : Matrix k k ℂ) (v : k → ℂ) : qf (M + N) v = qf M v + qf N v := by
  simp [qf, Matrix.add_mulVec, dotProduct_add]

lemma qf_one (v : k → ℂ) : qf 1 v = nsq v := by rw [qf, Matrix.one_mulVec, nsq_eq]

lemma nsq_mulVec_le (M : Matrix m k ℂ) (v : k → ℂ) : nsq (M *ᵥ v) ≤ ‖M‖ ^ 2 * nsq v :=
  sum_norm_sq_mulVec_le M v

lemma nsq_nonneg (v : k → ℂ) : 0 ≤ nsq v := Finset.sum_nonneg fun _ _ => by positivity

end Quad

/-! ### Isometries, projections and reflections -/

section Proj

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

lemma norm_le_one_of_selfAdjoint_involution {M : Matrix m m ℂ} (h1 : Mᴴ = M) (h2 : M * M = 1) :
    ‖M‖ ≤ 1 :=
  l2_opNorm_le_one_of_isometry (by rw [h1, h2])

lemma proj_idem {X : Matrix m k ℂ} (hX : Xᴴ * X = 1) : X * Xᴴ * (X * Xᴴ) = X * Xᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul]

lemma proj_conjTranspose (X : Matrix m k ℂ) : (X * Xᴴ)ᴴ = X * Xᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

lemma refl2_selfAdjoint (X : Matrix m k ℂ) :
    ((2 : ℂ) • (X * Xᴴ) - 1)ᴴ = (2 : ℂ) • (X * Xᴴ) - 1 := by
  rw [conjTranspose_sub, conjTranspose_smul, proj_conjTranspose, conjTranspose_one]
  simp

lemma refl2_sq {X : Matrix m k ℂ} (hX : Xᴴ * X = 1) :
    ((2 : ℂ) • (X * Xᴴ) - 1) * ((2 : ℂ) • (X * Xᴴ) - 1) = 1 := by
  have h := proj_idem hX
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, h,
    Matrix.one_mul, Matrix.mul_one]
  module

lemma norm_refl2_le {X : Matrix m k ℂ} (hX : Xᴴ * X = 1) : ‖(2 : ℂ) • (X * Xᴴ) - 1‖ ≤ 1 :=
  norm_le_one_of_selfAdjoint_involution (refl2_selfAdjoint X) (refl2_sq hX)

lemma cleanRefl_eq (J : Matrix m k ℂ) : cleanRefl J = -((2 : ℂ) • (J * Jᴴ) - 1) := by
  rw [cleanRefl]; abel

lemma norm_cleanRefl_le {J : Matrix m k ℂ} (hJ : Jᴴ * J = 1) : ‖cleanRefl J‖ ≤ 1 := by
  rw [cleanRefl_eq, norm_neg]; exact norm_refl2_le hJ

/-- The complementary projection `1 − XXᴴ` has norm at most one. -/
lemma norm_compl_le {X : Matrix m k ℂ} (hX : Xᴴ * X = 1) : ‖1 - X * Xᴴ‖ ≤ 1 := by
  have e : (1 : Matrix m m ℂ) - X * Xᴴ = (1 / 2 : ℂ) • (1 + cleanRefl X) := by
    rw [cleanRefl]; module
  rw [e, norm_smul]
  have h1 : ‖(1 : Matrix m m ℂ) + cleanRefl X‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    have := norm_cleanRefl_le hX
    have := l2_opNorm_one_le (n := m)
    linarith
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]; linarith

/-- **Projections of nearby isometries**: `‖XXᴴ − YYᴴ‖ ≤ ‖X − Y‖`. The difference is
`Π_X (1 − Π_Y) − (1 − Π_X) Π_Y`, two terms with orthogonal domains and ranges, each of norm at
most `‖X − Y‖`. -/
theorem norm_proj_sub_le {X Y : Matrix m k ℂ} (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) :
    ‖X * Xᴴ - Y * Yᴴ‖ ≤ ‖X - Y‖ := by
  set PX := X * Xᴴ with hPX
  set PY := Y * Yᴴ with hPY
  set Q := 1 - PY with hQ
  set A := PX * Q with hA
  set B := (1 - PX) * PY with hB
  have hPXi : PX * PX = PX := proj_idem hX
  have hPYi : PY * PY = PY := proj_idem hY
  have hPXs : PXᴴ = PX := proj_conjTranspose X
  have hPYs : PYᴴ = PY := proj_conjTranspose Y
  have hQs : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, hPYs]
  have hQi : Q * Q = Q := by
    rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hPYi]; abel
  have hdiff : PX - PY = A - B := by
    rw [hA, hB, hQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
  -- the two norms
  have hQY : Q * Y = 0 := by
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, hPY, Matrix.mul_assoc, hY, Matrix.mul_one, sub_self]
  have hPXX : (1 - PX) * X = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPX, Matrix.mul_assoc, hX, Matrix.mul_one, sub_self]
  have hXn : ‖X‖ ≤ 1 := l2_opNorm_le_one_of_isometry hX
  have hYn : ‖Y‖ ≤ 1 := l2_opNorm_le_one_of_isometry hY
  have hAn : ‖A‖ ≤ ‖X - Y‖ := by
    have e : A = X * (Q * (X - Y))ᴴ := by
      rw [Matrix.mul_sub, hQY, sub_zero, conjTranspose_mul, hQs, hA, hPX, Matrix.mul_assoc]
    rw [e]
    calc ‖X * (Q * (X - Y))ᴴ‖ ≤ ‖X‖ * ‖(Q * (X - Y))ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * (1 * ‖X - Y‖) := by
          rw [Matrix.l2_opNorm_conjTranspose]
          gcongr
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          gcongr
          exact norm_compl_le hY
      _ = ‖X - Y‖ := by ring
  have hBn : ‖B‖ ≤ ‖X - Y‖ := by
    have e : B = (1 - PX) * (Y - X) * Yᴴ := by
      rw [Matrix.mul_sub (1 - PX) Y X, hPXX, sub_zero, hB, hPY, Matrix.mul_assoc]
    rw [e]
    calc ‖(1 - PX) * (Y - X) * Yᴴ‖ ≤ ‖(1 - PX)‖ * ‖Y - X‖ * ‖Yᴴ‖ := by
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          gcongr
          exact Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖X - Y‖ * 1 := by
          rw [Matrix.l2_opNorm_conjTranspose, norm_sub_rev Y X]
          gcongr
          exact norm_compl_le hX
      _ = ‖X - Y‖ := by ring
  -- orthogonality
  have hAB : Aᴴ * B = 0 := by
    have : PX * (1 - PX) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPXi, sub_self]
    rw [hA, hB, conjTranspose_mul, hQs, hPXs, Matrix.mul_assoc, ← Matrix.mul_assoc PX, this,
      Matrix.zero_mul, Matrix.mul_zero]
  have hBA : Bᴴ * A = 0 := by
    rw [← conjTranspose_conjTranspose (Bᴴ * A), conjTranspose_mul, conjTranspose_conjTranspose,
      hAB, conjTranspose_zero]
  have hgram : (A - B)ᴴ * (A - B) = Aᴴ * A + Bᴴ * B := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hAB, hBA]; abel
  have hAQ : A * Q = A := by rw [hA, Matrix.mul_assoc, hQi]
  have hBP : B * PY = B := by rw [hB, Matrix.mul_assoc, hPYi]
  have hsplit : Qᴴ * Q + PYᴴ * PY = 1 := by
    rw [hQs, hPYs, hQi, hPYi, hQ]; abel
  rw [hdiff]
  apply l2_opNorm_le_of_sum (norm_nonneg _)
  intro v
  change nsq ((A - B) *ᵥ v) ≤ ‖X - Y‖ ^ 2 * nsq v
  rw [nsq_mulVec, hgram, qf_add, ← nsq_mulVec, ← nsq_mulVec]
  have e1 : A *ᵥ v = A *ᵥ (Q *ᵥ v) := by rw [Matrix.mulVec_mulVec, hAQ]
  have e2 : B *ᵥ v = B *ᵥ (PY *ᵥ v) := by rw [Matrix.mulVec_mulVec, hBP]
  have e3 : nsq (Q *ᵥ v) + nsq (PY *ᵥ v) = nsq v := by
    rw [nsq_mulVec, nsq_mulVec, ← qf_add, hsplit, qf_one]
  rw [e1, e2]
  have h1 := nsq_mulVec_le A (Q *ᵥ v)
  have h2 := nsq_mulVec_le B (PY *ᵥ v)
  have h3 : ‖A‖ ^ 2 ≤ ‖X - Y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAn 2
  have h4 : ‖B‖ ^ 2 ≤ ‖X - Y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBn 2
  have h5 := nsq_nonneg (Q *ᵥ v)
  have h6 := nsq_nonneg (PY *ᵥ v)
  nlinarith

end Proj


/-! ### The comparison isometry -/

section Comparison

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

lemma norm_conjTranspose_le_one {U : Matrix k k ℂ} (hU : U * Uᴴ = 1) : ‖Uᴴ‖ ≤ 1 :=
  l2_opNorm_le_one_of_isometry (by rw [conjTranspose_conjTranspose]; exact hU)

lemma real_smul_one_eq (r : ℝ) : algebraMap ℝ (Matrix k k ℂ) r = ((r : ℂ) • 1 : Matrix k k ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]

/-- The Gram matrix of `F = sU + E` differs from `s²` by at most `3 s² δ`. -/
lemma norm_gram_sub_le {F U : Matrix k k ℂ} (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) {s δ : ℝ}
    (hs : 0 ≤ s) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hF : ‖F - (s : ℂ) • U‖ ≤ s * δ) :
    ‖Fᴴ * F - ((s ^ 2 : ℝ) : ℂ) • 1‖ ≤ 3 * s ^ 2 * δ := by
  set E := F - (s : ℂ) • U with hE
  have hFE : F = (s : ℂ) • U + E := by rw [hE]; abel
  have hstar : star (s : ℂ) = s := Complex.conj_ofReal s
  have e : Fᴴ * F - ((s ^ 2 : ℝ) : ℂ) • 1 = (s : ℂ) • (Uᴴ * E + Eᴴ * U) + Eᴴ * E := by
    rw [hFE, conjTranspose_add, conjTranspose_smul, hstar]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hU1]
    push_cast
    module
  rw [e]
  have hUn : ‖U‖ ≤ 1 := l2_opNorm_le_one_of_isometry hU1
  have hUs : ‖Uᴴ‖ ≤ 1 := norm_conjTranspose_le_one hU2
  have hEn : ‖E‖ ≤ s * δ := hF
  have hEs : ‖Eᴴ‖ ≤ s * δ := by rw [Matrix.l2_opNorm_conjTranspose]; exact hF
  have h0 : 0 ≤ s * δ := mul_nonneg hs hδ0
  calc ‖(s : ℂ) • (Uᴴ * E + Eᴴ * U) + Eᴴ * E‖
      ≤ s * (‖Uᴴ‖ * ‖E‖ + ‖Eᴴ‖ * ‖U‖) + ‖Eᴴ‖ * ‖E‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ s * (1 * (s * δ) + (s * δ) * 1) + (s * δ) * (s * δ) := by gcongr
    _ ≤ 3 * s ^ 2 * δ := by nlinarith [mul_nonneg (mul_nonneg hs hs) hδ0]

variable {K : Matrix k k ℂ}

lemma abs_le_of_mem_spectrum (t : ℝ) (ht : t ∈ spectrum ℝ K) : |t| ≤ ‖K‖ := by
  have h1 := spectrum.subset_closedBall_norm_mul (𝕜 := ℝ) K ht
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
  calc |t| ≤ ‖K‖ * ‖(1 : Matrix k k ℂ)‖ := h1
    _ ≤ ‖K‖ * 1 := by gcongr; exact l2_opNorm_one_le
    _ = ‖K‖ := mul_one _

/-- `|√(c² − t) − c| ≤ |t| / c`. -/
lemma abs_sqrt_sub_le {c t : ℝ} (hc : 0 < c) (ht : t ≤ c ^ 2) :
    |Real.sqrt (c ^ 2 - t) - c| ≤ |t| / c := by
  set y := Real.sqrt (c ^ 2 - t) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y * y = c ^ 2 - t := Real.mul_self_sqrt (by linarith)
  have hprod : |y - c| * (y + c) = |t| := by
    rw [← abs_of_pos (show 0 < y + c by linarith), ← abs_mul,
      show (y - c) * (y + c) = -t by nlinarith, abs_neg]
  rw [le_div_iff₀ hc]
  calc |y - c| * c ≤ |y - c| * (y + c) := by gcongr; linarith
    _ = |t| := hprod

/-- **The square root of the failure Gram matrix**, by the continuous functional calculus applied
to the self-adjoint `K = FᴴF − s²`, whose spectrum lies in `[−‖K‖, ‖K‖]`. -/
structure SqrtData (K : Matrix k k ℂ) (c : ℝ) where
  R : Matrix k k ℂ
  Ri : Matrix k k ℂ
  sq : R * R = ((c ^ 2 : ℝ) : ℂ) • 1 - K
  mul_inv : R * Ri = 1
  inv_mul : Ri * R = 1
  sa : Rᴴ = R
  sa_inv : Riᴴ = Ri
  near : ‖R - (c : ℂ) • 1‖ ≤ ‖K‖ / c

theorem sqrtData (hK : IsSelfAdjoint K) {c : ℝ} (hc : 0 < c) (hKc : ‖K‖ < c ^ 2) :
    Nonempty (SqrtData K c) := by
  set g : ℝ → ℝ := fun t => Real.sqrt (c ^ 2 - t) with hg
  set gi : ℝ → ℝ := fun t => (Real.sqrt (c ^ 2 - t))⁻¹ with hgi
  have hpos : ∀ t ∈ spectrum ℝ K, 0 < c ^ 2 - t := by
    intro t ht
    have := abs_le_of_mem_spectrum t ht
    have := le_abs_self t
    linarith
  have hgc : ContinuousOn g (spectrum ℝ K) := by fun_prop
  have hgic : ContinuousOn gi (spectrum ℝ K) := by
    apply ContinuousOn.inv₀ hgc
    intro t ht
    exact (Real.sqrt_pos.2 (hpos t ht)).ne'
  have hone : ∀ f : ℝ → ℝ, Set.EqOn f (fun _ => 1) (spectrum ℝ K) → cfc f K = 1 := by
    intro f hf
    rw [cfc_congr hf, cfc_const_one ℝ K]
  have hsa : ∀ f : ℝ → ℝ, (cfc f K)ᴴ = cfc f K := by
    intro f
    have := (cfc_predicate f K : IsSelfAdjoint (cfc f K))
    rw [← star_eq_conjTranspose]; exact this
  refine ⟨⟨cfc g K, cfc gi K, ?_, ?_, ?_, hsa g, hsa gi, ?_⟩⟩
  · rw [← cfc_mul g g K hgc hgc]
    have : Set.EqOn (fun t => g t * g t) (fun t => c ^ 2 - t) (spectrum ℝ K) := by
      intro t ht
      exact Real.mul_self_sqrt (hpos t ht).le
    rw [cfc_congr this, cfc_sub (fun _ => c ^ 2) (fun t => t) K, cfc_const (c ^ 2) K,
      cfc_id' ℝ K, real_smul_one_eq]
  · rw [← cfc_mul g gi K hgc hgic]
    apply hone
    intro t ht
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hpos t ht)).ne'
  · rw [← cfc_mul gi g K hgic hgc]
    apply hone
    intro t ht
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 (hpos t ht)).ne'
  · have e : cfc g K - (c : ℂ) • 1 = cfc (fun t => g t - c) K := by
      rw [cfc_sub g (fun _ => c) K hgc, cfc_const c K, real_smul_one_eq]
    rw [e]
    apply norm_cfc_le (div_nonneg (norm_nonneg _) hc.le)
    intro t ht
    rw [Real.norm_eq_abs]
    refine (abs_sqrt_sub_le hc (by linarith [hpos t ht])).trans ?_
    exact div_le_div_of_nonneg_right (abs_le_of_mem_spectrum t ht) hc.le

end Comparison

/-! ### The failure component and the comparison isometry -/

section Failure

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
variable {J X : Matrix m k ℂ} {c : ℝ}

/-- The facts about the failure component `D = (1 − JJᴴ) X Ri` of an isometry `X` with block
`F = Jᴴ X`, for a square root `R` of `1 − FᴴF` with inverse `Ri`. -/
theorem failure_spec (hJ : Jᴴ * J = 1) (hX : Xᴴ * X = 1) {F R Ri : Matrix k k ℂ}
    (hF : F = Jᴴ * X) (hRR : R * R = 1 - Fᴴ * F) (hmi : R * Ri = 1) (him : Ri * R = 1)
    (hRi : Riᴴ = Ri) {D : Matrix m k ℂ} (hD : D = (1 - J * Jᴴ) * X * Ri) :
    Jᴴ * D = 0 ∧ Dᴴ * D = 1 ∧ X = J * F + D * R := by
  have hP : (1 - J * Jᴴ) * (1 - J * Jᴴ) = 1 - J * Jᴴ := by
    have := proj_idem hJ
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, this]; abel
  have hPs : (1 - J * Jᴴ)ᴴ = 1 - J * Jᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, proj_conjTranspose]
  subst hD
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, hJ, Matrix.one_mul, sub_self, Matrix.zero_mul, Matrix.zero_mul]
  · have e1 : ((1 - J * Jᴴ) * X * Ri)ᴴ * ((1 - J * Jᴴ) * X * Ri) =
        Ri * (Xᴴ * ((1 - J * Jᴴ) * (1 - J * Jᴴ)) * X) * Ri := by
      rw [conjTranspose_mul, conjTranspose_mul, hRi, hPs]
      simp only [Matrix.mul_assoc]
    rw [e1, hP]
    have e2 : Xᴴ * (1 - J * Jᴴ) * X = R * R := by
      rw [hRR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hX, hF, conjTranspose_mul,
        conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e2, ← Matrix.mul_assoc, him, Matrix.one_mul, hmi]
  · rw [Matrix.mul_assoc _ Ri, him, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, hF]
    abel

end Failure

/-! ### The plane rotation -/

section Rotation

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- The step of oblivious amplitude amplification for an isometry `Y`. -/
noncomputable def gstep (Y J : Matrix m k ℂ) : Matrix m m ℂ :=
  ((2 : ℂ) • (Y * Yᴴ) - 1) * cleanRefl J

lemma trig_P (φ θ : ℝ) :
    2 * (-(Real.sin φ * Real.sin θ) + Real.cos φ * Real.cos θ) * Real.sin θ + Real.sin φ =
      Real.sin (φ + 2 * θ) := by
  rw [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (-2 * Real.sin φ) * Real.sin_sq_add_cos_sq θ

lemma trig_D (φ θ : ℝ) :
    2 * (-(Real.sin φ * Real.sin θ) + Real.cos φ * Real.cos θ) * Real.cos θ - Real.cos φ =
      Real.cos (φ + 2 * θ) := by
  rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  ring

variable {J P D : Matrix m k ℂ}

/-- One step rotates the plane of `P` and `D` by `2θ`. -/
theorem gstep_rot (hPP : Pᴴ * P = 1) (hDD : Dᴴ * D = 1) (hPD : Pᴴ * D = 0)
    (hJP : J * Jᴴ * P = P) (hJD : Jᴴ * D = 0) (θ φ : ℝ) :
    gstep ((Real.sin θ : ℂ) • P + (Real.cos θ : ℂ) • D) J *
        ((Real.sin φ : ℂ) • P + (Real.cos φ : ℂ) • D) =
      (Real.sin (φ + 2 * θ) : ℂ) • P + (Real.cos (φ + 2 * θ) : ℂ) • D := by
  set Y := (Real.sin θ : ℂ) • P + (Real.cos θ : ℂ) • D with hY
  have hDP : Dᴴ * P = 0 := by
    rw [← conjTranspose_conjTranspose (Dᴴ * P), conjTranspose_mul, conjTranspose_conjTranspose,
      hPD, conjTranspose_zero]
  have hJD' : J * Jᴴ * D = 0 := by rw [Matrix.mul_assoc, hJD, Matrix.mul_zero]
  have hst : ∀ x : ℝ, star (x : ℂ) = x := fun x => Complex.conj_ofReal x
  have hYP : Yᴴ * P = (Real.sin θ : ℂ) • 1 := by
    rw [hY, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hst, hst, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, hPP, hDP, smul_zero, add_zero]
  have hYD : Yᴴ * D = (Real.cos θ : ℂ) • 1 := by
    rw [hY, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hst, hst, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, hPD, hDD, smul_zero, zero_add]
  have hR : cleanRefl J * ((Real.sin φ : ℂ) • P + (Real.cos φ : ℂ) • D) =
      (-(Real.sin φ) : ℂ) • P + (Real.cos φ : ℂ) • D := by
    rw [cleanRefl, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, hJP, hJD', smul_zero, add_zero]
    module
  rw [gstep, Matrix.mul_assoc, hR, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hYP, hYD,
    smul_smul, smul_smul, ← add_smul, Matrix.mul_smul, Matrix.mul_one, hY]
  rw [← trig_P φ θ, ← trig_D φ θ]
  push_cast
  module

/-- `G_Y^j Y = sin((2j+1)θ) P + cos((2j+1)θ) D`. -/
theorem gstep_pow (hPP : Pᴴ * P = 1) (hDD : Dᴴ * D = 1) (hPD : Pᴴ * D = 0)
    (hJP : J * Jᴴ * P = P) (hJD : Jᴴ * D = 0) (θ : ℝ) (j : ℕ) :
    gstep ((Real.sin θ : ℂ) • P + (Real.cos θ : ℂ) • D) J ^ j *
        ((Real.sin θ : ℂ) • P + (Real.cos θ : ℂ) • D) =
      (Real.sin ((2 * j + 1) * θ) : ℂ) • P + (Real.cos ((2 * j + 1) * θ) : ℂ) • D := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, gstep_rot hPP hDD hPD hJP hJD]
    push_cast
    ring_nf

end Rotation

/-! ### Accumulation of the comparison error -/

section Accum

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

lemma norm_gstep_le {Y J : Matrix m k ℂ} (hY : Yᴴ * Y = 1) (hJ : Jᴴ * J = 1) :
    ‖gstep Y J‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  have h1 := norm_refl2_le hY
  have h2 := norm_cleanRefl_le hJ
  calc ‖(2 : ℂ) • (Y * Yᴴ) - 1‖ * ‖cleanRefl J‖ ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

lemma norm_pow_le_one {G : Matrix m m ℂ} (hG : ‖G‖ ≤ 1) (j : ℕ) : ‖G ^ j‖ ≤ 1 := by
  induction j with
  | zero => rw [pow_zero]; exact l2_opNorm_one_le
  | succ j ih =>
    rw [pow_succ]
    calc ‖G ^ j * G‖ ≤ ‖G ^ j‖ * ‖G‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1

/-- Each step adds at most `2‖X − Y‖` to the comparison error. -/
theorem norm_gstep_pow_sub_le {X Y J : Matrix m k ℂ} (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (hJ : Jᴴ * J = 1) (j : ℕ) :
    ‖gstep X J ^ j * X - gstep Y J ^ j * Y‖ ≤ (2 * j + 1) * ‖X - Y‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : gstep X J ^ (j + 1) * X - gstep Y J ^ (j + 1) * Y =
        gstep X J * (gstep X J ^ j * X - gstep Y J ^ j * Y) +
          (gstep X J - gstep Y J) * (gstep Y J ^ j * Y) := by
      rw [pow_succ', pow_succ', Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    have hdiff : ‖gstep X J - gstep Y J‖ ≤ 2 * ‖X - Y‖ := by
      have e2 : gstep X J - gstep Y J = (2 : ℂ) • ((X * Xᴴ - Y * Yᴴ) * cleanRefl J) := by
        rw [gstep, gstep, ← Matrix.sub_mul]
        have : (2 : ℂ) • (X * Xᴴ) - 1 - ((2 : ℂ) • (Y * Yᴴ) - 1) =
            (2 : ℂ) • (X * Xᴴ - Y * Yᴴ) := by rw [smul_sub]; abel
        rw [this, Matrix.smul_mul]
      rw [e2, norm_smul]
      have h1 := norm_proj_sub_le hX hY
      have h2 := norm_cleanRefl_le hJ
      calc ‖(2 : ℂ)‖ * ‖(X * Xᴴ - Y * Yᴴ) * cleanRefl J‖
          ≤ 2 * (‖X * Xᴴ - Y * Yᴴ‖ * ‖cleanRefl J‖) := by
            rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; gcongr; exact norm_mul_le _ _
        _ ≤ 2 * (‖X - Y‖ * 1) := by gcongr
        _ = 2 * ‖X - Y‖ := by ring
    have hYn : ‖gstep Y J ^ j * Y‖ ≤ 1 := by
      calc ‖gstep Y J ^ j * Y‖ ≤ ‖gstep Y J ^ j‖ * ‖Y‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := by
            gcongr
            · exact norm_pow_le_one (norm_gstep_le hY hJ) j
            · exact l2_opNorm_le_one_of_isometry hY
        _ = 1 := one_mul 1
    rw [e]
    calc ‖gstep X J * (gstep X J ^ j * X - gstep Y J ^ j * Y) +
          (gstep X J - gstep Y J) * (gstep Y J ^ j * Y)‖
        ≤ ‖gstep X J‖ * ‖gstep X J ^ j * X - gstep Y J ^ j * Y‖ +
            ‖gstep X J - gstep Y J‖ * ‖gstep Y J ^ j * Y‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> exact Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ((2 * j + 1) * ‖X - Y‖) + (2 * ‖X - Y‖) * 1 := by
          gcongr
          exact norm_gstep_le hX hJ
      _ = (2 * ((j + 1 : ℕ) : ℝ) + 1) * ‖X - Y‖ := by push_cast; ring

end Accum


/-! ### Real inequalities used in Lemma 9.2 -/

lemma gram_lt_c_sq {s c δ : ℝ} (hs0 : 0 ≤ s) (hs5 : s ≤ 1 / 5) (hcs : s ^ 2 + c ^ 2 = 1)
    (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : 3 * s ^ 2 * δ < c ^ 2 := by
  have h1 : s ^ 2 ≤ 1 / 25 := by nlinarith
  have h2 : 3 * s ^ 2 * δ ≤ 3 * s ^ 2 := by nlinarith [sq_nonneg s]
  nlinarith

lemma comparison_sq {s c δ x a b : ℝ} (hs0 : 0 ≤ s) (hs5 : s ≤ 1 / 5) (hcs : s ^ 2 + c ^ 2 = 1)
    (hc : 0 < c) (hδ0 : 0 ≤ δ) (hx : 0 ≤ x) (h1 : x * x ≤ a ^ 2 + b ^ 2)
    (ha : a ^ 2 ≤ (s * δ) ^ 2) (hb : b ^ 2 ≤ (3 * s ^ 2 * δ / c) ^ 2) : x ≤ 6 / 5 * s * δ := by
  have h4 : (3 * s ^ 2 * δ / c) ^ 2 ≤ 3 / 8 * (s * δ) ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h24 : 24 * s ^ 2 ≤ c ^ 2 := by nlinarith
    have h5 : 0 ≤ s ^ 2 * δ ^ 2 := by positivity
    nlinarith
  have h6 : x ^ 2 ≤ (6 / 5 * s * δ) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 h6

lemma final_const {δ : ℝ} (hδ0 : 0 ≤ δ) : 6 / 5 * (Real.pi / 2) * δ ≤ 2 * δ := by
  have h := Real.pi_lt_d2
  have : 6 / 5 * (Real.pi / 2) ≤ 2 := by norm_num at h ⊢; linarith
  exact mul_le_mul_of_nonneg_right this hδ0

/-! ### Lemma 9.2 -/

section Main

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- **The amplified word** `(−V R Vᴴ R)^q V`, `R = 1 − 2JJᴴ`: `2q + 1` calls to `V` or `Vᴴ`
and `2q` reflections about the clean subspace, with the scalar `−1` once per pair. -/
noncomputable def oddAmp (q : ℕ) (V : Matrix m m ℂ) (J : Matrix m k ℂ) : Matrix m m ℂ :=
  ((-1 : ℂ) • (V * cleanRefl J * Vᴴ * cleanRefl J)) ^ q * V

lemma neg_conj_refl {V : Matrix m m ℂ} (hV : V * Vᴴ = 1) (J : Matrix m k ℂ) :
    (-1 : ℂ) • (V * cleanRefl J * Vᴴ * cleanRefl J) = gstep (V * J) J := by
  have e : V * cleanRefl J * Vᴴ = -((2 : ℂ) • (V * J * (V * J)ᴴ) - 1) := by
    rw [cleanRefl, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [gstep, e, Matrix.neg_mul, smul_neg, neg_smul, one_smul, neg_neg]

/-- `oddAmp q V J * J = G_X^q X` with `X = VJ`. -/
lemma oddAmp_mul_emb {V : Matrix m m ℂ} (hV : V * Vᴴ = 1) (q : ℕ) (J : Matrix m k ℂ) :
    oddAmp q V J * J = gstep (V * J) J ^ q * (V * J) := by
  rw [oddAmp, neg_conj_refl hV, Matrix.mul_assoc]

/-- **Lemma 9.2**, isometry form. Let `J` be an isometry, `V` and `U` unitaries,
`r = 2q + 1 ≥ 9`, `s = sin(π/(2r))` and `0 ≤ δ ≤ 1`. If `‖JᴴVJ − sU‖ ≤ sδ`, then the word of
`r` calls to `V` or `Vᴴ` and `r − 1` reflections is within `2δ` of `JU` on the full output. -/
theorem oddAmp_close {V : Matrix m m ℂ} (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1)
    {J : Matrix m k ℂ} (hJ : Jᴴ * J = 1) {U : Matrix k k ℂ} (hU1 : Uᴴ * U = 1)
    (hU2 : U * Uᴴ = 1) {q : ℕ} (hq : 4 ≤ q) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hF : ‖Jᴴ * V * J - (Real.sin (Real.pi / (2 * (2 * q + 1))) : ℂ) • U‖ ≤
      Real.sin (Real.pi / (2 * (2 * q + 1))) * δ) :
    ‖oddAmp q V J * J - J * U‖ ≤ 2 * δ := by
  set θ := Real.pi / (2 * (2 * q + 1)) with hθ
  set s := Real.sin θ with hs
  set c := Real.cos θ with hc
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  have hpi' := Real.pi_lt_d2
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ Real.pi / 18 := by
    rw [hθ]; apply div_le_div_of_nonneg_left hpi.le (by norm_num); linarith
  have hθ2 : θ < Real.pi / 2 := by linarith
  have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  have hsθ : s ≤ θ := Real.sin_le hθ0.le
  have hs5 : s ≤ 1 / 5 := by linarith
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  -- the isometry `X = VJ` and its block
  set X := V * J with hXdef
  have hX : Xᴴ * X = 1 := by
    rw [hXdef, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV1, Matrix.one_mul,
      hJ]
  set F := Jᴴ * X with hFdef
  have hF' : ‖F - (s : ℂ) • U‖ ≤ s * δ := by
    rw [hFdef, hXdef, ← Matrix.mul_assoc]; exact hF
  set K := Fᴴ * F - ((s ^ 2 : ℝ) : ℂ) • 1 with hKdef
  have hKsa : IsSelfAdjoint K := by
    rw [hKdef, IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
  have hKn : ‖K‖ ≤ 3 * s ^ 2 * δ := norm_gram_sub_le hU1 hU2 hs0.le hδ0 hδ1 hF'
  have hKc : ‖K‖ < c ^ 2 := hKn.trans_lt (gram_lt_c_sq hs0.le hs5 hcs hδ0 hδ1)
  obtain ⟨S⟩ := sqrtData hKsa hc0 hKc
  have hRR : S.R * S.R = 1 - Fᴴ * F := by
    rw [S.sq, hKdef, sub_sub_eq_add_sub, ← add_smul, ← Complex.ofReal_add, add_comm, hcs,
      Complex.ofReal_one, one_smul]
  set D := (1 - J * Jᴴ) * X * S.Ri with hDdef
  obtain ⟨hJD, hDD, hXdec⟩ :=
    failure_spec hJ hX hFdef hRR S.mul_inv S.inv_mul S.sa_inv hDdef
  -- the ideal output `P = JU` and the comparison isometry `Y`
  set P := J * U with hPdef
  have hPP : Pᴴ * P = 1 := by
    rw [hPdef, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul,
      hU1]
  have hPD : Pᴴ * D = 0 := by
    rw [hPdef, conjTranspose_mul, Matrix.mul_assoc, hJD, Matrix.mul_zero]
  have hDP : Dᴴ * P = 0 := by
    rw [← conjTranspose_conjTranspose (Dᴴ * P), conjTranspose_mul, conjTranspose_conjTranspose,
      hPD, conjTranspose_zero]
  have hDJ : Dᴴ * J = 0 := by
    rw [← conjTranspose_conjTranspose (Dᴴ * J), conjTranspose_mul, conjTranspose_conjTranspose,
      hJD, conjTranspose_zero]
  have hJP : J * Jᴴ * P = P := by
    rw [hPdef, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  set Y := (s : ℂ) • P + (c : ℂ) • D with hYdef
  have hst : ∀ x : ℝ, star (x : ℂ) = x := fun x => Complex.conj_ofReal x
  have hY : Yᴴ * Y = 1 := by
    rw [hYdef, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hst, hst]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPP,
      hPD, hDP, hDD, smul_zero, add_zero, zero_add, ← add_smul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      show s * s + c * c = 1 by linear_combination hcs, Complex.ofReal_one, one_smul]
  -- the comparison error
  have hXY : X - Y = J * (F - (s : ℂ) • U) + D * (S.R - (c : ℂ) • 1) := by
    conv_lhs => rw [hXdec]
    rw [hYdef, hPdef, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one]
    abel
  have hgram : (X - Y)ᴴ * (X - Y) = (F - (s : ℂ) • U)ᴴ * (F - (s : ℂ) • U) +
      (S.R - (c : ℂ) • 1)ᴴ * (S.R - (c : ℂ) • 1) := by
    rw [hXY, conjTranspose_add, conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add]
    rw [show (F - (s : ℂ) • U)ᴴ * Jᴴ * (J * (F - (s : ℂ) • U)) =
        (F - (s : ℂ) • U)ᴴ * (Jᴴ * J) * (F - (s : ℂ) • U) by simp only [Matrix.mul_assoc],
      show (F - (s : ℂ) • U)ᴴ * Jᴴ * (D * (S.R - (c : ℂ) • 1)) =
        (F - (s : ℂ) • U)ᴴ * (Jᴴ * D) * (S.R - (c : ℂ) • 1) by simp only [Matrix.mul_assoc],
      show (S.R - (c : ℂ) • 1)ᴴ * Dᴴ * (J * (F - (s : ℂ) • U)) =
        (S.R - (c : ℂ) • 1)ᴴ * (Dᴴ * J) * (F - (s : ℂ) • U) by simp only [Matrix.mul_assoc],
      show (S.R - (c : ℂ) • 1)ᴴ * Dᴴ * (D * (S.R - (c : ℂ) • 1)) =
        (S.R - (c : ℂ) • 1)ᴴ * (Dᴴ * D) * (S.R - (c : ℂ) • 1) by simp only [Matrix.mul_assoc],
      hJ, hJD, hDJ, hDD]
    simp
  have hRc : ‖S.R - (c : ℂ) • 1‖ ≤ 3 * s ^ 2 * δ / c :=
    S.near.trans (div_le_div_of_nonneg_right hKn hc0.le)
  have hXYn : ‖X - Y‖ ≤ 6 / 5 * s * δ := by
    have h1 : ‖X - Y‖ * ‖X - Y‖ ≤ ‖F - (s : ℂ) • U‖ ^ 2 + ‖S.R - (c : ℂ) • 1‖ ^ 2 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hgram]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose_mul_self]
      ring
    exact comparison_sq hs0.le hs5 hcs hc0 hδ0 (norm_nonneg _) h1
      (pow_le_pow_left₀ (norm_nonneg _) hF' 2) (pow_le_pow_left₀ (norm_nonneg _) hRc 2)
  -- the rotation and the accumulated error
  have hrot : gstep Y J ^ q * Y = P := by
    have h := gstep_pow hPP hDD hPD hJP hJD θ q
    rw [← hs, ← hc] at h
    rw [h]
    have : (2 * (q : ℝ) + 1) * θ = Real.pi / 2 := by rw [hθ]; field_simp
    rw [this, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  have hacc := norm_gstep_pow_sub_le hX hY hJ q
  rw [hrot] at hacc
  rw [oddAmp_mul_emb hV2, ← hXdef]
  have hrs : (2 * (q : ℝ) + 1) * s ≤ Real.pi / 2 := by
    calc (2 * (q : ℝ) + 1) * s ≤ (2 * (q : ℝ) + 1) * θ := by gcongr
      _ = Real.pi / 2 := by rw [hθ]; field_simp
  calc ‖gstep X J ^ q * X - P‖ ≤ (2 * q + 1) * ‖X - Y‖ := hacc
    _ ≤ (2 * q + 1) * (6 / 5 * s * δ) := by gcongr
    _ = 6 / 5 * ((2 * q + 1) * s) * δ := by ring
    _ ≤ 6 / 5 * (Real.pi / 2) * δ := by gcongr
    _ ≤ 2 * δ := final_const hδ0

/-- **Lemma 9.2**: the amplified word is within full-output diamond distance `4δ` of the ideal
isometry `JU`. -/
theorem oddAmp_diamond {V : Matrix m m ℂ} (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1)
    {J : Matrix m k ℂ} (hJ : Jᴴ * J = 1) {U : Matrix k k ℂ} (hU1 : Uᴴ * U = 1)
    (hU2 : U * Uᴴ = 1) {q : ℕ} (hq : 4 ≤ q) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hF : ‖Jᴴ * V * J - (Real.sin (Real.pi / (2 * (2 * q + 1))) : ℂ) • U‖ ≤
      Real.sin (Real.pi / (2 * (2 * q + 1))) * δ) :
    DiamondLE (oddAmp q V J * J) (J * U) (4 * δ) := by
  have h := oddAmp_close hV1 hV2 hJ hU1 hU2 hq hδ0 hδ1 hF
  have hX : (V * J)ᴴ * (V * J) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV1, Matrix.one_mul, hJ]
  have hA : ‖oddAmp q V J * J‖ ≤ 1 := by
    rw [oddAmp_mul_emb hV2]
    calc ‖gstep (V * J) J ^ q * (V * J)‖ ≤ ‖gstep (V * J) J ^ q‖ * ‖V * J‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 := by
          gcongr
          · exact norm_pow_le_one (norm_gstep_le hX hJ) q
          · exact l2_opNorm_le_one_of_isometry hX
      _ = 1 := one_mul 1
  have hB : ‖J * U‖ ≤ 1 := l2_opNorm_le_one_of_isometry (by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul, hU1])
  have := diamondLE_of_norm_sub_le hA hB h
  rwa [show 2 * (2 * δ) = 4 * δ by ring] at this

end Main
end OddAmp

end Graded
