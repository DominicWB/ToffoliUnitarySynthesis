import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The squared overlap of a uniformly random unit vector with a fixed one

A uniformly random unit vector of a complex space of dimension `a` is a standard complex Gaussian
vector divided by its norm. Its squared overlap with a fixed unit vector is at least `1 - ε` with
probability `ε ^ (a - 1)`, Eq. (295) of the paper.

* `stdGaussian_complex_tail`: `P[c ≤ ‖z‖²] = exp (-c / 2)` for one complex coordinate.
* `gaussian_cap_coord`: the probability for the first basis vector.
* `gaussian_cap_le`: the bound for every fixed vector of norm at most one.
* `gaussian_cap_eq`, `uniform_unit_cap`: the exact value for every fixed unit vector.
-/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal ENNReal Topology

namespace Graded.Paper.OutputStateCount

section GaussianHelpers

/-- Restrict a complex linear isometry equivalence to a real linear isometry equivalence. -/
def toRealLIE {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) : E ≃ₗᵢ[ℝ] F where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' r x := by
    change e (r • x) = r • e x
    rw [← algebraMap_smul ℂ r x, ← algebraMap_smul ℂ r (e x), e.map_smul]
  norm_map' := e.norm_map

@[simp]
lemma toRealLIE_apply {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (x : E) :
    toRealLIE e x = e x := rfl

/-- The standard Gaussian on `EuclideanSpace ℂ (Fin a)` is the pushforward of the product of
`a` independent copies of `stdGaussian ℂ` under `WithLp.toLp 2`. -/
lemma map_pi_stdGaussian_complex (a : ℕ) :
    (Measure.pi (fun _ : Fin a => stdGaussian ℂ)).map (WithLp.toLp 2) =
      stdGaussian (EuclideanSpace ℂ (Fin a)) := by
  haveI : IsProbabilityMeasure
      ((Measure.pi (fun _ : Fin a => stdGaussian ℂ)).map (WithLp.toLp 2)) :=
    Measure.isProbabilityMeasure_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
  apply Measure.ext_of_charFun (E := EuclideanSpace ℂ (Fin a))
  ext t
  rw [charFun_pi, charFun_stdGaussian]
  simp_rw [charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  simp_rw [← Complex.ofReal_pow]
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  simp [neg_div, Finset.sum_div, Finset.sum_neg_distrib]

lemma euclidean_real_inner_eq_re {m : ℕ} (a b : EuclideanSpace ℂ (Fin m)) :
    @inner ℝ _ _ a b = (⟪a, b⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [real_inner_eq_re_inner ℂ]

/-- Splitting `stdGaussian (EuclideanSpace ℂ (Fin (d + 1)))` into coordinate `0` and the remaining
`d` coordinates via `Fin.cons`. -/
lemma map_prod_stdGaussian_complex_cons (d : ℕ) :
    ((stdGaussian ℂ).prod (Measure.pi (fun _ : Fin d => stdGaussian ℂ))).map
      (fun p : ℂ × (Fin d → ℂ) => WithLp.toLp 2 (Fin.cons p.1 p.2)) =
      stdGaussian (EuclideanSpace ℂ (Fin (d + 1))) := by
  set ψ : ℂ × (Fin d → ℂ) → EuclideanSpace ℂ (Fin (d + 1)) :=
    fun p => WithLp.toLp 2 (Fin.cons p.1 p.2)
  have hψ_cont : Continuous ψ := by
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · exact continuous_fst
    · exact (continuous_apply k).comp continuous_snd
  haveI : IsProbabilityMeasure
      (((stdGaussian ℂ).prod (Measure.pi (fun _ : Fin d => stdGaussian ℂ))).map ψ) :=
    Measure.isProbabilityMeasure_map hψ_cont.measurable.aemeasurable
  apply Measure.ext_of_charFun (E := EuclideanSpace ℂ (Fin (d + 1)))
  ext t
  rw [charFun_stdGaussian, charFun_apply]
  have hfm : AEStronglyMeasurable
      (fun x : EuclideanSpace ℂ (Fin (d + 1)) => Complex.exp ((@inner ℝ _ _ x t : ℂ) * Complex.I))
      (((stdGaussian ℂ).prod (Measure.pi (fun _ : Fin d => stdGaussian ℂ))).map ψ) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_id.inner (𝕜 := ℝ) continuous_const)).mul continuous_const)).aestronglyMeasurable
  rw [integral_map hψ_cont.measurable.aemeasurable hfm]
  have hinner : ∀ p : ℂ × (Fin d → ℂ),
      @inner ℝ _ _ (ψ p) t =
        @inner ℝ _ _ p.1 (t 0) + ∑ k : Fin d, @inner ℝ _ _ (p.2 k) (t k.succ) := by
    intro p
    rw [euclidean_real_inner_eq_re, PiLp.inner_apply, Fin.sum_univ_succ, Complex.add_re,
      Complex.re_sum]
    have h0' : @inner ℝ _ _ p.1 (t 0) = (⟪p.1, t 0⟫_ℂ).re := by
      simp [real_inner_eq_re_inner ℂ]
    have hk' : ∀ k : Fin d, @inner ℝ _ _ (p.2 k) (t k.succ) = (⟪p.2 k, t k.succ⟫_ℂ).re := fun k => by
      simp [real_inner_eq_re_inner ℂ]
    rw [h0']
    simp_rw [hk']
    rfl
  have hexp : ∀ p : ℂ × (Fin d → ℂ),
      Complex.exp ((@inner ℝ _ _ (ψ p) t : ℂ) * Complex.I) =
        Complex.exp ((@inner ℝ _ _ p.1 (t 0) : ℂ) * Complex.I) *
          ∏ k : Fin d, Complex.exp ((@inner ℝ _ _ (p.2 k) (t k.succ) : ℂ) * Complex.I) := by
    intro p
    rw [hinner p, Complex.ofReal_add, Complex.ofReal_sum, add_mul, Complex.exp_add,
      Finset.sum_mul, Complex.exp_sum]
  simp_rw [hexp]
  rw [integral_prod_mul (f := fun z : ℂ => Complex.exp ((@inner ℝ _ _ z (t 0) : ℂ) * Complex.I))
    (g := fun w : Fin d → ℂ =>
      ∏ k : Fin d, Complex.exp ((@inner ℝ _ _ (w k) (t k.succ) : ℂ) * Complex.I))]
  rw [integral_fintype_prod_eq_prod
    (f := fun (k : Fin d) (z : ℂ) => Complex.exp ((@inner ℝ _ _ z (t k.succ) : ℂ) * Complex.I))]
  have h0 : ∫ z : ℂ, Complex.exp ((@inner ℝ _ _ z (t 0) : ℂ) * Complex.I) ∂(stdGaussian ℂ) =
      charFun (stdGaussian ℂ) (t 0) := (charFun_apply (t 0)).symm
  have hk : ∀ k : Fin d,
      ∫ z : ℂ, Complex.exp ((@inner ℝ _ _ z (t k.succ) : ℂ) * Complex.I) ∂(stdGaussian ℂ) =
        charFun (stdGaussian ℂ) (t k.succ) :=
    fun k => (charFun_apply (t k.succ)).symm
  rw [h0]
  simp_rw [hk, charFun_stdGaussian, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp_rw [← Complex.ofReal_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Complex.ofReal_add, Complex.ofReal_sum]
  simp only [neg_div, Finset.sum_div, Finset.sum_neg_distrib, add_div]
  ring

/-- `{0}` has `stdGaussian ℂ`-measure zero. -/
lemma stdGaussian_complex_singleton_zero :
    stdGaussian ℂ ({0} : Set ℂ) = 0 := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI]
  set φ : (Fin 2 → ℝ) → ℂ := fun x => ∑ i : Fin 2, x i • Complex.orthonormalBasisOneI i
  have hφ_meas : Measurable φ :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const).measurable
  rw [Measure.map_apply hφ_meas (measurableSet_singleton 0)]
  have hsub : φ ⁻¹' ({0} : Set ℂ) ⊆ ({0} : Set (Fin 2 → ℝ)) := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
    have hrepr : φ x = Complex.orthonormalBasisOneI.repr.symm (WithLp.toLp 2 x) :=
      Complex.orthonormalBasisOneI.sum_repr_symm (WithLp.toLp 2 x)
    rw [hrepr, LinearIsometryEquiv.map_eq_zero_iff] at hx
    ext i
    exact congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v i) hx
  haveI : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  haveI : NullSingletonClass (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)) :=
    Measure.pi_nullSingletonClass (0 : Fin 2)
  exact measure_mono_null hsub (measure_singleton 0)

/-- `{0}` has `stdGaussian`-measure zero on `EuclideanSpace ℂ (Fin (d + 1))`. -/
lemma stdGaussian_euclidean_singleton_zero (d : ℕ) :
    stdGaussian (EuclideanSpace ℂ (Fin (d + 1))) ({0} : Set (EuclideanSpace ℂ (Fin (d + 1)))) = 0 := by
  rw [← map_pi_stdGaussian_complex (d + 1)]
  rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable (measurableSet_singleton 0)]
  have hsub : (WithLp.toLp 2 : (Fin (d + 1) → ℂ) → EuclideanSpace ℂ (Fin (d + 1))) ⁻¹' {0} ⊆
      Function.eval (0 : Fin (d + 1)) ⁻¹' ({0} : Set ℂ) := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
    exact congr_arg (fun v : EuclideanSpace ℂ (Fin (d + 1)) => v 0) hx
  exact measure_mono_null hsub
    (Measure.pi_eval_preimage_null (fun _ : Fin (d + 1) => stdGaussian ℂ)
      (i := (0 : Fin (d + 1))) stdGaussian_complex_singleton_zero)

/-- For `t < 1/2` this is the exact moment `E[exp (t * x^2)]` of a real standard Gaussian variable.
For `t ≥ 1/2` the moment is infinite, and both sides are zero by the conventions of Lean for the
integral of a function that is not integrable, for division by zero and for the square root of a
negative number. -/
lemma integral_exp_mul_sq_gaussianReal (t : ℝ) :
    ∫ x : ℝ, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1 / 2 - t)) := by
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  have heq : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2)) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
    ext x
    rw [smul_eq_mul, gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integral_const_mul, integral_gaussian]

/-- Exact exponential-square moment of `stdGaussian ℂ`: `E[exp (t * ‖z‖^2)] = (1 - 2 * t)⁻¹`. -/
lemma integral_exp_mul_norm_sq_stdGaussian_complex {t : ℝ} (ht : t < 1 / 2) :
    ∫ z : ℂ, Real.exp (t * ‖z‖ ^ 2) ∂(stdGaussian ℂ) = (1 - 2 * t)⁻¹ := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI]
  set φ : (Fin 2 → ℝ) → ℂ := fun x => ∑ i : Fin 2, x i • Complex.orthonormalBasisOneI i
  have hφ_meas : Measurable φ :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const).measurable
  have hcont : Continuous (fun z : ℂ => Real.exp (t * ‖z‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  rw [integral_map hφ_meas.aemeasurable hcont.aestronglyMeasurable]
  have hcomp : (fun x : Fin 2 → ℝ => Real.exp (t * ‖φ x‖ ^ 2)) =
      fun x : Fin 2 → ℝ => ∏ i : Fin 2, Real.exp (t * (x i) ^ 2) := by
    ext x
    have hnorm : ‖φ x‖ ^ 2 = ∑ i : Fin 2, (x i) ^ 2 := by
      have hrepr : φ x = Complex.orthonormalBasisOneI.repr.symm (WithLp.toLp 2 x) :=
        Complex.orthonormalBasisOneI.sum_repr_symm (WithLp.toLp 2 x)
      rw [hrepr, LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
    rw [hnorm, Finset.mul_sum, Real.exp_sum]
  rw [hcomp, integral_fintype_prod_eq_pow (f := fun x : ℝ => Real.exp (t * x ^ 2)), Fintype.card_fin,
    integral_exp_mul_sq_gaussianReal t, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (div_nonneg Real.pi_pos.le (by linarith))]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (1 / 2 : ℝ) - t ≠ 0 := by linarith
  have h2 : (1 : ℝ) - 2 * t ≠ 0 := by linarith
  field_simp [hpi, h1, h2]

/-- Exact 1D complex Gaussian tail: `P_{z ~ stdGaussian ℂ}[‖z‖^2 ≥ c] = exp(-c / 2)` for `c ≥ 0`. -/
lemma stdGaussian_complex_tail {c : ℝ} (hc : 0 ≤ c) :
    (stdGaussian ℂ).real {z : ℂ | c ≤ ‖z‖ ^ 2} = Real.exp (-c / 2) := by
  set S : Set ℂ := {z : ℂ | c ≤ ‖z‖ ^ 2}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const (continuous_norm.pow 2)).measurableSet
  rw [← integral_indicator_one hS_meas]
  -- Express `stdGaussian ℂ` as pushforward of `(gaussianReal 0 1).prod (gaussianReal 0 1)`
  set e : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have he_cont : Continuous e :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hlaw : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map e = stdGaussian ℂ := by
    haveI : IsProbabilityMeasure (((gaussianReal 0 1).prod (gaussianReal 0 1)).map e) :=
      Measure.isProbabilityMeasure_map he_cont.measurable.aemeasurable
    apply Measure.ext_of_charFun (E := ℂ)
    ext t
    rw [charFun_stdGaussian, charFun_apply]
    have hfm : AEStronglyMeasurable
        (fun x : ℂ => Complex.exp ((@inner ℝ _ _ x t : ℂ) * Complex.I))
        (((gaussianReal 0 1).prod (gaussianReal 0 1)).map e) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_id.inner (𝕜 := ℝ) continuous_const)).mul continuous_const)).aestronglyMeasurable
    rw [integral_map he_cont.measurable.aemeasurable hfm]
    have hinner : ∀ p : ℝ × ℝ, @inner ℝ _ _ (e p) t = t.re * p.1 + t.im * p.2 := by
      intro p
      rw [real_inner_eq_re_inner ℂ]
      simp [e, RCLike.inner_apply, Complex.mul_re]
    have hexp : ∀ p : ℝ × ℝ,
        Complex.exp ((@inner ℝ _ _ (e p) t : ℂ) * Complex.I) =
          Complex.exp (((t.re * p.1 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((t.im * p.2 : ℝ) : ℂ) * Complex.I) := by
      intro p
      rw [hinner p, Complex.ofReal_add, add_mul, Complex.exp_add]
    simp_rw [hexp]
    rw [integral_prod_mul (f := fun x : ℝ => Complex.exp (((t.re * x : ℝ) : ℂ) * Complex.I))
      (g := fun y : ℝ => Complex.exp (((t.im * y : ℝ) : ℂ) * Complex.I))]
    have hcf : ∀ a : ℝ, ∫ x : ℝ, Complex.exp (((a * x : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
        charFun (gaussianReal 0 1) a := by
      intro a
      rw [charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [mul_comm]
    rw [hcf t.re, hcf t.im, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    simp_rw [← Complex.ofReal_pow]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
    ring
  have hS_ind : AEStronglyMeasurable (S.indicator (1 : ℂ → ℝ))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map e) :=
    aestronglyMeasurable_const.indicator hS_meas
  rw [← hlaw, integral_map he_cont.measurable.aemeasurable hS_ind]
  -- Unfold `(gaussianReal 0 1).prod (gaussianReal 0 1)` as density against Lebesgue on `ℝ × ℝ`
  have h1d : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hdens_prod :
      (gaussianReal 0 1).prod (gaussianReal 0 1) =
        (volume : Measure (ℝ × ℝ)).withDensity
          (fun p : ℝ × ℝ => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) := by
    rw [h1d, MeasureTheory.prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1)]
    rfl
  have hdens_meas : Measurable (fun p : ℝ × ℝ => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  rw [hdens_prod, integral_withDensity_eq_integral_toReal_smul hdens_meas
    (ae_of_all _ fun p => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top)]
  -- Apply polar coordinates on `ℝ × ℝ`
  let f : ℝ × ℝ → ℝ := fun p =>
    (gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2).toReal • S.indicator (1 : ℂ → ℝ) (e p)
  change ∫ p : ℝ × ℝ, f p ∂volume = Real.exp (-c / 2)
  rw [← integral_comp_polarCoord_symm f]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  have hsimp : ∀ p : ℝ × ℝ, p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi →
      p.1 • f (polarCoord.symm p) =
        ((2 * Real.pi)⁻¹ * (if c ≤ p.1 ^ 2 then p.1 * Real.exp (-p.1 ^ 2 / 2) else 0)) *
          (1 : ℝ) := by
    intro ⟨r, θ⟩ ⟨hr, _⟩
    have hr0 : 0 < r := hr
    dsimp [f, polarCoord]
    rw [ENNReal.toReal_mul, toReal_gaussianPDF, toReal_gaussianPDF,
      gaussianPDFReal, gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hnorm : ‖e (r * Real.cos θ, r * Real.sin θ)‖ ^ 2 = r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [e, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hsq_sum : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hpdf_prod :
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r * Real.cos θ) ^ 2 / 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r * Real.sin θ) ^ 2 / 2)) =
          (2 * Real.pi)⁻¹ * Real.exp (-r ^ 2 / 2) := by
      rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add]
      congr 2
      linarith
    have hind : S.indicator (1 : ℂ → ℝ) (e (r * Real.cos θ, r * Real.sin θ)) =
        if c ≤ r ^ 2 then 1 else 0 := by
      simp [S, Set.indicator, hnorm]
    rw [hpdf_prod, hind]
    split_ifs <;> ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hsimp]
  rw [Measure.volume_eq_prod,
    setIntegral_prod_mul
      (f := fun r : ℝ => (2 * Real.pi)⁻¹ * if c ≤ r ^ 2 then r * Real.exp (-r ^ 2 / 2) else 0)
      (g := fun _ : ℝ => (1 : ℝ))]
  have htheta : ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  rw [htheta, integral_const_mul]
  have hcancel : (2 * Real.pi)⁻¹ *
      (∫ r in Set.Ioi (0 : ℝ), if c ≤ r ^ 2 then r * Real.exp (-r ^ 2 / 2) else 0) *
      (2 * Real.pi) =
      ∫ r in Set.Ioi (0 : ℝ), if c ≤ r ^ 2 then r * Real.exp (-r ^ 2 / 2) else 0 := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi]
  rw [hcancel]
  -- Reduce to `∫ r in Ioi (Real.sqrt c), r * exp(-r^2 / 2)`
  have hset_eq :
      (∫ r in Set.Ioi (0 : ℝ), if c ≤ r ^ 2 then r * Real.exp (-r ^ 2 / 2) else 0) =
        ∫ r in Set.Ioi (Real.sqrt c), r * Real.exp (-r ^ 2 / 2) := by
    have h1 : ∀ r ∈ Set.Ioi (0 : ℝ),
        (if c ≤ r ^ 2 then r * Real.exp (-r ^ 2 / 2) else 0) =
          (Set.Ici (Real.sqrt c)).indicator (fun r => r * Real.exp (-r ^ 2 / 2)) r := by
      intro r hr
      have hr0 : 0 ≤ r := le_of_lt hr
      have hiff : c ≤ r ^ 2 ↔ Real.sqrt c ≤ r := by
        rw [Real.sqrt_le_iff]
        exact ⟨fun h => ⟨hr0, h⟩, fun h => h.2⟩
      simp [Set.indicator, hiff]
    rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Ici]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.sqrt c) =
        if c = 0 then Set.Ioi (0 : ℝ) else Set.Ici (Real.sqrt c) := by
      split_ifs with hc0
      · subst hc0; simp [Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self]
      · have hpos : 0 < Real.sqrt c := Real.sqrt_pos.mpr (lt_of_le_of_ne hc (Ne.symm hc0))
        exact Set.inter_eq_right.mpr fun x hx => lt_of_lt_of_le hpos hx
    rw [hinter]
    split_ifs with hc0
    · subst hc0; simp
    · exact integral_Ici_eq_integral_Ioi
  rw [hset_eq]
  -- Evaluate `∫ r in Ioi (Real.sqrt c), r * exp(-r^2 / 2) = exp(-c / 2)` by FTC
  have hderiv : ∀ r ∈ Set.Ici (Real.sqrt c),
      HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) (r * Real.exp (-r ^ 2 / 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-r) r := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      have h2 := hp.neg.div_const 2
      have heq : -(2 * r) / 2 = -r := by ring
      rwa [heq] at h2
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2))
        (Real.exp (-r ^ 2 / 2) * (-r)) r := h1.exp
    have h3 := h2.neg
    have heq : -(Real.exp (-r ^ 2 / 2) * -r) = r * Real.exp (-r ^ 2 / 2) := by ring
    rwa [heq] at h3
  have htend : Tendsto (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
      have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hdiv : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
        hsq.atTop_div_const (by norm_num : (0 : ℝ) < 2)
      have hcomp : (fun x : ℝ => -x ^ 2 / 2) = (fun y : ℝ => -y) ∘ (fun x : ℝ => x ^ 2 / 2) := by
        funext x; simp [neg_div]
      rw [hcomp]
      exact tendsto_neg_atTop_atBot.comp hdiv
    simpa using (Real.tendsto_exp_atBot.comp hneg).neg
  have hnonneg : ∀ r ∈ Set.Ioi (Real.sqrt c), 0 ≤ r * Real.exp (-r ^ 2 / 2) := by
    intro r hr
    have hr0 : 0 ≤ r := le_trans (Real.sqrt_nonneg c) (le_of_lt hr)
    positivity
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [hftc, zero_sub, neg_neg, Real.sq_sqrt hc]

/-- Exact single-column complex Gaussian spherical-cap probability aligned with coordinate `0`:
`P[(1 - ε) ‖z‖^2 ≤ ‖z 0‖^2] = ε^d` for all `0 < ε < 1`. -/
theorem gaussian_cap_coord (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (stdGaussian (EuclideanSpace ℂ (Fin (d + 1)))).real
      {z : EuclideanSpace ℂ (Fin (d + 1)) | (1 - ε) * ‖z‖ ^ 2 ≤ ‖z 0‖ ^ 2} = ε ^ d := by
  set E := EuclideanSpace ℂ (Fin (d + 1))
  set C₀ : Set E := {z : E | (1 - ε) * ‖z‖ ^ 2 ≤ ‖z 0‖ ^ 2}
  have hC₀_meas : MeasurableSet C₀ :=
    (isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (d + 1))).continuous.norm.pow 2)).measurableSet
  set ν_d : Measure (Fin d → ℂ) := Measure.pi (fun _ : Fin d => stdGaussian ℂ)
  set ψ : ℂ × (Fin d → ℂ) → E := fun p => WithLp.toLp 2 (Fin.cons p.1 p.2)
  have hψ_cont : Continuous ψ := by
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · exact continuous_fst
    · exact (continuous_apply k).comp continuous_snd
  have hC₀_ind : AEStronglyMeasurable (C₀.indicator (1 : E → ℝ))
      (((stdGaussian ℂ).prod ν_d).map ψ) :=
    aestronglyMeasurable_const.indicator hC₀_meas
  rw [← integral_indicator_one hC₀_meas, ← map_prod_stdGaussian_complex_cons d]
  change ∫ x : E, C₀.indicator (1 : E → ℝ) x ∂(((stdGaussian ℂ).prod ν_d).map ψ) = ε ^ d
  rw [integral_map hψ_cont.measurable.aemeasurable hC₀_ind]
  set α : ℝ := (1 - ε) / ε
  have hα_pos : 0 < α := div_pos (by linarith) hε0
  have hmem_iff : ∀ p : ℂ × (Fin d → ℂ),
      ψ p ∈ C₀ ↔ α * (∑ k : Fin d, ‖p.2 k‖ ^ 2) ≤ ‖p.1‖ ^ 2 := by
    intro ⟨z₀, w⟩
    simp only [C₀, Set.mem_setOf_eq]
    have hnorm : ‖ψ (z₀, w)‖ ^ 2 = ‖z₀‖ ^ 2 + ∑ k : Fin d, ‖w k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [ψ]
    have hcoord0 : (ψ (z₀, w)) 0 = z₀ := rfl
    rw [hnorm, hcoord0]
    dsimp [α]
    constructor <;> intro h
    · rw [div_mul_eq_mul_div, div_le_iff₀ hε0]; linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ hε0] at h; linarith
  have hint : Integrable (fun p : ℂ × (Fin d → ℂ) => C₀.indicator (1 : E → ℝ) (ψ p))
      ((stdGaussian ℂ).prod ν_d) := by
    have hpre : MeasurableSet (ψ ⁻¹' C₀) := hψ_cont.measurable hC₀_meas
    have heq : (fun p : ℂ × (Fin d → ℂ) => C₀.indicator (1 : E → ℝ) (ψ p)) =
        (ψ ⁻¹' C₀).indicator (1 : ℂ × (Fin d → ℂ) → ℝ) := by
      ext p; simp [Set.indicator]
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator hpre
  rw [integral_prod_symm _ hint]
  have hinner : ∀ w : Fin d → ℂ,
      ∫ z₀ : ℂ, C₀.indicator (1 : E → ℝ) (ψ (z₀, w)) ∂(stdGaussian ℂ) =
        ∏ k : Fin d, Real.exp (-(α / 2) * ‖w k‖ ^ 2) := by
    intro w
    set c : ℝ := α * ∑ k : Fin d, ‖w k‖ ^ 2
    have hc : 0 ≤ c := mul_nonneg hα_pos.le (Finset.sum_nonneg fun k _ => sq_nonneg _)
    have hEq :
        (∫ z₀ : ℂ, C₀.indicator (1 : E → ℝ) (ψ (z₀, w)) ∂(stdGaussian ℂ)) =
          ∫ z₀ : ℂ, ({z₀ : ℂ | c ≤ ‖z₀‖ ^ 2}).indicator (1 : ℂ → ℝ) z₀ ∂(stdGaussian ℂ) := by
      congr 1; funext z₀
      simp [Set.indicator, hmem_iff (z₀, w), c]
    have hmeas_c : MeasurableSet {z₀ : ℂ | c ≤ ‖z₀‖ ^ 2} :=
      (isClosed_le continuous_const (continuous_norm.pow 2)).measurableSet
    rw [hEq, integral_indicator_one hmeas_c, stdGaussian_complex_tail hc]
    dsimp [c]
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    ring
  simp_rw [hinner]
  rw [integral_fintype_prod_eq_pow (f := fun z : ℂ => Real.exp (-(α / 2) * ‖z‖ ^ 2)),
    Fintype.card_fin]
  have ht : -(α / 2) < 1 / 2 := by linarith
  rw [integral_exp_mul_norm_sq_stdGaussian_complex ht]
  congr 1
  dsimp [α]
  rw [inv_eq_iff_eq_inv]
  field_simp [hε0.ne']
  ring

/-- For a standard complex Gaussian vector `g` in dimension `d + 1` and a fixed unit vector `q`, the
probability that `‖⟪g, q⟫‖² ≥ (1 - ε) ‖g‖²` is exactly `ε ^ d`: rotate `q` to the first basis
vector. -/
theorem gaussian_cap_eq (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (q : EuclideanSpace ℂ (Fin (d + 1))) (hq_norm : ‖q‖ = 1) :
    (stdGaussian (EuclideanSpace ℂ (Fin (d + 1)))).real
      {g : EuclideanSpace ℂ (Fin (d + 1)) | (1 - ε) * ‖g‖ ^ 2 ≤ ‖⟪g, q⟫_ℂ‖ ^ 2} = ε ^ d := by
  let E := EuclideanSpace ℂ (Fin (d + 1))
  let μ : Measure E := stdGaussian E
  have hon : Orthonormal ℂ (({(0 : Fin (d + 1))} : Set (Fin (d + 1))).restrict
      (fun _ : Fin (d + 1) => q)) := by
    refine ⟨fun i => hq_norm, fun i j hij => ?_⟩
    exfalso
    apply hij
    apply Subtype.ext
    have hi : i.1 = 0 := Set.mem_singleton_iff.mp i.2
    have hj : j.1 = 0 := Set.mem_singleton_iff.mp j.2
    exact hi.trans hj.symm
  obtain ⟨c, hc⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin (d + 1)))
  have hc0 : c 0 = q := hc 0 (Set.mem_singleton 0)
  let C₀ : Set E := {z : E | (1 - ε) * ‖z‖ ^ 2 ≤ ‖z 0‖ ^ 2}
  have hC₀_meas : MeasurableSet C₀ :=
    (isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (d + 1))).continuous.norm.pow 2)).measurableSet
  have hpre : {g : E | (1 - ε) * ‖g‖ ^ 2 ≤ ‖⟪g, q⟫_ℂ‖ ^ 2} = c.repr ⁻¹' C₀ := by
    ext g
    change (1 - ε) * ‖g‖ ^ 2 ≤ ‖⟪g, q⟫_ℂ‖ ^ 2 ↔ (1 - ε) * ‖c.repr g‖ ^ 2 ≤ ‖(c.repr g) 0‖ ^ 2
    rw [c.repr.norm_map, c.repr_apply_apply, hc0, ← inner_conj_symm, RCLike.norm_conj]
  have hmap : μ.map (toRealLIE c.repr) = μ := stdGaussian_map (toRealLIE c.repr)
  have hmeas_eq : μ.real (c.repr ⁻¹' C₀) = μ.real C₀ := by
    have h1 : (μ.map (toRealLIE c.repr)).real C₀ = μ.real (toRealLIE c.repr ⁻¹' C₀) :=
      map_measureReal_apply (toRealLIE c.repr).continuous.measurable hC₀_meas
    rw [hmap] at h1
    simpa only [Set.preimage, toRealLIE_apply] using h1.symm
  change μ.real {g : E | (1 - ε) * ‖g‖ ^ 2 ≤ ‖⟪g, q⟫_ℂ‖ ^ 2} = _
  rw [hpre, hmeas_eq]
  exact gaussian_cap_coord d hε0 hε1

/-- The bound for a fixed vector `p` with `‖p‖ ≤ 1`, such as the projection of a unit vector:
`P[(1 - ε) ‖g‖^2 ≤ ‖⟪g, p⟫_ℂ‖^2] ≤ ε^d` for all `0 < ε < 1`. -/
theorem gaussian_cap_le (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (p : EuclideanSpace ℂ (Fin (d + 1))) (hp : ‖p‖ ≤ 1) :
    (stdGaussian (EuclideanSpace ℂ (Fin (d + 1)))).real
      {g : EuclideanSpace ℂ (Fin (d + 1)) | (1 - ε) * ‖g‖ ^ 2 ≤ ‖⟪g, p⟫_ℂ‖ ^ 2} ≤
      ε ^ d := by
  let E := EuclideanSpace ℂ (Fin (d + 1))
  let μ : Measure E := stdGaussian E
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (stdGaussian E))
  let C : Set E := {g : E | (1 - ε) * ‖g‖ ^ 2 ≤ ‖⟪g, p⟫_ℂ‖ ^ 2}
  by_cases hp0 : p = 0
  · have hsub : C ⊆ ({0} : Set E) := by
      intro g hg
      simp only [C, hp0, inner_zero_right, norm_zero, sq, mul_zero, Set.mem_setOf_eq] at hg
      have h1e : 0 < 1 - ε := by linarith
      have hg0 : ‖g‖ * ‖g‖ ≤ 0 := nonpos_of_mul_nonpos_right hg h1e
      have hgn : ‖g‖ = 0 := by nlinarith [norm_nonneg g]
      exact Set.mem_singleton_iff.mpr (norm_eq_zero.mp hgn)
    have hzero : μ.real C = 0 :=
      measureReal_mono_null hsub
        (by rw [measureReal_def, stdGaussian_euclidean_singleton_zero, ENNReal.toReal_zero])
    change μ.real C ≤ _
    rw [hzero]
    positivity
  · let q : E := (‖p‖⁻¹ : ℝ) • p
    have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hq_norm : ‖q‖ = 1 := by
      dsimp [q]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpn.le), inv_mul_cancel₀ hpn.ne']
    have hsub : C ⊆ {g : E | (1 - ε) * ‖g‖ ^ 2 ≤ ‖⟪g, q⟫_ℂ‖ ^ 2} := by
      intro g hg
      simp only [C, Set.mem_setOf_eq] at hg ⊢
      have hinner : ⟪g, p⟫_ℂ = (‖p‖ : ℂ) * ⟪g, q⟫_ℂ := by
        have hpq : p = (‖p‖ : ℝ) • q := by
          dsimp [q]
          rw [smul_smul, mul_inv_cancel₀ hpn.ne', one_smul]
        conv_lhs => rw [hpq]
        rw [← algebraMap_smul ℂ ‖p‖ q, inner_smul_right]
        rfl
      have hnorm_le : ‖⟪g, p⟫_ℂ‖ ≤ ‖⟪g, q⟫_ℂ‖ := by
        rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpn.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hp
      exact hg.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)
    exact (measureReal_mono hsub).trans (gaussian_cap_eq d hε0 hε1 q hq_norm).le

/-- **Probability of a large overlap for a uniformly random unit vector**, Eq. (295): if `g` is a
standard complex Gaussian vector in dimension `d + 1`, its normalisation `g / ‖g‖` has squared
overlap at least `1 - ε` with a fixed unit vector with probability exactly `ε ^ d`. -/
theorem uniform_unit_cap (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (q : EuclideanSpace ℂ (Fin (d + 1))) (hq : ‖q‖ = 1) :
    ((stdGaussian (EuclideanSpace ℂ (Fin (d + 1)))).map fun g => (‖g‖⁻¹ : ℝ) • g).real
      {x | 1 - ε ≤ ‖⟪x, q⟫_ℂ‖ ^ 2} = ε ^ d := by
  have hn : Measurable fun g : EuclideanSpace ℂ (Fin (d + 1)) => (‖g‖⁻¹ : ℝ) • g :=
    measurable_norm.inv.smul measurable_id
  have hm : MeasurableSet {x : EuclideanSpace ℂ (Fin (d + 1)) | 1 - ε ≤ ‖⟪x, q⟫_ℂ‖ ^ 2} :=
    (isClosed_le continuous_const
      ((continuous_id.inner (𝕜 := ℂ) continuous_const).norm.pow 2)).measurableSet
  rw [map_measureReal_apply hn hm, ← gaussian_cap_eq d hε0 hε1 q hq]
  refine measureReal_congr ?_
  have h0 : ∀ᵐ g ∂(stdGaussian (EuclideanSpace ℂ (Fin (d + 1)))), g ≠ 0 := by
    rw [ae_iff]
    simpa using stdGaussian_euclidean_singleton_zero d
  filter_upwards [h0] with g hg
  have hpos : 0 < ‖g‖ ^ 2 := by positivity
  refine propext ?_
  change 1 - ε ≤ ‖⟪(‖g‖⁻¹ : ℝ) • g, q⟫_ℂ‖ ^ 2 ↔ (1 - ε) * ‖g‖ ^ 2 ≤ ‖⟪g, q⟫_ℂ‖ ^ 2
  rw [← algebraMap_smul ℂ, inner_smul_left, norm_mul, RCLike.norm_conj,
    RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, abs_of_nonneg (by positivity), mul_pow,
    inv_pow, ← div_eq_inv_mul, le_div_iff₀ hpos]

end GaussianHelpers

end Graded.Paper.OutputStateCount
