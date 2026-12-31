import GradedSynthesis.Closures.Concentration.SphereNet
import GradedSynthesis.Prob.NetSharp
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Concentration of the rounding errors (Lemma 5.5, Appendix B.2)

Let `ξ` be a real vector of `2 z²` independent components, each of mean zero and each lying in an
interval of length at most `g`, and let `O` be a fixed real orthogonal matrix of that dimension.
If the real and imaginary parts of the entries of a complex `z × z` matrix `X` are the components
of `ζ O ξ`, then `Pr{‖X‖ > 8 g ζ √z} ≤ e^{-z}`.

* `scalar_tail`: Hoeffding's inequality for a linear form in the components (Eq. (B11)).
* `matrix_element_tail`: the real and imaginary parts of `x† X y` for unit vectors `x, y` are
  such linear forms, with coefficients of squared norm `ζ²` (Eqs. (B9) and (B10)).
* `rounding_tail_of_labels`: the lemma for arbitrary labels of the matrix indices and components,
  by a `1/4`-net of the unit sphere of `ℂ^z` with at most `9^{2z}` points (Eq. (B14)).
* `rounding_tail`: **Lemma 5.5**, on an arbitrary probability space.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Matrix.Norms.L2Operator

namespace Graded.Paper.RoundingTail

/-! ### Hoeffding's inequality for a linear form -/

section Scalar

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hoeffding's lemma for a multiple of a centred variable in an interval of length at most
`g`. -/
private lemma subgaussian_mul {ξ : Ω → ℝ} {g : ℝ} (hm : Measurable ξ)
    (hMean : ∫ ω, ξ ω ∂P = 0) (hInt : ∃ a b : ℝ, b - a ≤ g ∧ ∀ᵐ ω ∂P, ξ ω ∈ Set.Icc a b) (w : ℝ) :
    HasSubgaussianMGF (fun ω => w * ξ ω) ⟨w ^ 2 * g ^ 2 / 4, by positivity⟩ P := by
  obtain ⟨a, b, hab, hb⟩ := hInt
  have hb' : ∀ᵐ ω ∂P, ξ ω ∈ Set.Icc a (a + g) := by
    filter_upwards [hb] with ω hω
    exact ⟨hω.1, hω.2.trans (by linarith)⟩
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm.aemeasurable hb' hMean
  constructor
  · intro t
    simpa only [mul_assoc] using h.integrable_exp_mul (t * w)
  · intro t
    have he := h.mgf_le (t * w)
    simp only [mgf, mul_assoc] at he ⊢
    refine he.trans (le_of_eq ?_)
    congr 1
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs,
      div_pow, sq_abs, add_sub_cancel_left]
    change _ = w ^ 2 * g ^ 2 / 4 * t ^ 2 / 2
    ring

/-- **Hoeffding's inequality for a linear form** (Eq. (B11)): if the components of `ξ` are
independent, have mean zero and lie in intervals of length at most `g`, and `∑ w_k² ≤ ζ²`, then
`Pr{|∑ w_k ξ_k| ≥ u} ≤ 2 exp(-2u² / (g² ζ²))`. -/
theorem scalar_tail [Fintype κ] {ξ : κ → Ω → ℝ} (hInd : iIndepFun ξ P)
    (hm : ∀ k, Measurable (ξ k)) (hMean : ∀ k, ∫ ω, ξ k ω ∂P = 0) {g : ℝ}
    (hInt : ∀ k, ∃ a b : ℝ, b - a ≤ g ∧ ∀ᵐ ω ∂P, ξ k ω ∈ Set.Icc a b)
    (w : κ → ℝ) {ζ : ℝ} (hw : ∑ k, w k ^ 2 ≤ ζ ^ 2) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |∑ k, w k * ξ k ω|} ≤ 2 * Real.exp (-(2 * u ^ 2) / (g ^ 2 * ζ ^ 2)) := by
  set V : ℝ := g ^ 2 * ζ ^ 2 with hV
  let c : κ → ℝ≥0 := fun k => ⟨w k ^ 2 * g ^ 2 / 4, by positivity⟩
  have hind : iIndepFun (fun k ω => w k * ξ k ω) P :=
    hInd.comp (fun k (x : ℝ) => w k * x) fun k => by fun_prop
  have hs := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ) (c := c)
    fun k _ => subgaussian_mul (hm k) (hMean k) (hInt k) (w k)
  have hc : ((∑ k, c k : ℝ≥0) : ℝ) ≤ V / 4 := by
    rw [NNReal.coe_sum]
    change ∑ k, (w k ^ 2 * g ^ 2 / 4) ≤ V / 4
    rw [← Finset.sum_div, ← Finset.sum_mul, hV, mul_comm (g ^ 2)]
    gcongr
  let S := fun ω => ∑ k, w k * ξ k ω
  have ht : HasSubgaussianMGF S ⟨V / 4, (NNReal.coe_nonneg (∑ k, c k)).trans hc⟩ P := by
    refine ⟨hs.integrable_exp_mul, fun t => (hs.mgf_le t).trans ?_⟩
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg t)) (by norm_num)
  have hsub : {ω | u ≤ |S ω|} ⊆ {ω | u ≤ S ω} ∪ {ω | u ≤ (-S) ω} := by
    intro ω hω
    simpa only [Set.mem_setOf_eq, Set.mem_union, Pi.neg_apply, abs_eq_max_neg, le_max_iff]
      using hω
  have he : -(u ^ 2) / (2 * (V / 4)) = -(2 * u ^ 2) / V := by
    rw [show 2 * (V / 4) = V / 2 by ring, div_div_eq_mul_div]
    ring
  calc P.real {ω | u ≤ |S ω|} ≤ P.real {ω | u ≤ S ω} + P.real {ω | u ≤ (-S) ω} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ _ := by
      rw [two_mul, ← he]
      exact add_le_add (ht.measure_ge_le hu) (ht.neg.measure_ge_le hu)

end Scalar

/-! ### Matrix elements as real linear forms -/

section Tests

variable {n : Type*}

/-- The real vector of real (`false`) and imaginary (`true`) parts of the entries of `X`. -/
def vecR (X : Matrix n n ℂ) : n × n × Bool → ℝ :=
  fun p => if p.2.2 then (X p.1 p.2.1).im else (X p.1 p.2.1).re

/-- The real coefficients of `Re (x† X y)` in the real and imaginary parts of `X`. -/
def reCoef (x y : n → ℂ) : n × n × Bool → ℝ :=
  fun p => if p.2.2 then -(star (x p.1) * y p.2.1).im else (star (x p.1) * y p.2.1).re

/-- The real coefficients of `Im (x† X y)` in the real and imaginary parts of `X`. -/
def imCoef (x y : n → ℂ) : n × n × Bool → ℝ :=
  fun p => if p.2.2 then (star (x p.1) * y p.2.1).re else (star (x p.1) * y p.2.1).im

variable [Fintype n]

lemma sum_vecR_sq (X : Matrix n n ℂ) : ∑ p, vecR X p ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, vecR, if_true, Bool.false_eq_true, if_false]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma re_element (X : Matrix n n ℂ) (x y : n → ℂ) :
    ((X *ᵥ y) ⬝ᵥ star x).re = ∑ p, reCoef x y p * vecR X p := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Complex.re_sum, Pi.star_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, reCoef, vecR, if_true, Bool.false_eq_true, if_false]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : X i j * y j * star (x i) = (star (x i) * y j) * X i j := by ring
  rw [h, Complex.mul_re]
  ring

lemma im_element (X : Matrix n n ℂ) (x y : n → ℂ) :
    ((X *ᵥ y) ⬝ᵥ star x).im = ∑ p, imCoef x y p * vecR X p := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Complex.im_sum, Pi.star_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, imCoef, vecR, if_true, Bool.false_eq_true, if_false]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : X i j * y j * star (x i) = (star (x i) * y j) * X i j := by ring
  rw [h, Complex.mul_im]

/-- `x y†` has Frobenius norm `‖x‖ ‖y‖`, so its real coefficient vector does too. -/
lemma sum_reCoef_sq (x y : n → ℂ) :
    ∑ p, reCoef x y p ^ 2 = (∑ i, ‖x i‖ ^ 2) * ∑ j, ‖y j‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, reCoef, if_true, Bool.false_eq_true,
    if_false]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← norm_star (x i), ← mul_pow, ← norm_mul, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma sum_imCoef_sq (x y : n → ℂ) :
    ∑ p, imCoef x y p ^ 2 = (∑ i, ‖x i‖ ^ 2) * ∑ j, ‖y j‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, imCoef, if_true, Bool.false_eq_true,
    if_false]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← norm_star (x i), ← mul_pow, ← norm_mul, Complex.sq_norm, Complex.normSq_apply]
  ring

end Tests

/-! ### The tail of the operator norm -/

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

omit [DecidableEq n] in
/-- **The tail of a single matrix element** (Eqs. (B9)–(B11)): the real and the imaginary part of
`x† X y`, for unit vectors `x, y`, exceed `u` with probability at most
`2 exp(-2u² / (g² ζ²))` each. -/
theorem matrix_element_tail {ζ g : ℝ} {ξ : κ → Ω → ℝ} (hInd : iIndepFun ξ P)
    (hm : ∀ k, Measurable (ξ k)) (hMean : ∀ k, ∫ ω, ξ k ω ∂P = 0)
    (hInt : ∀ k, ∃ a b : ℝ, b - a ≤ g ∧ ∀ᵐ ω ∂P, ξ k ω ∈ Set.Icc a b)
    {O : Matrix κ κ ℝ} (hO : O ∈ Matrix.orthogonalGroup κ ℝ)
    (e : κ ≃ n × n × Bool) {X : Ω → Matrix n n ℂ}
    (hX : ∀ ω, vecR (X ω) ∘ e = ζ • (O *ᵥ fun k => ξ k ω))
    {x y : n → ℂ} (hx : ∑ i, ‖x i‖ ^ 2 = 1) (hy : ∑ i, ‖y i‖ ^ 2 = 1) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |((X ω *ᵥ y) ⬝ᵥ star x).re|} ≤
        2 * Real.exp (-(2 * u ^ 2) / (g ^ 2 * ζ ^ 2)) ∧
      P.real {ω | u ≤ |((X ω *ᵥ y) ⬝ᵥ star x).im|} ≤
        2 * Real.exp (-(2 * u ^ 2) / (g ^ 2 * ζ ^ 2)) := by
  -- a unit coefficient vector `a` gives the linear form `(ζ Oᵀ a)ᵀ ξ`
  have test : ∀ a : n × n × Bool → ℝ, ∑ p, a p ^ 2 = 1 →
      P.real {ω | u ≤ |∑ p, a p * vecR (X ω) p|} ≤
        2 * Real.exp (-(2 * u ^ 2) / (g ^ 2 * ζ ^ 2)) := by
    intro a ha
    set w : κ → ℝ := fun k => ζ * ((a ∘ e) ᵥ* O) k with hw
    have hform : ∀ ω, ∑ p, a p * vecR (X ω) p = ∑ k, w k * ξ k ω := by
      intro ω
      have h1 : ∑ p, a p * vecR (X ω) p = (a ∘ e) ⬝ᵥ (vecR (X ω) ∘ e) :=
        (Equiv.sum_comp e fun p => a p * vecR (X ω) p).symm
      rw [h1, hX ω, dotProduct_smul, smul_eq_mul, dotProduct_mulVec]
      simp only [dotProduct, hw, Finset.mul_sum, mul_assoc]
    have hnorm : ∑ k, w k ^ 2 = ζ ^ 2 := by
      have h1 : ((a ∘ e) ᵥ* O) ⬝ᵥ ((a ∘ e) ᵥ* O) = (a ∘ e) ⬝ᵥ (a ∘ e) := by
        have hOO : O * Oᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hO
        rw [← dotProduct_mulVec, mulVec_vecMul, hOO, one_mulVec]
      have h2 : (a ∘ e) ⬝ᵥ (a ∘ e) = 1 := by
        rw [← ha, ← Equiv.sum_comp e fun p => a p ^ 2]
        exact Finset.sum_congr rfl fun k _ => (sq _).symm
      have h3 : ∑ k, w k ^ 2 = ζ ^ 2 * (((a ∘ e) ᵥ* O) ⬝ᵥ ((a ∘ e) ᵥ* O)) := by
        simp only [hw, mul_pow, ← Finset.mul_sum, dotProduct, sq (((a ∘ e) ᵥ* O) _)]
      rw [h3, h1, h2, mul_one]
    simp_rw [hform]
    exact scalar_tail hInd hm hMean hInt w hnorm.le hu
  simp_rw [re_element, im_element]
  exact ⟨test _ (by rw [sum_reCoef_sq, hx, hy, one_mul]),
    test _ (by rw [sum_imCoef_sq, hx, hy, one_mul])⟩

/-- A `1/4`-net of the unit sphere of `ℂ^n` with at most `9^{2z}` points, `z = |n|`. -/
lemma exists_complex_net (n : Type*) [Fintype n] :
    ∃ N : Finset (EuclideanSpace ℂ n), (∀ x ∈ N, ‖x‖ = 1) ∧
      (N.card : ℝ) ≤ 9 ^ (2 * Fintype.card n) ∧
      ∀ y : EuclideanSpace ℂ n, ‖y‖ = 1 → ∃ x ∈ N, ‖y - x‖ < 1 / 4 := by
  obtain ⟨N, h1, h2, h3⟩ :=
    SphereNet.exists_sphere_net (EuclideanSpace ℂ n) (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨N, h1, h2.trans (le_of_eq ?_), h3⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ n) = 2 * Fintype.card n := by
    rw [← finrank_euclideanSpace (𝕜 := ℂ) (ι := n)]
    exact finrank_real_of_complex _
  rw [hdim]
  norm_num

/-- **Lemma 5.5 for arbitrary labels**: the rows and columns of `X` are labelled by any set of
`z ≥ 1` elements and the components of `ξ` by any set in bijection with the real and imaginary
parts of the entries. -/
theorem rounding_tail_of_labels (hz : 0 < Fintype.card n) {ζ g : ℝ} (hζ : 0 < ζ) (hg : 0 < g)
    {ξ : κ → Ω → ℝ} (hInd : iIndepFun ξ P) (hm : ∀ k, Measurable (ξ k))
    (hMean : ∀ k, ∫ ω, ξ k ω ∂P = 0)
    (hInt : ∀ k, ∃ a b : ℝ, b - a ≤ g ∧ ∀ᵐ ω ∂P, ξ k ω ∈ Set.Icc a b)
    {O : Matrix κ κ ℝ} (hO : O ∈ Matrix.orthogonalGroup κ ℝ)
    (e : κ ≃ n × n × Bool) {X : Ω → Matrix n n ℂ}
    (hX : ∀ ω, vecR (X ω) ∘ e = ζ • (O *ᵥ fun k => ξ k ω)) :
    P.real {ω | 8 * g * ζ * Real.sqrt (Fintype.card n) < ‖X ω‖} ≤
      Real.exp (-(Fintype.card n : ℝ)) := by
  set z := Fintype.card n
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  obtain ⟨N, hsph, hcard, hcov⟩ := exists_complex_net n
  have hunit : ∀ x ∈ N, ∑ i, ‖x i‖ ^ 2 = 1 := fun x hx => by
    rw [← EuclideanSpace.norm_sq_eq, hsph x hx, one_pow]
  -- a matrix element of modulus above `4 g ζ √z` has a part of modulus at least `u`
  set u : ℝ := 2 * g * ζ * Real.sqrt (2 * z) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ^ 2 = 8 * g ^ 2 * ζ ^ 2 * z := by
    rw [hu, mul_pow, Real.sq_sqrt (by positivity)]; ring
  let F : N × N → Set Ω := fun p =>
    {ω | u ≤ |((X ω *ᵥ p.2.1) ⬝ᵥ star (p.1.1 : n → ℂ)).re|} ∪
      {ω | u ≤ |((X ω *ᵥ p.2.1) ⬝ᵥ star (p.1.1 : n → ℂ)).im|}
  have hsub : {ω | 8 * g * ζ * Real.sqrt z < ‖X ω‖} ⊆ ⋃ p, F p := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hτ : 0 ≤ 4 * g * ζ * Real.sqrt z := by positivity
    have hle : ‖X ω‖ ≤ 2 * (4 * g * ζ * Real.sqrt z) := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine SphereNet.opNorm_le_two_mul_of_quarter_net _ hsph hcov hτ fun x hx y hy => ?_
      have hp := hnot (⟨x, hx⟩, ⟨y, hy⟩)
      simp only [F, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hp
      have hin : inner ℂ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (X ω) y) =
          (X ω *ᵥ y) ⬝ᵥ star (x : n → ℂ) := rfl
      rw [hin]
      set c := (X ω *ᵥ (y : n → ℂ)) ⬝ᵥ star (x : n → ℂ)
      refine abs_le_of_sq_le_sq' ?_ hτ |>.2
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : c.re * c.re ≤ u ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp.1.le 2
      have h2 : c.im * c.im ≤ u ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp.2.le 2
      calc c.re * c.re + c.im * c.im ≤ u ^ 2 + u ^ 2 := add_le_add h1 h2
        _ = (4 * g * ζ * Real.sqrt z) ^ 2 := by
            rw [hu2, mul_pow, Real.sq_sqrt hzr.le]; ring
    have hω' : 8 * g * ζ * Real.sqrt z < ‖X ω‖ := hω
    linarith
  have hexp : -(2 * u ^ 2) / (g ^ 2 * ζ ^ 2) = -(16 * (z : ℝ)) := by
    rw [hu2]; field_simp; ring
  have hF : ∀ p, P.real (F p) ≤ 4 * Real.exp (-(16 * (z : ℝ))) := by
    intro p
    obtain ⟨h1, h2⟩ := matrix_element_tail hInd hm hMean hInt hO e hX
      (hunit _ p.1.2) (hunit _ p.2.2) hu0
    rw [hexp] at h1 h2
    calc P.real (F p) ≤ _ + _ := measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-(16 * (z : ℝ))) + 2 * Real.exp (-(16 * (z : ℝ))) := add_le_add h1 h2
      _ = 4 * Real.exp (-(16 * (z : ℝ))) := by ring
  have hNN : (Fintype.card (N × N) : ℝ) ≤ 9 ^ (4 * z) := by
    rw [Fintype.card_prod, Fintype.card_coe]
    push_cast
    calc (N.card : ℝ) * N.card ≤ 9 ^ (2 * z) * 9 ^ (2 * z) := by gcongr
      _ = 9 ^ (4 * z) := by rw [← pow_add]; ring_nf
  calc P.real {ω | 8 * g * ζ * Real.sqrt z < ‖X ω‖} ≤ P.real (⋃ p, F p) := measureReal_mono hsub
    _ ≤ ∑ p, P.real (F p) := measureReal_iUnion_fintype_le F
    _ ≤ ∑ _p : N × N, 4 * Real.exp (-(16 * (z : ℝ))) := Finset.sum_le_sum fun p _ => hF p
    _ = (Fintype.card (N × N) : ℝ) * (4 * Real.exp (-(16 * (z : ℝ)))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 9 ^ (4 * z) * (4 * Real.exp (-(16 * (z : ℝ)))) := by gcongr
    _ = 4 * (9 : ℝ) ^ (4 * z) * Real.exp (-(16 * (z : ℝ))) := by ring
    _ ≤ Real.exp (-(z : ℝ)) := net_union_le hz

/-- **Lemma 5.5** (concentration of the rounding errors). Let `z` be a positive integer and
`ζ, g > 0`. Suppose that `ξ`, a random vector in `ℝ^{2z²}`, has independent components, each of
mean zero and each lying in an interval of length at most `g`, and let `O` be a fixed real
orthogonal matrix of dimension `2z²`. If the vector of real and imaginary parts of the entries of
a complex `z × z` matrix `X`, listed in any fixed order `e`, is `ζ O ξ`, then
`Pr{‖X‖ > 8 g ζ √z} ≤ e^{-z}`. -/
theorem rounding_tail {z : ℕ} (hz : 0 < z) {ζ g : ℝ} (hζ : 0 < ζ) (hg : 0 < g)
    {ξ : Fin (2 * z ^ 2) → Ω → ℝ} (hInd : iIndepFun ξ P) (hm : ∀ k, Measurable (ξ k))
    (hMean : ∀ k, ∫ ω, ξ k ω ∂P = 0)
    (hInt : ∀ k, ∃ a b : ℝ, b - a ≤ g ∧ ∀ᵐ ω ∂P, ξ k ω ∈ Set.Icc a b)
    {O : Matrix (Fin (2 * z ^ 2)) (Fin (2 * z ^ 2)) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * z ^ 2)) ℝ)
    (e : Fin (2 * z ^ 2) ≃ Fin z × Fin z × Bool) {X : Ω → Matrix (Fin z) (Fin z) ℂ}
    (hX : ∀ ω, vecR (X ω) ∘ e = ζ • (O *ᵥ fun k => ξ k ω)) :
    P.real {ω | 8 * g * ζ * Real.sqrt z < ‖X ω‖} ≤ Real.exp (-(z : ℝ)) := by
  have h := rounding_tail_of_labels (n := Fin z) (by rwa [Fintype.card_fin]) hζ hg hInd hm hMean
    hInt hO e hX
  rwa [Fintype.card_fin] at h

end Tail

end Graded.Paper.RoundingTail
