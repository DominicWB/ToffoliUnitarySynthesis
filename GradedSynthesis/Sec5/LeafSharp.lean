import GradedSynthesis.Sec5.LeafTail
import Mathlib.Probability.Moments.SubGaussian

/-!
# The sharp leaf estimates of Section 5.5

The set-up of the leaf rounding in Sections 5.4 and 5.5 states that each rounding error is centred
and belongs to an interval of length `g`, and uses Hoeffding's lemma in its sharp form: a centred
variable supported on an interval of length `g` has moment generating function at most
`e^{t² g² / 8}`, so a linear form `∑_q c_q err_q` of the independent leaf errors has the two-sided
tail `2 exp[-2u² / (g² p²)]` when `∑_q c_q² ≤ p²`, in particular each test `Re (x† X_w y)`,
`Im (x† X_w y)` with unit `x, y`. This file proves these statements as stated (all laws of the
package are finite, `FinLaw`), under the premises `hg : 0 < g`, `hp : 0 < p`, `hs : 0 < s` and
`hu : 0 ≤ u` where they occur:

* `rv_sub_mem_Icc`: `rv g x b - x ∈ [-f g, (1 - f) g]` with `f = fract (x / g)`, an interval of
  length `g` containing `0`, for either rounding direction (the error is centred under
  `bern f`: `bern_E_rv_sub`);
* `SubG.of_mem_Icc`: **Hoeffding's lemma**, a centred variable on a finite probability space with
  values in `[a, b]` has `𝔼 e^{λX} ≤ e^{λ² (b - a)² / 8}` (variance proxy `(b - a)² / 4`), from
  Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`;
* `subG_leaf_sharp`, `subG_leaves_sharp`: a linear form of the errors of one leaf, or of
  independent leaves, is sub-Gaussian with variance proxy `∑ (c_q g)² / 4`;
* `leaf_form_tail_sharp`: for independent leaves and `∑ c_q² ≤ p²`, its two-sided tail at `u` is
  at most `2 exp[-2u² / (g² p²)]`;
* `leaf_re_tail_sharp`, `leaf_im_tail_sharp`: the tests of Appendix B.2, for the leaf contribution
  and transports of `leaf_tail_generic`: the tail of `Re (x† X y)` and of `Im (x† X y)`, `x, y`
  unit, at `u` is at most `2 exp[-2u² / (g² s²)]`, `s` the path product `ζ_w` of Eq. (142).

Route: the leaf tail of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md; `leaf_tail_generic`, averaged over the pilot data in `leaf_tail`) does
not go through this file. It uses `|rv g x b - x| ≤ g` (`abs_rv_sub_le`), Hoeffding's lemma with
`|X| ≤ M` (`SubG.of_bdd`, variance proxy `M²`) and a `1/8`-net with at most `2^{20z}` points, which
gives `C₅ = 40`, `c₅ = 20`.
-/

open MeasureTheory ProbabilityTheory

namespace Graded

namespace SubG

variable {Ω : Type*} [Fintype Ω]

/-- **Hoeffding's lemma** (sharp form): a centred variable with values in `[a, b]` has
`𝔼 e^{λX} ≤ e^{λ² (b - a)² / 8}`, i.e. variance proxy `(b - a)² / 4`. -/
lemma of_mem_Icc (μ : FinLaw Ω) (X : Ω → ℝ) (hX : μ.E X = 0) {a b : ℝ}
    (h : ∀ ω, X ω ∈ Set.Icc a b) : SubG μ X ((b - a) ^ 2 / 4) := by
  classical
  letI : MeasurableSpace Ω := ⊤
  haveI : DiscreteMeasurableSpace Ω := ⟨fun _ => trivial⟩
  set ν : Measure Ω := ∑ ω, ENNReal.ofReal (μ.w ω) • Measure.dirac ω with hν
  have hsing : ∀ x : Ω, ν {x} = ENNReal.ofReal (μ.w x) := by
    intro x
    rw [hν]
    simp [Finset.sum_apply, Measure.dirac_apply', Set.indicator_apply]
  have hreal : ∀ x : Ω, ν.real {x} = μ.w x := by
    intro x
    rw [Measure.real, hsing, ENNReal.toReal_ofReal (μ.nonneg x)]
  haveI : IsProbabilityMeasure ν := by
    constructor
    rw [hν, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => μ.nonneg ω), μ.sum_one, ENNReal.ofReal_one]
  have hint : ∀ f : Ω → ℝ, ∫ ω, f ω ∂ν = μ.E f := by
    intro f
    rw [integral_fintype Integrable.of_finite]
    simp only [hreal, smul_eq_mul, FinLaw.E]
  have hH := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := ν) (X := X)
    (Measurable.of_discrete.aemeasurable) (Filter.Eventually.of_forall h) (by rw [hint]; exact hX)
  intro lam
  have hm := hH.mgf_le lam
  rw [mgf, hint] at hm
  refine hm.trans (le_of_eq ?_)
  congr 1
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, div_pow, sq_abs]
  norm_num
  ring

end SubG

namespace Sec5

variable {sh : Shape}

/-- For `0 < g`, each rounding error lies in the interval `[-f g, (1 - f) g]`, `f = fract (x / g)`,
of length `g`, for either rounding direction (also when `x` is on the grid, `f = 0`). -/
lemma rv_sub_mem_Icc {g : ℝ} (hg : 0 < g) (x : ℝ) (b : Bool) :
    rv g x b - x ∈ Set.Icc (-(Int.fract (x / g)) * g) ((1 - Int.fract (x / g)) * g) := by
  rw [rv_sub_eq hg]
  have h0 := Int.fract_nonneg (x / g)
  have h1 := Int.fract_lt_one (x / g)
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, Set.mem_Icc] <;> constructor <;>
    nlinarith

/-- A leaf rounding, sharp form (`0 < g`): any fixed linear form in its coordinate errors is
sub-Gaussian with variance proxy `∑_q (c_q g)² / 4`. -/
lemma subG_leaf_sharp {g : ℝ} (hg : 0 < g) (A : Mat sh 0) (c : LQ sh → ℝ) :
    SubG (leafLaw g A) (fun ω => ∑ q, c q * lerr g A q (ω q)) (∑ q, (c q * g) ^ 2 / 4) := by
  unfold leafLaw
  refine SubG.pi _ (fun q b => c q * lerr g A q b) _ fun q => ?_
  have h1 : SubG (bern (Int.fract (coord A q / g))) (lerr g A q) (g ^ 2 / 4) := by
    have := SubG.of_mem_Icc _ (lerr g A q) (by unfold lerr; exact bern_E_rv_sub hg _)
      (fun b => rv_sub_mem_Icc hg (coord A q) b)
    refine this.mono (le_of_eq ?_)
    ring
  refine (h1.const_mul (c q)).mono (le_of_eq ?_)
  ring

/-- Independent leaves, sharp form (`0 < g`): a fixed linear form in the coordinate errors of
independent leaf roundings (arbitrary targets `A i`) is sub-Gaussian with variance proxy
`∑_i ∑_q (c_{iq} g)² / 4`. -/
lemma subG_leaves_sharp {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℝ} (hg : 0 < g)
    (A : ι → Mat sh 0) (c : ι → LQ sh → ℝ) :
    SubG (FinLaw.pi fun i => leafLaw g (A i))
      (fun β => ∑ i, ∑ q, c i q * lerr g (A i) q (β i q)) (∑ i, ∑ q, (c i q * g) ^ 2 / 4) := by
  have h := SubG.pi (S := fun _ : ι => LQ sh → Bool) (fun i => leafLaw g (A i))
    (fun i ω => ∑ q, c i q * lerr g (A i) q (ω q)) (fun i => ∑ q, (c i q * g) ^ 2 / 4)
    (fun i => subG_leaf_sharp hg (A i) (c i))
  exact h

/-- For `0 < g`, `0 < p` and `0 ≤ u`, the two-sided tail of a linear form of the errors of
independent leaf roundings with `∑_i ∑_q c_{iq}² ≤ p²`:
`ℙ{|∑_i ∑_q c_{iq} err_{iq}| ≥ u} ≤ 2 exp[-2u² / (g² p²)]`. -/
lemma leaf_form_tail_sharp {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℝ} (hg : 0 < g)
    (A : ι → Mat sh 0) (c : ι → LQ sh → ℝ) {p : ℝ} (hp : 0 < p)
    (hc : ∑ i, ∑ q, c i q ^ 2 ≤ p ^ 2) {u : ℝ} (hu : 0 ≤ u) :
    (FinLaw.pi fun i => leafLaw g (A i)).P
        {β | u ≤ |∑ i, ∑ q, c i q * lerr g (A i) q (β i q)|} ≤
      2 * Real.exp (-(2 * u ^ 2) / (g ^ 2 * p ^ 2)) := by
  have hv : ∑ i, ∑ q, (c i q * g) ^ 2 / 4 ≤ g ^ 2 * p ^ 2 / 4 := by
    have e : ∑ i, ∑ q, (c i q * g) ^ 2 / 4 = g ^ 2 / 4 * ∑ i, ∑ q, c i q ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [e]
    have hg2 : 0 ≤ g ^ 2 / 4 := by positivity
    nlinarith
  have hpos : 0 < g ^ 2 * p ^ 2 / 4 := by positivity
  refine (((subG_leaves_sharp hg A c).mono hv).abs_tail hu hpos).trans (le_of_eq ?_)
  congr 2
  field_simp
  ring

open Matrix in
/-- The tests of Appendix B.2, real part: for the leaf contribution `X = ∑_p s L_p (rnd - A_p) R_pᴴ`
of independent leaf roundings, with the transports of `leaf_tail_generic` (premises `hg`, `hs`,
`hfrob`), and unit `x, y`, the two-sided tail of `Re (x† X y)` at `u ≥ 0` is at most
`2 exp[-2u² / (g² s²)]` (`s` is the path product `ζ_w` of Eq. (142)). -/
theorem leaf_re_tail_sharp {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N]
    {g : ℝ} (hg : 0 < g) (A : ι → Mat sh 0)
    (Lp Rp : ι → Matrix N (Ix sh 0) ℂ) {s : ℝ} (hs : 0 < s)
    (hfrob : ∀ v w : N → ℂ, ∑ p, (∑ x, ‖((Lp p)ᴴ *ᵥ v) x‖ ^ 2) * (∑ y, ‖((Rp p)ᴴ *ᵥ w) y‖ ^ 2) =
      (∑ x, ‖v x‖ ^ 2) * (∑ y, ‖w y‖ ^ 2))
    (x y : N → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 = 1) (hy : ∑ i, ‖y i‖ ^ 2 = 1) {u : ℝ} (hu : 0 ≤ u) :
    (FinLaw.pi fun p => leafLaw g (A p)).P
        {β | u ≤ |(((∑ p, ((s : ℝ) : ℂ) • (Lp p * (rnd g (A p) (β p) - A p) * (Rp p)ᴴ)) *ᵥ y) ⬝ᵥ
          star x).re|} ≤
      2 * Real.exp (-(2 * u ^ 2) / (g ^ 2 * s ^ 2)) := by
  have hc : ∑ p, ∑ q, cRe s ((Lp p)ᴴ *ᵥ x) ((Rp p)ᴴ *ᵥ y) q ^ 2 ≤ s ^ 2 := by
    simp only [(sumSq_coef s _ _).1]
    rw [← Finset.mul_sum, hfrob x y, hx, hy]
    simp
  have h := leaf_form_tail_sharp hg A (fun p => cRe s ((Lp p)ᴴ *ᵥ x) ((Rp p)ᴴ *ᵥ y)) hs hc hu
  have e : ∀ β : ι → LQ sh → Bool,
      (((∑ p, ((s : ℝ) : ℂ) • (Lp p * (rnd g (A p) (β p) - A p) * (Rp p)ᴴ)) *ᵥ y) ⬝ᵥ star x).re =
        ∑ p, ∑ q, cRe s ((Lp p)ᴴ *ᵥ x) ((Rp p)ᴴ *ᵥ y) q * lerr g (A p) q (β p q) := by
    intro β
    rw [leaf_form, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [re_quad s _ _ (fun q => lerr g (A p) q (β p q))]
  simp only [e]
  exact h

open Matrix in
/-- The tests of Appendix B.2, imaginary part: under the same premises, the same tail for
`Im (x† X y)`. -/
theorem leaf_im_tail_sharp {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N]
    {g : ℝ} (hg : 0 < g) (A : ι → Mat sh 0)
    (Lp Rp : ι → Matrix N (Ix sh 0) ℂ) {s : ℝ} (hs : 0 < s)
    (hfrob : ∀ v w : N → ℂ, ∑ p, (∑ x, ‖((Lp p)ᴴ *ᵥ v) x‖ ^ 2) * (∑ y, ‖((Rp p)ᴴ *ᵥ w) y‖ ^ 2) =
      (∑ x, ‖v x‖ ^ 2) * (∑ y, ‖w y‖ ^ 2))
    (x y : N → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 = 1) (hy : ∑ i, ‖y i‖ ^ 2 = 1) {u : ℝ} (hu : 0 ≤ u) :
    (FinLaw.pi fun p => leafLaw g (A p)).P
        {β | u ≤ |(((∑ p, ((s : ℝ) : ℂ) • (Lp p * (rnd g (A p) (β p) - A p) * (Rp p)ᴴ)) *ᵥ y) ⬝ᵥ
          star x).im|} ≤
      2 * Real.exp (-(2 * u ^ 2) / (g ^ 2 * s ^ 2)) := by
  have hc : ∑ p, ∑ q, cIm s ((Lp p)ᴴ *ᵥ x) ((Rp p)ᴴ *ᵥ y) q ^ 2 ≤ s ^ 2 := by
    simp only [(sumSq_coef s _ _).2]
    rw [← Finset.mul_sum, hfrob x y, hx, hy]
    simp
  have h := leaf_form_tail_sharp hg A (fun p => cIm s ((Lp p)ᴴ *ᵥ x) ((Rp p)ᴴ *ᵥ y)) hs hc hu
  have e : ∀ β : ι → LQ sh → Bool,
      (((∑ p, ((s : ℝ) : ℂ) • (Lp p * (rnd g (A p) (β p) - A p) * (Rp p)ᴴ)) *ᵥ y) ⬝ᵥ star x).im =
        ∑ p, ∑ q, cIm s ((Lp p)ᴴ *ᵥ x) ((Rp p)ᴴ *ᵥ y) q * lerr g (A p) q (β p q) := by
    intro β
    rw [leaf_form, Complex.im_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [im_quad s _ _ (fun q => lerr g (A p) q (β p q))]
  simp only [e]
  exact h

end Sec5

end Graded
