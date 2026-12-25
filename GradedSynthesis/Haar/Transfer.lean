import GradedSynthesis.Haar.BP

/-!
# Transporting the design to a relabelled basis

* `reindexU σ`: relabelling the basis is a continuous group isomorphism of unitary groups; it maps
  Haar probability measures to Haar probability measures (`isHaarProb_map`).
* `transfer_real`: for a real statistic `p` that is a balanced polynomial of degree `≤ t` with
  coefficient sum `B`, the expectation of `p` over a relative `ε`-approximate `t`-design of
  relabelled unitaries is at most its Haar expectation plus `ε z^t B`.
-/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048
set_option linter.unusedSectionVars false

namespace Graded.Tr

open BP

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-! ### Relabelling unitary groups -/

lemma reindex_mem_unitaryGroup (σ : J ≃ I) {U : Matrix J J ℂ} (hU : U ∈ unitaryGroup J ℂ) :
    Matrix.reindex σ σ U ∈ unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_reindex]
  have h := (Matrix.mem_unitaryGroup_iff).1 hU
  rw [Matrix.star_eq_conjTranspose] at h
  rw [← coe_reindexRingEquiv ℂ σ, ← map_mul, h, map_one]

/-- Relabelling as a group homomorphism. -/
noncomputable def reindexU (σ : J ≃ I) : UGrp J →* UGrp I where
  toFun U := ⟨Matrix.reindex σ σ (U : Matrix J J ℂ), reindex_mem_unitaryGroup σ U.2⟩
  map_one' := Subtype.ext (by
    show Matrix.reindex σ σ (1 : Matrix J J ℂ) = 1
    rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv])
  map_mul' U V := Subtype.ext (by
    show Matrix.reindex σ σ ((U : Matrix J J ℂ) * (V : Matrix J J ℂ)) =
      Matrix.reindex σ σ (U : Matrix J J ℂ) * Matrix.reindex σ σ (V : Matrix J J ℂ)
    exact (map_mul (reindexRingEquiv ℂ σ) (U : Matrix J J ℂ) V))

lemma reindexU_apply (σ : J ≃ I) (U : UGrp J) :
    ((reindexU σ U : UGrp I) : Matrix I I ℂ) = Matrix.reindex σ σ (U : Matrix J J ℂ) := rfl

lemma reindexU_symm (σ : J ≃ I) (U : UGrp I) : reindexU σ (reindexU σ.symm U) = U := by
  refine Subtype.ext ?_
  rw [reindexU_apply, reindexU_apply]
  ext x y; simp

lemma continuous_reindexU (σ : J ≃ I) : Continuous (reindexU σ) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun x => continuous_pi fun y => ?_
  have e : (fun U : UGrp J => (Matrix.reindex σ σ (U : Matrix J J ℂ)) x y) =
      fun U : UGrp J => (U : Matrix J J ℂ) (σ.symm x) (σ.symm y) := rfl
  rw [e]
  exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

lemma measurable_reindexU (σ : J ≃ I) : Measurable (reindexU σ) :=
  (continuous_reindexU σ).measurable

/-- Relabelling maps Haar probability measures to Haar probability measures. -/
theorem isHaarProb_map (σ : J ≃ I) {μ : Measure (UGrp J)} (hμ : IsHaarProb μ) :
    IsHaarProb (μ.map (reindexU σ)) := by
  haveI := hμ.prob
  haveI := hμ.left
  haveI := hμ.right
  have hm := measurable_reindexU σ
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩⟩
  · rw [Measure.map_map (measurable_const_mul g) hm]
    have e : (fun x => g * x) ∘ reindexU σ =
        reindexU σ ∘ (fun x => reindexU σ.symm g * x) := by
      funext x; simp [map_mul, reindexU_symm]
    rw [e, ← Measure.map_map hm (measurable_const_mul _), map_mul_left_eq_self]
  · rw [Measure.map_map (measurable_mul_const g) hm]
    have e : (fun x => x * g) ∘ reindexU σ =
        reindexU σ ∘ (fun x => x * reindexU σ.symm g) := by
      funext x; simp [map_mul, reindexU_symm]
    rw [e, ← Measure.map_map hm (measurable_mul_const _), map_mul_right_eq_self]

/-! ### The transfer for real statistics -/

/-- **Transfer of a real balanced statistic.** -/
theorem transfer_real [Nonempty J] {Ω : Type} [Fintype Ω] (ν : FinLaw Ω) (W : Ω → Matrix J J ℂ)
    (hW : ∀ ω, W ω ∈ unitaryGroup J ℂ) (σ : J ≃ I) (μH : Measure (UGrp J)) (hμH : IsHaarProb μH)
    {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hD : RelDesign ν W μH t ε) {B : ℝ} {p : Matrix I I ℂ → ℝ}
    (hp : IsBP t B (fun V => (p V : ℂ))) :
    ν.E (fun ω => p (Matrix.reindex σ σ (W ω))) ≤
      ∫ U, p (U : Matrix I I ℂ) ∂(μH.map (reindexU σ)) + ε * (Fintype.card J : ℝ) ^ t * B := by
  haveI := hμH.prob
  have hp' := hp.reindex σ
  have htr := design_transfer ν W hW μH hε hD hp'
  have hcont : Continuous fun U : UGrp I => p (U : Matrix I I ℂ) := by
    have h1 : Continuous fun V : Matrix I I ℂ => ((p V : ℝ) : ℂ) := hp.continuous
    have h2 : Continuous fun V : Matrix I I ℂ => p V := by
      have := Complex.continuous_re.comp h1
      exact this.congr fun V => by simp
    exact h2.comp continuous_subtype_val
  have hmap : ∫ U, p (U : Matrix I I ℂ) ∂(μH.map (reindexU σ)) =
      ∫ U, p (Matrix.reindex σ σ (U : Matrix J J ℂ)) ∂μH := by
    rw [integral_map (measurable_reindexU σ).aemeasurable hcont.aestronglyMeasurable]
    rfl
  have hre := (Complex.re_le_norm _).trans htr
  rw [Complex.sub_re, FinLaw.EC_re] at hre
  have hint : (∫ U, ((p (Matrix.reindex σ σ (U : Matrix J J ℂ)) : ℝ) : ℂ) ∂μH).re =
      ∫ U, p (Matrix.reindex σ σ (U : Matrix J J ℂ)) ∂μH := by
    rw [integral_complex_ofReal, Complex.ofReal_re]
  simp only [Complex.ofReal_re] at hre
  rw [hint] at hre
  rw [hmap]
  linarith

end Graded.Tr
