import GradedSynthesis.Sec3.Blocks

/-!
# Failure probabilities of the tests under a relative design

Let `ν` be a finite law of unitaries `W_ω` on `J`, relabelled to `X` by `σ`. Suppose it is a
relative `ε`-approximate `t`-design (the published input `bhh_design`). Markov's inequality
applies to a nonnegative balanced statistic of degree at most `t`. Its design expectation is
its Haar expectation plus at most `ε |J|^t B` (`Tr.transfer_real`, `design_markov`).

* `vec_fail_le`: the vector test, statistic `q^m`, with the Haar moment `haar_vec_moment`.
* `sub_fail_le`: the subspace test, statistic `‖Z^{2^l}‖_F²` (`sstat`), with the Haar moment
  `haar_sub_moment` and `sstat ≤ |S| ‖P_S V Π‖^{2^{l+2}}`.
-/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded.Sec3

open BP

variable {J X : Type} [Fintype J] [DecidableEq J] [Nonempty J] [Fintype X] [DecidableEq X]
  {Ω : Type} [Fintype Ω]

/-- **Markov's inequality through a relative design.** -/
theorem design_markov (ν : FinLaw Ω) (Wr : Ω → Matrix J J ℂ)
    (hW : ∀ ω, Wr ω ∈ Matrix.unitaryGroup J ℂ) (σ : J ≃ X) (μH : Measure (UGrp J))
    (hμH : IsHaarProb μH) {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hD : RelDesign ν Wr μH t ε) {B : ℝ}
    {p : Matrix X X ℂ → ℝ} (hp : IsBP t B fun V => (p V : ℂ)) (hp0 : ∀ V, 0 ≤ p V) {s : ℝ}
    (hs : 0 < s) {H : ℝ} (hH : ∫ U, p (U : Matrix X X ℂ) ∂(μH.map (Tr.reindexU σ)) ≤ H) :
    ν.P {ω | s ≤ p (Matrix.reindex σ σ (Wr ω))} ≤
      (H + ε * (Fintype.card J : ℝ) ^ t * B) / s := by
  refine (ν.markov _ (fun ω => hp0 _) hs).trans ?_
  apply div_le_div_of_nonneg_right _ hs.le
  have := Tr.transfer_real ν Wr hW σ μH hμH hε hD hp
  linarith

/-- **The vector test fails rarely.** -/
theorem vec_fail_le (ν : FinLaw Ω) (Wr : Ω → Matrix J J ℂ)
    (hW : ∀ ω, Wr ω ∈ Matrix.unitaryGroup J ℂ) (σ : J ≃ X) (μH : Measure (UGrp J))
    (hμH : IsHaarProb μH) {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hD : RelDesign ν Wr μH t ε)
    (hz : 4 ≤ Fintype.card X) (S : Finset X) (hS : 1 ≤ S.card) (x : X → ℂ)
    (hx : ∑ j, ‖x j‖ ^ 2 = 1) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 ≤ γ) {m : ℕ} (hm : 1 ≤ m)
    (hmt : m ≤ t) :
    ν.P {ω | (1 + γ) * (S.card / Fintype.card X) < vstat S x (Matrix.reindex σ σ (Wr ω))} ≤
      ((1 + θ) ^ (2 * m) * (S.card / Fintype.card X) ^ m +
          3 * (1 + 1 / θ) ^ (2 * m) * (96 * m / Fintype.card X) ^ m +
          ε * (Fintype.card J : ℝ) ^ t * (S.card * (∑ j, ‖x j‖) ^ 2) ^ m) /
        ((1 + γ) * (S.card / Fintype.card X)) ^ m := by
  have hz0 : (0 : ℝ) < Fintype.card X := by exact_mod_cast (by omega : 0 < Fintype.card X)
  have hs0 : 0 < (1 + γ) * (S.card / Fintype.card X : ℝ) := by
    have : (0 : ℝ) < S.card := by exact_mod_cast hS
    positivity
  have hp : IsBP (I := X) t ((S.card * (∑ j, ‖x j‖) ^ 2) ^ m)
      (fun V => ((vstat S x V ^ m : ℝ) : ℂ)) :=
    (isBP_vstat_pow S x m).mono' hmt le_rfl
  have hμX := Tr.isHaarProb_map σ hμH
  have hH := haar_vec_moment (μH.map (Tr.reindexU σ)) hμX hz S x hx hθ m hm
  refine le_trans (ν.P_mono ?_) (design_markov ν Wr hW σ μH hμH hε hD hp
    (fun V => pow_nonneg (vstat_nonneg S x V) m) (pow_pos hs0 m) hH)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  exact pow_le_pow_left₀ hs0.le hω.le m

/-- **The subspace test fails rarely.** -/
theorem sub_fail_le (ν : FinLaw Ω) (Wr : Ω → Matrix J J ℂ)
    (hW : ∀ ω, Wr ω ∈ Matrix.unitaryGroup J ℂ) (σ : J ≃ X) (μH : Measure (UGrp J))
    (hμH : IsHaarProb μH) {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hD : RelDesign ν Wr μH t ε)
    (hz : 4 ≤ Fintype.card X) (S T : Finset X) {b : ℕ} (hb : 1 ≤ b) (hS : S.card = b)
    (hT : T.card ≤ b) (U : Matrix X X ℂ) (hU : U ∈ Matrix.unitaryGroup X ℂ) (l : ℕ)
    (hlt : 2 ^ l + 2 ^ l ≤ t) {K : ℝ} (hK : 0 < K) :
    ν.P {ω | K * Real.sqrt (b / Fintype.card X) <
        ‖dproj S * Matrix.reindex σ σ (Wr ω) * (U * dproj T * Uᴴ)‖} ≤
      (b * (7 * (Net.Cnet * (b + 2 ^ (l + 1)) / Fintype.card X) ^ 2 ^ (l + 1)) +
          ε * (Fintype.card J : ℝ) ^ t * (Fintype.card X *
            (Fintype.card X * ∑ k, ∑ m, ‖(U * dproj T * Uᴴ) k m‖) ^ (2 * 2 ^ l))) /
        (K * Real.sqrt (b / Fintype.card X)) ^ 2 ^ (l + 2) := by
  set Pr := U * dproj T * Uᴴ with hPr
  have hUs : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hPr2 : Pr * Pr = Pr := by
    rw [hPr]
    calc U * dproj T * Uᴴ * (U * dproj T * Uᴴ) = U * dproj T * (Uᴴ * U) * dproj T * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * dproj T * Uᴴ := by
          rw [hUs, Matrix.mul_one, Matrix.mul_assoc U, dproj_mul_self]
  have hPrh : Prᴴ = Pr := by
    rw [hPr, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      dproj_conjTranspose, Matrix.mul_assoc]
  have hz0 : (0 : ℝ) < Fintype.card X := by exact_mod_cast (by omega : 0 < Fintype.card X)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hs0 : 0 < (K * Real.sqrt (b / Fintype.card X)) ^ 2 ^ (l + 2) := by
    have : 0 < Real.sqrt (b / Fintype.card X) := Real.sqrt_pos.2 (by positivity)
    positivity
  have hp := isBP_sstat S Pr l
  have hp' : IsBP (I := X) t _ (fun V => ((sstat S Pr l V : ℝ) : ℂ)) := hp.mono' hlt le_rfl
  have hμX := Tr.isHaarProb_map σ hμH
  haveI := hμX.prob
  -- the Haar expectation of the statistic
  have hH : ∫ V : UGrp X, sstat S Pr l (V : Matrix X X ℂ) ∂(μH.map (Tr.reindexU σ)) ≤
      b * (7 * (Net.Cnet * (b + 2 ^ (l + 1)) / Fintype.card X) ^ 2 ^ (l + 1)) := by
    have hmom := haar_sub_moment (μH.map (Tr.reindexU σ)) hμX hz S T hb hS hT U hU (2 ^ (l + 1))
      Nat.one_le_two_pow
    have e2 : 2 * 2 ^ (l + 1) = 2 ^ (l + 2) := by ring
    rw [e2] at hmom
    have hcont : Continuous fun V : UGrp X => ‖dproj S * (V : Matrix X X ℂ) * Pr‖ ^ 2 ^ (l + 2) :=
      (((continuous_const.mul continuous_subtype_val).mul continuous_const).norm).pow _
    have hcont2 : Continuous fun V : UGrp X => sstat S Pr l (V : Matrix X X ℂ) := by
      have := (isBP_sstat S Pr l).continuous
      have h2 : Continuous fun V : Matrix X X ℂ => sstat S Pr l V := by
        have h3 := Complex.continuous_re.comp this
        exact h3.congr fun V => by simp
      exact h2.comp continuous_subtype_val
    calc ∫ V : UGrp X, sstat S Pr l (V : Matrix X X ℂ) ∂(μH.map (Tr.reindexU σ))
        ≤ ∫ V : UGrp X, (b : ℝ) * ‖dproj S * (V : Matrix X X ℂ) * Pr‖ ^ 2 ^ (l + 2)
            ∂(μH.map (Tr.reindexU σ)) := by
          refine integral_mono (HaarM.integrable_of_cont hcont2 _)
            (HaarM.integrable_of_cont (continuous_const.mul hcont) _) fun V => ?_
          have := sstat_le S hPr2 hPrh l (V : Matrix X X ℂ)
          rw [hS] at this
          exact this
      _ = b * ∫ V : UGrp X, ‖dproj S * (V : Matrix X X ℂ) * Pr‖ ^ 2 ^ (l + 2)
            ∂(μH.map (Tr.reindexU σ)) := integral_const_mul _ _
      _ ≤ b * (7 * (Net.Cnet * (b + 2 ^ (l + 1)) / Fintype.card X) ^ 2 ^ (l + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hb0.le
          have e3 : ((b : ℕ) : ℝ) + ((2 ^ (l + 1) : ℕ) : ℝ) = (b : ℝ) + 2 ^ (l + 1) := by
            push_cast; ring
          simpa [hPr, e3] using hmom
  refine le_trans (ν.P_mono ?_) (design_markov ν Wr hW σ μH hμH hε hD hp'
    (fun V => sstat_nonneg S Pr l V) hs0 hH)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have hge := sstat_ge S hPr2 hPrh l (Matrix.reindex σ σ (Wr ω))
  have hK0 : 0 ≤ K * Real.sqrt (b / Fintype.card X) := by positivity
  exact (pow_le_pow_left₀ hK0 hω.le _).trans hge

end Graded.Sec3
