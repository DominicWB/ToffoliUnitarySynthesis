import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nets of the unit sphere of a finite-dimensional real space

A maximal set of points of the unit sphere separated by at least `ε` is an `ε`-net, and comparing
volumes bounds its size: the balls of radius `ε / 2` about its points have disjoint interiors and
lie in the ball of radius `1 + ε / 2`, so there are at most `(1 + 2 / ε) ^ dim` points.

* `card_le_of_separated`: the volume bound.
* `exists_sphere_net`: the net. With `ε = 1/2` it has at most `5 ^ dim` points (Appendix A.3), and
  with `ε = 1/4` at most `9 ^ dim` points (Appendix B.2).
* `opNorm_le_two_mul_of_half_net`: a real linear map is bounded by twice its largest value on a
  `1/2`-net.
* `opNorm_le_two_mul_of_quarter_net`: a complex linear map is bounded by twice its largest matrix
  element between points of a `1/4`-net.
-/

open MeasureTheory Metric Module

open scoped ENNReal Function

namespace Graded.Paper.SphereNet

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The volume bound**: a finite set of points of the closed unit ball at mutual distance at
least `ε` has at most `(1 + 2 / ε) ^ dim` elements. -/
theorem card_le_of_separated {ε : ℝ} (hε : 0 < ε) (s : Finset E) (hs : ∀ c ∈ s, ‖c‖ ≤ 1)
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ε ≤ ‖c - d‖) :
    (s.card : ℝ) ≤ (1 + 2 / ε) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hδ : 0 < ε / 2 := by positivity
  have hρ : 0 < 1 + ε / 2 := by positivity
  set A := ⋃ c ∈ s, ball (c : E) (ε / 2) with hA
  have hdisj : Set.Pairwise (s : Set E) (Disjoint on fun c => ball (c : E) (ε / 2)) := by
    rintro c hc d hd hcd
    apply ball_disjoint_ball
    rw [dist_eq_norm, add_halves]
    exact h c hc d hd hcd
  have hsub : A ⊆ ball (0 : E) (1 + ε / 2) := by
    refine Set.iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right, add_comm]
    exact add_le_add (hs x hx) le_rfl
  have hvol : (s.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal ((1 + ε / 2) ^ finrank ℝ E) * μ (ball 0 1) :=
    calc (s.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ finrank ℝ E) * μ (ball 0 1) = μ A := by
          rw [hA, measure_biUnion_finset hdisj fun c _ => measurableSet_ball]
          simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) (1 + ε / 2)) := measure_mono hsub
      _ = ENNReal.ofReal ((1 + ε / 2) ^ finrank ℝ E) * μ (ball 0 1) := by
          rw [μ.addHaar_ball_of_pos _ hρ]
  have hcard : (s.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ finrank ℝ E) ≤
      ENNReal.ofReal ((1 + ε / 2) ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).1 hvol
  have hreal := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) hcard
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] at hreal
  have e : (1 + 2 / ε) = (1 + ε / 2) / (ε / 2) := by field_simp; ring
  rw [e, div_pow, le_div_iff₀ (pow_pos hδ _)]
  exact hreal

/-- **An `ε`-net of the unit sphere** with at most `(1 + 2 / ε) ^ dim` points, all on the sphere:
a maximal set of points separated by at least `ε`. -/
theorem exists_sphere_net (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset E, (∀ x ∈ N, ‖x‖ = 1) ∧ (N.card : ℝ) ≤ (1 + 2 / ε) ^ finrank ℝ E ∧
      ∀ y : E, ‖y‖ = 1 → ∃ x ∈ N, ‖y - x‖ < ε := by
  classical
  let Q : ℕ → Prop := fun k => ∃ s : Finset E, s.card = k ∧ (∀ x ∈ s, ‖x‖ = 1) ∧
    ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ε ≤ ‖c - d‖
  have hbound : ∀ k, Q k → k ≤ ⌊(1 + 2 / ε) ^ finrank ℝ E⌋₊ := by
    rintro k ⟨s, rfl, h1, h2⟩
    exact Nat.le_floor (card_le_of_separated hε s (fun c hc => (h1 c hc).le) h2)
  have h0 : Q 0 := ⟨∅, rfl, by simp, by simp⟩
  obtain ⟨N, hcard, hsph, hsep⟩ : Q (Nat.findGreatest Q ⌊(1 + 2 / ε) ^ finrank ℝ E⌋₊) :=
    Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨N, hsph, card_le_of_separated hε N (fun c hc => (hsph c hc).le) hsep, ?_⟩
  intro y hy
  by_contra hno
  push Not at hno
  have hyN : y ∉ N := fun hmem => by
    have := hno y hmem
    rw [sub_self, norm_zero] at this
    linarith
  have hQ : Q (N.card + 1) := by
    refine ⟨insert y N, Finset.card_insert_of_notMem hyN, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [hy, hsph x hx]
    · intro c hc d hd hcd
      rcases Finset.mem_insert.1 hc with rfl | hc' <;> rcases Finset.mem_insert.1 hd with rfl | hd'
      · exact absurd rfl hcd
      · exact hno d hd'
      · rw [norm_sub_rev]; exact hno c hc'
      · exact hsep c hc' d hd' hcd
  have := Nat.le_findGreatest (hbound _ hQ) hQ
  omega

end Volume

/-! ### Operator norms from nets -/

/-- **The one-sided bound from a `1/2`-net**: `‖T‖ ≤ 2 max_x ‖T x‖`. -/
theorem opNorm_le_two_mul_of_half_net {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {N : Finset E}
    (hN : ∀ y : E, ‖y‖ = 1 → ∃ x ∈ N, ‖y - x‖ < 1 / 2) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ x ∈ N, ‖T x‖ ≤ τ) : ‖T‖ ≤ 2 * τ := by
  have hb : ‖T‖ ≤ τ + ‖T‖ / 2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun y hy => ?_
    obtain ⟨x, hx, hxy⟩ := hN y hy
    calc ‖T y‖ = ‖T x + T (y - x)‖ := by rw [map_sub, add_sub_cancel]
      _ ≤ ‖T x‖ + ‖T‖ * ‖y - x‖ := (norm_add_le _ _).trans (by gcongr; exact T.le_opNorm _)
      _ ≤ τ + ‖T‖ * (1 / 2) := by gcongr; exact h x hx
      _ = τ + ‖T‖ / 2 := by ring
  linarith

/-- **The two-sided bound from a `1/4`-net**: `‖T‖ ≤ 2 max_{x,y} |⟨x, T y⟩|`. -/
theorem opNorm_le_two_mul_of_quarter_net {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) {N : Finset E} (hsph : ∀ x ∈ N, ‖x‖ = 1)
    (hN : ∀ y : E, ‖y‖ = 1 → ∃ x ∈ N, ‖y - x‖ < 1 / 4) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ x ∈ N, ∀ y ∈ N, ‖inner ℂ x (T y)‖ ≤ τ) : ‖T‖ ≤ 2 * τ := by
  have hb : ‖T‖ ≤ τ + ‖T‖ / 2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun y hy => ?_
    rcases eq_or_ne (T y) 0 with h0 | h0
    · rw [h0, norm_zero]; positivity
    have hpos : 0 < ‖T y‖ := norm_pos_iff.2 h0
    -- the unit vector `x` for which `⟨x, T y⟩ = ‖T y‖`
    set x : E := ((‖T y‖⁻¹ : ℝ) : ℂ) • T y with hxdef
    have hx : ‖x‖ = 1 := by
      rw [hxdef, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hpos.ne']
    have hxy : ‖T y‖ = ‖inner ℂ x (T y)‖ := by
      rw [hxdef, inner_smul_left, inner_self_eq_norm_sq_to_K]
      simp only [Complex.conj_ofReal, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_norm, RCLike.norm_ofReal]
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    obtain ⟨x₀, hx₀, hdx⟩ := hN x hx
    obtain ⟨y₀, hy₀, hdy⟩ := hN y hy
    have e : inner ℂ x (T y) =
        inner ℂ x₀ (T y₀) + inner ℂ (x - x₀) (T y) + inner ℂ x₀ (T (y - y₀)) := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    have b1 : ‖inner ℂ (x - x₀) (T y)‖ ≤ 1 / 4 * ‖T‖ := by
      calc ‖inner ℂ (x - x₀) (T y)‖ ≤ ‖x - x₀‖ * ‖T y‖ := norm_inner_le_norm _ _
        _ ≤ 1 / 4 * (‖T‖ * ‖y‖) := by gcongr; exact T.le_opNorm y
        _ = 1 / 4 * ‖T‖ := by rw [hy, mul_one]
    have b2 : ‖inner ℂ x₀ (T (y - y₀))‖ ≤ 1 / 4 * ‖T‖ := by
      calc ‖inner ℂ x₀ (T (y - y₀))‖ ≤ ‖x₀‖ * ‖T (y - y₀)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖T‖ * ‖y - y₀‖) := by rw [hsph x₀ hx₀]; gcongr; exact T.le_opNorm _
        _ ≤ 1 * (‖T‖ * (1 / 4)) := by gcongr
        _ = 1 / 4 * ‖T‖ := by ring
    calc ‖T y‖ = ‖inner ℂ x (T y)‖ := hxy
      _ ≤ ‖inner ℂ x₀ (T y₀)‖ + ‖inner ℂ (x - x₀) (T y)‖ + ‖inner ℂ x₀ (T (y - y₀))‖ := by
          rw [e]; exact norm_add₃_le
      _ ≤ τ + 1 / 4 * ‖T‖ + 1 / 4 * ‖T‖ := by gcongr; exact h x₀ hx₀ y₀ hy₀
      _ = τ + ‖T‖ / 2 := by ring
  linarith

end Graded.Paper.SphereNet
