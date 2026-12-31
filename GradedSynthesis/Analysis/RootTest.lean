import GradedSynthesis.Analysis.TracePower

/-!
# The exact root test

The root test of Section 8 compares `‖B − A‖² ≤ c²/16` exactly. As a norm test it is sound and
complete at the same radius `c/4`: `rootAcc_gapTest` gives `GapTest (c/4) (c/4)`, so it accepts
every error up to the bound `c/4` of Eq. (41), including the boundary (`root_accepts_boundary`)
and every error strictly between `7c/40` and `c/4` (`root_accepts_between`,
`exists_between_accepted`). The trace-power test of `TPTest.gapTest_root` is complete only up to
`7c/40`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exact root test `‖Y‖² ≤ c²/16`. -/
def rootAcc (c : ℝ) (Y : Matrix n n ℂ) : Prop := ‖Y‖ ^ 2 ≤ c ^ 2 / 16

theorem rootAcc_iff {c : ℝ} (hc : 0 ≤ c) (Y : Matrix n n ℂ) : rootAcc c Y ↔ ‖Y‖ ≤ c / 4 := by
  unfold rootAcc
  rw [show c ^ 2 / 16 = (c / 4) ^ 2 by ring]
  exact sq_le_sq₀ (norm_nonneg _) (by positivity)

/-- **The exact root test is a norm test without a gap**: sound and complete at `c/4`. -/
theorem rootAcc_gapTest {c : ℝ} (hc : 0 ≤ c) : GapTest (c / 4) (c / 4) (rootAcc (n := n) c) :=
  ⟨fun Y h => (rootAcc_iff hc Y).1 h, fun Y h => (rootAcc_iff hc Y).2 h⟩

theorem root_accepts_boundary {c : ℝ} (hc : 0 ≤ c) {Y : Matrix n n ℂ} (hY : ‖Y‖ = c / 4) :
    rootAcc c Y :=
  (rootAcc_iff hc Y).2 hY.le

theorem root_accepts_between {c : ℝ} (hc : 0 ≤ c) {Y : Matrix n n ℂ} (_h1 : 7 * c / 40 < ‖Y‖)
    (h2 : ‖Y‖ < c / 4) : rootAcc c Y :=
  (rootAcc_iff hc Y).2 h2.le

theorem root_rejects {c : ℝ} (hc : 0 ≤ c) {Y : Matrix n n ℂ} (h : c / 4 < ‖Y‖) : ¬ rootAcc c Y :=
  fun hY => absurd ((rootAcc_iff hc Y).1 hY) (not_le.2 h)

/-- An error of norm `c/5 = 8c/40`, strictly between `7c/40` and `c/4`, is accepted. -/
theorem exists_between_accepted {c : ℝ} (hc : 0 < c) :
    ∃ Y : Matrix (Fin 1) (Fin 1) ℂ, 7 * c / 40 < ‖Y‖ ∧ ‖Y‖ < c / 4 ∧ rootAcc c Y := by
  refine ⟨((c / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ), ?_⟩
  have hn : ‖((c / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = c / 5 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_one, mul_one]
  rw [hn]
  refine ⟨by linarith, by linarith, ?_⟩
  exact root_accepts_between hc.le (by rw [hn]; linarith) (by rw [hn]; linarith)

end Graded
