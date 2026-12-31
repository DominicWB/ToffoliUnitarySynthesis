import GradedSynthesis.Compile.OneRunG
import GradedSynthesis.Tower.CheckCost

/-!
# Theorem 2.2: the routing checks of one run

The run of `Compile/OneRunG.lean` accepts at every coded level of its tower description the first
drawn graph that passes the level's tests (`GraphOK`); a graph passes iff the bank checker
(bipartite matching on both destination lists of every alternative, `Bank.BatchW.checkBank`)
succeeds on it (`graphOK_iff_check`), and the checker then returns the links
(`Tower.SpecW.graphLinks`). Here the cost of these checks is bounded:

* `towerCheckBits_runD_le`: one check at every coded level of `runD N` costs at most
  `CchkG · N^7` bit operations (`Tower.towerCheckBits_le`: at most `W · Φ(W)` for the width `W`
  of one invocation, and `W ≤ 2 CtG 2^q ≤ c N` by the bounds of Section 7);
* **`run_checks`**: the expected bit cost of the routing checks of one run (`checkCount`, every
  draw up to the accepted one at every level) is at most `70/61 · CchkG · N^7`.

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Filter
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Compile

open Prog Root Count Sec4 Sec4.Sched Sec5 Layout Exact Tower

/-- The width constant of the towers of the runs: `W ≤ cG · N`. -/
noncomputable def cG : ℝ := 2 * CtG * (2 + 2 ^ Qrun)

/-- **The constant of the routing checks**: one check at every coded level of a run costs at
most `CchkG · N^7` bit operations. -/
noncomputable def CchkG : ℝ := 60 * cG ^ 2 * (cG + 1) ^ 4 * (2 * cG + 2)

lemma cG_nonneg : 0 ≤ cG := by
  unfold cG; have := CtG_nonneg; positivity

/-- **One check at every coded level of the tower of a run costs at most `CchkG · N^7`.** -/
theorem towerCheckBits_runD_le {N : ℕ} (hN : 2 ≤ N) :
    (towerCheckBits (runD N) : ℝ) ≤ CchkG * N ^ 7 := by
  -- the width of one invocation of the tower
  obtain ⟨W, hW⟩ : ∃ W, W = (towq (runD N)).wcost 0 0 := ⟨_, rfl⟩
  have hb : (towerCheckBits (runD N) : ℝ) ≤ W * checkPoly W := by
    rw [hW]
    exact towerCheckBits_le _ _ _ (runD N) 0 0
  have hW0 : 0 ≤ W := by rw [hW]; exact tower_wcost_nonneg _ _ _ (runD N) 0 0
  have hspec := runD_spec N (RouteChoice.own (runD N))
  rw [TD.reroute_own] at hspec
  have hWb : W ≤ CtG * 2 ^ Fintype.card (Fin (qRun N)) * (2 ^ 0 + 2 ^ 0) := by
    rw [hW]; exact hspec.2.1 0 0
  -- `2^q ≤ (2 + 2^Qrun) N`
  obtain ⟨hNk, hlt, -⟩ := Params.clog_facts hN
  have h2q : 2 ^ qRun N ≤ 2 * N + 2 ^ Qrun := by
    have hg : 0 < 2 ^ Qrun := pow_pos (by norm_num) _
    rcases le_total (Nat.clog 2 N) Qrun with h | h
    · rw [qRun, max_eq_right h]; omega
    · rw [qRun, max_eq_left h]; omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h2q' : (2 : ℝ) ^ Fintype.card (Fin (qRun N)) ≤ (2 + 2 ^ Qrun) * N := by
    rw [Fintype.card_fin]
    have h1 : ((2 ^ qRun N : ℕ) : ℝ) ≤ ((2 * N + 2 ^ Qrun : ℕ) : ℝ) := by exact_mod_cast h2q
    push_cast at h1
    have h2 : (2 : ℝ) ^ Qrun ≤ 2 ^ Qrun * N := le_mul_of_one_le_right (by positivity) hN1
    linarith
  have hCt := CtG_nonneg
  have hWc : W ≤ cG * N := by
    unfold cG
    have : CtG * 2 ^ Fintype.card (Fin (qRun N)) * (2 ^ 0 + 2 ^ 0) ≤
        CtG * ((2 + 2 ^ Qrun) * N) * 2 := by
      simp only [pow_zero]
      have := mul_le_mul_of_nonneg_left h2q' hCt
      nlinarith
    nlinarith
  -- `W Φ(W) ≤ (cN) Φ(cN) ≤ CchkG N^7`
  have hc0 := cG_nonneg
  have hm := checkPoly_mono hW0 hWc
  have h1 : W * checkPoly W ≤ (cG * N) * checkPoly (cG * N) :=
    mul_le_mul hWc hm (checkPoly_nonneg hW0) (by positivity)
  have h2 : (cG * N) * checkPoly (cG * N) ≤ CchkG * N ^ 7 := by
    unfold checkPoly CchkG
    have e1 : cG * N + 1 ≤ (cG + 1) * N := by nlinarith
    have e2 : 2 * (cG * N) + 2 ≤ (2 * cG + 2) * N := by nlinarith
    have e3 : (cG * N + 1) ^ 4 ≤ ((cG + 1) * N) ^ 4 :=
      pow_le_pow_left₀ (by positivity) e1 4
    have hcN : 0 ≤ cG * N := by positivity
    calc cG * N * (60 * (cG * N) * (cG * N + 1) ^ 4 * (2 * (cG * N) + 2))
        = 60 * (cG * N) ^ 2 * ((cG * N + 1) ^ 4 * (2 * (cG * N) + 2)) := by ring
      _ ≤ 60 * (cG * N) ^ 2 * (((cG + 1) * N) ^ 4 * ((2 * cG + 2) * N)) := by
          gcongr
      _ = 60 * cG ^ 2 * (cG + 1) ^ 4 * (2 * cG + 2) * N ^ 7 := by ring
  linarith

/-- **The expected bit cost of the routing checks of one run**: at most `70/61 · CchkG · N^7`
(every coded level, every draw up to the accepted one, each checked by bipartite matching). -/
theorem run_checks (ε₀ : ℝ) {N : ℕ} (hN : 2 ≤ N) (M : Matrix (Fin N) (Fin N) ℂ) (τ : ℕ → ℝ)
    (wt : (Sq (Fintype.card (Fin (qRun N)))).WordTests cC)
    (K : Finset (Sq (Fintype.card (Fin (qRun N)))).Key)
    (accM : Mat (Sq (Fintype.card (Fin (qRun N)))).shape (Sq (Fintype.card (Fin (qRun N)))).L →
      Prop) [DecidablePred accM] (m : ℕ) :
    (runGLaw ε₀ M τ wt K accM m).E (fun p => checkCount m (runD N) p.1) ≤
      70 / 61 * (CchkG * N ^ 7) := by
  unfold runGLaw
  rw [FinLaw.E_prod_fst]
  have h1 := E_checkCount m (runD N)
  have h2 := towerCheckBits_runD_le hN
  linarith

end Compile

end Graded
