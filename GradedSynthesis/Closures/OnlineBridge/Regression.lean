import GradedSynthesis.RegressionGen
import GradedSynthesis.Closures.Elementary.CliffordTElem
import GradedSynthesis.Closures.PaidCost.PaidController
import GradedSynthesis.Closures.OnlineBridge.Ranges
import GradedSynthesis.Closures.OnlineBridge.Admissible
import GradedSynthesis.Closures.SelBin.PaidCorrections

namespace Graded.Algo.X.Bridge
open Gen SizeCount RegressionGen Round Depth
open scoped Matrix.Norms.L2Operator

theorem gate_tests :
    ¬ (Gate.cz 0 1 : Gate ℕ).ElemCT ∧ ¬ (Gate.cnot 0 0 : Gate ℕ).ElemCT ∧
    (Gate.t 0 : Gate ℕ).ElemCT ∧ (Gate.tdg 0 : Gate ℕ).ElemCT :=
  ⟨id, fun h => h rfl, trivial, trivial⟩

/-- A nonempty correction and a single final charge for every action in the legal trace. -/
theorem paid_example (w : ℕ) :
    (x₁.corrC fun _ => true).val.length = 22 ∧
    (execPaid w (Prg.legalP d₁) [true]).val = (Prg.circ LRule.sem (Prg.legalP d₁)).run [true] ∧
    (execPaid w (Prg.legalP d₁) [true]).cost =
      (Prg.exec LRule.sem 0 (Prg.legalP d₁) [true]).cost + w * 28 := by
  refine ⟨corr_length_true, execPaid_val _ _ _, ?_⟩
  rw [execPaid_cost, ← Prg.exec_val LRule.sem 1, controller_legal]

theorem ordinary_scanned_ranges :
    ImplSpecNP (charge ordinaryFee (implXS rkIX)) wcX :=
  ordinary_with_ranges implXS_specNP ordinary_poly

/-- The batch setup already pays for the offsets through groupC. Both size tables
share the same height and inner indices, so the only additional charge is tableFee. -/
theorem trade_scanned_ranges :
    ImplTradeSpec (charge (fun N _ => tableFee N) (implTS rkIX)) BatchD.wcT tBat batX BatchD.numBat :=
  trade_with_ranges implTS_spec table_poly

theorem paid_admissible {l : ℕ} (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1)))
    (hM : ‖M.val‖ ≤ 2⁻¹ ^ 10) {P : ℕ} (hP : 1 ≤ P) (r : ℕ)
    (zs : List (Entry l)) (h : Rnd.Outs (Paid.corrections hl P M r) (some zs)) :
    zs.length = P ∧ CorrW hl (Er l 0 M.size) (tgtIn M) zs ∧
      ∀ x ∈ zs.map Prod.fst, WFDesc (kk l + 1) x := by
  rw [Paid.corrections_eq, Rnd.outs_tick] at h
  exact corrIn_admissible hl M hM hP r zs h

end Graded.Algo.X.Bridge
