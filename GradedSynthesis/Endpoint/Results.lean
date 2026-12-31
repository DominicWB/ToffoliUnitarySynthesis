import GradedSynthesis.Level.Main
import GradedSynthesis.Level.AsymMain
import GradedSynthesis.Level.SelectionCost.SelectionBounds
import GradedSynthesis.Algo.Final
import GradedSynthesis.Lower.Statement
import GradedSynthesis.Lower.Volume
import GradedSynthesis.Precision.Upper
import GradedSynthesis.Precision.Batch

/-!
# The main results

With every construction premise discharged:

* `selectWith_walsh` proves coherent selection for `2^L` programs with global modes
  on at least 4095 data wires for the finite core of the family in Eq. (A4), using
  `Level.root_plan` with the resource bounds of Eqs. (42)–(43) (`Paper.SelectionCost.select_bounds`),
  through `Level.RtSel.selectWith_of_root`;
* `fixedAccuracyStatement`: **Approximation and global selection in Proposition 3.1** on at least 4095 data wires for targets of norm at most `2⁻¹⁰` for `m = 2^L` programs with global
  modes (`Round.fixedAccuracy_of_walsh`);
* `upperStatement` and `upperStatementReal` give the integer and real upper bounds of Theorem 2.1 for `N ≥ 2` and unitary targets, with `p ≥ 1` or `0 < ε ≤ 1/2` respectively.
  In the real-error regime `upperStatementCliffordT` gives `NoToffoli`. See `Graded.upperStatementCliffordTElem` for `ElemCT`.
* For `N ≥ 2`, `p ≥ 1` and unitary targets, `tradeStatement`: **the counts of Proposition E.1**, Appendix E, Eqs. (E15)–(E17) (the width at very high
  precision);
* For `N ≥ 2`, `p ≥ 1` and a complex matrix `M` within `2^{−p−6}` of some unitary,
  `compilerOutputStatement` gives one circuit with error at most `2^{−p}` for
  every unitary within `2^{−p−6}` of `M` (Theorem 2.2).
* For dyadic inputs with `N ≥ 2`, `p ≥ 1` and `M` within `ρ = 2^{−p−6}` of a unitary, `compileSpec_compile` bounds expected cost, failure probability and output error at each
  cap in `Algo.CompileSpec`. Agreement across successful paths is a separate theorem,
  `compileSpecCoherent_compile`. For the restarted implementation see the continuation
  clause of `Algo.X.ImplSpecNP`.
* Under the hypotheses of `LowerStatement`, `lowerStatement` gives the joint static `Circ.Elem` bounds with five one-qubit Cliffords and simultaneous count, operation and width caps.
* `volumeStatement` gives a consequence of Lemma 10.1 for the branch states of static adaptive circuits, for `N² ℓ` above a constant.

Theorem 2.2 for the implemented algorithm, Proposition 3.1(iii), the selection of Eq. (40),
Proposition 8.2, Proposition E.1 for every compatible unitary and for the implemented compiler at
every precision, and the further statements of the lower bounds are collected in
`Endpoint/Implemented.lean`.
-/

namespace Graded

/-- Coherent selection for the finite core of Eq. (A4) on at least 4095 data wires,
with `2^L` programs and global modes. -/
theorem selectWith_walsh :
    ∃ Csel : ℝ, Round.SelectWith (Round.finCore Round.walshFam Round.absSupply_walshFam) Csel :=
  Paper.SelectionCost.coherent_selection

/-- **Approximation and global selection in Proposition 3.1** on at least 4095 data wires for targets of norm at most `2⁻¹⁰` for `m = 2^L` programs with global modes. -/
theorem fixedAccuracyStatement : FixedAccuracyStatement := by
  obtain ⟨Csel, h⟩ := selectWith_walsh
  exact Round.fixedAccuracy_of_walsh Csel h

/-- **The upper bounds of Theorem 2.1** for unitary targets with `N ≥ 2` and integer precision `p ≥ 1`. -/
theorem upperStatement : UpperStatement := Upper.upper_of_fixedAccuracy fixedAccuracyStatement

/-- **The upper bounds of Theorem 2.1** for unitary targets with `N ≥ 2` and `0 < ε ≤ 1/2`. -/
theorem upperStatementReal : UpperStatementReal :=
  Upper.upperReal_of_fixedAccuracy fixedAccuracyStatement

/-- The `NoToffoli` upper bounds for unitary targets with `N ≥ 2` and `0 < ε ≤ 1/2`. Elementary legality is separate in `Graded.upperStatementCliffordTElem`. -/
theorem upperStatementCliffordT : UpperStatementCliffordT :=
  Upper.cliffordT_of_fixedAccuracy fixedAccuracyStatement

/-- **The counts of Proposition E.1**, Appendix E, Eqs. (E15)–(E17), for unitary targets with `N ≥ 2` and `p ≥ 1`. -/
theorem tradeStatement : TradeStatement := Batch.trade_of_fixedAccuracy fixedAccuracyStatement

/-- **Circuit existence in Theorem 2.2 under the hypotheses of `CompilerOutputStatement`.** -/
theorem compilerOutputStatement : CompilerOutputStatement :=
  Upper.compilerOutput_of_fixedAccuracy fixedAccuracyStatement

/-- The per-cap cost, failure and soundness guarantees under the input hypotheses of `Algo.CompileSpec`. -/
theorem compileSpec_compile : Algo.CompileSpec Algo.compile := by
  obtain ⟨Csel, h⟩ := selectWith_walsh
  exact Algo.compile_of_select Csel h

/-- Static five-generator bounds under the hypotheses of `Graded.LowerStatement`, including all three caps. -/
theorem lowerStatement : LowerStatement := Lower.lowerStatement

/-- Thresholded branch-ray estimate of `Graded.VolumeStatement`, a consequence of Lemma 10.1. -/
theorem volumeStatement : VolumeStatement := Lower.volumeStatement

end Graded
