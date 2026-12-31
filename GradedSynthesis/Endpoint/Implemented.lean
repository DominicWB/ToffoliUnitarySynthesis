import GradedSynthesis.Endpoint.Results
import GradedSynthesis.Algo.ImplementedX
import GradedSynthesis.Algo.CostXFinal
import GradedSynthesis.Lower.CliffordT
import GradedSynthesis.Lower.WidthImp
import GradedSynthesis.Lower.Model
import GradedSynthesis.Lower.Product
import GradedSynthesis.Precision.BinSelect
import GradedSynthesis.Algo.TradeX
import GradedSynthesis.Algo.AlignX
import GradedSynthesis.Algo.SuppliedX
import GradedSynthesis.Semantics.PhaseFeedCtl
import GradedSynthesis.Algo.ImplTrade
import GradedSynthesis.Algo.SuppliedCounts

/-!
# Theorem 2.2 for the implemented algorithm, and further statements

The implementation bounds below apply under the input hypotheses of their respective
specifications. For the ordinary compiler assume `N ≥ 2`, `p ≥ 1` and a dyadic matrix `M`
within `2^{−p−6}` of some unitary.

* `implementedCompilerStatement`: **Theorem 2.2 for the implemented algorithm**
  `Algo.X.implX Algo.X.rkIX` (`Algo.X.implX_spec`): one Las Vegas procedure on `N`, `p`, `M` and
  fair bits whose truncations after `r` trials fail with probability at most `2^{−r}` and have
  expected bit cost polynomial in `N`, `p` and the input bit length (setup, failed trials,
  restarts and the emission of the description included), returning descriptions of polynomial
  size whose expansion by the controller costs polynomially many bit operations along every record
  and is the amplified selection circuit of the returned programs, sound for every unitary
  within `2^{−p−6}` of `M` with the bounds of Eqs. (5)–(7) (`Algo.X.ImplSpec`);
* `implementedCompilerStatementNP`: the same procedure with the size of every returned
  description and the cost of the controller on every record bounded by a polynomial in `N` and
  `p` alone, uniformly over promised inputs, trial counts and records (`Algo.X.ImplSpecNP`, proved as
  `Algo.X.implX_specNP`); the expected cost of compilation keeps the input bit length;
* For `l ≥ 4095`, `Algo.X.prop21X_oneTarget` takes a represented aligned target with
  `Inv E A` and `E ≥ eB l (kk l + 1)`. For raw dyadic `M` with `‖M.val‖ ≤ 2⁻¹⁰`,
  use `Algo.X.prop72X` at `P = 1`, including alignment.
* For `l ≥ 4095` and `P ≥ 1`, `Algo.X.prop72X` takes raw dyadic input with
  `‖M.val‖ ≤ 2⁻¹⁰`. With the same layout and length floors, `Algo.X.prop72X_list`
  takes an aligned target `A` at `E ≥ eB l (kk l + 1)` with `Inv E A` and numerators
  `X` representing `A` at `E`. Under the respective hypotheses, success gives `P`
  ordered programs, exact blocks and residuals. Failure probability after `r`
  trials is at most `2^{−r}`. The raw expected charge includes alignment.
* For `N ≥ 2`, `suppliedListStatement` assumes prepared access to `m` well-formed
  programs (possibly none) and any mode table on `k` control qubits. It gives exact
  clean blocks and a selector. Generation, size and per-record controller cost are
  polynomial in `d + m + 2^k`. For a finite nonempty list and its `2 m 2^k` mode bits
  see `Algo.X.Paid.supplied_spec`. For `N ≥ 2` and `m ≥ 1`, `suppliedListCountsStatement`
  adds the three quantum counts of
  the same concrete circuit `Gen.BinSel.binCircL`: at most `C 2^k d √m` Toffoli gates and wires
  and at most `C 2^k d² m / log₂ (2 + d m)` operations and temporaries
  (`Algo.X.SuppliedListCountsStatement`);
* For at least 4095 data wires, `binSelectStatement` implements `SEL_bin` on arbitrary
  inputs for `m ≥ 1` targets of norm at most `2⁻¹⁰`, allowing repetitions and any table
  of modes on `k` control qubits. The three bounds of Eqs. (43)–(44) carry a factor
  `2^k`, absorbed in the constant when `k` is fixed as in Proposition 3.1(ii).
* For `N ≥ 2`, `p ≥ 1` and a complex matrix `M` within `2^{−p−6}` of some unitary,
  `tradeOutputStatement` gives one elementary circuit with the three bounds of
  Appendix E, Eqs. (E15)–(E17), and error at most `2^{−p}` for every compatible
  unitary. If `M` is also dyadic and `P ≤ d²` (`kOf p + 1 ≤ 2 q(N)`),
  `implementedTradeSmallStatement` gives these same resource and error bounds for
  each description returned by the ordinary compiler. Its cost bounds follow from
  `implementedCompilerStatementNP`.
* `implementedTradeStatement` proves `Algo.X.ImplTradeSpec` for `Algo.X.implT Algo.X.rkIX`.
  The numbering `Gen.BatchD.numBat` is injective for all `N,p`. For `N ≥ 2`, `p ≥ 1`
  and dyadic `M` within `2^{−p−6}` of a unitary, the truncations form one procedure.
  On this domain, failure after `r` trials has probability at most `2^{−r}`, the cost
  bounds apply and every output meets Proposition E.1 for every compatible unitary.
* Under the hypotheses of the cited declarations, `lowerStatementCliffordT` assumes static `NoToffoli` circuits with five primitive one-qubit Cliffords and simultaneous `Tb, Gb, Wb` caps.
  `lowerWidthStatement` gives (322) for static five-generator `Elem` circuits with the same three caps. `Graded.GenModel.lowerWidthStatementGenModel24` needs only count and width.
  `lowerProductStatement` and `lowerProductStatementCliffordT` use count and width caps only
  in the corresponding static models, giving (319) for the Toffoli count and for the `T` count.
  `Lower.lowerStatementPaperModel` assumes fixed data outputs, five one-qubit Cliffords and joint `Tb, Gb, Wb` caps
  with reusable work wires and peak width. Under the hypotheses of `Graded.Lower.lowerStatementWitness`,
  the lower bounds also apply to elementary witness families.
* `RecordsAre.feedCtl` (`Semantics/PhaseFeedCtl.lean`): **Lemma 6.1** with its control qubit,
  Eq. (160).
-/

namespace Graded

/-- **Theorem 2.2 for the implemented algorithm**: `Algo.X.implX Algo.X.rkIX` satisfies
`Algo.X.ImplSpec` with the controller charge `Algo.X.wcX`. -/
theorem implementedCompilerStatement :
    Algo.X.ImplSpec (Algo.X.implX Algo.X.rkIX) Algo.X.wcX :=
  Algo.X.implX_spec

/-- Assume `N ≥ 2`, `p ≥ 1` and a complex dyadic input within `2^{−p−6}` of some unitary.
By `Algo.X.ImplSpecNP` the returned size and every controller charge are polynomial in
`N + p`, uniformly over bit lengths. Expected construction cost can depend on input bit
length. Output soundness holds for every compatible unitary. -/
theorem implementedCompilerStatementNP :
    Algo.X.ImplSpecNP (Algo.X.implX Algo.X.rkIX) Algo.X.wcX :=
  Algo.X.implX_specNP

/-- Proposition 3.1(ii) with binary selection on at least 4095 data wires. Given `m ≥ 1`
targets of norm at most `2⁻¹⁰`, `Precision.BinSelectStatement` permits repetitions and
any mode table on `k` control qubits. Padded labels and unused settings act as the identity.
The bounds of Eqs. (43)–(44) include a factor `2^k` when `k` varies. -/
theorem binSelectStatement : Precision.BinSelectStatement :=
  Precision.binSelect_of_fixedAccuracy fixedAccuracyStatement

/-- Under the hypotheses of `Graded.LowerProductStatement`, Eq. (319) holds with the Toffoli count for static
five-generator elementary circuits with uniform Toffoli and width caps. -/
theorem lowerProductStatement : LowerProductStatement := Lower.lowerProductStatement

/-- Under the hypotheses of `Graded.LowerProductStatementCliffordT`, Eq. (319) holds for static
`NoToffoli` circuits with uniform `T` and width caps. -/
theorem lowerProductStatementCliffordT : LowerProductStatementCliffordT :=
  Lower.lowerProductStatementCliffordT

/-- For `N ≥ 2`, `p ≥ 1` and a complex matrix `M` within `2^{−p−6}` of some unitary,
`Batch.TradeOutputStatement` gives one elementary circuit satisfying Appendix E,
Eqs. (E15)–(E17), with error at most `2^{−p}` for every unitary within `2^{−p−6}`
of `M` (Proposition E.1). -/
theorem tradeOutputStatement : Batch.TradeOutputStatement :=
  Batch.tradeOutput_of_fixedAccuracy fixedAccuracyStatement

/-- Proposition E.1 for one batch. Assume `N ≥ 2`, `p ≥ 1`, `P ≤ d²`
(equivalently `kOf p + 1 ≤ 2 q(N)`) and a dyadic matrix `M` within `2^{−p−6}` of a
unitary. Every description returned by
`Algo.X.implX Algo.X.rkIX` meets the resource bounds and has full-output error at most
`2^{−p}` for every compatible unitary. See `implementedCompilerStatementNP` for costs. -/
theorem implementedTradeSmallStatement : Algo.X.ImplTradeSmallStatement :=
  Algo.X.implX_trade_small

/-- The trade compiler has injective numbering for all `N,p`. For `N ≥ 2`, `p ≥ 1`
and dyadic `M` within `2^{−p−6}` of some unitary, `Algo.X.ImplTradeSpec` gives the continuation law
and bounds expected cost and failure probability (at most `2^{−r}` after `r` trials).
Expected construction cost may depend on input bit length. Size and every controller
charge are polynomial in `N + p`. Each amplified batched circuit meets Proposition E.1
for every compatible unitary. -/
theorem implementedTradeStatement :
    Algo.X.ImplTradeSpec (Algo.X.implT Algo.X.rkIX) Gen.BatchD.wcT Algo.X.tBat Algo.X.batX
      Gen.BatchD.numBat :=
  Algo.X.implT_spec

/-- For `N ≥ 2`, prepared access to `m` well-formed programs (including the case `m = 0`)
and a mode table on `k` control qubits, `Algo.X.SuppliedListStatement` gives exact clean
blocks and a selector. Generation, size and controller cost on each record are polynomial
in `d + m + 2^k`. -/
theorem suppliedListStatement : Algo.X.SuppliedListStatement := Algo.X.suppliedList_spec

/-- Proposition 8.2(ii). The first conjunct is `suppliedListStatement` for `N ≥ 2`,
including `m = 0`. For `N ≥ 2` and `m ≥ 1`, `Algo.X.SuppliedListCountsStatement` bounds
the concrete selector `Gen.BinSel.binCircL` of Eqs. (43)–(44). It uses at most
`C 2^k d √m` Toffoli gates on each record and at most `C 2^k d √m` wires. Operations
and temporaries together are bounded by `C 2^k d² m / log₂ (2 + d m)`. -/
theorem suppliedListCountsStatement :
    Algo.X.SuppliedListStatement ∧ Algo.X.SuppliedListCountsStatement :=
  ⟨Algo.X.suppliedList_spec, Algo.X.suppliedListCounts_spec⟩

end Graded
