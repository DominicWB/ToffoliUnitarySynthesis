import GradedSynthesis.Algo.ImplementedX
import GradedSynthesis.Precision.Batch

/-!
# The implemented compiler for one batch (Proposition E.1)

Assume `N ≥ 2`, `p ≥ 1` and a complex dyadic matrix `M` within `2^{−p−6}` of some unitary.
Write `P = 2^{kOf p + 1}` and `d = 2^{q(N)}`. For `P ≤ d²`, equivalently
`kOf p + 1 ≤ 2 q(N)`, the single batch uses the ordinary circuit of Theorem 2.2.
This includes `P = d²`. The bounds of Appendix E, Eqs. (E15)–(E17) concern the
circuit returned on success. The cost bounds come separately from `implX_specNP`.

* `TradeAt`: the trade-off form of `SoundAt`: the amplified word of a selection circuit has the
  bounds of Appendix E, Eqs. (E15)–(E17) (`O(N √p + p)` Toffolis, width `O(min(N √p, N²) + log₂(2 + p))`,
  `O(N² p / log₂(2 + N) + p)` elementary operations) and full-output error at most `2^{−p}` for
  every unitary within `2^{−p−6}` of the input.
* For `P ≤ d²`, `tradeData_witOf` identifies the resource data of the amplified
  selection circuit with those of the batched circuit with one batch.
* Under the input and precision hypotheses above, `implX_trade_small` proves
  `ImplTradeSmallStatement`. Each description returned by `implX rkIX` expands to
  a circuit satisfying `TradeAt` for every compatible unitary with a uniform constant.
  For the batched compiler at any precision, see `implT_spec` under the input
  hypotheses of `ImplTradeSpec`. Its numbering is injective for all `N,p`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

namespace X

open Round Upper Level

/-- **The trade-off form of soundness at a selection circuit**: the witness of the amplified word
`cAmp cs` (logical unitary `ampOf K N p xs`) has the bounds of Appendix E, Eqs. (E15)–(E17) with constant `C`,
and full-output error at most `2^{−p}` for every unitary `U` with `‖M − U‖ ≤ 2^{−p−6}`. -/
def TradeAt (K : SchemeCore) (C : ℝ) {N : ℕ} (p : ℕ) (M U₀ : Matrix (Fin N) (Fin N) ℂ)
    (xs : ℕ → K.Desc (Fin (qOf N))) (t : ℕ) (cs : Circ (SelW K N p ⊕ Fin t)) : Prop :=
  ∃ (hU : Implements (Amp.cAmp cs) (Amp.EG (Fin (qOf N)) (wN K N) (kOf p) t)
      (ampOf K N p xs))
    (hD : DiamondLE (ampOf K N p xs * dataEmb N (qOf N) (AncW K N p))
      (dataEmb N (qOf N) (AncW K N p) * U₀) ((1 / 2 : ℝ) ^ p)),
    (witOf K U₀ xs t cs hU hD).circ.Elem ∧
    ((witOf K U₀ xs t cs hU hD).tofCount : ℝ) ≤ C * (N * Real.sqrt p + p) ∧
    ((witOf K U₀ xs t cs hU hD).width : ℝ) ≤
      C * (min (N * Real.sqrt p) ((N : ℝ) ^ 2) + Real.logb 2 (2 + p)) ∧
    ((witOf K U₀ xs t cs hU hD).gateCount : ℝ) ≤
      C * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) + p) ∧
    ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      DiamondLE (ampOf K N p xs * dataEmb N (qOf N) (AncW K N p))
        (dataEmb N (qOf N) (AncW K N p) * U) ((1 / 2 : ℝ) ^ p)

/-- **For `P ≤ d²`, the compiler's circuit has the data of the batched circuit with one batch**:
its selection circuit satisfies the bounds of `Batch.select_ext` at the batch width
`bOf N p = kOf p + 1`, and the witness of its amplified word has the exact counts and width of
`Batch.TradeData`. -/
theorem tradeData_witOf {N p : ℕ} (hb : kOf p + 1 ≤ 2 * qOf N)
    {U₀ : Matrix (Fin N) (Fin N) ℂ} (xs : ℕ → KX.Desc (Fin (qOf N)))
    (hU : Implements (Amp.cAmp (selX N p xs))
      (Amp.EG (Fin (qOf N)) (wN KX N) (kOf p) (Fintype.card (RtSel.TWRt (lN N) (kOf p + 1))))
      (ampOf KX N p xs))
    (hD : DiamondLE (ampOf KX N p xs * dataEmb N (qOf N) (AncW KX N p))
      (dataEmb N (qOf N) (AncW KX N p) * U₀) ((1 / 2 : ℝ) ^ p)) :
    Batch.TradeData (KX.toScheme selectFor_KX) N p
      (witOf KX U₀ xs (Fintype.card (RtSel.TWRt (lN N) (kOf p + 1))) (selX N p xs) hU hD) := by
  obtain ⟨-, -, htof, hcard, hops⟩ := selX_spec N p xs
  have hB : Batch.bOf N p = kOf p + 1 := Batch.bOf_of_le hb
  refine ⟨Fintype.card (RtSel.TWRt (lN N) (kOf p + 1)), selX N p xs, ⟨?_, ?_, ?_⟩, rfl, rfl,
    ?_, GradedWitness.prepCount_le_width _⟩
  · have e : (2 : ℝ) ^ (kOf p + 1 - Batch.bOf N p) *
        Batch.tB (KX.toScheme selectFor_KX) (Fin (qOf N)) (Batch.bOf N p) +
        8 * ((2 : ℝ) ^ (kOf p + 1 - Batch.bOf N p) - 1) =
        Batch.tB (KX.toScheme selectFor_KX) (Fin (qOf N)) (kOf p + 1) := by
      rw [hB]; simp
    have h0 : ((selX N p xs).tofCount : ℝ) ≤
        Batch.tB (KX.toScheme selectFor_KX) (Fin (qOf N)) (kOf p + 1) := htof
    exact h0.trans e.symm.le
  · have e : Batch.tB (KX.toScheme selectFor_KX) (Fin (qOf N)) (Batch.bOf N p) +
        2 * ((kOf p + 1 - Batch.bOf N p : ℕ) : ℝ) =
        Batch.tB (KX.toScheme selectFor_KX) (Fin (qOf N)) (kOf p + 1) := by
      rw [hB]; simp
    have h1 : Fintype.card (RtSel.TWRt (lN N) (kOf p + 1)) ≤
        Fintype.card (SelW KX N p ⊕
          Fin (Fintype.card (RtSel.TWRt (Fintype.card (Fin (qOf N))) (kOf p + 1)))) := by
      rw [Fintype.card_sum (α := SelW KX N p), Fintype.card_fin]
      exact Nat.le_add_left _ _
    have h2 : ((Fintype.card (RtSel.TWRt (lN N) (kOf p + 1)) : ℕ) : ℝ) ≤
        Batch.tB (KX.toScheme selectFor_KX) (Fin (qOf N)) (kOf p + 1) :=
      (Nat.cast_le.2 h1).trans hcard
    exact h2.trans e.symm.le
  · have e : (2 : ℝ) ^ (kOf p + 1 - Batch.bOf N p) *
        Batch.gB (KX.toScheme selectFor_KX) (Fin (qOf N)) (Batch.bOf N p) +
        12 * ((2 : ℝ) ^ (kOf p + 1 - Batch.bOf N p) - 1) =
        Batch.gB (KX.toScheme selectFor_KX) (Fin (qOf N)) (kOf p + 1) := by
      rw [hB]; simp
    have h1 : ((selX N p xs).opCount : ℝ) ≤
        ((Fintype.card (RtSel.TWRt (Fintype.card (Fin (qOf N))) (kOf p + 1)) +
          (selX N p xs).opCount : ℕ) : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ (Fintype.card (RtSel.TWRt (Fintype.card (Fin (qOf N))) (kOf p + 1)) : ℝ) :=
        Nat.cast_nonneg _
      linarith
    have h2 : ((selX N p xs).opCount : ℝ) ≤
        Batch.gB (KX.toScheme selectFor_KX) (Fin (qOf N)) (kOf p + 1) := h1.trans hops
    exact h2.trans e.symm.le
  · simp only [witOf, GradedWitness.width, Fintype.card_sum, Fintype.card_fin,
      Amp.length_restW, wN, SchemeCore.toScheme]

/-- **Proposition E.1 for the implemented compiler when `P ≤ d²`** (the statement). There is one
constant `C` such that for all `N ≥ 2`, `p ≥ 1` with `kOf p + 1 ≤ 2 q(N)` and every input `M` within
`2^{−p−6}` of a unitary `U₀`, every description returned by `implX rkIX` (after any number of
trials) expands to the amplified selection circuit of some programs, whose witness has the bounds
of Appendix E, Eqs. (E15)–(E17) and full-output error at most `2^{−p}` for every unitary within `2^{−p−6}` of
`M` (`TradeAt`). The costs of compilation and execution are those of `implX_specNP`. -/
def ImplTradeSmallStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N p : ℕ) (M : InMat N), 2 ≤ N → 1 ≤ p →
    kOf p + 1 ≤ 2 * qOf N →
    ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
    ∀ (r : ℕ) (d : Gen.Prg Gen.LRule ℕ), Rnd.Outs (implX rkIX N p M r) (some d) →
      ∃ xs : Out N, Gen.Prg.circ Gen.LRule.sem d =
          (Amp.cAmp (selX N p xs)).map (fun v : GWX N p => (Rk.rk v : ℕ)) ∧
        TradeAt KX C p M.val U₀ xs (Fintype.card (RtSel.TWRt (lN N) (kOf p + 1)))
          (selX N p xs)

/-- **Proposition E.1 for the implemented compiler when `P ≤ d²`**: `implX rkIX` satisfies
`ImplTradeSmallStatement` with the constant `Kup` of the scheme of the implemented family. -/
theorem implX_trade_small : ImplTradeSmallStatement := by
  obtain ⟨C, Cw, k, hC, hCw, H⟩ := implX_specNP
  refine ⟨Kup (KX.toScheme selectFor_KX), Kup_pos _,
    fun N p M hN hp hb U₀ hU₀ hM r d hd => ?_⟩
  obtain ⟨-, -, -, hout⟩ := H N p M hN hp U₀ hU₀ hM
  obtain ⟨-, -, xs, hcirc, hsound⟩ := hout r d hd
  obtain ⟨hU, hD, -, hall⟩ := hsound
  refine ⟨xs, hcirc, hU, hD, ?_⟩
  have hdat := tradeData_witOf (U₀ := U₀) hb xs hU hD
  obtain ⟨h1, h2, h3⟩ := Batch.trade_bounds_of_data _ hN hp _ hdat
  exact ⟨Amp.elem_cAmp (selX_spec N p xs).1, h1, h2, h3, hall⟩

end X

end Algo

end Graded
