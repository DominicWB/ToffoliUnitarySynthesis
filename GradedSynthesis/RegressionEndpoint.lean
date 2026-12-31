import GradedSynthesis.Endpoint.Implemented
import GradedSynthesis.Algo.AlignX

/-!
# Regression tests: the strengthened statements

* **Execution cost** (Theorem 2.2). For `N ≥ 2`, `p ≥ 1` and `M` within `2^{−p−6}` of a unitary,
  the example checks the uniform polynomial controller bound on every record, regardless
  of input bit length. The full theorem
  `implementedCompilerStatementNP` also bounds description size.
* **Linear gate caps** (Proposition 10.4). For suitable `c > 0` and `L₀`, take `N ≥ 2`,
  `0 < ε ≤ 1/2`, `N² ℓ ≥ L₀` and `K > 0`, with `ℓ = ell ε`. A family approximating
  every unitary within `ε` with uniform width cap `Wb` and count cap `K N` satisfies
  `Wb ≥ c N ℓ / K`. In Eq. (318) the count is that of the `T` and `T†` gates for `NoToffoli` circuits,
  and that of the Toffoli gates for `Elem` circuits.
* **One circuit for every compatible unitary** (Proposition E.1) gives the trade-off bounds for
  the input `M = U` (`Batch.trade_of_tradeOutput`).
* For `l ≥ 4095` and `‖M.val‖ ≤ 2⁻¹⁰`, the three-program example checks the length,
  the first block's accuracy and the residual starting at `2 (R₀ − B₀)`. For the same inputs and `P ≥ 1` the
  failure probability after `r` trials is at most `2^{−r}` by `Algo.X.prop72X`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

/-- For `N ≥ 2`, `p ≥ 1` and `M` within `2^{−p−6}` of a unitary, one polynomial in
`N + p` bounds controller cost on every record of every returned description,
uniformly over input bit lengths. -/
example : ∃ (C : ℝ) (k : ℕ), ∀ (N p : ℕ) (M : Algo.InMat N), 2 ≤ N → 1 ≤ p →
    ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
    ∀ (r : ℕ) (d : Gen.Prg Gen.LRule ℕ), Algo.Rnd.Outs (Algo.X.implX Algo.X.rkIX N p M r) (some d) →
      ∀ ω : List Bool, ((Gen.Prg.exec Gen.LRule.sem (Algo.X.wcX N p) d ω).cost : ℝ) ≤
        C * ((N + p + 2 : ℕ) : ℝ) ^ k := by
  obtain ⟨C, Cw, k, hC, hCw, h⟩ := implementedCompilerStatementNP
  exact ⟨C, k, fun N p M hN hp U₀ hU₀ hM r d hd ω =>
    ((h N p M hN hp U₀ hU₀ hM).2.2.2 r d hd).2.1 ω⟩

/-- Eq. (318) for the Toffoli count. For suitable `c > 0` and `L₀`, assume `N ≥ 2`, `0 < ε ≤ 1/2`,
`N² ℓ ≥ L₀` with `ℓ = ell ε`, and `K > 0`. If an `Elem` family approximates every
unitary within `ε` with uniform width cap `Wb` and Toffoli count cap `K N`,
then `Wb ≥ c N ℓ / K`. -/
example : ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε) →
      ∀ K Wb : ℝ, 0 < K → (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ K * N ∧ ((F U).width : ℝ) ≤ Wb) →
      c * (N * ell ε) / K ≤ Wb := by
  obtain ⟨c, L₀, hc, h⟩ := lowerProductStatement
  refine ⟨c, L₀, hc, fun N hN ε h0 h1 hL F hF K Wb hK hB => ?_⟩
  have hp := h N hN ε h0 h1 hL F hF (K * N) Wb hB
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [div_le_iff₀ hK]
  have e : c * ((N : ℝ) ^ 2 * ell ε) = N * (c * (N * ell ε)) := by ring
  have e2 : Wb * (K * N) = N * (Wb * K) := by ring
  rw [e, e2] at hp
  exact le_of_mul_le_mul_left hp hN0

/-- Eq. (318) for the `T` count. For suitable `c > 0` and `L₀`, assume `N ≥ 2`, `0 < ε ≤ 1/2`,
`N² ℓ ≥ L₀` with `ℓ = ell ε`, and `K > 0`. If a `NoToffoli` family approximates every
unitary within `ε` with uniform width cap `Wb` and combined `T` and `T†` count cap `K N`,
then `Wb ≥ c N ℓ / K`. -/
example : ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε) →
      ∀ K Wb : ℝ, 0 < K → (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).circ.tcount : ℝ) ≤ K * N ∧ ((F U).width : ℝ) ≤ Wb) →
      c * (N * ell ε) / K ≤ Wb := by
  obtain ⟨c, L₀, hc, h⟩ := lowerProductStatementCliffordT
  refine ⟨c, L₀, hc, fun N hN ε h0 h1 hL F hF K Wb hK hB => ?_⟩
  have hp := h N hN ε h0 h1 hL F hF (K * N) Wb hB
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [div_le_iff₀ hK]
  have e : c * ((N : ℝ) ^ 2 * ell ε) = N * (c * (N * ell ε)) := by ring
  have e2 : Wb * (K * N) = N * (Wb * K) := by ring
  rw [e, e2] at hp
  exact le_of_mul_le_mul_left hp hN0

/-- Proposition E.1 for every compatible unitary gives the trade-off statement. -/
example : TradeStatement := Batch.trade_of_tradeOutput tradeOutputStatement

open Algo Algo.X Round Depth in
/-- For `l ≥ 4095`, `‖M.val‖ ≤ 2⁻¹⁰` and `P = 3` in Proposition 8.2(i), every returned list has three entries, the first
block is within `c/4` of the input target and the second target is `2 (R₀ − B₀)`. -/
example {l : ℕ} (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1)))
    (hM : ‖M.val‖ ≤ 2⁻¹ ^ 10) (r : ℕ) (zs) (hz : Rnd.Outs (corrIn hl 3 M r) (some zs)) :
    zs.length = 3 ∧ ∃ z zs', zs = z :: zs' ∧ ‖decBlock hl z.1 - tgtIn M‖ ≤ 2⁻¹ ^ 10 / 4 ∧
      CorrW hl (Er l 0 M.size) ((2 : ℂ) • (tgtIn M - decBlock hl z.1)) zs' := by
  obtain ⟨hlen, hw⟩ := (prop72X hl M hM (by norm_num) r).1 zs hz
  refine ⟨hlen, ?_⟩
  match zs, hw with
  | z :: zs', hw' => exact ⟨z, zs', rfl, hw'.1, hw'.2.2.2.2.2⟩

open Algo Algo.X Round Depth in
/-- For `l ≥ 4095`, `‖M.val‖ ≤ 2⁻¹⁰` and `P ≥ 1`, the probability of failure
after `r` trials is at most `2^{−r}`. -/
example {l : ℕ} (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1)))
    (hM : ‖M.val‖ ≤ 2⁻¹ ^ 10) (P : ℕ) (hP : 1 ≤ P) (r : ℕ) :
    Rnd.prob (corrIn hl P M r) (fun o => o = none) ≤ (1 / 2) ^ r :=
  (prop72X hl M hM hP r).2.1

end Graded
