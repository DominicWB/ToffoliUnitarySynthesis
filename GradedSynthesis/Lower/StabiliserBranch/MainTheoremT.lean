import GradedSynthesis.Closures.Elementary.TCount
import GradedSynthesis.Lower.StabiliserBranch.PossibleOutcomesLower

/-!
# Theorem 2.1 with the tradeoff of Eq. (8)

`theorem_main_T` is Theorem 2.1 of the paper in one statement for adaptive Clifford+`T` circuits,
together with the tradeoff between the number of qubits and the `T` count in Eq. (8). The circuits
for the upper bounds use `T` and `T†` only inside Toffoli gates. All counts and widths are maxima over
the possible sequences of measurement outcomes.

`tcount_of_linear_width` is the example before Proposition 10.4: with `O(n)` qubits, `n`-qubit
unitaries require `Ω(4^n / n)` gates `T` or `T†` at fixed accuracy.
-/

open Matrix

namespace Graded.Paper.LowerBounds

open Lower hiding Gate24
open GenModel FixedQubits Branch Stabiliser

/-- **Theorem 2.1 and Eq. (8).** There are absolute constants `0 < c ≤ C` such that for all `N ≥ 2`
and `0 < ε ≤ 1/2`, with `ℓ = log₂ (1/ε)`:

* for every unitary `U` there is a circuit `w` of Clifford gates and Toffoli instructions, with the
  error of Eq. (4) including the persistent work qubits (`GradedWitness`), such that the circuit `p`
  obtained by replacing every Toffoli instruction by its exact circuit consists of single-qubit
  Clifford gates, CNOTs, `T` and `T†` gates and satisfies Eqs. (5)–(7) simultaneously;
* some unitary requires at least `c (N √ℓ + ℓ)` gates `T` or `T†`;
* some unitary requires at least `c (N² ℓ / log₂ (2 + N ℓ) + ℓ)` elementary operations;
* for `ℓ ≤ N²`, circuits for all unitaries with at most `K (N √ℓ + ℓ)` gates `T` or `T†` and at most
  `W` qubits have `W ≥ c N √ℓ / (1 + K)`;
* Eq. (8): circuits for all unitaries with at most `T` gates `T` or `T†` and at most `W` qubits have
  `W T ≥ c N² ℓ`.

The lower bounds hold for all circuits in the model, also when the work qubits are discarded at the
end (`PaperCircuitGen24.Approximates`). -/
theorem theorem_main_T : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ (w : GradedWitness N U ε) (p : PaperCircuitGen24 N),
      w.circ.Elem ∧ p = liveCircuit w.expandTof.toAdaptive ∧
      (p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε) ∧
      (p.tcountPoss : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
      (p.gatePoss : ℝ) ≤
        C * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ∧
      (p.peakPoss : ℝ) ≤ C * (N * Real.sqrt (ell ε))) ∧
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ p.tcountPoss) ∧
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ p.gatePoss) ∧
    (ell ε ≤ (N : ℝ) ^ 2 → ∀ K W : ℝ, 0 ≤ K →
      (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
        (p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε) ∧
        (p.tcountPoss : ℝ) ≤ K * (N * Real.sqrt (ell ε) + ell ε) ∧ (p.peakPoss : ℝ) ≤ W) →
      c / (1 + K) * (N * Real.sqrt (ell ε)) ≤ W) ∧
    (∀ T W : ℝ,
      (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
        (p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε) ∧
        (p.tcountPoss : ℝ) ≤ T ∧ (p.peakPoss : ℝ) ≤ W) →
      c * ((N : ℝ) ^ 2 * ell ε) ≤ W * T) := by
  obtain ⟨C, hC, hup⟩ := upper_instructions
  obtain ⟨c₁, C₁, hc₁, -, h1⟩ := theorem_main_cliffordT_possible
  obtain ⟨c₂, hc₂, h2⟩ := lower_uniform_cliffordT_possible
  set c := min (min c₁ c₂) C with hc
  have hm1 : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨c, C, lt_min (lt_min hc₁ hc₂) hC, min_le_right _ _, fun N hN ε hε0 hε1 => ?_⟩
  obtain ⟨-, ⟨U₁, hU₁, g1⟩, ⟨U₂, hU₂, g2⟩, g3⟩ := h1 N hN ε hε0 hε1
  have hℓ : 0 < ell ε := lt_of_lt_of_le one_pos (one_le_ell hε0 hε1)
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  refine ⟨fun U hU => ?_, ⟨U₁, hU₁, fun p hp => le_trans ?_ (g1 p hp)⟩,
    ⟨U₂, hU₂, fun p hp => le_trans ?_ (g2 p hp)⟩, fun hN2 K W hK hfam => ?_, fun T W hfam => ?_⟩
  · obtain ⟨w, hw, hb⟩ := hup N hN U hU ε hε0 hε1
    obtain ⟨p, hpw, hp, ha, -, -, he, -, ht, hg, hq⟩ := exists_live w.expandTof
    obtain ⟨-, k2, k3, k4⟩ := p.poss_le
    exact ⟨w, p, hw, hpw, ⟨hp, he hb.elem, ha⟩,
      (Nat.cast_le.2 k2).trans (by rw [ht]; exact hb.tcount),
      (Nat.cast_le.2 k3).trans (by rw [hg]; exact hb.gates),
      (Nat.cast_le.2 k4).trans (by rw [hq]; exact hb.width)⟩
  · exact mul_le_mul_of_nonneg_right hm1 (by positivity)
  · exact mul_le_mul_of_nonneg_right hm1 (by positivity)
  · refine le_trans ?_ ((g3 hN2).2 K W hK hfam)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm1 (by linarith)) (by positivity)
  · haveI : Nonempty (PaperCircuitGen24 N) := ⟨(hfam 1 (one_mem _)).choose⟩
    choose! F hF ht hw using hfam
    refine le_trans (mul_le_mul_of_nonneg_right hm2 (by positivity))
      ((h2 N hN ε hε0 hε1 F (fun U hU => ?_) T 0 W).2.2 fun U hU => ⟨ht U hU, hw U hU⟩).2
    exact ⟨(hF U hU).1, (hF U hU).2.1.noToffoli, (hF U hU).2.2⟩

/-- **The example before Proposition 10.4.** There is `c > 0` such that for all `n ≥ 1` and `K > 0`,
if every unitary on `n` qubits has a Clifford+`T` circuit with diamond error at most `1/2`, at most
`K n` qubits and at most `T` gates `T` or `T†`, then `T ≥ c 4^n / (K n)`. -/
theorem tcount_of_linear_width : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ K T : ℝ, 0 < K →
    (∀ U ∈ unitaryGroup (Fin (2 ^ n)) ℂ, ∃ p : PaperCircuitGen24 (2 ^ n),
      (p.WF ∧ CliffordT p.prog ∧ p.Approximates U (1 / 2)) ∧
      (p.tcountPoss : ℝ) ≤ T ∧ (p.peakPoss : ℝ) ≤ K * n) →
    c * (4 ^ n / (K * n)) ≤ T := by
  obtain ⟨c, C, hc, -, h⟩ := theorem_main_T
  refine ⟨c, hc, fun n hn K T hK hfam => ?_⟩
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hn
  have h3 := (h (2 ^ n) h2 (1 / 2) (by norm_num) le_rfl).2.2.2.2 T (K * n) hfam
  have hl : ell (1 / 2) = 1 := by unfold ell; norm_num
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : ((2 ^ n : ℕ) : ℝ) ^ 2 = 4 ^ n := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hl, mul_one, h4] at h3
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

end Graded.Paper.LowerBounds
