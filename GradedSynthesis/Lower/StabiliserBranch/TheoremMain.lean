import GradedSynthesis.Lower.StabiliserBranch.UniformLower
import GradedSynthesis.Lower.StabiliserBranch.LiveEmbedding
import GradedSynthesis.Endpoint.Results

/-!
# Theorem 2.1 in one circuit model

Both halves of Theorem 2.1 for circuits that prepare qubits in `|0⟩`, apply gates, measure with
classical control, reset and discard qubits (`PaperCircuitGen24`). The upper bounds come from the
construction on a fixed set of qubits (`upperStatementReal`) through `FixedQubits.exists_live`, and
the lower bounds are those of Section 10 (`theorem_lower_half`).

* `theorem_main_cliffordT`: Theorem 2.1 for Clifford and `T` circuits, as in the paper.
* `theorem_main`: the same bounds for circuits of Clifford and Toffoli gates.

`theorem_main_T` in `MainTheoremT` combines Theorem 2.1 with the tradeoff in Eq. (8).
-/

open Matrix

namespace Graded.Paper.LowerBounds

open Lower hiding Gate24
open GenModel FixedQubits

/-- **Theorem 2.1 (unitary synthesis).** There are absolute constants `0 < c ≤ C` such that, for
every `N ≥ 2` and `0 < ε ≤ 1/2`, with `ell ε = log₂ (1/ε)`:

* for every unitary `U` of dimension `N` there is one circuit of one-qubit Clifford, `CNOT` and
  Toffoli gates that approximates `U` to diamond-norm error at most `ε`, with the persistent work
  qubits included in the output (`w : GradedWitness N U ε`), and satisfies the three upper bounds of Eqs. (5)–(7) simultaneously: at most `C (N √(log (1/ε)) + log (1/ε))` Toffoli
  gates, at most `C (N² log (1/ε) / log (2 + N log (1/ε)) + log (1/ε))` gates in total, and at most
  `C N √(log (1/ε))` qubits;
* some unitary needs at least `c (N √(log (1/ε)) + log (1/ε))` Toffoli gates in every such circuit;
* some unitary needs at least `c (N² log (1/ε) / log (2 + N log (1/ε)) + log (1/ε))` gates in every
  such circuit;
* if `log (1/ε) ≤ N²`, the number of qubits is optimal among circuits with that Toffoli count.
  `C N √(log (1/ε))` qubits suffice for all unitaries with at most
  `C (N √(log (1/ε)) + log (1/ε))` Toffoli gates. For every `K ≥ 0`, if `W` qubits suffice for all
  unitaries with at most `K (N √(log (1/ε)) + log (1/ε))` Toffoli gates, then
  `W ≥ (c / (1 + K)) N √(log (1/ε))`.

The circuit `p = liveCircuit w.toAdaptive` is the circuit of `w` written in the general model. In
that model `p.Approximates U ε` compares the data qubits only, so the lower bounds hold for every
circuit that meets the stronger requirement of the paper.

The gate count includes preparations, measurements and resets. The Toffoli count and the gate
count are maxima over all branches of the program, and the number of qubits is the largest number
of qubits in use at one time on any branch. `theorem_main_possible` has the maxima over the
measurement outcomes that can occur.

These bounds count Toffoli gates; `theorem_main_cliffordT` states Theorem 2.1 for the `T` count of
the paper. -/
theorem theorem_main : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ (w : GradedWitness N U ε) (p : PaperCircuitGen24 N),
      p = liveCircuit w.toAdaptive ∧ (p.WF ∧ p.Elem ∧ p.Approximates U ε) ∧
      (p.tofCount : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
      (p.gateCount : ℝ) ≤
        C * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ∧
      (p.peakWidth : ℝ) ≤ C * (N * Real.sqrt (ell ε))) ∧
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ p.Elem ∧ p.Approximates U ε →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ p.tofCount) ∧
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ p.Elem ∧ p.Approximates U ε →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ p.gateCount) ∧
    (ell ε ≤ (N : ℝ) ^ 2 →
      (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
        (p.WF ∧ p.Elem ∧ p.Approximates U ε) ∧
        (p.tofCount : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
        (p.peakWidth : ℝ) ≤ C * (N * Real.sqrt (ell ε))) ∧
      ∀ K W : ℝ, 0 ≤ K →
        (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
          (p.WF ∧ p.Elem ∧ p.Approximates U ε) ∧
          (p.tofCount : ℝ) ≤ K * (N * Real.sqrt (ell ε) + ell ε) ∧ (p.peakWidth : ℝ) ≤ W) →
        c / (1 + K) * (N * Real.sqrt (ell ε)) ≤ W) := by
  obtain ⟨C, hC, hup⟩ := upperStatementReal
  obtain ⟨c, hc, hlow⟩ := theorem_lower_half
  refine ⟨min c C, C, lt_min hc hC, min_le_right _ _, fun N hN ε hε0 hε1 => ?_⟩
  have hℓ := one_le_ell hε0 hε1
  obtain ⟨⟨U₁, hU₁, h1⟩, ⟨U₂, hU₂, h2⟩, h3⟩ := hlow N hN ε hε0 hε1
  have hup' : ∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ (w : GradedWitness N U ε) (p : PaperCircuitGen24 N),
      p = liveCircuit w.toAdaptive ∧ (p.WF ∧ p.Elem ∧ p.Approximates U ε) ∧
      (p.tofCount : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
      (p.gateCount : ℝ) ≤
        C * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ∧
      (p.peakWidth : ℝ) ≤ C * (N * Real.sqrt (ell ε)) := by
    intro U hU
    obtain ⟨w, hw⟩ := hup N hN U hU ε hε0 hε1
    obtain ⟨p, hpw, hp, ha, he, -, -, ht, -, hg, hq⟩ := exists_live w
    exact ⟨w, p, hpw, ⟨hp, he hw.elem, ha⟩, by rw [ht]; exact hw.tof, by rw [hg]; exact hw.gates,
      by rw [hq]; exact hw.width⟩
  refine ⟨hup', ⟨U₁, hU₁, fun p hp => ?_⟩, ⟨U₂, hU₂, fun p hp => ?_⟩, fun hℓN =>
    ⟨fun U hU => ?_, fun K W hK hfam => ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left c C) (by positivity)).trans (h1 p hp)
  · exact (mul_le_mul_of_nonneg_right (min_le_left c C) (gate_size_nonneg hN hℓ)).trans (h2 p hp)
  · obtain ⟨-, p, -, hp, ht, -, hq⟩ := hup' U hU
    exact ⟨p, hp, ht, hq⟩
  · refine le_trans ?_ (h3 hℓN K W hK hfam)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_left c C) (by linarith)) (by positivity)

/-! ### Clifford and `T` circuits -/

/-- The number of qubits of Clifford and `T` circuits with an optimal `T` count, for
`log (1/ε) ≤ N²`. -/
lemma width_cliffordT : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ell ε ≤ (N : ℝ) ^ 2 → ∀ K W : ℝ, 0 ≤ K →
      (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
        (p.WF ∧ p.NoToffoli ∧ p.Approximates U ε) ∧
        (p.tcount : ℝ) ≤ K * (N * Real.sqrt (ell ε) + ell ε) ∧ (p.peakWidth : ℝ) ≤ W) →
      c / (1 + K) * (N * Real.sqrt (ell ε)) ≤ W := by
  classical
  obtain ⟨c, hc, h⟩ := lower_uniform_cliffordT
  refine ⟨c / 2, by positivity, fun N hN ε hε0 hε1 hℓN K W hK hfam => ?_⟩
  obtain ⟨p₀, -⟩ := hfam 1 (one_mem _)
  let F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N := fun U =>
    if hU : U ∈ unitaryGroup (Fin N) ℂ then (hfam U hU).choose else p₀
  have hF : ∀ U (hU : U ∈ unitaryGroup (Fin N) ℂ), F U = (hfam U hU).choose := fun U hU =>
    dif_pos hU
  have h1 := ((h N hN ε hε0 hε1 F
    (fun U hU => by rw [hF U hU]; exact (hfam U hU).choose_spec.1) _ 0 W).2.2 fun U hU => by
      rw [hF U hU]; exact (hfam U hU).choose_spec.2).2
  have hW : 0 ≤ W := (Nat.cast_nonneg _).trans (hfam 1 (one_mem _)).choose_spec.2.2
  rw [div_div]
  exact width_of_product hN (one_le_ell hε0 hε1) hℓN hK hW rfl h1

/-- **Theorem 2.1 for Clifford and `T` circuits**: the statement of `theorem_main` for circuits of
one-qubit Clifford, `CNOT`, `T` and `T†` gates, with the number of `T` and `T†` gates in place of
the Toffoli count. The lower bounds hold for all circuits without Toffoli gates
(`lower_half_cliffordT`, `width_cliffordT`). -/
theorem theorem_main_cliffordT : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ (w : GradedWitness N U ε) (p : PaperCircuitGen24 N),
      p = liveCircuit w.toAdaptive ∧ (p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε) ∧
      (p.tcount : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
      (p.gateCount : ℝ) ≤
        C * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ∧
      (p.peakWidth : ℝ) ≤ C * (N * Real.sqrt (ell ε))) ∧
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ p.tcount) ∧
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ p.gateCount) ∧
    (ell ε ≤ (N : ℝ) ^ 2 →
      (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
        (p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε) ∧
        (p.tcount : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
        (p.peakWidth : ℝ) ≤ C * (N * Real.sqrt (ell ε))) ∧
      ∀ K W : ℝ, 0 ≤ K →
        (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
          (p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε) ∧
          (p.tcount : ℝ) ≤ K * (N * Real.sqrt (ell ε) + ell ε) ∧ (p.peakWidth : ℝ) ≤ W) →
        c / (1 + K) * (N * Real.sqrt (ell ε)) ≤ W) := by
  obtain ⟨C, hC, hup⟩ := upperStatementCliffordTElem
  obtain ⟨c₁, hc₁, hlow⟩ := lower_half_cliffordT
  obtain ⟨c₂, hc₂, hwid⟩ := width_cliffordT
  have hm1 : min (min c₁ c₂) C ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : min (min c₁ c₂) C ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨min (min c₁ c₂) C, C, lt_min (lt_min hc₁ hc₂) hC, min_le_right _ _,
    fun N hN ε hε0 hε1 => ?_⟩
  have hℓ := one_le_ell hε0 hε1
  obtain ⟨⟨U₁, hU₁, h1⟩, ⟨U₂, hU₂, h2⟩⟩ := hlow N hN ε hε0 hε1
  have hup' : ∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ (w : GradedWitness N U ε) (p : PaperCircuitGen24 N),
      p = liveCircuit w.toAdaptive ∧ (p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε) ∧
      (p.tcount : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
      (p.gateCount : ℝ) ≤
        C * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ∧
      (p.peakWidth : ℝ) ≤ C * (N * Real.sqrt (ell ε)) := by
    intro U hU
    obtain ⟨w, hw, hwt, hwq, hwg⟩ := hup N hN U hU ε hε0 hε1
    obtain ⟨p, hpw, hp, ha, -, -, he, -, ht, hg, hq⟩ := exists_live w
    exact ⟨w, p, hpw, ⟨hp, he hw, ha⟩, by rw [ht]; exact hwt, by rw [hg]; exact hwg,
      by rw [hq]; exact hwq⟩
  refine ⟨hup', ⟨U₁, hU₁, fun p hp => ?_⟩, ⟨U₂, hU₂, fun p hp => ?_⟩, fun hℓN =>
    ⟨fun U hU => ?_, fun K W hK hfam => ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans
      (h1 p ⟨hp.1, hp.2.1.noToffoli, hp.2.2⟩)
  · exact (mul_le_mul_of_nonneg_right hm1 (gate_size_nonneg hN hℓ)).trans
      (h2 p ⟨hp.1, hp.2.1.noToffoli, hp.2.2⟩)
  · obtain ⟨-, p, -, hp, ht, -, hq⟩ := hup' U hU
    exact ⟨p, hp, ht, hq⟩
  · refine le_trans ?_ (hwid N hN ε hε0 hε1 hℓN K W hK fun U hU => ?_)
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hm2 (by linarith)) (by positivity)
    · obtain ⟨p, hp, hr⟩ := hfam U hU
      exact ⟨p, ⟨hp.1, hp.2.1.noToffoli, hp.2.2⟩, hr⟩

end Graded.Paper.LowerBounds
