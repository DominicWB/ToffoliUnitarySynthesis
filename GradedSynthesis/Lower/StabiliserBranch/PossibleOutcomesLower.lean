import GradedSynthesis.Closures.DynamicModel.PossibleOutcomes
import GradedSynthesis.Lower.StabiliserBranch.TheoremMain

/-!
# Theorem 2.1 and Proposition 10.4 with maxima over the possible outcomes

In the paper each count is the maximum over all possible sequences of measurement outcomes. The
theorems of `UniformLower` and `TheoremMain` use maxima over all branches of the program, also
those of probability zero. Here we prove them, with the same constants, for the counts
`PaperCircuitGen24.tofPoss`, `tcountPoss`, `gatePoss` and `peakPoss` over the outcomes with
nonzero probability for some input. These counts are at most the counts over all branches, so
the lower bounds below are the stronger ones. For the proofs we replace, in every circuit, the
branch of each impossible outcome by that of the other outcome (`PaperCircuitGen24.prune_spec`).

* `lower_uniform_possible`, `lower_uniform_cliffordT_possible`: Proposition 10.4.
* `lower_proposition_possible`, `lower_proposition_cliffordT_possible`: the same for large
  `N² log (1/ε)`.
* `toffoli_needed_possible`: some unitary needs a Toffoli gate on a possible branch of every circuit
  of Clifford and Toffoli gates that approximates it to diamond error `ε ≤ 1/2`.
* `theorem_lower_half_possible`, `lower_half_cliffordT_possible`, `width_cliffordT_possible`: the
  lower half of Theorem 2.1.
* `theorem_main_cliffordT_possible`: Theorem 2.1, both halves, for the `T` count of the paper;
  `theorem_main_possible`: the same bounds for circuits of Clifford and Toffoli gates.
-/

open Matrix

namespace Graded.Paper.LowerBounds

open Lower hiding Gate24
open GenModel FixedQubits Branch Stabiliser

variable {N : ℕ}

/-! ### Pruned circuits -/

/-- Pruning keeps the gates allowed in `toffoli_needed`. -/
lemma prune_cliffordToffoli {p : PaperCircuitGen24 N} (h : CliffordToffoli p.prog) :
    CliffordToffoli p.prune.prog :=
  DynCircGen24.prune_of_gates (fun _ => trivial) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) p.prog _ _ h

/-- An elementary circuit with its impossible branches replaced. -/
lemma prune_good {p : PaperCircuitGen24 N} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    (h : p.WF ∧ p.Elem ∧ p.Approximates U ε) :
    p.prune.WF ∧ p.prune.Elem ∧ p.prune.Approximates U ε :=
  ⟨DynCircGen24.prune_wf _ _ _ h.1, DynCircGen24.prune_elem _ _ _ h.2.1,
    (p.prune_approximates_iff U ε).2 h.2.2⟩

/-- A circuit without Toffoli gates with its impossible branches replaced. -/
lemma prune_good_cliffordT {p : PaperCircuitGen24 N} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    (h : p.WF ∧ p.NoToffoli ∧ p.Approximates U ε) :
    p.prune.WF ∧ p.prune.NoToffoli ∧ p.prune.Approximates U ε :=
  ⟨DynCircGen24.prune_wf _ _ _ h.1, DynCircGen24.prune_noToffoli _ _ _ h.2.1,
    (p.prune_approximates_iff U ε).2 h.2.2⟩

section Real

variable {p : PaperCircuitGen24 N} (hN : 2 ≤ N) (hp : p.WF)
include hN hp

lemma prune_tof_real : (p.prune.tofCount : ℝ) = p.tofPoss := by
  exact_mod_cast (p.prune_counts (by omega) hp).1

lemma prune_tcount_real : (p.prune.tcount : ℝ) = p.tcountPoss := by
  exact_mod_cast (p.prune_counts (by omega) hp).2.1

lemma prune_gate_real : (p.prune.gateCount : ℝ) = p.gatePoss := by
  exact_mod_cast (p.prune_counts (by omega) hp).2.2.1

lemma prune_peak_real : (p.prune.peakWidth : ℝ) = p.peakPoss := by
  exact_mod_cast (p.prune_counts (by omega) hp).2.2.2

end Real

/-! ### Proposition 10.4 -/

/-- **Some unitary needs a Toffoli gate on a possible branch.** For every `N ≥ 2` there is a
unitary of dimension `N` such that every circuit of Clifford and Toffoli gates approximating it to
diamond error `ε ≤ 1/2` has a possible sequence of measurement outcomes with at least one Toffoli
gate. -/
theorem toffoli_needed_possible (hN : 2 ≤ N) :
    ∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ ε : ℝ, ε ≤ 1 / 2 → ∀ p : PaperCircuitGen24 N, p.WF →
      CliffordToffoli p.prog → p.Approximates U ε → 1 ≤ p.tofPoss := by
  obtain ⟨U, hU, h⟩ := toffoli_needed hN
  refine ⟨U, hU, fun ε hε p hw hc ha => ?_⟩
  rw [← (p.prune_counts (by omega) hw).1]
  exact h ε hε p.prune (DynCircGen24.prune_wf _ _ _ hw) (prune_cliffordToffoli hc)
    ((p.prune_approximates_iff U ε).2 ha)

/-- **Proposition 10.4 for large `N² log (1/ε)`, with the maxima of the paper**: the statement of
`lower_proposition` for the counts over the possible measurement outcomes. -/
theorem lower_proposition_possible : ∃ c L₀ : ℝ, 0 < c ∧
    ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N,
      (∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ,
      ((∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).tofPoss : ℝ) ≤ Tb) →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb) ∧
      ((∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).gatePoss : ℝ) ≤ Gb) →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb) ∧
      ((∀ U ∈ unitaryGroup (Fin N) ℂ,
          ((F U).tofPoss : ℝ) ≤ Tb ∧ ((F U).peakPoss : ℝ) ≤ Wb) →
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb ∧
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb) := by
  obtain ⟨c, L₀, hc, h⟩ := lower_proposition
  refine ⟨c, L₀, hc, fun N hN ε hε0 hε1 hL F hF Tb Gb Wb => ?_⟩
  obtain ⟨hT, hG, hB⟩ := h N hN ε hε0 hε1 hL (fun U => (F U).prune)
    (fun U hU => prune_good (hF U hU)) Tb Gb Wb
  exact ⟨fun hb => hT fun U hU => (prune_tof_real hN (hF U hU).1).trans_le (hb U hU),
    fun hb => hG fun U hU => (prune_gate_real hN (hF U hU).1).trans_le (hb U hU),
    fun hb => hB fun U hU => ⟨(prune_tof_real hN (hF U hU).1).trans_le (hb U hU).1,
      (prune_peak_real hN (hF U hU).1).trans_le (hb U hU).2⟩⟩

/-- **The same bounds for Clifford and `T` circuits**: the statement of
`lower_proposition_cliffordT` for the counts over the possible measurement outcomes. -/
theorem lower_proposition_cliffordT_possible : ∃ c L₀ : ℝ, 0 < c ∧
    ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N,
      (∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ,
      ((∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).tcountPoss : ℝ) ≤ Tb) →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb) ∧
      ((∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).gatePoss : ℝ) ≤ Gb) →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb) ∧
      ((∀ U ∈ unitaryGroup (Fin N) ℂ,
          ((F U).tcountPoss : ℝ) ≤ Tb ∧ ((F U).peakPoss : ℝ) ≤ Wb) →
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb ∧
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb) := by
  obtain ⟨c, L₀, hc, h⟩ := lower_proposition_cliffordT
  refine ⟨c, L₀, hc, fun N hN ε hε0 hε1 hL F hF Tb Gb Wb => ?_⟩
  obtain ⟨hT, hG, hB⟩ := h N hN ε hε0 hε1 hL (fun U => (F U).prune)
    (fun U hU => prune_good_cliffordT (hF U hU)) Tb Gb Wb
  exact ⟨fun hb => hT fun U hU => (prune_tcount_real hN (hF U hU).1).trans_le (hb U hU),
    fun hb => hG fun U hU => (prune_gate_real hN (hF U hU).1).trans_le (hb U hU),
    fun hb => hB fun U hU => ⟨(prune_tcount_real hN (hF U hU).1).trans_le (hb U hU).1,
      (prune_peak_real hN (hF U hU).1).trans_le (hb U hU).2⟩⟩

/-- **Proposition 10.4 for all parameters, with the maxima of the paper.** There is an absolute
constant `c > 0` such that, for every `N ≥ 2` and `0 < ε ≤ 1/2`, if for every `U ∈ U(N)` a
circuit of Clifford and Toffoli gates approximates `U` to diamond error `ε`, and `T`, `G` and `W`
are upper bounds on the Toffoli count, the gate count and the width over all `U` and all possible
sequences of measurement outcomes, then `T ≥ c (N √(log (1/ε)) + log (1/ε))`,
`G ≥ c (N² log (1/ε) / log (2 + N log (1/ε)) + log (1/ε))`, `W² + W T ≥ c N² log (1/ε)` and
`W T ≥ c N² log (1/ε)`. The constant is that of `lower_uniform`. -/
theorem lower_uniform_possible : ∃ c : ℝ, 0 < c ∧
    ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N,
      (∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ,
      ((∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).tofPoss : ℝ) ≤ Tb) →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb) ∧
      ((∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).gatePoss : ℝ) ≤ Gb) →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb) ∧
      ((∀ U ∈ unitaryGroup (Fin N) ℂ,
          ((F U).tofPoss : ℝ) ≤ Tb ∧ ((F U).peakPoss : ℝ) ≤ Wb) →
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb ∧
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb) := by
  obtain ⟨c, hc, h⟩ := lower_uniform
  refine ⟨c, hc, fun N hN ε hε0 hε1 F hF Tb Gb Wb => ?_⟩
  obtain ⟨hT, hG, hB⟩ := h N hN ε hε0 hε1 (fun U => (F U).prune)
    (fun U hU => prune_good (hF U hU)) Tb Gb Wb
  exact ⟨fun hb => hT fun U hU => (prune_tof_real hN (hF U hU).1).trans_le (hb U hU),
    fun hb => hG fun U hU => (prune_gate_real hN (hF U hU).1).trans_le (hb U hU),
    fun hb => hB fun U hU => ⟨(prune_tof_real hN (hF U hU).1).trans_le (hb U hU).1,
      (prune_peak_real hN (hF U hU).1).trans_le (hb U hU).2⟩⟩

/-- **The same bounds for Clifford and `T` circuits**, with the number of `T` and `T†` gates over
the possible measurement outcomes in place of the Toffoli count. The constant is that of
`lower_uniform_cliffordT`. -/
theorem lower_uniform_cliffordT_possible : ∃ c : ℝ, 0 < c ∧
    ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N,
      (∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ,
      ((∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).tcountPoss : ℝ) ≤ Tb) →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb) ∧
      ((∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).gatePoss : ℝ) ≤ Gb) →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb) ∧
      ((∀ U ∈ unitaryGroup (Fin N) ℂ,
          ((F U).tcountPoss : ℝ) ≤ Tb ∧ ((F U).peakPoss : ℝ) ≤ Wb) →
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb ∧
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb) := by
  obtain ⟨c, hc, h⟩ := lower_uniform_cliffordT
  refine ⟨c, hc, fun N hN ε hε0 hε1 F hF Tb Gb Wb => ?_⟩
  obtain ⟨hT, hG, hB⟩ := h N hN ε hε0 hε1 (fun U => (F U).prune)
    (fun U hU => prune_good_cliffordT (hF U hU)) Tb Gb Wb
  exact ⟨fun hb => hT fun U hU => (prune_tcount_real hN (hF U hU).1).trans_le (hb U hU),
    fun hb => hG fun U hU => (prune_gate_real hN (hF U hU).1).trans_le (hb U hU),
    fun hb => hB fun U hU => ⟨(prune_tcount_real hN (hF U hU).1).trans_le (hb U hU).1,
      (prune_peak_real hN (hF U hU).1).trans_le (hb U hU).2⟩⟩

/-! ### Theorem 2.1 -/

/-- **The lower half of Theorem 2.1, with the maxima of the paper**: the statement of
`theorem_lower_half`, with the same constant, for the Toffoli count, the gate count and the width
over the possible sequences of measurement outcomes. -/
theorem theorem_lower_half_possible : ∃ c : ℝ, 0 < c ∧
    ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ p.Elem ∧ p.Approximates U ε →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ p.tofPoss) ∧
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ p.Elem ∧ p.Approximates U ε →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ p.gatePoss) ∧
    (ell ε ≤ (N : ℝ) ^ 2 → ∀ K W : ℝ, 0 ≤ K →
      (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
        (p.WF ∧ p.Elem ∧ p.Approximates U ε) ∧
        (p.tofPoss : ℝ) ≤ K * (N * Real.sqrt (ell ε) + ell ε) ∧ (p.peakPoss : ℝ) ≤ W) →
      c / (1 + K) * (N * Real.sqrt (ell ε)) ≤ W) := by
  obtain ⟨c, hc, h⟩ := theorem_lower_half
  refine ⟨c, hc, fun N hN ε hε0 hε1 => ?_⟩
  obtain ⟨⟨U₁, hU₁, h1⟩, ⟨U₂, hU₂, h2⟩, h3⟩ := h N hN ε hε0 hε1
  refine ⟨⟨U₁, hU₁, fun p hp => (h1 p.prune (prune_good hp)).trans_eq (prune_tof_real hN hp.1)⟩,
    ⟨U₂, hU₂, fun p hp => (h2 p.prune (prune_good hp)).trans_eq (prune_gate_real hN hp.1)⟩,
    fun hℓN K W hK hfam => h3 hℓN K W hK fun U hU => ?_⟩
  obtain ⟨p, hp, ht, hw⟩ := hfam U hU
  exact ⟨p.prune, prune_good hp, (prune_tof_real hN hp.1).trans_le ht,
    (prune_peak_real hN hp.1).trans_le hw⟩

/-- **The lower bounds on the two counts in Theorem 2.1 for Clifford and `T` circuits**, over the
possible sequences of measurement outcomes. -/
theorem lower_half_cliffordT_possible : ∃ c : ℝ, 0 < c ∧
    ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ p.NoToffoli ∧ p.Approximates U ε →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ p.tcountPoss) ∧
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ p.NoToffoli ∧ p.Approximates U ε →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ p.gatePoss) := by
  obtain ⟨c, hc, h⟩ := lower_half_cliffordT
  refine ⟨c, hc, fun N hN ε hε0 hε1 => ?_⟩
  obtain ⟨⟨U₁, hU₁, h1⟩, ⟨U₂, hU₂, h2⟩⟩ := h N hN ε hε0 hε1
  exact ⟨⟨U₁, hU₁, fun p hp =>
      (h1 p.prune (prune_good_cliffordT hp)).trans_eq (prune_tcount_real hN hp.1)⟩,
    ⟨U₂, hU₂, fun p hp =>
      (h2 p.prune (prune_good_cliffordT hp)).trans_eq (prune_gate_real hN hp.1)⟩⟩

/-- The number of qubits of Clifford and `T` circuits with an optimal `T` count, for
`log (1/ε) ≤ N²`, over the possible sequences of measurement outcomes. -/
lemma width_cliffordT_possible : ∃ c : ℝ, 0 < c ∧
    ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ell ε ≤ (N : ℝ) ^ 2 → ∀ K W : ℝ, 0 ≤ K →
      (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
        (p.WF ∧ p.NoToffoli ∧ p.Approximates U ε) ∧
        (p.tcountPoss : ℝ) ≤ K * (N * Real.sqrt (ell ε) + ell ε) ∧ (p.peakPoss : ℝ) ≤ W) →
      c / (1 + K) * (N * Real.sqrt (ell ε)) ≤ W := by
  obtain ⟨c, hc, h⟩ := width_cliffordT
  refine ⟨c, hc, fun N hN ε hε0 hε1 hℓN K W hK hfam =>
    h N hN ε hε0 hε1 hℓN K W hK fun U hU => ?_⟩
  obtain ⟨p, hp, ht, hw⟩ := hfam U hU
  exact ⟨p.prune, prune_good_cliffordT hp, (prune_tcount_real hN hp.1).trans_le ht,
    (prune_peak_real hN hp.1).trans_le hw⟩

/-- **Theorem 2.1 (unitary synthesis), with the maxima of the paper.** This is `theorem_main` with
the same constants, where the Toffoli count, the gate count and the width of every circuit are
the maxima over the possible sequences of measurement outcomes: those with nonzero probability
for some input state. The lower bounds are stronger than those of `theorem_main`. The circuits of
the upper bounds are the same, and their counts over all branches obey the same bounds.

These bounds count Toffoli gates; `theorem_main_T` states Theorem 2.1 for the `T` count of the
paper. -/
theorem theorem_main_possible : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ (w : GradedWitness N U ε) (p : PaperCircuitGen24 N),
      p = liveCircuit w.toAdaptive ∧ (p.WF ∧ p.Elem ∧ p.Approximates U ε) ∧
      (p.tofPoss : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
      (p.gatePoss : ℝ) ≤
        C * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ∧
      (p.peakPoss : ℝ) ≤ C * (N * Real.sqrt (ell ε))) ∧
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ p.Elem ∧ p.Approximates U ε →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ p.tofPoss) ∧
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ p.Elem ∧ p.Approximates U ε →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ p.gatePoss) ∧
    (ell ε ≤ (N : ℝ) ^ 2 →
      (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
        (p.WF ∧ p.Elem ∧ p.Approximates U ε) ∧
        (p.tofPoss : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
        (p.peakPoss : ℝ) ≤ C * (N * Real.sqrt (ell ε))) ∧
      ∀ K W : ℝ, 0 ≤ K →
        (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
          (p.WF ∧ p.Elem ∧ p.Approximates U ε) ∧
          (p.tofPoss : ℝ) ≤ K * (N * Real.sqrt (ell ε) + ell ε) ∧ (p.peakPoss : ℝ) ≤ W) →
        c / (1 + K) * (N * Real.sqrt (ell ε)) ≤ W) := by
  obtain ⟨c, C, hc, hcC, h⟩ := theorem_main
  refine ⟨c, C, hc, hcC, fun N hN ε hε0 hε1 => ?_⟩
  obtain ⟨hup, ⟨U₁, hU₁, h1⟩, ⟨U₂, hU₂, h2⟩, h3⟩ := h N hN ε hε0 hε1
  refine ⟨fun U hU => ?_,
    ⟨U₁, hU₁, fun p hp => (h1 p.prune (prune_good hp)).trans_eq (prune_tof_real hN hp.1)⟩,
    ⟨U₂, hU₂, fun p hp => (h2 p.prune (prune_good hp)).trans_eq (prune_gate_real hN hp.1)⟩,
    fun hℓN => ⟨fun U hU => ?_, fun K W hK hfam => (h3 hℓN).2 K W hK fun U hU => ?_⟩⟩
  · obtain ⟨w, p, hpw, hp, ht, hg, hq⟩ := hup U hU
    obtain ⟨k1, -, k3, k4⟩ := p.poss_le
    exact ⟨w, p, hpw, hp, (Nat.cast_le.2 k1).trans ht, (Nat.cast_le.2 k3).trans hg,
      (Nat.cast_le.2 k4).trans hq⟩
  · obtain ⟨p, hp, ht, hq⟩ := (h3 hℓN).1 U hU
    obtain ⟨k1, -, -, k4⟩ := p.poss_le
    exact ⟨p, hp, (Nat.cast_le.2 k1).trans ht, (Nat.cast_le.2 k4).trans hq⟩
  · obtain ⟨p, hp, ht, hw⟩ := hfam U hU
    exact ⟨p.prune, prune_good hp, (prune_tof_real hN hp.1).trans_le ht,
      (prune_peak_real hN hp.1).trans_le hw⟩

/-- A circuit of Clifford and `T` gates with its impossible branches replaced. -/
lemma prune_good_gatesCT {p : PaperCircuitGen24 N} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    (h : p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε) :
    p.prune.WF ∧ CliffordT p.prune.prog ∧ p.prune.Approximates U ε :=
  ⟨DynCircGen24.prune_wf _ _ _ h.1,
    DynCircGen24.prune_of_gates (fun _ => trivial) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) p.prog _ _ h.2.1,
    (p.prune_approximates_iff U ε).2 h.2.2⟩

/-- **Theorem 2.1 for Clifford and `T` circuits, with the maxima of the paper**: the statement of
`theorem_main_cliffordT`, with the same constants, for the counts and the width over the possible
sequences of measurement outcomes. -/
theorem theorem_main_cliffordT_possible : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ (w : GradedWitness N U ε) (p : PaperCircuitGen24 N),
      p = liveCircuit w.toAdaptive ∧ (p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε) ∧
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
    (ell ε ≤ (N : ℝ) ^ 2 →
      (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
        (p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε) ∧
        (p.tcountPoss : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
        (p.peakPoss : ℝ) ≤ C * (N * Real.sqrt (ell ε))) ∧
      ∀ K W : ℝ, 0 ≤ K →
        (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
          (p.WF ∧ CliffordT p.prog ∧ p.Approximates U ε) ∧
          (p.tcountPoss : ℝ) ≤ K * (N * Real.sqrt (ell ε) + ell ε) ∧ (p.peakPoss : ℝ) ≤ W) →
        c / (1 + K) * (N * Real.sqrt (ell ε)) ≤ W) := by
  obtain ⟨c, C, hc, hcC, h⟩ := theorem_main_cliffordT
  refine ⟨c, C, hc, hcC, fun N hN ε hε0 hε1 => ?_⟩
  obtain ⟨hup, ⟨U₁, hU₁, h1⟩, ⟨U₂, hU₂, h2⟩, h3⟩ := h N hN ε hε0 hε1
  refine ⟨fun U hU => ?_,
    ⟨U₁, hU₁, fun p hp =>
      (h1 p.prune (prune_good_gatesCT hp)).trans_eq (prune_tcount_real hN hp.1)⟩,
    ⟨U₂, hU₂, fun p hp =>
      (h2 p.prune (prune_good_gatesCT hp)).trans_eq (prune_gate_real hN hp.1)⟩,
    fun hℓN => ⟨fun U hU => ?_, fun K W hK hfam => (h3 hℓN).2 K W hK fun U hU => ?_⟩⟩
  · obtain ⟨w, p, hpw, hp, ht, hg, hq⟩ := hup U hU
    obtain ⟨-, k2, k3, k4⟩ := p.poss_le
    exact ⟨w, p, hpw, hp, (Nat.cast_le.2 k2).trans ht, (Nat.cast_le.2 k3).trans hg,
      (Nat.cast_le.2 k4).trans hq⟩
  · obtain ⟨p, hp, ht, hq⟩ := (h3 hℓN).1 U hU
    obtain ⟨-, k2, -, k4⟩ := p.poss_le
    exact ⟨p, hp, (Nat.cast_le.2 k2).trans ht, (Nat.cast_le.2 k4).trans hq⟩
  · obtain ⟨p, hp, ht, hw⟩ := hfam U hU
    exact ⟨p.prune, prune_good_gatesCT hp, (prune_tcount_real hN hp.1).trans_le ht,
      (prune_peak_real hN hp.1).trans_le hw⟩

end Graded.Paper.LowerBounds
