import GradedSynthesis.Count.Final
import GradedSynthesis.Endpoint.ExpandTof

/-!
# The Clifford+T form of `Count.graded_uniform`

`Count.graded_uniform` bounds the worst-record count of non-Clifford gates, a Toffoli gate being
charged one unit by `Gate.cost`. Replacing every Toffoli by its exact, ancilla-free seven-`T`
circuit (`Semantics/ExpandTof.lean`: `Gate.tofCT`, `Circ.expandTof`; `Endpoint/ExpandTof.lean`:
`GradedWitness.expandTof`) gives a Toffoli-free witness with the same wires, logical unitary,
records and diamond error, and at most seven times the count.

* **`Count.graded_uniform_cliffordT`**: `Count.graded_uniform` with a Toffoli-free witness.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

namespace Graded

namespace Count

/-- **Theorem 1.1 (uniform gate synthesis) for Clifford+T circuits.** There is an absolute constant
`C > 0` such that for every `N ≥ 2`, every `U ∈ U(N)` and every `ε` with `0 < ε ≤ 1/2` there is a
graded witness `w` (a finite adaptive circuit whose every complete record acts as `γ_h V`, with
full-output diamond error at most `ε`) whose circuit uses no Toffoli gate (`Circ.NoToffoli`: a
Clifford+T circuit, so `w.tcount` is its worst-record number of `T` and `T†` gates), with
worst-record count and number of wires at most `C (N √ℓ + ℓ)`, `ℓ = log₂(1/ε)`. It follows from
`graded_uniform` through `GradedWitness.expandTof` (constant `7 C`, by the seven-`T` decomposition
of the Toffoli gate in Section 2.1 of the paper). -/
theorem graded_uniform_cliffordT :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ w : GradedWitness N U ε, w.circ.NoToffoli ∧
        (w.tcount : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
        (w.width : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) := by
  obtain ⟨C, hC, h⟩ := graded_uniform
  refine ⟨7 * C, by positivity, fun N hN U hU ε h0 h1 => ?_⟩
  obtain ⟨w, hT, hW⟩ := h N hN U hU ε h0 h1
  refine ⟨w.expandTof, w.noToffoli_expandTof, ?_, ?_⟩
  · have h7 : (w.expandTof.tcount : ℝ) ≤ 7 * w.tcount := by exact_mod_cast w.tcount_expandTof_le
    nlinarith
  · rw [w.width_expandTof]
    have h0' : (0 : ℝ) ≤ w.width := Nat.cast_nonneg _
    nlinarith

end Count

end Graded
