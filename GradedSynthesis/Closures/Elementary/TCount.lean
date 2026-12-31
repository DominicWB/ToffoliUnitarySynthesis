import GradedSynthesis.Closures.Elementary.CliffordTElem
import GradedSynthesis.Endpoint.Implemented
import GradedSynthesis.Gen.Prg

/-!
# The `T` count of a circuit specified with Toffoli instructions

The circuits of the paper consist of single-qubit Clifford gates, CNOTs, `T` and `T†` gates, and
they use `T` and `T†` only inside Toffoli gates. As in Section 2.1 of the paper, the classical
algorithm specifies a Toffoli gate by a single instruction. In the package such a circuit satisfies
`Circ.Elem` (Clifford and Toffoli gates, no `T` or `T†`), and `Circ.expandTof` replaces every
instruction by the exact circuit `Gate.tofCT`. Here we prove the counts for this replacement.

* `Gate.toffoli_decomposition`: seven `T` or `T†` gates, six CNOTs and two Hadamard gates, exact and
  without additional qubits.
* `Circ.counts_expandTof`: each instruction contributes exactly seven to the `T` count and fifteen
  to the number of elementary operations (`Circ.instrCount`).
* `Circ.run_expandTof`: on every measurement record, expanding the instructions one at a time as
  they occur gives the gates of the expanded circuit.
* `SimBoundsCT`: the bounds of Eqs. (5)–(7) for the `T` count, the width and the number of
  elementary operations of one Clifford+`T` circuit; `SimBounds.expandTof` derives them from the
  bounds for the circuit with Toffoli instructions.
* `upper_instructions`: the upper bounds of Theorem 2.1 for a circuit in which `T` and `T†` occur
  only inside Toffoli gates.
* `compilerOutputStatementCliffordT`: the circuit of Theorem 2.2 for every compatible unitary.
* `tradeOutputStatementCliffordT`: the circuit of Proposition E.1.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

variable {ι : Type*} [DecidableEq ι]

namespace Gate

/-- **The decomposition of a Toffoli gate** (Section 2.1): on three distinct wires, fifteen gates,
of which seven are `T` or `T†`, six are CNOTs and two are Hadamard gates, with exactly the matrix of
the Toffoli gate and on the same wires. -/
theorem toffoli_decomposition [Fintype ι] {c₁ c₂ tg : ι} (h12 : c₁ ≠ c₂) (h1 : c₁ ≠ tg)
    (h2 : c₂ ≠ tg) :
    expandTof (toffoli c₁ c₂ tg) =
      [h tg, cnot c₂ tg, tdg tg, cnot c₁ tg, t tg, cnot c₂ tg, tdg tg, cnot c₁ tg, t c₂, t tg,
        h tg, cnot c₁ c₂, t c₁, tdg c₂, cnot c₁ c₂] ∧
    Circ.listOp (expandTof (toffoli c₁ c₂ tg)) = (toffoli c₁ c₂ tg).op :=
  ⟨by simp [expandTof, tofCT, h12, h1, h2], listOp_expandTof _⟩

/-- An instruction contributes seven to the `T` count and fifteen to the number of gates; every
other gate of the library is kept. -/
lemma counts_expandTof {g : Gate ι} (hg : g.Elem) :
    (g.expandTof.map Gate.cost).sum = 7 * g.tof ∧ g.expandTof.length = 1 + 14 * g.tof := by
  cases g with
  | toffoli c₁ c₂ tg =>
    obtain ⟨h12, h1, h2⟩ := hg
    simp [expandTof, tofCT, tof, Gate.cost, h12, h1, h2]
  | t _ => exact absurd hg id
  | tdg _ => exact absurd hg id
  | cz _ _ => exact absurd hg id
  | _ => simp [expandTof, tof, Gate.cost]

end Gate

namespace Circ

/-- **The number of elementary operations of a circuit with Toffoli instructions**, as in
Section 2.1: every instruction counts as fifteen operations and every other gate or measurement as
one; the maximum over all measurement records. -/
def instrCount : Circ ι → ℕ
  | stop => 0
  | gate g c => 1 + 14 * g.tof + instrCount c
  | meas _ c₀ c₁ => 1 + max (instrCount c₀) (instrCount c₁)

/-- **Each Toffoli instruction contributes exactly seven to the `T` count and fifteen to the number
of elementary operations.** -/
theorem counts_expandTof {c : Circ ι} (h : c.Elem) :
    (expandTof c).tcount = 7 * c.tofCount ∧ (expandTof c).opCount = c.instrCount := by
  induction c with
  | stop => exact ⟨rfl, rfl⟩
  | gate g c ih =>
    have hg := Gate.counts_expandTof h.1
    have hc := ih h.2
    simp only [expandTof, tcount_seq, tcount_ofList, opCount_seq, opCount_ofList, tofCount,
      instrCount]
    omega
  | meas _ c₀ c₁ ih₀ ih₁ =>
    have h₀ := ih₀ h.1
    have h₁ := ih₁ h.2
    simp only [expandTof, tcount, opCount, tofCount, instrCount]
    omega

/-- The bounds for the expanded circuit from bounds on the Toffoli count and on the number of
operations with each Toffoli gate counted once. -/
lemma cliffordT_of_elem {c : Circ ι} (h : c.Elem) :
    (expandTof c).ElemCT ∧ (expandTof c).tcount = 7 * c.tofCount ∧
      (expandTof c).opCount ≤ 15 * c.opCount :=
  ⟨elemCT_expandTof h, (counts_expandTof h).1, c.opCount_expandTof_le'⟩

/-- Replace a gate in the list of operations of an execution by its exact Clifford+`T` circuit. -/
def expandAct : Gen.Act ι → List (Gen.Act ι)
  | .gate g => g.expandTof.map .gate
  | .meas i b => [.meas i b]

/-- **The instructions can be expanded as they occur**: on every measurement record the operations
of the expanded circuit are those of the circuit with each Toffoli gate replaced in place. -/
theorem run_expandTof (c : Circ ι) (ω : List Bool) :
    (expandTof c).run ω = ((c.run ω).1.flatMap expandAct, (c.run ω).2) := by
  induction c generalizing ω with
  | stop => rfl
  | gate g c ih =>
    simp only [expandTof, run_seq, run_ofList, ih, run, List.flatMap_cons, expandAct]
  | meas i c₀ c₁ ih₀ ih₁ =>
    rw [expandTof, run_meas, run_meas]
    cases ω.headD false <;> simp [ih₀, ih₁, expandAct]

end Circ

/-! ### The bounds of Theorems 2.1 and 2.2 -/

/-- **The three bounds of Eqs. (5)–(7) for one Clifford+`T` circuit**, at precision parameter `x`:
the circuit consists of elementary Clifford+`T` gates, its number of `T` and `T†` gates is at most
`C (N √x + x)`, its number of qubits at most `C N √x`, and its number of elementary operations at
most `C (N² x / log₂ (2 + N x) + x)`. -/
structure SimBoundsCT (C x : ℝ) {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    (w : GradedWitness N U ε) : Prop where
  elem : w.circ.ElemCT
  tcount : (w.tcount : ℝ) ≤ C * (N * Real.sqrt x + x)
  width : (w.width : ℝ) ≤ C * (N * Real.sqrt x)
  gates : (w.gateCount : ℝ) ≤ C * ((N : ℝ) ^ 2 * x / Real.logb 2 (2 + N * x) + x)

namespace GradedWitness

variable {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}

/-- The `T` count is seven times the number of Toffoli instructions. -/
theorem tcount_expandTof_eq {w : GradedWitness N U ε} (h : w.circ.Elem) :
    w.expandTof.tcount = 7 * w.tofCount :=
  (Circ.counts_expandTof h).1

/-- Bounds `T`, `W` and `G` on the Toffoli count, the width and the number of operations give the
bounds `15 T`, `15 W` and `15 G` for the expanded circuit. -/
lemma expandTof_bounds {w : GradedWitness N U ε} (h : w.circ.Elem) {T W G : ℝ}
    (hT : (w.tofCount : ℝ) ≤ T) (hW : (w.width : ℝ) ≤ W) (hG : (w.gateCount : ℝ) ≤ G) :
    (w.expandTof.tcount : ℝ) ≤ 15 * T ∧ (w.expandTof.width : ℝ) ≤ 15 * W ∧
      (w.expandTof.gateCount : ℝ) ≤ 15 * G := by
  have h7 : (w.expandTof.tcount : ℝ) = 7 * w.tofCount := by exact_mod_cast tcount_expandTof_eq h
  have h15 : (w.expandTof.gateCount : ℝ) ≤ 15 * w.gateCount := by
    exact_mod_cast w.gateCount_expandTof_le
  have h0 : (0 : ℝ) ≤ w.tofCount := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ w.width := Nat.cast_nonneg _
  refine ⟨by linarith, ?_, by linarith⟩
  rw [w.width_expandTof]
  linarith

end GradedWitness

/-- The bounds of Eqs. (5)–(7) for the circuit in which every Toffoli instruction is replaced by its
exact Clifford+`T` circuit. -/
theorem SimBounds.expandTof {C x : ℝ} {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    {w : GradedWitness N U ε} (h : SimBounds C x w) : SimBoundsCT (15 * C) x w.expandTof := by
  obtain ⟨h1, h2, h3⟩ := GradedWitness.expandTof_bounds h.elem h.tof h.width h.gates
  exact ⟨w.elemCT_expandTof h.elem, by linarith, by linarith, by linarith⟩

/-- **The upper bounds of Theorem 2.1, with `T` and `T†` used only inside Toffoli gates.** The
circuit `w.expandTof` for the unitary `U` is the expansion of a circuit `w` of Clifford gates and
Toffoli instructions. -/
theorem upper_instructions : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ w : GradedWitness N U ε, w.circ.Elem ∧ SimBoundsCT C (ell ε) w.expandTof := by
  obtain ⟨C, hC, h⟩ := upperStatementReal
  refine ⟨15 * C, by positivity, fun N hN U hU ε h0 h1 => ?_⟩
  obtain ⟨w, hw⟩ := h N hN U hU ε h0 h1
  exact ⟨w, hw.elem, hw.expandTof⟩

/-- **The circuit of Theorem 2.2 for every compatible unitary, with its `T` count.** One constant
`C` such that for every `N ≥ 2`, `p ≥ 1` and every matrix `M` within `2^{−p−6}` of a unitary there
is one circuit of Clifford gates and Toffoli instructions whose expansion satisfies Eqs. (5)–(7) and
has a channel within diamond distance `2^{−p}` of every unitary `U` with `‖M − U‖ ≤ 2^{−p−6}`. -/
theorem compilerOutputStatementCliffordT :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ p : ℕ, 1 ≤ p → ∀ M : Matrix (Fin N) (Fin N) ℂ,
      ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
        ∃ w : GradedWitness N U₀ ((1 / 2 : ℝ) ^ p), w.circ.Elem ∧ SimBoundsCT C p w.expandTof ∧
          ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
            DiamondLE (w.expandTof.V * dataEmb N w.expandTof.n w.expandTof.A)
              (dataEmb N w.expandTof.n w.expandTof.A * U) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨C, hC, h⟩ := compilerOutputStatement
  refine ⟨15 * C, by positivity, fun N hN p hp M U₀ hU₀ hM => ?_⟩
  obtain ⟨w, hw, hall⟩ := h N hN p hp M U₀ hU₀ hM
  exact ⟨w, hw.elem, hw.expandTof, hall⟩

/-- **The circuit of Proposition E.1 for every compatible unitary, with its `T` count**
(Eqs. (E15)–(E17)). One constant `C` such that for every `N ≥ 2`, `p ≥ 1` and every matrix `M`
within `2^{−p−6}` of a unitary there is one circuit of Clifford gates and Toffoli instructions whose
expansion is a Clifford+`T` circuit with at most `C (N √p + p)` gates `T` or `T†`,
`C (min(N √p, N²) + log₂ (2 + p))` qubits and `C (N² p / log₂ (2 + N) + p)` elementary operations,
and has a channel within diamond distance `2^{−p}` of every unitary `U` with
`‖M − U‖ ≤ 2^{−p−6}`. -/
theorem tradeOutputStatementCliffordT :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ p : ℕ, 1 ≤ p → ∀ M : Matrix (Fin N) (Fin N) ℂ,
      ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
        ∃ w : GradedWitness N U₀ ((1 / 2 : ℝ) ^ p), w.circ.Elem ∧ w.expandTof.circ.ElemCT ∧
          (w.expandTof.tcount : ℝ) ≤ C * (N * Real.sqrt p + p) ∧
          (w.expandTof.width : ℝ) ≤
            C * (min (N * Real.sqrt p) ((N : ℝ) ^ 2) + Real.logb 2 (2 + p)) ∧
          (w.expandTof.gateCount : ℝ) ≤ C * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) + p) ∧
          ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
            DiamondLE (w.expandTof.V * dataEmb N w.expandTof.n w.expandTof.A)
              (dataEmb N w.expandTof.n w.expandTof.A * U) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨C, hC, h⟩ := tradeOutputStatement
  refine ⟨15 * C, by positivity, fun N hN p hp M U₀ hU₀ hM => ?_⟩
  obtain ⟨w, he, h1, h2, h3, hall⟩ := h N hN p hp M U₀ hU₀ hM
  obtain ⟨k1, k2, k3⟩ := GradedWitness.expandTof_bounds he h1 h2 h3
  exact ⟨w, he, w.elemCT_expandTof he, by linarith, by linarith, by linarith, hall⟩

end Graded
