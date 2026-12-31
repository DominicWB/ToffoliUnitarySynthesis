import GradedSynthesis.Endpoint
import GradedSynthesis.Semantics.ExpandTof

/-!
# The circuit witness with every Toffoli replaced

`GradedWitness.expandTof` is the same witness with the expanded circuit of
`Semantics/ExpandTof.lean`: the wires, logical unitary, records, block and diamond error are
unchanged, the circuit has no Toffoli gate and its count is at most seven times the original one.
-/

open Matrix

namespace Graded

namespace GradedWitness

variable {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}

/-- **The graded witness with every Toffoli replaced by its exact Clifford+T circuit**
(the seven-`T` decomposition, Section 2.1). Premise: a graded witness `w` for `U` at error `ε`. The
data qubits, persistent work wires, temporary wires, logical unitary `V`, records (through
`Circ.implements_expandTof`) and diamond error are those of `w`; the circuit is
`w.circ.expandTof`. -/
noncomputable def expandTof (w : GradedWitness N U ε) : GradedWitness N U ε where
  n := w.n
  A := w.A
  T := w.T
  circ := w.circ.expandTof
  V := w.V
  dim_le := w.dim_le
  records := Circ.implements_expandTof w.records
  diamond := w.diamond

/-- The expanded witness has the same logical unitary (the
replacement is exact). Premise: a graded witness `w`. -/
theorem expandTof_V (w : GradedWitness N U ε) : w.expandTof.V = w.V := by
  rfl

/-- The expanded witness has the same actual clean block (the clean block
`J^† V J`, with `J` the isometry `J_N` of Section 2.1). Premise: a graded witness `w`. -/
theorem block_expandTof (w : GradedWitness N U ε) : w.expandTof.block = w.block := by
  rfl

/-- The expanded witness has the same peak live width (the replacement is ancilla-free; `W` of
Theorem 2.1). Premise: a graded witness `w`. -/
theorem width_expandTof (w : GradedWitness N U ε) : w.expandTof.width = w.width := by
  rfl

/-- The expanded witness has at most seven times the worst-record count (at most seven per Toffoli).
Premise: a graded witness `w`. -/
theorem tcount_expandTof_le (w : GradedWitness N U ε) : w.expandTof.tcount ≤ 7 * w.tcount := by
  exact Circ.tcount_expandTof_le w.circ

/-- The circuit of the expanded witness has no Toffoli gate (a Clifford+T circuit,
Section 2.1). Premise: a graded witness `w`. -/
theorem noToffoli_expandTof (w : GradedWitness N U ε) : w.expandTof.circ.NoToffoli := by
  exact Circ.noToffoli_expandTof w.circ

end GradedWitness

end Graded
