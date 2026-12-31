import GradedSynthesis.Gen.PrgLegal

/-!
# Regression tests: compact descriptions and the controller (Theorem 2.2)

A consumption of a phase state with a correction rule of the smallest shape (empty labels, one
measured bit, the table `Q = (1)`), placed after a Hadamard gate, and run by the controller on
both outcomes of its measurement:

* the correction rule computes `22` correction gates for each outcome
  (`corr_length_true`, `corr_length_false`);
* **the controller's operations depend on the outcome**: `26` operations on the record `[1]`
  (the Hadamard, the XOR into the resource, the measurement, the reset `X`, the corrections) and
  `25` on the record `[0]` (no reset), `controller_two_records`; by `Prg.exec_val` these are the
  operations of the expanded circuit along the two records (`controller_eq_run`);
* the legalised description emits `28` operations on the record `[1]` (`CZ` becomes
  `H · CNOT · H`), `controller_legal`.
-/

namespace Graded

namespace RegressionGen

open Gen

/-- A rule of the smallest shape: empty labels, one measured bit, the table `Q = (1)`. -/
def x₁ : CRule := ⟨0, 0, 0, 1, [[[[[true]]]]], [10], [11], [12, 13], 14, [15], 16, [17]⟩

/-- A Hadamard gate followed by the consumption of a phase state on wire `20` for the data wire
`17` with the rule `x₁`. -/
def d₁ : Prg CRule ℕ := Prg.seq (Prg.gates [Gate.h 0]) (Prg.feed [20] [17] x₁)

theorem corr_length_true : (x₁.corrC fun _ => true).val.length = 22 := by decide

theorem corr_length_false : (x₁.corrC fun _ => false).val.length = 22 := by decide

/-- **The controller on the two records of the measurement.** -/
theorem controller_two_records :
    ((Prg.exec CRule.sem 1 d₁ [true]).val.1.length,
      (Prg.exec CRule.sem 1 d₁ [false]).val.1.length) = (26, 25) := by
  decide

/-- The controller emits the operations of the expanded circuit along every record. -/
theorem controller_eq_run (ω : List Bool) :
    (Prg.exec CRule.sem 1 d₁ ω).val = (Prg.circ CRule.sem d₁).run ω :=
  Prg.exec_val CRule.sem 1 d₁ ω

/-- **The legalised description** on the record `[1]`. -/
theorem controller_legal :
    (Prg.exec LRule.sem 1 (Prg.legalP d₁) [true]).val.1.length = 28 := by
  decide

end RegressionGen

end Graded
