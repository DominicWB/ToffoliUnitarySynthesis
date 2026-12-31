import GradedSynthesis.Closures.OnlineBridge.Stepper
import GradedSynthesis.Closures.SuppliedListMachine.SelectionMachine

/-!
# The selection circuit for a given list, with all classical computation during execution

We prove Proposition 8.2(ii) and the last two sentences of Proposition 3.1(iii) on the finite bit
machine. The classical computation during one execution of the circuit includes storing the outcomes
and assembling the input of every call.
-/

namespace Graded.Paper.SuppliedListMachine

open Precision Precision.Bin CompileV3 BitWhile HighPrecisionMachine Algo.X

/-- For any circuit with the properties in `Compiles`, the total classical computation during
execution is polynomial in the same variable. -/
lemma Compiles.controls : ∃ κ' : ℕ, ∀ {a e : DetProg} {q m k T c κ n : ℕ}
    {num : Registers q m k ⊕ Fin T → Fin (Fintype.card (Registers q m k ⊕ Fin T))} {C : ℝ}
    {xs : Fin m → Program q} {μ : Fin m → Bits (Fin k) → Bits (Fin 2)}
    {B : Fin m → DyadicMat (2 ^ q)} {D : CircuitDesc (Registers q m k ⊕ Fin T)}, 2 ≤ n →
    Compiles a e c num (polyBd κ n) C xs μ B D →
      Bridge.Controls Bridge.storeProg Bridge.stepProg (numbered num D)
        (polyBd (κ' * (κ + 1)) n) := by
  obtain ⟨κ', h⟩ := Bridge.controls_of_length
  refine ⟨κ', fun hn hD => h _ _ _ _ hn (le_trans ?_ hD.output_length)⟩
  rw [listOutput, bitLen_valOfPair, bitLen_valOfPair]
  omega

/-- **Compilation of a given list of programs, with all classical computation during execution.**
The statement is `selection_machine` with one more guarantee (`Bridge.Controls`): for every sequence
of measurement outcomes, the deterministic program `store` appends the outcomes of each measurement
to the list of all earlier outcomes, and the deterministic program `step` computes the current
correction from the description and this list. The total classical computation during one execution
of the circuit, with the inputs and outputs of all calls, is polynomial in `d + m + 2 ^ k`. -/
theorem selection_execution : ∃ (a e store step : DetProg) (κ : ℕ) (C : ℝ) (T : ℕ → ℕ → ℕ → ℕ)
    (ctl : ℕ → ℕ → ℕ) (num : ∀ q m k, Registers q m k ⊕ Fin (T q m k) →
      Fin (Fintype.card (Registers q m k ⊕ Fin (T q m k)))),
    0 < C ∧ (∀ q m k, Numbering (ctl q m) (num q m k)) ∧
    ∀ q m k : ℕ, 4095 ≤ q → 1 ≤ m → ∀ xs : Fin m → Program q, (∀ j, WFDesc _ (xs j)) →
      ∀ μ : Fin m → Bits (Fin k) → Bits (Fin 2),
        ∃ (B : Fin m → DyadicMat (2 ^ q)) (D : CircuitDesc (Registers q m k ⊕ Fin (T q m k))),
          Compiles a e (ctl q m) (num q m k) (polyBd κ (2 ^ q + m + 2 ^ k)) (C * 2 ^ k) xs μ B
            D ∧
          Bridge.Controls store step (numbered (num q m k) D) (polyBd κ (2 ^ q + m + 2 ^ k)) := by
  obtain ⟨a, e, κ, C, T, ctl, num, hC, hnum, h⟩ := selection_machine
  obtain ⟨κ', h'⟩ := Compiles.controls
  refine ⟨a, e, Bridge.storeProg, Bridge.stepProg, max κ (κ' * (κ + 1)), C, T, ctl, num, hC, hnum,
    fun q m k hq hm xs hxs μ => ?_⟩
  obtain ⟨B, D, hD⟩ := h q m k hq hm xs hxs μ
  have h1 := Nat.one_le_two_pow (n := q)
  have h2 := Nat.one_le_two_pow (n := k)
  exact ⟨B, D, hD.mono (polyBd_mono_left (le_max_left _ _)) le_rfl,
    (h' (by omega) hD).mono (polyBd_mono_left (le_max_right _ _))⟩

/-- **Proposition 8.2(ii), and the last two sentences of Proposition 3.1(iii), on the bit machine,
with all classical computation during execution.** The statement is
`selection_machine_constant_control` with one more guarantee (`Bridge.Controls`): for every sequence
of measurement outcomes, the deterministic program `store` appends the outcomes of each measurement
to the list of all earlier outcomes, and the deterministic program `step` computes the current
correction from the description and this list. The total classical computation during one execution
of the circuit, with the inputs and outputs of all calls, is polynomial in `d + m`.

The count here is that of the Toffoli instructions; `selection_execution_cliffordT` gives the bounds
for the `T` count of the paper. -/
theorem selection_execution_constant_control : ∃ (a e store step : DetProg) (T : ℕ → ℕ → ℕ → ℕ)
    (ctl : ℕ → ℕ → ℕ) (num : ∀ q m k, Registers q m k ⊕ Fin (T q m k) →
      Fin (Fintype.card (Registers q m k ⊕ Fin (T q m k)))),
    (∀ q m k, Numbering (ctl q m) (num q m k)) ∧
    ∀ K : ℕ, ∃ (κ : ℕ) (C : ℝ), 0 < C ∧
      ∀ q m k : ℕ, 4095 ≤ q → 1 ≤ m → k ≤ K → ∀ xs : Fin m → Program q,
        (∀ j, WFDesc _ (xs j)) → ∀ μ : Fin m → Bits (Fin k) → Bits (Fin 2),
          ∃ (B : Fin m → DyadicMat (2 ^ q)) (D : CircuitDesc (Registers q m k ⊕ Fin (T q m k))),
            Compiles a e (ctl q m) (num q m k) (polyBd κ (2 ^ q + m)) C xs μ B D ∧
            Bridge.Controls store step (numbered (num q m k) D) (polyBd κ (2 ^ q + m)) := by
  obtain ⟨a, e, T, ctl, num, hnum, h⟩ := selection_machine_constant_control
  obtain ⟨κ', h'⟩ := Compiles.controls
  refine ⟨a, e, Bridge.storeProg, Bridge.stepProg, T, ctl, num, hnum, fun K => ?_⟩
  obtain ⟨κ, C, hC, hK⟩ := h K
  refine ⟨max κ (κ' * (κ + 1)), C, hC, fun q m k hq hm hk xs hxs μ => ?_⟩
  obtain ⟨B, D, hD⟩ := hK q m k hq hm hk xs hxs μ
  have h1 := Nat.one_le_two_pow (n := q)
  exact ⟨B, D, hD.mono (polyBd_mono_left (le_max_left _ _)) le_rfl,
    (h' (by omega) hD).mono (polyBd_mono_left (le_max_right _ _))⟩

end Graded.Paper.SuppliedListMachine
