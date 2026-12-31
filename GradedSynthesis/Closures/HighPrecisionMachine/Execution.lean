import GradedSynthesis.Closures.HighPrecisionMachine.Compiler
import GradedSynthesis.Closures.OnlineBridge.Stepper

/-!
# Proposition E.1 with all classical computation during execution

`propositionE1_execution` is Proposition E.1 on the finite bit machine. The classical computation
during one execution of the circuit includes storing the outcomes and assembling the input of every
call.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

namespace Graded.Paper.HighPrecisionMachine

open CompileV3 BitWhile

/-- **Proposition E.1 on the bit machine, with all classical computation during execution.** The
statement is `propositionE1_machine` with one more guarantee (`Bridge.Controls`): for every sequence
of measurement outcomes, the deterministic program `store` appends the outcomes of each measurement
to the list of all earlier outcomes, and the deterministic program `step` computes the current
correction from the description and this list. The total classical computation during one execution
of the circuit, with the inputs and outputs of all calls, takes at most `(N + p + 2) ^ k` bit
operations. The bound for repeated calls of `e` in `propositionE1_machine` follows from the clause
for `e` by `Bridge.replay`.

The count here is that of the Toffoli instructions; `propositionE1_execution_cliffordT` gives the
bounds for the `T` count of the paper. -/
theorem propositionE1_execution :
    ∃ (a : RandomProg) (e store step : DetProg) (k : ℕ) (C : ℝ), 0 < C ∧
      ∀ (N p : ℕ) (M : DyadicMat N), 2 ≤ N → 1 ≤ p →
        (∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U₀) →
        let inp := compileInputVal N p M
        termProb a inp = 1 ∧
        expectedCost a inp ≤ (polyBd k (N + p + M.maxBitLen) : ENNReal) ∧
        ∀ y : Val, 0 < haltProb a inp y →
          ∃ d : CompilerOutput N,
            y = outputVal d ∧
            y.bitLen ≤ polyBd k (N + p) ∧
            d.desc.numSites ≤ polyBd k (N + p) ∧
            (∀ fr : FullRecord d.desc,
              Runs e (fullReqVal y fr) (gateListsVal fr.allActions) (polyBd k (N + p))) ∧
            Bridge.Controls store step d (polyBd k (N + p)) ∧
            ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
              (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V),
              ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
                ∃ hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
                    (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p),
                  let w : GradedWitness N U ((1 / 2 : ℝ) ^ p) :=
                    ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩
                  w.circ.Elem ∧
                  (w.tofCount : ℝ) ≤ C * (N * Real.sqrt p + p) ∧
                  (w.width : ℝ) ≤
                    C * (min (N * Real.sqrt p) ((N : ℝ) ^ 2) + Real.logb 2 (2 + p)) ∧
                  (w.gateCount : ℝ) ≤
                    C * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) + p) := by
  obtain ⟨a, e, k, C, hC, H⟩ := propositionE1_machine
  obtain ⟨κ, hκ⟩ := Bridge.controls_of_length
  have hk (n : ℕ) : polyBd k n ≤ polyBd (max k (κ * (k + 1))) n :=
    polyBd_mono_left (le_max_left _ _)
  refine ⟨a, e, Bridge.storeProg, Bridge.stepProg, max k (κ * (k + 1)), C, hC,
    fun N p M hn hp h => ?_⟩
  obtain ⟨ht, hc, hy⟩ := H N p M hn hp h
  refine ⟨ht, hc.trans (by exact_mod_cast hk _), fun y hprob => ?_⟩
  obtain ⟨d, he, hl, hs, hr, -, hsem⟩ := hy y hprob
  exact ⟨d, he, hl.trans (hk _), hs.trans (hk _), fun fr => (hr fr).mono (hk _),
    (hκ k (N + p) N d (by omega) (he ▸ hl)).mono (polyBd_mono_left (le_max_right _ _)), hsem⟩

end Graded.Paper.HighPrecisionMachine
