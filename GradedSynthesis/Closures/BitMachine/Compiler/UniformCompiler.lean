import GradedSynthesis.Closures.BitMachine.Compiler.SingleProg
import GradedSynthesis.Closures.BitMachine.Compiler.CompiledSelectInst
import GradedSynthesis.Closures.BitMachine.Compiler.CompilerBounds

/-!
# Proposition 3.1(iii), first sentence, and Theorem 2.2 Las Vegas Compiler Endpoints

Instantiates `CompileV3.theorem12_of_compilers` and `CompileV3.theorem12_log_input_of_compilers`
with the proved single-program Las Vegas compiler (`compiledSingleProg_proved`) and the proved
deterministic selection-circuit emitter (`compiledSelect_proved`), yielding unconditional proofs of
`Prop21CompileStatement` and `Theorem12LasVegasStatement` using strictly standard Lean axioms.
-/

namespace Graded.CompileV3

/-- Proved `CompiledSingleProg` instance assembled from `SingleProg`. -/
def compiledSingleProg_proved : CompiledSingleProg where
  prog := progCompileSingle
  k_sp := kCompileSingle
  C_b := 227329
  spec := progCompileSingle_uniform_spec

/-- First sentence of Proposition 3.1(iii) for a single target under `Graded.CompileV3.Prop21CompileStatement`. -/
theorem prop21CompileStatement_proved : Prop21CompileStatement :=
  prop21CompileStatement

/-- Unconditional Theorem 2.2 Las Vegas classical compiler and expected bit-cost theorem. -/
theorem theorem12LasVegasStatement_proved : Theorem12LasVegasStatement :=
  theorem12_of_compilers compiledSingleProg_proved compiledSelect_proved

/-- Unconditional logarithmic-input corollary of Theorem 2.2: for `N ≥ 2`, `p ≥ 1` and promised dyadic input with `M.maxBitLen ≤ K * (Nat.clog 2 N + p)`,
the expected bit cost of the Las Vegas compiler is polynomial in `(N + p)` alone. -/
theorem theorem12_log_input_proved (K : ℕ) :
    ∃ (a : BitWhile.RandomProg) (e : BitWhile.DetProg) (k' : ℕ) (C : ℝ),
      0 < C ∧
      ∀ (N p : ℕ) (M : BitWhile.DyadicMat N),
        2 ≤ N → 1 ≤ p →
        M.maxBitLen ≤ K * (Nat.clog 2 N + p) →
        (∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U₀) →
        let inp := compileInputVal N p M
        BitWhile.termProb a inp = 1 ∧
        BitWhile.expectedCost a inp ≤ (BitWhile.polyBd k' (N + p) : ENNReal) ∧
        ∀ y : BitWhile.Val, 0 < BitWhile.haltProb a inp y →
          ∃ d : CompilerOutput N,
            y = outputVal d ∧
            y.bitLen ≤ BitWhile.polyBd k' (N + p) ∧
            d.desc.numSites ≤ BitWhile.polyBd k' (N + p) ∧
            (∀ fr : FullRecord d.desc,
              BitWhile.Runs e (fullReqVal y fr) (gateListsVal fr.allActions)
                (BitWhile.polyBd k' (N + p))) ∧
            ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
              (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V),
              ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
                ∃ hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
                    (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p),
                  SimBounds C p ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩ :=
  theorem12_log_input_of_compilers compiledSingleProg_proved compiledSelect_proved K

end Graded.CompileV3
