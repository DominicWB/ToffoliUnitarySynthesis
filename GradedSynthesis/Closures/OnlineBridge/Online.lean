import GradedSynthesis.Closures.OnlineBridge.Causal

open Matrix Graded.BitWhile
open scoped Matrix.Norms.L2Operator
namespace Graded.CompileV3.Bridge

/-- Theorem 2.2 on the finite bit machine, with a bound for one call of the evaluator after every
measurement. `theorem12_execution` also counts storing the outcomes and assembling the input of each
call. -/
theorem theorem12_online :
  ∃ (a : BitWhile.RandomProg) (e : BitWhile.DetProg) (k : ℕ) (C : ℝ),
    0 < C ∧
    ∀ (N p : ℕ) (M : DyadicMat N),
      2 ≤ N → 1 ≤ p →
      (∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U₀) →
      let inp := compileInputVal N p M
      BitWhile.termProb a inp = 1 ∧
      BitWhile.expectedCost a inp ≤ (polyBd k (N + p + M.maxBitLen) : ENNReal) ∧
      ∀ y : BitWhile.Val, 0 < BitWhile.haltProb a inp y →
        ∃ d : CompilerOutput N,
          y = outputVal d ∧
          y.bitLen ≤ polyBd k (N + p) ∧
          d.desc.numSites ≤ polyBd k (N + p) ∧
          (∀ fr : FullRecord d.desc,
            BitWhile.Runs e (fullReqVal y fr) (gateListsVal fr.allActions) (polyBd k (N + p))) ∧
          (∀ fr : FullRecord d.desc,
            (∀ i : Fin d.desc.numSites,
              let q := padded fr (i.val + 1)
              BitWhile.Runs e (fullReqVal y q) (gateListsVal q.allActions) (polyBd k (N + p)) ∧
              q.allActions.take (i.val+1) = fr.allActions.take (i.val+1)) ∧
            (∑ _i : Fin d.desc.numSites, polyBd k (N + p)) ≤ (polyBd k (N + p)) ^ 2) ∧
          ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
            (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V),
            ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
              ∃ hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
                  (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p),
                SimBounds C p ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩ := by
  obtain ⟨a,e,k,C,hC,H⟩ := theorem12LasVegasStatement_proved
  refine ⟨a,e,k,C,hC,fun N p M hn hp h => ?_⟩
  obtain ⟨ht,hc,hy⟩ := H N p M hn hp h
  refine ⟨ht,hc,fun y hprob => ?_⟩
  obtain ⟨d,he,hl,hs,hr,hsem⟩ := hy y hprob
  exact ⟨d,he,hl,hs,hr,replay hs hr,hsem⟩

end Graded.CompileV3.Bridge
