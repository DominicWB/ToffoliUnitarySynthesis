import GradedSynthesis.Closures.OnlineBridge.Online
import GradedSynthesis.Closures.OnlineBridge.Stepper

/-!
# Theorem 2.2 with all classical computation during execution

`theorem12_execution` is Theorem 2.2 on the finite bit machine. The classical computation during one
execution of the circuit includes storing the outcomes and assembling the input of every call.
-/

open Matrix Graded.BitWhile
open scoped Matrix.Norms.L2Operator

namespace Graded.CompileV3.Bridge

/-- **Theorem 2.2 on the finite bit machine, with all classical computation during execution.**
There are one algorithm `a` with random bits, two deterministic programs `store` and `step`, an
exponent `k` and a constant `C` such that for all `N ≥ 2` and `p ≥ 1` and every dyadic matrix `M`
within `2 ^ (-(p + 6))` of a unitary:

* `a` halts with probability one, and its expected bit cost is polynomial in `N`, `p` and the
  maximum bit length of the input numerators and denominators;
* every circuit that `a` returns has a description of at most `(N + p + 2) ^ k` bits;
* for every sequence of measurement outcomes, `store` appends the outcomes of each measurement to
  the list of all earlier outcomes, and `step` computes the current correction from the description
  and this list. The total classical computation during one execution of the circuit, with the
  inputs and outputs of all calls, takes at most `(N + p + 2) ^ k` bit operations (`Controls`);
* one deterministic program `e` computes all corrections from the full record within the same bound;
* the circuit has a channel within diamond distance `2 ^ (-p)` of every unitary `U` within
  `2 ^ (-(p + 6))` of `M` and satisfies the three bounds of Theorem 2.2 (`SimBounds`).

The bound for repeated calls of `e` in `theorem12_online` follows from the clause for `e` by
`replay`.

The count here is that of the Toffoli instructions; `theorem12_execution_cliffordT` gives the bounds
for the `T` count of the paper. -/
theorem theorem12_execution :
  ∃ (a : RandomProg) (e store step : DetProg) (k : ℕ) (C : ℝ),
    0 < C ∧
    ∀ (N p : ℕ) (M : DyadicMat N),
      2 ≤ N → 1 ≤ p →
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
          Controls store step d (polyBd k (N + p)) ∧
          ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
            (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V),
            ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, M.Near p U →
              ∃ hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
                  (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p),
                SimBounds C p ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩ := by
  obtain ⟨a, e, k, C, hC, H⟩ := theorem12_online
  obtain ⟨κ, hκ⟩ := controls_of_length
  have hk (n : ℕ) : polyBd k n ≤ polyBd (max k (κ * (k + 1))) n :=
    polyBd_mono_left (le_max_left _ _)
  refine ⟨a, e, storeProg, stepProg, max k (κ * (k + 1)), C, hC, fun N p M hn hp h => ?_⟩
  obtain ⟨ht, hc, hy⟩ := H N p M hn hp h
  refine ⟨ht, hc.trans (by exact_mod_cast hk _), fun y hprob => ?_⟩
  obtain ⟨d, he, hl, hs, hr, -, hsem⟩ := hy y hprob
  exact ⟨d, he, hl.trans (hk _), hs.trans (hk _), fun fr => (hr fr).mono (hk _),
    (hκ k (N + p) N d (by omega) (he ▸ hl)).mono (polyBd_mono_left (le_max_right _ _)), hsem⟩

end Graded.CompileV3.Bridge
