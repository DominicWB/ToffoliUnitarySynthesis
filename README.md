# Unitary synthesis with optimal $T$ and total gate counts

Lean 4 formalisation of the paper by Dominic W. Berry, Abhishek S. Rawat, Sophia Simon and Guang Hao Low.

At fixed diamond-norm accuracy, our construction implements any $N$-dimensional unitary with $\mathcal{O}(N)$ $T$ gates, $\mathcal{O}(N^2/\log N)$ elementary operations in total and $\mathcal{O}(N)$ qubits. The same adaptive Clifford+$T$ circuit achieves both gate counts, each asymptotically optimal in the worst case. The construction uses $T$ and $T^\dagger$ gates only to implement Toffoli gates.

## Main results in Lean

| Paper | Result | Lean declaration |
| --- | --- | --- |
| Theorem 2.1 and Eq. (8) | Optimal gate counts and the trade-off between width and $T$ count | [`theorem_main_T`](GradedSynthesis/Lower/StabiliserBranch/MainTheoremT.lean#L39) |
| Theorem 2.2 | Classical compilation in expected polynomial time | [`theorem12_execution_cliffordT`](GradedSynthesis/Closures/PaperForms/TCount.lean#L385) |
| Proposition E.1 | Reduced width at high precision | [`propositionE1_execution_cliffordT`](GradedSynthesis/Closures/PaperForms/TCount.lean#L479) |

The [formalisation guide](docs/FORMALISATION.md) gives the bounds at arbitrary precision and [maps the paper’s numbered results to Lean proofs](docs/FORMALISATION.md#correspondence-with-the-paper).

## Build and verify

The project pins [Lean 4.32.1](lean-toolchain) and [Mathlib v4.32.1](lakefile.toml). With Git and [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build GradedSynthesis
lake env lean checks/Axioms.lean
```

The last command checks the [axiom dependencies](checks/Axioms.lean) of 18,623 declarations. The main results use only `propext`, `Classical.choice` and `Quot.sound`.
