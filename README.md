# Unitary synthesis with optimal non-Clifford complexity

This project formalises the unitary synthesis bounds in the accompanying paper by Dominic W. Berry, Abhishek S. Rawat, Sophia Simon and Guang Hao Low.

For every $N$-dimensional unitary with $N\ge 2$ and every $0<\epsilon\le 1/2$, the formalisation gives an adaptive Clifford+$T$ circuit with full-output diamond-norm error at most $\epsilon$. Its worst-case $T$ count over measurement records and its total number of allocated qubits are both $\mathcal{O}(N\sqrt{\ell}+\ell)$, where $\ell=\log_2(1/\epsilon)$. The proof uses four published results as axioms.

At fixed error, Lean also proves that every circuit returned by the classical compiler meets its accuracy and resource bounds. It bounds the expected cost of individual stages by a polynomial in $N$. Section 12 of the paper gives the expected running time analysis for the entire compiler.

The [formalisation guide](docs/FORMALISATION.md) links these results to their Lean statements and identifies their assumptions.
