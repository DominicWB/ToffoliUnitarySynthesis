# The construction with a cubic amplification step

These notes describe the formalised construction whose final amplification step uses the cubic map $3B-4BB^\dagger B$: the endpoints `Count.graded_uniform`, `Count.graded_uniform_half` and `Count.graded_uniform_cliffordT`, and the compiler theorems in `Compile/`. For unitary targets with $N\ge2$ and $0<\epsilon\le1/2$, the synthesis endpoints prove bounds $O(N\sqrt\ell+\ell)$ on the worst-record non-Clifford count and the width, conditional on four published results stated as axioms. They do not verify the results of the paper cited in the [README](../README.md); see the [formalisation guide](FORMALISATION.md) for those. Each claim in these notes is made under the hypotheses of the cited declarations, with separate domains for synthesis, sampling and checked routing.

All numbers in these notes and in [the fixed-error compiler](../GradedSynthesis/Compile/Theorem.lean) follow the historical cubic construction, including its routing and tower arguments. Theorem 1.1 of that construction uses a common bound for count and width. For the current simultaneous bounds and the current Theorem 2.2, see the [formalisation guide](FORMALISATION.md). In formulas, $\log$ has base two and $\ln$ is the natural logarithm.

| Manuscript result | Where to start in Lean | Scope under the hypotheses of the cited declarations |
| --- | --- | --- |
| Theorem 1.1: accuracy, non-Clifford gates and qubits | [`Count.graded_uniform`](../GradedSynthesis/Count/Final.lean), [`Count.graded_uniform_half`](../GradedSynthesis/Count/HalfResidual.lean) | For unitary targets with $N\ge2$ and $0<\epsilon\le1/2$, the same finite adaptive circuit meets the full-output error and both resource bounds. The second construction uses the manuscript’s half-residual terminal program. |
| Clifford+$T$ form | [`Count.graded_uniform_cliffordT`](../GradedSynthesis/Count/CliffordT.lean) | Exact replacement of each Toffoli (on three distinct wires) by seven $T$ or $T^\dagger$ gates, with no new wires and no change to the maps for any measurement record. |
| Theorem 1.2: fixed-error classical compiler | [`Compile.compiler_theorem`](../GradedSynthesis/Compile/Theorem.lean), [`Compile.las_vegas_lazy`](../GradedSynthesis/Compile/LazyOneRun.lean), [`Compile.las_vegas_lazy_tested`](../GradedSynthesis/Compile/Tested.lean), [`Compile.lazy_public_circuit`](../GradedSynthesis/Compile/PublicRun.lean) | For $N\ge2$ and fixed $0<\epsilon_0\le1/2$, the results use represented inputs within `rhoD` of a unitary and the respective test assumptions. The lazy circuit result assumes a successful `LzOut` and routing graphs passing the checker. The restart and expected stage-cost bounds have their own sampling hypotheses. The expected running time of the *whole* compiler is established on paper. |

**Guide to the detailed notes:**

- [Published assumptions](#published-assumptions)
- [Endpoints and implementation choices](#endpoints-and-implementation-choices)
- [From program samples to accurate circuits](#from-program-samples-to-accurate-circuits)
- [Clipping, admissibility and basis words](#clipping-admissibility-and-basis-words)
- [Constructing and testing the classical data](#constructing-and-testing-the-classical-data)
- [Analysis of the recursive construction](#analysis-of-the-recursive-construction)
- [Packing, addresses and the resource recurrence](#packing-addresses-and-the-resource-recurrence)
- [Table lookup and delivery of the coefficient data](#table-lookup-and-delivery-of-the-coefficient-data)

## Published assumptions

Theorem 1.1 uses four results from the literature in addition to Lean’s foundational axioms. The linked files state the precise hypotheses used in the proofs. The [axiom checks](../checks/Axioms.lean) identify which assumptions enter the synthesis and compiler theorems.

| Lean declaration | Published result and use |
| --- | --- |
| [`Graded.meckes_concentration`](../GradedSynthesis/Haar/Axioms.lean) | E. S. Meckes and M. W. Meckes, *Spectral measures of powers of random matrices*, Theorem 15 and Corollary 17: concentration for Haar measure on the unitary group in Lemma 3.1. |
| [`Graded.bhh_design`](../GradedSynthesis/Haar/Axioms.lean) | F. G. S. L. Brandão, A. W. Harrow and M. Horodecki, *Local random quantum circuits are approximate polynomial-designs*, Corollary 7: a bound on the length of the basis words in Lemma 3.1. |
| [`Graded.bmprv_universal`](../GradedSynthesis/Haar/CTUniversal.lean) | P. O. Boykin et al., *A new universal and fault-tolerant quantum basis*: universality of the two-qubit gate alphabet used for the design in Lemma 3.1. |
| [`Graded.tropp_hoeffding`](../GradedSynthesis/Prob/Tropp.lean) | J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Theorem 1.3: matrix Hoeffding concentration for the error at a given late depth in Section 5. |

For each $N\ge2$, $U\in U(N)$ and $0<\epsilon\le1/2$, write $\ell=\log(1/\epsilon)$. The error and both resource bounds refer to the same finite adaptive circuit: its full output is correct to diamond-norm error $\epsilon$ for inputs entangled with any reference, and both its worst-record non-Clifford count and its total allocated width are at most $C(N\sqrt\ell+\ell)$. Total allocated width bounds the number of live qubits. The proof of coherent family selection uses the resource bounds for the same tower whose clean block is analysed in Section 5.

## Endpoints and implementation choices

### The gate count and the replacement of each Toffoli

The gate count in `Graded.Count.graded_uniform` charges $T$, $T^\dagger$ and Toffoli one unit each. To obtain the Clifford+$T$ form of the theorem, Lean replaces each Toffoli by its exact ancilla-free implementation (`Graded.Gate.tofCT`, `Graded.Gate.listOp_tofCT`). The replacement preserves every measurement-record map and all allocated wires, removes all Toffolis, and multiplies the worst-record count by at most seven (`Graded.Circ.expandTof`, `Graded.Circ.recs_expandTof`, `Graded.Circ.noToffoli_expandTof`, `Graded.Circ.tcount_expandTof_le`, `Graded.GradedWitness.width_expandTof`). The resulting theorem is `Graded.Count.graded_uniform_cliffordT`, with constant $7C$.

### The choice of contraction targets and the large-leaf implementation

In Section 11, the all-zero string of $P$ coins selects the terminal program with probability $2^{-P}$. The common amplification proof (`Graded.uniform_construction_of`) accepts any choice of contraction targets for which the selected block is within $(c/2)2^{-P}$ of $(c/2)U$ on the padded space. The zero-matrix target gives that bound for $P\ge1$ and is used by `Graded.Count.graded_uniform`. The half-residual target $X_P/2$ used in the text gives the sharper bound $(c/4)2^{-P}$, including at $P=0$, and yields the same theorem by the same amplification proof (`Graded.Count.graded_uniform_half`). Both constructions and the compiler use one large-leaf implementation: the padded table is loaded and unloaded using a coefficient module of width $\max\{2^{a_h},2^{a_l}K\}$. For $K\le2^{2\,\mathrm{bexp}+12}$ and $a_l+2\,\mathrm{bexp}+12\le a_h$ in the tower $2^{a_l}K\le2^{a_h}$, so the module has width exactly $2^{a_h}$ (`Count.leaf_width_eq`). This equality concerns the module; it does not give the separate peak scratch estimate $W_{\rm leaf}$ in (52) for the entire leaf.

### Compiling at fixed error

For fixed $0<\epsilon_0\le1/2$, $N\ge2$ and a represented input within `rhoD` of a unitary, under the hypotheses of `Compile.lazy_public_circuit`, `Compile.lazy_public_circuit` proves correctness for each successful outcome of the lazy run and every choice of routing graphs that pass the checker on its public layout. The circuit assembled from the accepted programs, words, samples and graphs has $T,W\le C_{\epsilon_0}N$; its description has size $\mathcal{O}_{\epsilon_0}(N^4)$ and decodes to that circuit. Its full output has error at most $\epsilon_0$ for every unitary within $\rho_0$ of the same represented input. Lean also proves the restart bounds and a polynomial bound on the expected charges for the stages with basis words drawn on demand. The cost model assigns a prescribed charge per visit, including two basis-word proposals at an internal node and the random digits at a leaf. Section 12 relates these charges to the expected work of drawing words. The formal cost bound for these stages excludes public setup, the routing graphs and writing the circuit description. Section 12 includes these costs in the proof of polynomial expected running time for the entire compiler.

### The terminal programs and word tests of the compiler

The two compiler statements have different terminal programs. Under the hypotheses of `Compile.compile_fixed_error` the correctness result for a fixed selection of programs (`Compile.compile_fixed_error`, part of `Compile.compiler_theorem`) uses the zero target. In an actual sampled run the all-zero coin string selects the program for $X_P$ (`Compile.one_run`, `Layout.block_closeS`), giving the bound $(c/2)2^{-P}$ for the residual contribution when $P\ge1$. Neither compiler statement needs the sharper half-residual estimate. The compiler’s word tests likewise have completeness radius $3a_{j+1}/4$, and their trace-power instance uses $p\ge2n$; the text uses a radius of at most $7a_{j+1}/10$ with $p\ge n$. The acceptance proof applies to both choices, as detailed below.

### Routing at one bank

Lean proves Lemma 9.3 by routing one bit plane at a time. For part (a), given $30Rh\le4^k$ and $h\le2^k$, `Bank.exists_router` gives the router. Its action is described by `Bank.Router.actsAs_route` and `Bank.Router.routeFn_bank_of_set`. The forward and reverse gate counts are `Bank.Router.cost_route` and `Bank.Router.cost_route_reverse`, and the wire count is `Bank.card_RtW`. Part (b) is `Bank.exists_router_scatter`; for $0<\delta<1$, $R\ge1$ and $h\le R^{1-\delta}$ its router satisfies Hall’s condition for every set of at most $h$ bank positions, so by `Bank.Router.asg_of_hall` it serves every list of $h$ distinct positions. For $h\ge1$ the proof takes the same $k=\lceil\log_4(30Rh)\rceil$ and constant as the text, and for $h=0$ it takes $k=0$. In Lean the tower applies part (a) directly at each bank level, where $2^k(k+1)\le R$; the proof of Lemma 9.4 applies part (b), with $\delta=\theta/2$. Lean also proves the two-colour decomposition using Hall’s theorem, cited in the manuscript, on the degree-two multigraph (`Graded.Bank.decomp`). The tower instead computes the colouring by matching and uses the resulting switch settings (`Graded.Bank.setD_spec`). The proof of the upper bound uses no hypothesis asserting the existence of the graded compiler. It does not certify a lower bound or practical gate counts.

## From program samples to accurate circuits

### The sampler of Section 5

Section 5 is formalised with the sampler itself. Lean defines the finite law of the program samples, pilots included, with the weights (13) as its definition (`Graded.gw`, `Graded.pilLaw`). It proves that the coin rule of Section 5.1 has this law. At one node, for an arbitrary kernel of trials, the following hold.

- The index of the first heads among $Q_j$ fair coins ($Q_j$ if there is none) has the weights (13) (`Graded.E_coins_firstOne`).

- Let the trials be continued regardless of the coins and independently of them, as in the proof of (15). Then the kept index, the pilots before it and the kept trial have the law of the pilot data followed by a fresh trial at the resulting correction (`Graded.E_runLaw_keptOf`, `Graded.E_runLaw_pil`).

- The virtual birth of the coin process has mean zero (`Graded.EM_vterm_coins`).

The program law at every node above the leaves is this law with the node’s kernel of trials (`Sec5.E_law_succ_coins`).

Under the hypotheses of the cited declarations Lean proves:

- the cancellation (15) for an arbitrary kernel of trials (`Graded.EM_vterm`);

- Proposition 5.1 with the probability bound (21) (`Sec5.centred_tree`, `Sec5.root_fail_strong`);

- the expected number of trials for every work profile and, for every nonnegative work profile, the worst-case number (`Sec5.E_cost_le`, `Sec5.cost_le`);

- the bound on retries, for the loop stopped after at most $m$ runs and every $m$, for any test that accepts every run with $\left\lVert C-cX\right\rVert\le7c/40$ (`Sec5.retry_test`).

Lean proves the proposition, (21) and the bound on retries under the hypotheses collected in `Sec5.Hyp`:

- the inputs from Sections 2, 3, 4;

- the two properties of the clipping rule stated in the remarks after the proposition (`Sec5.Hyp.clip_le`, `Sec5.Hyp.clip_eq`);

- conditions on the parameters and the dimensions.

These hypotheses hold for the schedule of the next sentence at all large $n$ and every admissible word choice (`Sec4.hypW_eventually`). For the schedule with prefix start $u_0=e_0\ln2$, $e_0\ge179$, and $c=2\sin(\pi/(2\cdot3^k))$ with $k\ge12$ and $600(e_0+41)c\le1$, all large $n$, every contraction $X$ and every admissible word choice (`Sec4.Sched.WordsOK`), `Sec4.compiled_block_sampler` gives a success probability of at least $1-e^{-n^2}$ of one run and the factor $4n$ in the expected number of trials. On every outcome, `Sec4.cost_sched_le` gives at most $(3n^2+1)^{k+2}(d/z_j)^2$ trials at depth $j$, where $k$ is the number of extension levels in Section 12; the asymptotic form $d^{2+o(1)}$ is on paper.

### The root test, the family and the interface

At the constants of the development, for all large $n$, every admissible choice of basis words and every contraction $X$, Lean also proves the following.

- The root test is a test of the clean block of the circuit for *every* sample (`Prog.sampProg_block`).

- The forward and actual-adjoint modes of Lemma 11.3 hold for the programs of arbitrary samples with admissible words (`Root.sampFamily_of_counts` with the tower counts `Count.towerCounts`, for $m$ a power of two).

- The forward and actual-adjoint modes hold for the programs of arbitrary samples with admissible words, for every finite $m\ge1$, with the family padded to $2^{\lceil\log m\rceil}\le2m$ labels (in place of the $R^2<4m$ labels of the proof), one of the given programs repeated at unused labels as in the proof and label $i$ selecting target $i$, with $T,W\le C\,d\sqrt m$ for a constant $C$ (`Count.sampFamily_card`; the same padding for any interface of the kind described below is `FixedAccuracyCompiler.family_card`, which uses no published input).

With the same padding, for all large $n$, every finite $m\ge1$ and any $m$ contraction targets, Lean also proves Lemma 11.3 with the program at each label applied forward, as its actual adjoint or not at all, as chosen by the label, with one number of temporary wires for every such choice and $T,W\le C\,d\sqrt m$:

- for the programs of arbitrary samples with admissible words, at any clip thresholds and whenever the schedule has the properties that Lean checks (`Count.sampFamily_modes_card`);

- for the concrete programs (`Count.concFamily_modes_card`).

The coherently enabled mode, with the enable on one further wire beside the $\lceil\log m\rceil$ padded label wires and the direction chosen by those wires, has the same bound (`Count.sampFamily_enabled_card`, `Count.concFamily_enabled_card`). The two forms for the concrete programs also use Tropp’s inequality. These statements are in `Root/FamilyModes.lean` and are not used by `Graded.Count.graded_uniform`. The interface described below keeps the forward and actual-adjoint modes. In the proof of Lemma 11.3, Lean loads each instruction bit that depends on the column index $j$ of the external label by a split load (`Circ.sload`). The column index has one-hot indicators of its own but is never decoded jointly with $i$ and $y$. For every value $c$ of $j$, the split load writes the corresponding bit of $\bigoplus_{a,b}g_{a,b}f(a,c,b;h)$ into one clean scratch wire by CNOTs, XORs its conjunction with the one-hot indicator of $j=c$ into the instruction register by one Toffoli gate, and erases the candidate, so one Toffoli gate per value of $j$ and per bit (`Circ.cost_sload`). The corrections at the large leaf are loaded instead by a load bilinear in the one-hot indicators of $j$ and of the remaining, decoded part of the label, which are computed once per invocation and fed to the calls; this load also reads the wire of the adjoint mode, with three Toffoli gates per value of $j$ and per bit, one of them controlled by the indicator of $j=c$ and two by the mode wire and a scratch wire (`Circ.bload`, `cost_bload`). These loads replace the $R$ candidate words and the binary swap tree controlled by $j$; the bound (64) is the same. The programs of samples that pass the root test, with admissible words, form an interface with the accuracy and work clauses of Proposition 11.1 and the forward and actual-adjoint modes of Lemma 11.3 (`Count.selInterface`); (62) and (63) are not fields of that interface. These last statements do not use [Tropp’s matrix Hoeffding inequality](../GradedSynthesis/Prob/Tropp.lean); they use the other three published inputs.

### The second route

For unitary targets with $N\ge2$ and $0<\epsilon\le1/2$, from the interface `Count.selInterface` Lean derives the statement of `Graded.Count.graded_uniform` (Theorem 1.1 with each Toffoli counted as one non-Clifford unit) a second time, for an arbitrary choice of the clipping thresholds and, for each contraction, of basis words and of one sample (`Count.graded_uniform_selector`). In this derivation the witness is built from the programs so selected and, like the statements above, Tropp’s inequality is not used. The constant $C$ that its proof produces may depend on the selection. The premise that, for some $q_1$ and every contraction on at least $q_1$ qubits, the selected words are admissible and the selected samples pass the root test belongs to this route only. `Graded.Count.graded_uniform` has no premise and uses all four published inputs, and the second route is not Theorem 1.2.

Of the counts of Proposition 11.1, Lean proves (62) and the split-label clause for the tower, but not the record display (63); see [Packing, addresses and the resource recurrence](#packing-addresses-and-the-resource-recurrence).

For unitary $U$ and $V$, $J^\dagger J=I$ and $\left\lVert F-U/2\right\rVert\le\delta\le1$, Lean proves the bound $\left\lVert AJ-JU\right\rVert\le8\delta$ of Lemma 11.6 (`Graded.ampWord_close`) through the Gram matrix of $AJ-JU$ and the block identity $J^\dagger AJ=3F-4FF^\dagger F$ (`Graded.ampWord_block`), not through (66). Lean also proves (66) itself, for unitary $V$ and $J^\dagger J=I$ (`Graded.ampWord_mul_emb`).

The root and clipping tests of Section 12 are formalised as follows. Lean proves (67) (`Graded.norm_pow_le_tpow`, `Graded.tpow_le`).

## Clipping, admissibility and basis words

### The clipping rule

Proposition 5.1 is proved for an arbitrary clipping rule with the two properties stated in the remarks after it (`Sec5.Hyp.clip_le`, `Sec5.Hyp.clip_eq`). The schedule uses the rule $\widetilde h$ of Section 12 (`Graded.tpClip`, `Sec4.Sched.data_clp_eq`). Every real threshold is allowed, being moved into the admissible interval if it lies outside.

### The root test

For the root, Lean’s result has the following scope:

- at the constants of the development (one start $u_0=e_0\ln2$ and one $k$ with $e_0\ge179$, $k\ge12$ and $600(e_0+41)c\le1$ for $c=2\sin(\pi/(2\cdot3^k))$);

- for all large $q$ (with $d=2^q$ and $n=q+1$) at which the schedule satisfies its conditions (`Sec4.Sched.OK`);

- for every choice of the clip thresholds;

- for every choice of basis words that gives admissible children (`Sec4.Sched.WordsOK`);

- for every contraction $X$.

With this scope, Lean proves both implications for every decidable test that accepts only matrices of norm at most $c/4$ and accepts every matrix of norm at most $7c/40$ (`Graded.GapTest`, `Prog.sampProg_roottest`):

- the clean block of the circuit of an accepted sample is within $c/4$ of $cX$;

- a sample is rejected with probability at most $e^{-n^2}$;

- the bounds on the retries hold for the loop stopped after at most $m$ runs, for every $m$.

Under the hypotheses of the cited declarations the comparison (68) with a threshold in the admissible interval is such a test (`Graded.gapTest_tpow`, `Prog.sampProg_tptest`).

### Constants of the schedule

Lean fixes $K_1=108$, $\beta=1/256$, $C_5=40$ and $C_7=41$, in place of the choice $C_7>C_5+2$, $C_7\beta\le1/8$ in the proof of Proposition 5.1. Here $C_7\beta=41/256$, and under the hypotheses of the cited declarations for $t_0\le\beta/10$ the root budget is $5\delta_0+C_7\beta c\le83c/512\le7c/40$ (`Sec4.Sched.hyp_root_budget`).

Lean takes $K_a=4C=8\cdot10^6$, with its constant $C=2\cdot10^6$ in Lemma 3.1, an instance of $K_a\ge\max\{2,4C\}$ of Section 4, and $\sigma_{\rm base}=2^{40}>4K_a$. For a schedule with `Sec4.Sched.OK` and $c>0$ it proves:

- $a_{j+1}r_{j+1}\le(4K_a/\sigma_{\rm base})a_jr_j$ for $j+1<L$ (`Sec4.Sched.amp_rr_succ_le`);

- the strict decrease of $a_jr_j$ over $0\le j<L$ (`Sec4.Sched.amp_rr_strictAntiOn`; the non-strict form is `Sec4.Sched.amp_rr_antitoneOn`).

For any reals $K\ge0$ and $\sigma_{\rm base}>0$ and real sequences with $a_{j+1}=(K/\sigma_j)a_j$, $\sigma_j\ge\sigma_{\rm base}$, $r_{j+1}\le4r_j$, $a_j\ge0$ and $r_{j+1}\ge0$ at a level $j$, Lean proves $a_{j+1}r_{j+1}\le(4K/\sigma_{\rm base})a_jr_j$ (`Sec4.rec_rr_succ_le`); if $4K<\sigma_{\rm base}$, $a_j>0$ and $r_j>0$ for $j<L$ and the first three conditions hold for $j+1<L$, it proves that $a_jr_j$ strictly decreases over $0\le j<L$ (`Sec4.rec_rr_strictAntiOn`).

### The basis-word tests

For the basis-word tests Lean uses a single family `Sec4.Sched.WordTestsAt`: at radius fraction $\rho$, acceptance implies the child operator bound $a_{j+1}$, and the operator test must accept every child of norm at most $\rho a_{j+1}$. The Frobenius test is the same for both choices of $\rho$. For a schedule satisfying `Sec4.Sched.OK`, $c>0$ and $t_0\le\beta/10$, a pair satisfying (3) at a candidate within $2\delta_j$ of an admissible target gives children with $\left\lVert T_{ik}\right\rVert\le7a_{j+1}/10$ (`Sec4.Sched.child_bounds_of_flat_sharp`). The pair therefore passes both tests for every $\rho\ge7/10$ (`Sec4.Sched.accepts_of_flat`). For $\rho=7/10$ as in Section 12, a power of two $p\ge n$ suffices for the trace-power window (`Sec4.Sched.op_window_dyadic`, `Sec4.Sched.tpWordTestsSharp`). For $\rho=3/4$ as in the compiler, Lean uses a power of two $p\ge2n$ (`Sec4.Sched.op_window`, `Sec4.Sched.tpWordTests`). In both cases the comparisons may use dyadic thresholds lying in the relevant windows (`Sec4.Sched.exactTests`).

### Child targets

In the results below on child targets, $0\le j<L$ is an internal level ($k=L-1-j<L$ in Lean), and the basis words act on $\max\{2,\log z_j\}$ qubits and have length at most `Sec4.Sched.nbW` at $n$ (`Sec4.Sched.BW`); Lean reads (3) for them through a fixed but arbitrary bijection between their $2^{\max\{2,\log z_j\}}$ basis states and the parent index of size $z_j=D_jz_{j+1}$, so each result for basis words satisfying (3) also takes the cardinality identity $2^{\max\{2,\log z_j\}}=z_j$, that is $z_j\ge4$, as a premise; the two results for the canonical words derive it for every $j<L$ from `Sec4.Sched.OK` (`Sec4.Sched.card_qk`).

For $c>0$ and every candidate $A'$ with $\left\lVert A'-A\right\rVert\le4\delta_j$, where $\left\lVert A\right\rVert\le a_j$ and $\tau_{z_j}(A)\le\mu_j\lambda_j$, and basis words satisfying (3) at $A'$, Lean proves the envelopes of Section 4 as stated there: the child targets (6) satisfy (7) (`Sec4.Sched.fnorm_ctgtP_le_of_flat_wide`), and, if $4\delta_j\le a_j$, also $\left\lVert T_{ik}\right\rVert\le4Ca_j/\sigma_j=a_{j+1}$ at $K_a=4C$, so the children are admissible (`Sec4.Sched.child_bounds_of_flat_wide`, `Sec4.Sched.pairOK_of_flat_wide`).

The operator step is proved for any parent bound. For basis words satisfying (3) at any $A'$, the following hold:

- every child target has $\left\lVert T_{ik}\right\rVert\le2C\left\lVert A'\right\rVert/\sigma_j$ (`Sec4.Sched.norm_ctgtP_le_of_flat`);

- hence, for every $a$ with $\left\lVert A\right\rVert\le a$ and $\left\lVert A'-A\right\rVert\le a$, $\left\lVert T_{ik}\right\rVert\le4Ca/\sigma_j$ (`Sec4.Sched.norm_ctgtP_le_of_flat_of_le`) and $\left\lVert T_{ik}\right\rVert\le a'$ for every $K\ge4C$ and every $a'\ge Ka/\sigma_j$ (`Sec4.Sched.norm_ctgtP_le_of_flat_of_Ka_le`), the step $a_{j+1}=K_aa_j/\sigma_j$ of (4) for any $K_a\ge4C$;

- and, for every $a$ with $\left\lVert A\right\rVert\le a$ and $4\delta_j\le a$, every candidate with $\left\lVert A'-A\right\rVert\le4\delta_j$ and every $a'\ge4Ca/\sigma_j$, the chain $\left\lVert T_{ik}\right\rVert\le4Ca/\sigma_j\le a'$ holds (`Sec4.Sched.norm_ctgtP_le_four_C`).

For a schedule with `Sec4.Sched.OK` and $c>0$ Lean proves $m\delta_j\le a_j$ for $j<L$ for every real $m$ with $mt_0\le1$, from $t_j\le t_0$ and $\lambda_j\le a_j$ (`Sec4.Sched.mul_del_le_amp_of_le`); at $j=0$, where $\delta_0=t_0a_0$, this condition is also necessary. So the following hold:

- $t_0\le1/5$ gives $5\delta_j\le a_j$ for $j<L$ (`Sec4.Sched.five_mul_del_le_amp_of_le`; for $t_0\le\beta/10$, `Sec4.Sched.five_mul_del_le_amp`);

- $t_0\le1/4$ gives admissible children for basis words satisfying (3) at every candidate within $4\delta_j$ of an admissible target (`Sec4.Sched.pairOK_of_flat_wide_of_OK_of_le`; for the canonical words, given the conclusion of Lemma 3.1 at $n$, `Sec4.Sched.pairOK_wc0_wide_of_le`; for $t_0\le\beta/10$, `Sec4.Sched.pairOK_of_flat_wide_of_OK` and `Sec4.Sched.pairOK_wc0_wide`), including the candidates not used in the final program.

Lean’s proof of Theorem 1.1 uses these bounds on the range $2\delta_j$ of the corrections (`Sec4.Sched.WordsOK`).

### The explicit schedule

The schedule of the Lean development is the explicit one of Section 12: Lemma 9.5 is proved for every $k\ge33$ and every ratio $t\in[8/3,11/4]$ satisfying (51) (`Sec4.dimension_fit_window`), and the schedule takes the count $k$ and the ratio $t$ described there (`Sec4.kFit`, `Sec4.tFit`, `Sec4.dimension_fit_canon`).

For Theorem 1.2, Lean certifies the returned circuit and bounds the expected cost of its stages. The proof of the expected running time of the entire compiler remains on paper.

Of the remark after Theorem 1.2 in the introduction (rounding each real coordinate of $U$ to within $\rho_0/(2N)$), Lean proves the dyadic form and the norm implication. For $N$-by-$N$ complex $U$ whose entries have modulus at most $1$ (every $U\in U(N)$) and $\rho>0$, with $b=\lceil\log N\rceil+\lceil\log\lceil1/\rho\rceil\rceil$, there is an $M$ whose real coordinates are $k/2^b$ with integers $|k|\le2^b$, each within $\rho/(2N)$ of that of $U$, with $\|M-U\|\le\rho$ (`Exact.exists_dyadic_input`; Lean’s witness rounds each real coordinate of $U$ to the nearest multiple of $2^{-b}$). So $b=\mathcal{O}(\log N)$ at fixed $\rho$. For $N$-by-$N$ complex $M$, $U$ and $\rho\ge0$, if every real coordinate of $M-U$ is at most $\rho/(2N)$ in absolute value then $\|M-U\|\le\rho$ (`Exact.norm_sub_le_of_coords`).

Under the exact representation and input hypotheses of the cited declarations Lean tracks the approximate input through the construction: `Compile.X0_exact` gives the first root over $\mathcal R$, and `Compile.stage_sizes` and `Compile.compiler_stages_exact` bound the sizes of subsequent targets and blocks. For every returned outcome the circuit has $T,W\le C_{\epsilon_0}N$ and its full-output channel is within $\epsilon_0$ of the ideal clean output for every unitary within $\rho_0$ of the same input matrix (`Compile.compiler_theorem`, `Compile.one_run_graphs`).

## Constructing and testing the classical data

### The explicit cost model

Under the hypotheses of `Exact.expected_bits`, for an explicit cost model of the ring operations, Lean also bounds the expected cost of at most $m$ root attempts stopped at the first accepted one, each trial of the program sampler being charged its entry of a bit profile (`Exact.expected_bits`). The bound holds for the same prefix start $e_0$ and amplitude $c$ as for `Sec4.compiled_block_sampler`, all large $n$, every root target $cX$ with $X$ a contraction, all size parameters of the profile, every cap $m$ and every decidable root test with the gap $[7c/40,c/4]$ (`Graded.GapTest`). The profile `Exact.bitProfile` charges a trial at a node of height at least one its arithmetic and twice the cost of one word proposal, and a leaf its bisection and a bound for the expected cost of its digits. For all public data, word tests, finite sets of keys and values of the two root-size parameters of the profile (which the statement does not tie to the root target), this expected cost is at most $8n(n+1)4^n$ times the bound `Exact.BitsMax` of every entry of the profile at the heights of the tree (`Exact.bitProfile_le`). This is a charge for the work: it allows two word proposals per trial at an internal node, whereas a new key needs fewer than two in expectation and a stored key needs no new proposal. The lazy-stage analysis below also charges access to the key table. For matrices over $\mathcal R$ the trace-power and squared Frobenius tests with dyadic thresholds reduce to exact integer comparisons (`Exact.tpow_le_dyadic_iff`, `Exact.fnormSq_le_dyadic_iff`). These facts do not give the cost of generating the public data or a time bound for the whole compiler.

### Word proposals

Under the hypotheses of `Sec3.two_sided_balancing_prob` the balancing lemma proves existence of admissible words and gives a joint failure bound for two sampled words (`Sec3.two_sided_balancing_prob`). For every finite number $m$ of proposals and $p_v>0$, Lean proves that the first passing pair is the $(i+1)$-th draw, $i<m$, and equals a given pair with probability $(1-p_v)^ip_v$ times the weight of that pair under the finite accepted-pair law (`Graded.P_firstAcc_cond`; under the premises of the next sentence, `Sec4.Sched.proposals_key_exact`). For a schedule with `Sec4.Sched.OK` and $c>0$, at a candidate within $2\delta_j$ of an admissible target, for large $n$ and $t_0\le\beta/10$, Lean proves the bound $p_v\ge1-C_{\rm bal}z_j^3d^{-9}>1/2$ of Section 12, with the constant of Lemma 3.1 made explicit as $C_{\rm bal}=1/16$ (`Sec3.two_sided_balancing_prob_d`, `Sec4.Sched.pAcc_ge`). Both proofs pass through Lean’s failure bound $32z^3e^{-10n}$ of `Sec3.two_sided_balancing_prob`, which gives $p_v\ge1-32z_j^3e^{-10n}$ (`Sec4.Sched.pAcc_ge_exp`). The value $1/16$ comes from this route, in which each individual test fails with probability at most $8e^{-10n}$ in place of the $d^{-9}$ of the proof of Lemma 3.1. Under the same premises Lean proves the following.

- The draw number $D_v$ has $\mathbb P(D_v=i+1)=(1-p_v)^ip_v$, the same among every number $m>i$ of proposals, and the mean $\sum_{m\ge1}m\,\mathbb P(D_v=m)=1/p_v<2$ of Section 12 (`Graded.hasSum_draws`, `Sec4.Sched.proposals_key_mean`).

- The expected number of proposals among at most $m$, stopped at the first passing one, is $(1-(1-p_v)^m)/p_v$, which tends to $1/p_v$ as $m\to\infty$ (`Graded.E_attempts_eq`, `Graded.tendsto_E_attempts`, `Sec4.Sched.proposals_key_exact`).

### The table of accepted pairs

The conditioning on the whole table of accepted pairs in Section 12 is formalised for every finite set $K$ of keys $v=(j,A')$. Lean defines:

- the law of a table with independent entries at the keys of $K$, the entry at $v$ drawn from the accepted-pair law $\nu_j(\,\cdot\mid E_v)$, or from $\nu_j$ itself if $p_v=0$ (`Sec4.Sched.tabLaw`);

- the word choice of a table (`Sec4.Sched.tabWC`), which at a key of $K$ uses the table’s pair if that pair passes the two tests and otherwise, and at every other key, uses the canonical words, that is, words with the conclusion of Lemma 3.1 for the candidate chosen by existence, and the empty words if there are none (`Sec4.Sched.wc0`);

- the law of one root attempt that draws the table first, independently of the pilot and rounding coins, and then the program sample with the words of the table (`Sec4.Sched.rootLaw`).

If the canonical words are admissible, so are the words of every table (`Sec4.Sched.wordsOK_tab`). On the support of the table law the table’s pair is used at every key of $K$ with $p_v>0$ (`Sec4.Sched.tabWC_eq`). Proposition 5.1 is applied to each fixed table and averaged (`Sec4.Sched.rootLaw_test`): for the schedule with $u_0\ge179\ln2$, and $c=2\sin(\pi/(2\cdot3^k))$ with $k\ge12$ and $600(u_0/\ln2+41)c\le1$, Lean proves, for all large $n$, every finite $K$, all public data and word tests (`Sec4.Sched.WordTests`), every contraction $X$ and every decidable root test with the gap $[7c/40,c/4]$ (`Graded.GapTest`), the following (`Sec4.root_words`):

- for every table and sample an accepted attempt has $\left\lVert C-cX\right\rVert\le c/4$ and an attempt with $\left\lVert C-cX\right\rVert\le7c/40$ is accepted;

- one attempt is rejected with probability at most $e^{-n^2}$;

- the bounds on the retries hold for the loop stopped after at most $m$ attempts, for every $m$.

For the constants of the development (one such $u_0$ and $k$), all large $q$ (with $d=2^q$ and $n=q+1$) at which the schedule satisfies its conditions (`Sec4.Sched.OK`), every choice of the clip thresholds, every finite $K$, all word tests, every contraction $X$ and every such root test, the same holds at the circuit level (`Prog.tabProg_roottest`): the clean block of the circuit of an accepted attempt is within $c/4$ of $cX$ for every table and sample, and the retry bounds hold for every cap $m$. These two statements use all four published inputs. The same law can be sampled by storing each basis-word pair only on the first request for its key. The reader makes one query at each internal trial. The set of keys the reader can ask is finite. For any finite table containing these keys, the lazy procedure has the same law for the sample, its actual block and the number of queries (`Sec5.WData.evalE_lawR`, `Sec4.Sched.lz_eq_root`). For an admissible root target whose entries have exact representations of a given exponent and width, as in the compiler, the keys actually asked admit distinct bit strings of at most the charged length (`Compile.lz_keys_keyLen`). A run therefore needs a trie lookup for each request, and a draw and an insertion only for a new key. The formal cost covers this in expectation: it charges a lookup and an insertion for every request and, for every internal trial, two proposals with their tests, which bounds the expected number. For input exponent $e_M$ and width $w_M$, the expected cost of the stages with these charges is polynomial in $N+e_M+w_M$ at fixed $\epsilon_0$ (`Compile.lazy_cost_poly`, `Compile.las_vegas_lazy`).

### Exact arithmetic and the walk step

The exact ring arithmetic, its bit profile and the leaf rounding generated from fair bits are formalised by `Exact.blocks_exact`, `Exact.bitProfile_le` and `Exact.lazy_law`. For one choice of a walk step of Section 12 (an adjacent pair or a letter) from a list of length $L\ge1$, Lean reads $k=\lceil\log L\rceil$ fair bits, least significant first, as an index and accepts the draw if the index is below $L$ (`Exact.bitsIndex`, `Exact.walkAcc`). For every $L$ a draw is accepted with probability $p=L/2^k$ (`Exact.walkAcc_prob`).

The selector `Exact.walkStep` returns the entry of a singleton without a draw and otherwise repeats independent draws, at most $m$ of them for a cap $m$, until the first accepted one. For $L\ge2$ it is this rejection loop (`Exact.walkStep_eq_loop`). For a singleton it makes no draw and uses no fair bits on every outcome and for every cap, hence also in expectation (`Exact.walkStep_one`, `Exact.walkStep_E_draws_one`, `Exact.walkStep_E_bits_one`). For $L\ge1$ and every cap $m$ its expected number of draws is $0$ for a singleton and $(1-(1-p)^m)/p$ otherwise, below $2$ in both cases (`Exact.walkStep_E_draws_eq`, `Exact.walkStep_E_draws_lt_two`). For $L\ge1$ and without a cap, the mean number of draws until it returns an index is $0$ for a singleton and $2^k/L<2$ otherwise (`Exact.walkStep_hasSum_draws`, `Exact.walkStep_mean_lt_two`), and the mean number of fair bits is $0$ and $k2^k/L$ respectively (`Exact.walkStep_hasSum_bits`). For $L\ge2$ and every cap it uses fewer than $2k$ fair bits in expectation (`Exact.walkStep_E_bits_lt`). A returned index is below $L$ for every $L$, cap and outcome (`Exact.walkStep_index_lt`). For $L\ge1$ and every cap an index is returned with probability $1$ for a singleton and $1-(1-p)^m$ otherwise (`Exact.walkStep_P_isSome`). For $L\ge1$, every cap and every $i<L$ the index $i$ is returned with $1/L$ times this probability (`Exact.walkStep_index_law`), so a returned index is uniform on the list. For the rejection loop alone, which for a singleton and a cap $m\ge1$ makes one draw of no fair bits, Lean proves:

- for $L\ge1$, the expected number $(1-(1-p)^m)/p<2$ of draws among at most $m$ for every cap $m$ (`Exact.walkDraw_E_draws_eq`, `Exact.walkDraw_E_draws_lt_two`) and the mean $2^k/L<2$ of the number of the first accepted draw (`Exact.walkDraw_hasSum_draws`, `Exact.walkDraw_mean_lt_two`);

- for every $L$ and every cap, that the expected number of fair bits is $k$ times the expected number of draws (`Exact.walkDraw_E_bits_eq`), hence below $2k$ for $L\ge2$ and $0$ for $L=1$ (`Exact.walkDraw_E_bits_lt`, `Exact.walkDraw_E_bits_one`);

- for $L\ge1$, that conditioned on acceptance each string of fair bits with index below $L$ has weight $1/L$ and the index is $i$ with probability $1/L$ for every $i<L$ (`Exact.walkAcc_condLaw_w`, `Exact.walkAcc_condLaw_index`);

- for $L\ge1$, $j<m$ and $i<L$, that the first accepted draw among at most $m$ is the $(j+1)$-th and has index $i$ with probability $(1-p)^jp/L$ (`Exact.walkDraw_firstAcc_index`).

These are costs for sampling a single index; the arithmetic charge for a word proposal is a separate part of `Exact.bitProfile`.

### Public exponents and widths

For a schedule with `Sec4.Sched.OK`, $0<c\le1$ and every admissible word choice (`Sec4.Sched.WordsOK`), Lean proves the recursion $\mathsf b_j\le3s_j(\mathsf b_{j+1}+3n+4)+\operatorname{poly}(n)$ (`Exact.Wb_step_sharp`). Under the same hypotheses, unrolling the weaker step $\mathsf b_j\le3s_j(\mathsf b_{j+1}+\operatorname{poly}(n))$ (`Exact.Wb_step`, `Exact.Wb_unroll`), Lean bounds the public exponents and widths of the blocks by $(m+2+L\,\operatorname{poly}(n))\prod_j3s_j$ for the leaf grid $g=2^{-m}$, and those of the local remainders and of the corrections by three times this bound plus one and plus two respectively (`Exact.blocks_exact_sharp`, `Exact.Wb_le_BndS`). For the schedule of Section 4 with $u_0\ge179\ln2$ and all large $n$, Lean proves $(\prod_j3s_j)^2\le d\,n^{442}$ (`Exact.Gs_sq_sched`). With $m=\mathcal{O}(\log n)$ at fixed $c$ (below; so $\mathsf b_L=\mathcal{O}(\log n)$, `Exact.leaf_sizes_sched`) this is the bound $\mathsf b_0\le\operatorname{poly}(n)\prod_j3s_j=\sqrt d\,\operatorname{poly}(n)$ of Section 12, with a polynomial in $n$ and $M$ whenever $2^{-M}\le c$ (`Exact.BndS_sched_le`). For an admissible root target over $\mathcal R$ of exponent $e_{\rm root}$ and width $w_{\rm root}$ Lean bounds the public target exponents by $e_{\rm root}$ and the public target widths by $e_{\rm root}+w_{\rm root}$, each plus at most four times the block bound plus $\operatorname{poly}(n)$ (`Exact.targets_exact_sharp`, `Exact.targets_le_abs`), as in Section 12.

### The banks and the routing graph

Lean proves:

- that the banks exist under the hypotheses of Lemma 9.1 (`Bank.exists_bank_sharp`);

- that the banks exist, with $Q$ and $\Lambda$ as there and $R\le(1+C/\Lambda)Q$ for a $C$ depending only on $c$, for every $c>0$ and all $M,h\ge1$ with $\Lambda$ above a threshold depending only on $c$ and $c\Lambda\le\ln(M/h)$ (`Bank.exists_bank`);

- that for $B\ge1$ intermediate positions and $30Rh\le B^2$ a routing graph exists in which every set of at most $h$ bank positions has at least as many neighbours (`Bank.exists_hallGraph`);

- that such a graph has an assignment for every list of $h$ distinct bank positions with $h$ distinct source positions (`Bank.exists_assign`).

Lean also proves the failure bound of the proof of Lemma 9.3, in counting form: for all natural numbers $R$, $B$ and $l$, $\binom{R}{l}\binom{B}{l}\,l^{3l}\le(e^2RBl)^l$, with no premise (`Bank.term_le_exp_two_mul`), and $\binom{R}{l}\binom{B}{l}\,l^{3l}\le[e^2/30]^lB^{3l}$ when $30Rl\le B^2$ (`Bank.term_le_exp_two`). For $B\ge1$, division by $B^{3l}$ gives that proof’s bounds: the $l$-th term $\binom{R}{l}\binom{B}{l}(l/B)^{3l}$ is at most $[e^2Rl/B^2]^l$, and at most $[e^2/30]^l$ when $30Rl\le B^2$. The sum of the terms $[e^2/30]^l$ from $l=2$ to $h$, for every $h$, and the whole series from $l=2$ are below $0.09$ (`Bank.sum_exp_two_div_lt`, `Bank.hasSum_exp_two_div_lt`). So for any number $B\ge1$ of intermediate positions and all $R$ and $h$ with $30Rh\le B^2$ (without $B=2^k$ or $h\le B$), fewer than $0.09\,B^{3R}$ of the $B^{3R}$ choices of three neighbours for each of the $R$ bank positions, repetitions allowed, have a set of at most $h$ bank positions with fewer neighbours than elements (`Bank.card_not_hallTo_lt`). Hence a uniformly drawn graph gives every such set at least as many neighbours, and so with `Bank.exists_assign` assignments for all lists of $h$ distinct bank positions, each with $h$ distinct source positions, at once, with probability above $0.9$ (`Bank.unif_hallTo_gt`). Under the same premises, drawing independent uniform graphs until the first such graph takes at most two draws in expectation (`Bank.hasSum_hallDraws_le_two`), and so does drawing until the first graph that passes any decidable test passed by every such graph (`Bank.hasSum_draws_le_two_of_hallTo`), in particular the test of Section 12: an assignment, in the form of `Bank.exists_assign`, for every list of a finite family of lists of $h$ distinct bank positions, each with $h$ distinct source positions (`Bank.hasSum_assignDraws_le_two`).

### Checks, description and restart analysis

Under the hypotheses of the cited declarations, for a drawn graph the compiler checks the actual lists by bipartite matching and uses the links returned by the checker (`Bank.BatchW.checkBank_spec`). The expected cost of the checks in one run is $\mathcal{O}(N^7)$ in the formal cost model (`Compile.run_checks`). For the accepted data Lean constructs a description of size $\mathcal{O}_{\epsilon_0}(N^4)$ that decodes to the certified circuit (`Compile.emitRun_circ`, `Compile.one_run_graphs`). This description shares instructions between measurement records. The run theorems hold for any word tests and any root test with the stated gaps. On every returned outcome the root test accepts each of the $P+1$ programs, and the word tests accept every pair of basis words that these programs use (`Compile.las_vegas_lazy_tested`). Hence the words are admissible and each block is within $c/4$ of its target (`Compile.LzOut`). For the routing graphs, passing the checker is itself a premise (`Compile.lazy_public_circuit`). Exact comparisons of the form used in Section 12 are instances: `Sec4.Sched.exactTests` for the words, at the radius $3a_{j+1}/4$ and with $p\ge2n$ as described above, and `Graded.gapTest_tpow` for the root test, each with any threshold in its window, in particular a dyadic one. For the eager stages, the graph draws, checks and output are included in one restart analysis (`Compile.las_vegas`); the corresponding lazy result (`Compile.las_vegas_lazy`) covers the stages. With the chosen cap, one run fails with probability at most $1/2$, so the probability of no return after $r$ independent runs is at most $2^{-r}$. Neither result bounds the expected bit cost of the entire compiler in Theorem 1.2: the public setup is not fully costed, the bound on the description size does not charge all arithmetic for producing its symbols, and the lazy-stage and full-output costs are not combined in a single run law.

The remainder of this guide compares the proofs in the manuscript and in Lean at intermediate steps.

## Analysis of the recursive construction

### Lemma 2.1

Lean proves Lemma 2.1 as stated, for $(h+1)\lVert B\rVert<1$ and every labelling and with the same constant (`Sec2.norm_Fmap_sub_le`), by recursion on the highest colour bit (`Sec2.ML_norm`). In degree $p$, the words whose top bits all agree form an affine restriction as in the manuscript proof and are bounded by the same character average (`Sec2.pinch`); a switch of the top bit fixes the highest differing bit at one adjacency, and from $k$ to $k+1$ colour bits $(k+1)^{p-1}+(p-1)(k+1)^{p-2}\le(k+2)^{p-1}$ counts the patterns. The even degrees are removed by conjugating with the grade sign, which maps $H(B)$ to $-H(B)$ (`Sec2.odd_blk01`).

### Lemma 3.1

Under the hypotheses of the cited declarations Lean proves the statement of Lemma 3.1 (`Sec3.two_sided_balancing`, `Sec3.two_sided_balancing_prob_d`) by a route that differs in the following steps. In the subspace test it applies Markov’s inequality to $\|(PVTV^\dagger P)^{2^l}\|_{\rm F}^2$, where $16n\le2^{l+1}\le32n$, in place of $\operatorname{Tr}(PVTV^\dagger P)^k$. For both tests it transfers the moments through the relative-design form of [the local random-circuit design theorem](../GradedSynthesis/Haar/Axioms.lean) in place of the diamond-norm bound on the twirl, and it bounds the failure probability of each test by at most $8e^{-10n}$ in place of $d^{-10}$ and $d^{-9}$. It reaches the density of the gate alphabet in $SU(4)$ without connectedness (`Graded.ct_dense`; see the proof of Lemma 3.1). Section 3 estimates the Haar moments from beta laws: the vector moment exactly, and the subspace moment through the beta tail of one matrix element and a $1/4$-net. In place of the beta laws, keeping a net for the subspace moment, Lean uses Haar concentration.

### The leaf roundings

For the leaf roundings Lean proves, as stated, four statements on the leaf errors that the proof of (17) uses, for grid step $g>0$:

- each error lies in an interval of length $g$ (`Sec5.rv_sub_mem_Icc`);

- a centred variable on a finite probability space with values in an interval of length $g$ has moment generating function at most $e^{t^2g^2/8}$ (`SubG.of_mem_Icc`, which Lean derives from Mathlib’s Hoeffding lemma on any probability space);

- for $p_{wL}>0$, a real linear form in the errors of independent leaf roundings whose coefficients have sum of squares at most $p_{wL}^2$ has, for every $u\ge0$, two-sided tail at $u$ at most $2\exp[-2u^2/(g^2p_{wL}^2)]$ (`Sec5.leaf_form_tail_sharp`);

- and so do the tests $\operatorname{Re}(x^\dagger X_wy)$ and $\operatorname{Im}(x^\dagger X_wy)$ for unit $x,y$ (`Sec5.leaf_re_tail_sharp`, `Sec5.leaf_im_tail_sharp`; stated, as `Sec5.leaf_tail_generic` is, for any independent leaf roundings for which pulling back every rank-one test $vw^\dagger$ on the output space preserves its Frobenius norm, as `Sec5.sum_sumSq_trL_trR` proves for the tree’s transports when the basis words are unitary (`Sec5.Unitaries`), from every Lean height at most $k$ to a node of Lean height $k+1$, every family of child targets and every top pilot record).

Lean’s proof of (17) takes another route. It uses that each error is centred and has absolute value at most $g$ (not the interval of length $g$), with variance proxy $g^2$, and a $1/8$-net of at most $2^{20z_w}$ points in place of the $1/4$-net of size $9^{2z_w}$, which gives $C_5=40$ and $c_5=20$. For such leaf roundings, $g>0$, $p_{wL}>0$, $z_w>0$, $b>0$ and $gp_{wL}\le b/\sqrt{z_w}$, Lean proves $\mathbb P\{\left\lVert X_w\right\rVert>40b\}\le e^{-20z_w}$ (`Sec5.leaf_tail_generic`; in `Sec5.leaf_tail`, for every family of child targets at Lean height $k<L$, averaged over the pilot data, under `Sec5.Hyp`, with $b=\beta\lambda_w$ and with the weaker $e^{-20n^2}$ in place of $e^{-20z_w}$, as $z_w\ge n^2$ at the output height $k+1\le L$ by `Sec5.Hyp.dim_ge`).

### The errors born at a late depth

For the errors born at a late depth, Section 5 proves (20) by a trace-moment bound. Lean proves the same statement with $C_6=6$ by Tropp’s matrix Hoeffding inequality applied to the Hermitian dilations: under `Sec5.Hyp`, for every family $T$ of child targets and Lean’s gap $g$ and height $k$ with $g<k<L$ (a node of Lean height $k+1\le L$ and births at Lean height $k-g\ge1$, not at the leaves), given the pilot data strictly above depth $j$, for every $K\ge0$ and every conditionally independent, centred family with $\left\lVert Z_v\right\rVert\le K\delta_j$ (`Sec5.late_tail_cond`). Lean’s `Sec5.late_tail`, under `Sec5.Hyp`, for $g<k<L$ and every $T$ only, is the same bound for the virtual births, bounded there by $3\delta_j\le10\delta_j$ (so with $K=10$ in place of $K=3$), averaged over that pilot data.

Lean’s failure bound is $p_h=(2Ld^2+2)^{h+1}e^{-2n^2}$.

### The two bounds of (9)

In the schedule of Section 4 with $u_0\ge179\ln2$, Lean proves:

- the first bound of (9) as stated, for large $n$, every $w\le J$ and every $c>0$ (`Sec4.Sched.sum_early_le`, which holds for every schedule with the schedule properties that Lean checks for this one);

- and, for each fixed $c>0$, $r_{J+1}\le4\ln n$ for large $n$ (`Sec4.rr_J_sched_le`), hence $t_{J+1}^{50}n^{162}\le(K_1c^2)^{50}(4\ln n)^{100}e^{54u_0}$, that is $t_{J+1}=\mathcal{O}(n^{-12\kappa}\ln^2n)$ (`Sec4.tt_J_sched_pow`), and the second bound of (9) in the form $n^2\sum_{j>J}^{L-1}t_j\to0$ as $n\to\infty$ (`Sec4.late_sum_sq_tendsto`).

Lean’s proof of Section 5 uses neither bound directly. Under the schedule and index hypotheses of the cited declarations it bounds the early sums termwise (`Sec4.Sched.tt_mult_height`). From $t_{J+1}\le\beta/(480n)$ for large $n$ (`Sec4.tt_J_small`, through the cruder $r_{J+1}\le n$) and $t_{j+1}\le t_j/2$ for $j+1<L$ (`Sec4.Sched.decay`), with the schedule’s other conditions and the amplitude conditions $0<c\le1$, $t_0\le\beta/10$ and $3r_0c\le1/2$, it derives the weaker weighted late-depth budget that Section 5 uses (`Sec4.Sched.hyp_late_sum`).

### The leaf grid

For the leaf grid Lean proves $m\le M+9+214\lceil\log n\rceil$ for every integer $M\ge0$ with $2^{-M}\le c$, for the schedule of Section 4 with $u_0\ge179\ln2$ and all large $n$ (`Exact.gexp_sched_le`), that is $m=\mathcal{O}(\log n)$ for each fixed $c>0$; for the same schedule and all large $n$ it also proves, for every $c>0$:

- $a_L\le c\,n^{-11}$ (`Exact.amp_sched_le11`), hence $a_L\le n^{-10}$ for each fixed $c>0$ (`Exact.amp_sched_le_fixed`);

- $b^3\lambda_L^2\le8c^2n^{-5}$, that is $C_4b^{3/2}\lambda_L=\mathcal{O}(n^{-5/2})$ in (10) (`Exact.b3_lam2_sched_le`);

- and $\lambda_j\ge c\,n^{-211}$ for $j\le L$ (`Exact.lam_sched_ge`), hence $\min_{j\le L}\lambda_j\ge n^{-C_3}$ with $C_3=212$ for each fixed $c>0$ (`Exact.lam_sched_ge_fixed`).

The proof of Theorem 1.1 uses none of these. It uses bounds valid for every schedule with Lean’s schedule conditions and every $c>0$: $\lambda_L\ge c\,2^{-(n-1)}$ and, for every integer $M\ge0$ with $2^{-M}\le c$, the cruder $m\le2n+8+M$ (`Prog.lam_ge`, `Prog.gexp_le`), and, from $\lambda_L\le c\,2^{-39L}$, $b^3\lambda_L^2\le1/16$ for $0<c\le10^{-5}$ (`Prog.b3_lam2_le`).

### The recursion (7)

For every schedule with Lean’s schedule conditions and $c>0$, Lean proves $\mu_j\le2$ for $j\le L$ whenever $t_0\le1/16$, from the recursion (7), which gives $\mu_j\le(1+\gamma)^j(1+4\sum_{i<j}t_i)$, and $\sum_{i<m}t_i\le2t_0$ for every $m\le L$ (`Sec4.Sched.μ_le`, `Sec4.Sched.sum_tt_le_two`). In place of $L\gamma=o(1)$ it uses $L\gamma\le1/82$, that is $82L\le n$, valid for every schedule with Lean’s schedule conditions, which gives $(1+\gamma)^j\le82/81$ (`Sec4.Sched.L_le_n`, `Sec4.Sched.μ_le_two`). For the schedule of Section 4 with $u_0\ge179\ln2$, $L\gamma=o(1)$ follows from $2^L\le n^5$ for all large $n$ (`Exact.pow_L_sched_le`).

### The prefix and the schedule of Section 4

For the prefix (8) of the schedule of Section 4, Lean proves:

- for every lattice point $u_0\ge0$ (with $J=0$ when no $u_j$ reaches $2\ln n$, which for $n\ge2$ happens only when $u_0\le\ln2$) that $u_J<3\ln n$, in Lean’s integer form $2^{u_J/\ln2}<n^3$, for all large $n$ (`Exact.pow_pre_Jn_lt`) and $J=\mathcal{O}(\ln\ln n)$ (`Exact.J_sched_isBigO`);

- and for $u_0\ge2\ln2$ that $2\ln n\le u_J<3\ln n$ for all large $n$ (`Exact.uJ_sched_bounds`).

For $u_0\ge179\ln2$, at Lean’s $\sigma_{\rm base}=2^{40}$ (an instance of the choice of $\sigma_{\rm base}$ in Section 4) and $K_a=8\cdot10^6$, Lean proves:

- $\sum_{j<L}\ln\sigma_j\le211\ln n$ for all large $n$ (`Exact.sum_log_σ_sched_le`), hence $\sum_j\ln\sigma_j=\mathcal{O}(\ln n)$ (`Exact.sum_log_σ_sched_isBigO`);

- for each fixed $c>0$, the four bounds of the paragraph together: $J=\mathcal{O}(\ln\ln n)$, $\sum_{j<L}\ln\sigma_j=\mathcal{O}(\ln n)$ and, for all large $n$, $a_L\le n^{-10}$ and $\min_{j\le L}\lambda_j\ge n^{-C_3}$ with $C_3=212$ (`Exact.sched_bounds`).

The proof of Theorem 1.1 uses none of these.

## Packing, addresses and the resource recurrence

### Lemma 9.1

For Lemma 9.1, given $0<\theta<1$, $M,h>0$, sufficiently large $Q=\sqrt{Mh}$ and $\theta\ln(Mh)\le\ln(M/h)$, Lean proves:

- the lemma up to its last sentence, with the threshold, $\gamma$ and the constant in $\mathcal{O}(Q^{-\gamma})$ quantified explicitly and depending only on $\theta$ (`Bank.exists_bank_sharp`);

- the whole lemma, its last sentence holding for the same bank with a constant in $\mathcal{O}(\Lambda^{-2})$ that also depends only on $\theta$ (`Bank.exists_bank_sharp_both`).

The formal construction of the bank proceeds as follows:

- on one exact sphere of a lattice box, two points being joined when their inner product is small in absolute value, in place of the cube distance graph of the proof;

- with Chernoff bounds by exponential moments in place of scalar Hoeffding;

- with both sides one $R$-subset of the sphere chosen by deletion in place of any $R$ vertices.

Under the hypotheses of `Bank.exists_bank` the count of one level uses only the consequence $R\le(1+C_b/\Lambda_j)\sqrt{M_jh_j}$, where $\Lambda_j=\tfrac12\ln(M_jh_j)$ at level $j$ (`Bank.exists_bank`). Lean proves this bound directly, by the same construction at the rate $1/\Lambda_j$, and the count rests on that proof. `Bank.exists_bank_of_sharp` also derives this bound from `Bank.exists_bank_sharp`. The schedule makes $\sum_j1/\Lambda_j$ bounded, so the multipliers $1+C_b/\Lambda_j$ have bounded product.

### The bank condition (55)

For Lean’s own $M'$ and $h'$ (with the $q$ and tile width below), at levels with $\log D_j\ge10^9$ and the further size and ratio conditions of `Count.exists_levelSpec`, the bounds on $\ln M'$ and $\ln h'$ derived in the proof of that theorem imply (55) with the same constant $\tfrac1{100}$, by the inequality for real numbers `Count.bank_conds_sharp`. Lean does not state (55) for $M'$ and $h'$ as a separate theorem. The tower itself needs only the weaker inequality $\tfrac1{200}\ln(M'h')\le\ln(M'/h')$: `Count.exists_levelSpec` obtains it from `Count.bank_conds` and uses it to apply `Bank.exists_bank`.

### Lemma 6.2

Lean does not state Lemma 6.2 for general $q$ and $\delta$: it bounds the bank area of a coded level only at $q=\log D_j$, under the size and ratio conditions of `Count.exists_levelSpec`. The lemma enters through three declarations:

- that theorem (the bank area of a coded level);

- `Count.coded_step` (the area bounds of the invariant `Count.LInv` one level up, from that invariant of a child whose events come in triples of a common width, under the conditions of `Count.exists_levelSpec` and its own further size conditions);

- `Node.gnodeLevelCoded_triple` (the triple structure, for every child level with a triple template and every coded specification whose number of alternatives is the pooled count (37)).

Section 10 of the manuscript takes a dyadic $q\in[u_j^2,2u_j^2)$ at the coded levels. With $\ell_j=\log D_j=u_j/\ln 2$, Lean takes the parity code size $q=\ell_j$ and the tile width $\lceil w/q\rceil$, where $w$ is the width shared by all events of the child (`Tower.TripleW`), so each event is cut into at most $q\times q$ tiles. Its factor $c_j$ in (56) is then $1+\mathcal{O}(1/u_j)$ (`Count.exists_levelSpec`), and these factors still have bounded product. Lean’s tower does not use (53) and (54) as displayed, and it codes the level above the large leaf like the others, whose events also come in triples (`LeafCall.leafLevel_triple`). The factor $c_j$ of (56) at the text’s parameters (a dyadic $q\in[u_j^2,2u_j^2)$ and no parity code at $j=L-2$) is not a claim of the formal verification.

### The displays (53) and (54)

Lean proves a general bound for the two displays using the instance $\eta=u^{-2}$ of Lemma 9.2 on a template of $k\ge1$ copies of each of $T\ge1$ events of widths $w_e\ge1$, for every $u\ge1$: with $q_t=\max\{1,\lfloor u^{-2}\sqrt{\mathsf A/\mathsf H}\rfloor\}$ for $\mathsf A=k\sum_ew_e^2$ and $\mathsf H=kT$, and $h'=k\sum_e\lceil w_e/q_t\rceil^2$, it proves $q_t^2h'\le(1+u^{-2})^2k\sum_ew_e^2$ and $h'\le4(1+u^{-2})^2u^4kT\le16u^4kT$ (`Bank.tile_slack`). To recover (53) and (54) in the paper, take $u=u_j$ in this bound, so $\eta=u_j^{-2}$. With $k=q^2+2q$, $T$ the number of representatives and the text’s event count $kT=\mathcal{O}((q^2+2q)(s_{j+1}+1))$, these give the two displays.

### The bounds (60)

Lean does not state (60) as sums over records: each label is split into an undecoded part of $l_z$ wires and a decoded part of $l_w$ wires. Lean bounds the cost of one invocation by an affine function of $2^{l_z}$ and $2^{l_w}$ (`Count.Aff`, `Count.AffLe`) and bounds its indicator coefficient (the volume of the decoded indicators) and the sum of its split-load coefficient and its base work (`Count.LInv`). The split-load coefficient is the part paid once per column value; it includes the instruction bits loaded through split loads, the decoders of the undecoded part and, at the large leaf, the bilinear correction loads.

### Lemma 8.3

For Lemma 8.3 Lean proves (38) and bounds the address work (39), slot-label decoder and group flags included, for every tower, with any colour exponent $f_i$ and fine-block exponent $e_i\ge f_i$ at each level ($s_i=2^{f_i}$ colours, $D_i=2^{e_i}$ fine blocks, depths counted from the top). A node level called with $l_w$ decoded label wires evaluates its child’s cost at $l_w+2e_i+4$ wires (`Count.tower_node_tcost_child`, `Count.tower_node_wcost_child`). So the level at depth $k<H$ of a tower of height $H$ receives $l_w+\sum_{i<k}(2e_i+4)$ wires (`Count.depthLabel_eq`), and the added wires take exactly $16^k\prod_{i<k}D_i^2=16^k(d/z_k)^2$ values (`Count.two_pow_depthLabel`): this is (38) with $C=16$.

The indicator coefficients $b$ of the non-Clifford count and width accumulate the decoded-label indicators of every level. Each coded child call of a node level at depth $i$, with positive parity side and the pooled number of alternatives, also copies its slot label of $P=2e_i+2$ wires and decodes the copy separately, to select the group at the parent’s bank, with $2(2^P-1)$ Toffoli gates and $2^P+P$ wires, and holds at most $2^{2e_i-f_i}\le2^P$ group flags loaded by parities (`Call.CodedCall.cost_gInd`, `Call.CodedCall.card_tmp`, `Count.nGrp_le_two_pow_PSG`). Lean charges these to the constant coefficients $c$ (`Count.codedAffT`, `Count.codedAffW`). It collects them over the tower into one charge for the count and one for the width, each at most $c$ (`Count.selDecT`, `Count.selDecW`, `Count.selDecT_le_c`, `Count.selDecW_le_c`). For a tower whose large leaf is at depth $j$, the last level counted, $b$ plus this charge plus $3$ is at most $41\prod_{i<j}64s_iD_i^2=41(64/3)^jE_j(d/z_j)^2$, for the count and for the width, with $E_j=3^j\prod_{i<j}s_i$ invocations (`Count.towerAffT_b_selDecT_le`, `Count.towerAffW_b_selDecW_le`, `Count.two_pow_addrExp`; for $b$ alone `Count.towerAffT_b_le`, `Count.towerAffW_b_le`). This bound is one term of the sum in (39) with $C=64/3$. As $16\le64/3$, both displays hold with $C=64/3$. Lean bounds the other terms of $c$ only for the tower of the schedule (`Count.LInv`, `Count.TowerVolumes`). Among these terms are the per-slot constants `Count.stepK` and `Count.wstepK`, the library term `Count.libK` and the base `Count.leafBase` of the large leaf, which holds its microleaf lookup. The terms in $2^{f_i+4}$ of the per-slot constants are the two conditioned timestamp transpositions of each slot, with a nonzero target timestamp for either value of the direction bit (`Node.LFree.tsSwapG`). These transpositions act on the template’s timestamp register of $f_i+1$ wires, not on the address. The unary decoder of $t$ label wires, with $2^t-1$ Toffoli gates, and the parity load (40) into a wire distinct from every indicator, on inputs carrying the label’s one-hot indicators, are `Circ.cost_decoder` and `Circ.listFn_parityLoad`. At a schedule with `Sec4.Sched.OK`, for every tower with the schedule’s shapes and at most $L$ levels, the exponent of these bounds is the exponent of `Count.LInv` (`Count.addrExp_sched`, `Count.towerAffT_b_le_sched`, `Count.towerAffW_b_le_sched`, `Count.towerAffT_b_selDecT_le_sched`, `Count.towerAffW_b_selDecW_le_sched`). At such a schedule, Lean bounds this exponent by $n-1=\log d$ at the root (`Sec4.Sched.hexp_L`) under the ratio conditions `Count.SchedRatios` and $744L+8\sum_{j\le J}\log D_j<n$ (`Count.Bs_le_hexp`).

Of the counts of Proposition 11.1, Lean proves (62) and the split-label clause, with the six numbers of that clause taken to be the coefficients of the affine bounds on the tower’s costs (`Count.towerAffT`, `Count.towerAffW`). In this form, Lean proves that there are a constant $C$ and a $q_0$ such that, for every $q\ge q_0$ and $d=2^q$, some tower has the following two properties (`Count.TowerVolumes`, `Count.towerVolumes`).

- Its top level has at most $C$ events of one common width and total area at most $Cd^2$.

- Every invocation of it with its label split into $l_z$ undecoded and $l_w$ decoded wires, and with program, direction and enable chosen by the label, uses for all $l_z,l_w\ge0$, apart from the preparation and storage of the outer resources, at most $\mathsf K\,2^{l_z}+\mathsf A\,2^{l_w}+\mathsf W_0$ non-Clifford gates and $\mathsf K'2^{l_z}+\mathsf A'2^{l_w}+\mathsf W_0'$ temporaries, where these coefficients lie in $[0,Cd]$.

The clause as stated, in which the numbers are only asserted to exist, follows by taking these coefficients (`Count.towerVolumes_exists`). Apart from Lean’s foundational axioms, these two theorems use only the [local random-circuit design theorem](../GradedSynthesis/Haar/Axioms.lean) and the [universality theorem](../GradedSynthesis/Haar/CTUniversal.lean).

For the same tower Lean proves the indicator bound of the proof of Lemma 8.3 and of Section 10.2: $(\mathsf A+3)^{16}$ and $(\mathsf A'+3)^{16}$ are at most $41^{16}d^{15}n^{3816}$, with $n=q+1$, that is $\mathsf A,\mathsf A'\le41\,d^{15/16}n^{477/2}=d^{15/16}\operatorname{poly}(n)=o(d)$ (`Count.TowerVolumesInd`, `Count.towerVolumes_ind`; it uses the same published inputs). For this tower both coefficients are at most $41\cdot2^B-3$ with $B=\sum_{j\le L-2}(\log s_j+2\log D_j+6)$ (the same two declarations; `Count.LInv` for one invocation). For every schedule with `Sec4.Sched.OK` Lean proves $16B\le15(n-1)+744L+8\sum_{j\le J}\log D_j$ (`Count.Bs_le_sharp`). For the schedule of Section 4 with prefix start $u_0=e_0\ln2$, $e_0\ge179$, and all large $n$, Lean proves $2^{16B}\le d^{15}n^{3816}$ (`Count.Bs_sched_sharp`). The endpoint uses instead the weaker bound $B\le n-1$ (hence $2^B\le d$). Lean proves this weaker bound on its own for a schedule with `Sec4.Sched.OK`, the ratio conditions `Count.SchedRatios` and $744L+8P+1\le n$ for some $P\ge\sum_{j\le J}\log D_j$ (`Count.Bs_le_hexp`). The weaker bound suffices for the first bound of (60).

The record display (63) is not formalised: Lean bounds the tower through the coefficients of the affine bounds on its costs, the number of its top-level events and their area (`Count.TowerVolumes`), but defines along a complete record neither the count $A_t$ of an internal address interval nor the count $K_e$ of a target-dependent table read, so it states no sums $\sum_tA_t$ or $\sum_eK_e$. The same statement gives the form with one cost: at most $2Cd(2^{l_z}+2^{l_w})$ non-Clifford gates and temporaries, at most $2C$ events and area at most $2Cd^2$ (`Count.TowerVolumes.towerBound`, with conclusion `Count.TowerBoundRes`).

The endpoint uses `Count.towerCounts`, which proves these resource bounds together with a bound on the size of the circuit description (`Root.TowerBound`) for all large $q$ at which the schedule satisfies its conditions. Lean obtains these bounds level by level from `Count.LInv`:

- Under the hypotheses of the cited declarations, for gates and for temporaries, one invocation of a level with $T$ triples of width $w$ has split-load coefficient plus base work at most a constant times $Tw$, and indicator coefficient at most $41\cdot2^{B}$ for an exponent $B$ fixed by the level (`Count.coded_step`, `Count.leaf_inv`). At the root, $2^{B}\le d$ for a schedule with `Sec4.Sched.OK`, the ratio conditions `Count.SchedRatios` and $744L+8P+1\le n$ for some $P\ge\sum_{j\le J}\log D_j$ (`Count.Bs_le_hexp`).

- For a valid schedule with the required ratios and $j+1<L$, the schedule’s gap $20\log(s_js_{j+1})\le39\log D_j+1640$ between consecutive levels (`Count.ff_gap`, used through `Count.gap_le`) takes the place of the ratio of bank works. This gap gives the bound $-u_j/40$ of Section 10.2, up to an additive constant, on the natural logarithm of the ratio in (58).

- Under the hypotheses of `Count.root_bound` the bound at the root (`Count.root_bound`) gives the $\mathcal{O}(d)$ bounds on gates and temporaries just stated, the conclusion of Section 10.2.

Lean proves the evaluation (59) of the product $E_j=\prod_{i<j}3s_i$ given by $E_0=1$ and $E_{j+1}=3s_jE_j$:

- its first equality at every level $j\le L$ of a schedule that satisfies its conditions (`Exact.Es_eq`);

- for the schedule of Section 4 with $u_0\ge179\ln2$ and all large $n$, the bound in the squared form $E_j^2z_j\le d\,n^{442}$ at every level (`Exact.Es_sq_sched`).

No Lean statement says that a tower invokes level $j$ that many times: Lean bounds the cost of one invocation and has no quantity for the total work of a level. So the bank works $B_j$, their ratio (58) and the sums $\mathcal{O}(d^{31/32}\operatorname{poly}(n))$ for the leaf lookups and $\sqrt d\operatorname{poly}(n)$ for the local terms of Section 10.2 are not formalised.

## Table lookup and delivery of the coefficient data

### Table lookup

For Lemma 7.2 Lean takes the same module width $w=\max(M/\mu,\mu K)$, the table matrix zero-padded to a square of that width (`LeafCall.wd`, `LeafCall.tableMatF`), for both data events of a large-leaf call (`LeafCall.LCallB.callAt`). Lean proves the bounds of the lemma on $M/\mu$, $\mu K$ and $w$, each for some dyadic $\mu$: for every $K$ (`LeafCall.exists_eAd`) and for $1\le K\le M$ (`LeafCall.exists_eAd_le`). The tower and compiler both use this padded module. For the tower’s dyadic split (`Count.alL`, `Count.ahL`), the hypotheses of `Count.leaf_inv` give $\mu K\le M/\mu$, so the module width is exactly $M/\mu=2^{a_h}$ (`Count.leaf_width_eq`).

For Lemma 7.1 and Lemma 7.2 Lean selects the low address by its one-hot indicators in place of the swap tree: for each low value and each of the $K$ destination bits, one Toffoli gate controlled by the indicator of that value and the matching bit of that value’s loaded register XORs into that destination bit (`Circ.lookupCopies`, `LeafCall.LCallB.gCp`). These are $\mu K$ Toffoli gates in place of the swap tree’s $(\mu-1)K$ Fredkin gates and their reversal (`LeafCall.LCallB.cost_gCp`). Both selection costs are $\mathcal{O}(\mu K)$. At $\mu=1$ the swap tree is empty, while Lean’s selection still uses $K$ Toffoli gates. With both indicator trees computed and erased, Lean’s lookup for Lemma 7.1, $M$ padded, uses exactly $2(M/\mu-1)+2(\mu-1)+\mu K$ non-Clifford gates (`Circ.cost_lookup`).

Lean also proves both resource clauses of Lemma 7.1 (`Programs/LookupCount.lean`; not used by `Graded.Count.graded_uniform`). For the padded table, $M$ a power of two, the temporary wires, the indicators and the loaded registers, are exactly the wires that the lookup takes at zero and returns at zero (`LookupW.IsTemp`, `LookupW.clean_iff`, `Circ.listFn_lookup`) and number exactly $M/\mu+\mu+\mu K$ (`LookupW.card_isTemp`). For $K\ge1$, $M$ a power of two, every power of two $\mu\le M$ and every table, the lookup uses at most $3(M/\mu+\mu K)$ non-Clifford gates and $2(M/\mu+\mu K)$ temporary wires (`Circ.cost_lookup_le`, `LookupW.card_isTemp_le`). For $K\ge1$ and every $M$, padded to $2^{a}\ge M$ rows with $a=\lceil\log M\rceil$ ($a=0$ for $M\le1$), the following hold.

- Every power of two $\mu\le M$ gives at most $6(M/\mu+\mu K)$ non-Clifford gates for every table and at most $4(M/\mu+\mu K)$ temporary wires (`Circ.exists_pad_lookup_le`).

- One power of two $\mu\le2^{a}$ gives at most $15(\sqrt{MK}+K)$ non-Clifford gates for every table and at most $15(\sqrt{MK}+K)$ temporary wires (`Circ.exists_split_lookup_le_sqrt`; for $M$ a power of two, at most $10\sqrt{MK}+6K+4$ gates and $6\sqrt{MK}+4K+2$ wires, `Circ.exists_split_lookup_le`).

### Closure of the program constructions

Proposition 8.2 is formalised construction by construction. Under the hypotheses of the cited declarations, for every colour list and basis-word length bound, each of the following implements, on all work and data wires (the full persistent space), for every family of programs, directions and enables chosen coherently by a label, the selected forward, actual-adjoint or identity operation (`execOp`, `LevelImpl.consume`):

- the large leaf (`LeafCall.leafLevel`, for every enumeration of the pooled alternatives and every identification of its address wires with the high and low address bits);

- the graded node over any provider of selected child calls whose number of alternatives is the pooled count (37) (`Node.gnodeLevel`, with gate lists for the local operations and the timestamps, composed with the selected child calls to implement $Q_t$ and the pieces).

The coded child call (`Call.codedCall`, `CallProvider.ofCoded`) implements the selected forward, actual-adjoint or identity operation on all work and data wires of the child, for every child level with a triple template, every coded specification (parity side, tile size, tiling, bank and routing data), every pool of alternative programs chosen by the caller label and every alternative, direction and enable chosen by the slot label (`CallProvider.call`). `Node.gnodeLevelCoded` is the graded node over it, for a specification whose number of alternatives is that pooled count, with the colour list `Sec2.colList` reversed, the order in which the node operator is `Prog.nodeOp`, the node program of the manuscript (`Node.nodeOpG_colList`). The tower takes the same order at the large leaf (`Tower.csOf`). In each case the following hold.

- The record weights are nonnegative and independent of the label.

- The coefficient data of the resources depend on the programs only (for the coded call, on the pool), never on the direction or the enable; their events and widths, hence the area and the number of module occurrences, depend on none of these.

- The non-Clifford count and the width have explicit upper bounds (`LeafCall.leafTcost`, `LeafCall.leafWcost`, `Node.gnodeTcost`, `Node.gnodeWcost`, `Call.codedTcost`, `Call.codedWcost`).

Lean passes the enable to the one selected child call and, at the large leaf, to the interpreter alone, with unconditional feeds, in place of the masked port (35). The bound of Proposition 8.2 on the additional work of the modes is not formalised: Lean states one cost for the single implementation serving all modes and has no forward-only circuit to compare it with.

### Estimates in the text

The sharper level bank-width, batch-area and schedule estimates in the text are not claims of the formal verification. Of the indicator estimates in the text, the two displays of Lemma 8.3, for every tower (above), and the cost $d^{15/16}\operatorname{poly}(n)$ for the tower of the schedule (`Count.towerVolumes_ind`) are claims of it; the others are not.

### Lemma 8.1

For Lemma 8.1 Lean proves the following.

- Each feed of a register of $m$ wires through a resource prepared on initially clean registers is a teleportation all of whose $2^{2m}$ corrected records have amplitude $2^{-m}$ ($2^{4w}$ records of amplitude $2^{-2w}$ for $D_F$, $m=2w$):

  - for a fixed quadratic-phase module on three injective, mutually disjoint registers with any wire for the scalar correction (`RecordsAre.teleportModule`);

  - and for a module selected by a label with indicator-loaded Clifford corrections and in the split-load and bilinear forms that the tower uses, under the wire conditions `SelTeleWires`, `SelTeleWiresS` and `BTeleWires` on inputs satisfying `GoodInd`, `GoodSp` and `BClean`, respectively (`RecordsAre.teleportSelected`, `RecordsAre.teleportSelectedS`, `RecordsAre.teleportBilin`).

- Take a sequence of selected feeds with the following properties.

  - Each feed has its teleported register and the two halves of its resource injective, mutually disjoint and off the label, the indicators and the load wire, with the load wire distinct from every indicator wire.

  - The inputs have the one-hot indicators of the label and a clean load wire.

  - The resources of the feeds are all prepared before the computation on initially clean registers, disjoint across feeds and off every feed’s teleported register, and consumed in the order of the sequence.

  - Each feed is possibly preceded by a fixed measurement-free gate list, the same on every record, acting off the label, the indicators, the load wire and every resource wire.

  Then every corrected record implements the sequence of gate lists and selected modules with the same positive amplitude $2^{-\sum_em_e}$, independent of the label and of the input-reference state, where the $e$th module is a quadratic phase on $m_e$ teleported wires ($m_e=2w_e$ for $D_{F_{x,e}}$), and the only coefficient modules are the feeds’ own, one per event, so by construction feeding adds no coefficient area (`RecordsAre.feedSelSeq`).

- The same holds for the coherent choice between the fixed order and its reverse, with the two events of each pair of equal width in mirrored slots. Controlled swaps, by a label wire, of the resource registers (reference and output halves) of the two events of every pair, with $2m$ Toffoli gates for a pair of width $m$, are followed by the feeds with the corrections of the routed modules. Then every corrected record implements the sequence with the modules of mirrored slots exchanged on the branch where the label wire is one (with at most one unpaired event, in the middle, the reverse order) with the same positive amplitude $2^{-\sum_em_e}$, independent of the label and of the input-reference state (`RecordsAre.feedSelSeq_cswap`, `Graded.cost_routeGates`; for any measurement-free gate list acting as that exchange, `RecordsAre.feedSelSeq_route`, through `route_selResAll`).

- The same holds for paired events of unequal widths, in either slot order (`RecordsAre.feedSelSeq_cswap_pad`, `SelUPair.width_pairList`, `SelUPair.selModAll_pad`, `SelUPair.selQ_route_narrow`, `SelUPair.selQ_route_wide`, `selQ_pad`):

  - the narrower event of each pair, of width $m$, is padded with $k$ extra teleported wires and identity Bell pairs to the width $m+k$ of the wider one, and with the feeds’ premises on the padded registers every corrected record has the same positive amplitude $2^{-\sum_em_e}$ over the padded widths, independent of the label and of the input-reference state;

  - where the label wire is zero each event has its original module on its original register (the padded fixed order has exactly the original gate lists and modules), and where it is one the wider slot has the narrower module on its first $m$ wires and the identity on the other $k$, and the narrower slot has the wider module on its padded register, the padding wires included;

  - the extra Bell pairs never enter a coefficient module;

  - and the padded total teleportation width and the Toffoli count of the routing are each at most twice the original total width.

- The tower’s consumers take resources prepared in advance in a prescribed order with $4w_e$ resource wires per event, and consumers of the individual steps compose into a consumer of their sequence having exactly the events of its steps (`Node.LCons.seq`, `Node.LCons.ofFn`). For $n$ time slots with the same inner events $r$ of widths $w(r)$, a consumer for the order selected by a label wire (slot $i$ read as slot $n-1-i$ where the wire is one, $r$ kept) gives a consumer for the fixed resource order with at most $4n\sum_rw(r)$ further Toffoli gates (`Node.LCons.route`). All these consumers have records of nonnegative amplitudes with unit square sum.

Lean also proves the masked port (35), with $2w$ Toffoli gates (`tcount_masked`) and, under `SelTeleWires` with the enable and source wires off $a'$ and both resource halves, on inputs with clean resource halves, a clean $a'$ and `GoodInd`, one use of the module and the same uniform records on both enable branches (`RecordsAre.teleportMasked`).

The tower uses none of `RecordsAre.feedSelSeq`, the routed forms `RecordsAre.feedSelSeq_route`, `RecordsAre.feedSelSeq_cswap` and `RecordsAre.feedSelSeq_cswap_pad`, and the masked port: it passes the enable bit to the child call and, at the large leaf, to the microleaf interpreter, with unconditional feeds. In `RecordsAre.feedSelSeq` and its routed forms the gate list before each feed is fixed, measurement-free and off the label, so they cover neither further record-dependent instructions between feeds nor label-controlled gates before a feed; the tower places a label-controlled resource-free step before a consumer through `Node.LCons.pre`.
