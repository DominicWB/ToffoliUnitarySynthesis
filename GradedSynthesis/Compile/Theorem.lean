import GradedSynthesis.Compile.Final
import GradedSynthesis.Compile.Cost
import GradedSynthesis.Count.Routes
import GradedSynthesis.Compile.OneRun
import GradedSynthesis.Compile.OneRunG
import GradedSynthesis.Compile.OneRunC

/-!
# The fixed-error compiler of Theorem 1.2 in the historical cubic construction

**`compiler_theorem`**: for every accuracy `ε₀ ∈ (0, 1/2]` and every threshold `q₁` of the root
tests, the conjunction of

1. `ReturnedCircuits ε₀ q₁` (`compile_fixed_error`): there are `ρ₀ > 0`, `C₀ > 0` and `C₁` such
   that, for every selector passing the root test, every `N ≥ 2` and every `N × N` matrix `M`
   within `ρ₀` of a unitary, there is a circuit with worst-record non-Clifford count and width at
   most `C₀ N`, a description (gates and binary-polynomial correction rules) of size at most
   `C₁ N⁴`, and full-output channel `ε₀`-close to the ideal clean output of every unitary `U`
   with `‖M − U‖ ≤ ρ₀`;
2. `CompilerStages eStart kStart` (`compiler_stages` for the schedules `sched eStart n` of the
   construction, `Sq q = sched eStart (q + 1)`, and the amplitude `cC = cAmp kStart`): for all
   large `n`, every gap root test, every number `P` of programs, every cap `m` on the attempts
   per program and every starting contraction, the expected bit cost of the `P` stages is at
   most `P · 8n(n+1) 4^n BitsMax`, the compiler fails to return with probability at most
   `P 2^{−m}`, and on every outcome every target is a contraction and every accepted block
   passes the root test `‖B − cX‖ ≤ c/4`;
3. `RoutingGraphs` (the routing checks of the compiler, Section 7): for all large `q` the
   schedule `Sq q` has a tower description whose levels satisfy the bounds of Section 6 for
   **every** choice of routing graphs passing their tests (`Count.towerCounts_routes`), and at
   every coded level a uniformly random graph passes the tests with probability at least `1/2`,
   the expected number of draws is at most `2`, and `n` draws all fail with probability at most
   `2^{−n}`. The tests are decided by the **routing checker** `Bank.BatchW.checkBank`:
   augmenting-path bipartite matching on the two destination lists of every bank alternative,
   which succeeds iff the graph passes the tests (`graphOK_iff_check`), returns valid links when
   it succeeds, and takes at most `60 M (h + 1)^4` elementary operations (`checkOps_le`).

4. `RunStatement ε₀` (`one_run_graphs`): **one run** of the compiler on a dyadic
   input `M` (exponent `eM`, width `wM`) within the dyadic radius `ρ₀` of a unitary, **with its
   routing graphs**, is one finite law `runGLaw`: `m` uniform draws of the routing graph at every
   coded level of the run's tower description `runD N`, and, independently, the `P + 1`
   dependent stages of `runLaw` started at the dyadic root target `c̃ (1 − ρ₀) M̄`. The **same**
   law fails to return with probability at most `(P + 1) 2^{−m} + nLev · (9/70)^m`, has expected
   bit cost at most `(P + 1) · 8n(n+1) 4^n BitsMax (runE, runW)` with the cost model at the
   **certified** sizes of the residuals it visits, expects at most `nLev · 70/61` graph
   draws, and expects at most `70/61 · CchkG N⁷` bit operations of the routing checker over all
   the draws it tests (`run_checks`, the checker on every draw, at its bit cost
   `checkBits`, bounded through the width of the tower); on every returned outcome `p` with accepted graphs `ρ`, the stage targets are the
   targets visited by `p`, every stage uses the words and the sample of its accepted attempt, and
   the **explicit** circuit `runCircG ε₀ M τ (runθ p.2) (runω p.2) ρ` (the tower
   `(runD N).reroute ρ` with the accepted graphs, its level circuits `Tower.towerCons`, the
   explicit family circuits, the amplified circuit) implements `Vrun (runθ p.2) (runω p.2)`
   exactly, with `T, W ≤ CrunTG ε₀ N` and full-output channel `ε₀`-close to every unitary
   within `ρ₀` of `M`; and the **emitted description** `emitOut … p ρ = emitRun ε₀ M τ (runθ p.2)
   (runω p.2) ρ` (gate lists, teleportations with their correction rules, sequencing;
   an explicit function of the public data, the accepted graphs with the links found by the
   routing checker and the computed switch settings, and the accepted words and samples) decodes
   to that circuit and has size at most `CrunDG ε₀ N⁴`.

`OneRunStatement ε₀` (`one_run`) is the same statement without the graph draws and
with an existential circuit; `one_run_graphs` is proved from it.

**On paper** (not formalised). This fixed-error argument uses a separate cost model: the bit cost is the cost model
of `Exact/Cost.lean`, evaluated at operand sizes certified by `Exact.blocks_exact` and
`Exact.targets_exact` for the run's own residuals, and the per-trial combination of the word
proposals and leaf digits with the trial counts is on paper. The graph tests
are costed by the operation count of the checker's own definition (every scan counted in full)
times the word size `k + ⌈log₂ h⌉ + 2`; that this is the cost of running it is on paper. Every consumer, gadget and description of the construction is an explicit
definition (`LCons`, `LFree`, `Describes` are data), so the emitted description and the circuit
are explicit functions of the run's choices; the time to write the description is not costed here. The public data of the run's tower description `runD N` (tilings, banks, sizes)
are chosen from `towerCounts_routes`; that they are computed is on paper.

All theorem, section, lemma and equation numbers here, including the routing and tower
references, follow the historical cubic description in `docs/CUBIC_CONSTRUCTION.md`.
For the current Theorem 2.2 see `Endpoint/Implemented.lean` and `Closures/OnlineBridge/Online.lean`.
-/

open Matrix Filter
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 4096

namespace Graded

namespace Compile

open Prog Root Count Sec4 Sec4.Sched Sec5 Exact Tower Bank Layout

/-- **Part 1 of `compiler_theorem`**: every selector of passing programs has a correct circuit,
with linear counts and a description of size `O(N⁴)` (the statement of `compile_fixed_error`). -/
def ReturnedCircuits (ε₀ : ℝ) (q₁ : ℕ) : Prop :=
  ∃ ρ₀ C₀ C₁ : ℝ, 0 < ρ₀ ∧ 0 < C₀ ∧ ∀ (sel : Selector), sel.Passes q₁ →
    ∀ {N : ℕ}, 2 ≤ N → ∀ M : Matrix (Fin N) (Fin N) ℂ,
      (∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ ρ₀) →
      ∃ (n : ℕ) (A T : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype T)
        (_ : DecidableEq T) (circ : Circ ((Fin n ⊕ A) ⊕ T)) (V : Op (Fin n ⊕ A)),
        N ≤ 2 ^ n ∧ Implements circ (cleanEmb (Fin n ⊕ A) T) V ∧
        (circ.tcount : ℝ) ≤ C₀ * N ∧
        (Fintype.card ((Fin n ⊕ A) ⊕ T) : ℝ) ≤ C₀ * N ∧
        Nonempty (Describes circ (C₁ * N ^ 4)) ∧
        ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ ρ₀ →
          DiamondLE (V * dataEmb N n A) (dataEmb N n A * U) ε₀

/-- **Part 2 of `compiler_theorem`**: the `P` stages of the compiler for the schedules `sched e₀ n`
and the amplitude `cAmp k`: expected bit cost, failure probability and soundness of every
outcome (the statement of `compiler_stages`). -/
def CompilerStages (e₀ k : ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (eR wR : ℕ) (σf : (sched e₀ n).SigmaF)
    (wt : (sched e₀ n).WordTests (cAmp k)) (K : Finset (sched e₀ n).Key)
    (accM : Mat (sched e₀ n).shape (sched e₀ n).L → Prop) [DecidablePred accM],
    GapTest (7 * cAmp k / 40) (cAmp k / 4) accM → ∀ (P m : ℕ)
    (X₀ : Mat (sched e₀ n).shape (sched e₀ n).L), ‖X₀‖ ≤ 1 →
      (stageLaw (fun X => attLaw ((sched e₀ n).rootLaw wt σf K (((cAmp k : ℝ) : ℂ) • X)) m)
          (nextTgt accM σf wt K m) X₀ P).E
        (stageCost (nextTgt accM σf wt K m)
          (fun X => retryCost (fun x => cost (fun h => (bitProfile (sched e₀ n) (cAmp k) eR wR h :
            ℝ)) (sched e₀ n).L x.2) (accR accM σf wt K X) m) X₀ P) ≤
        P * (8 * n * ((n : ℝ) + 1) * 4 ^ n * BitsMax (sched e₀ n) (cAmp k) eR wR) ∧
      (stageLaw (fun X => attLaw ((sched e₀ n).rootLaw wt σf K (((cAmp k : ℝ) : ℂ) • X)) m)
          (nextTgt accM σf wt K m) X₀ P).P
        {h | stageFail (nextTgt accM σf wt K m) (fun X => allFail (accR accM σf wt K X) m) X₀ P h}
        ≤ P * (1 / 2) ^ m ∧
      ∀ h, ∀ Y ∈ stageStates (nextTgt accM σf wt K m) X₀ P h, ‖Y‖ ≤ 1 ∧
        ∀ a : Att ((sched e₀ n).Tab K × Samp (sched e₀ n).shape (sched e₀ n).L) m,
        ∀ p, firstAcc (accR accM σf wt K Y) m a = some p →
          ‖accBlk σf wt K Y p.2 - ((cAmp k : ℝ) : ℂ) • Y‖ ≤ cAmp k / 4

/-- **Part 3 of `compiler_theorem`**: the routing graphs. The towers of all large schedules satisfy the
bounds of Section 6 for every choice of tested routing graphs, and at every coded level a random
graph passes the tests with probability at least `1/2`, with at most `2` draws in expectation and
`2^{−n}` probability that `n` draws all fail. A drawn graph passes the tests iff the routing
checker (bipartite matching on both destination lists of every alternative, `checkBank`)
succeeds on it; the links that it returns are valid; and one check takes at most
`60 M (h + 1)^4` elementary operations. -/
def RoutingGraphs : Prop :=
  (∃ (q₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q, q₀ ≤ q → (Sq q).OK →
    ∃ (T w : ℕ) (D : TDq q T w), ∀ ρ : RouteChoice D, TowerBoundD q C (D.reroute ρ)) ∧
  (∀ {Tc wc : ℕ} (S : SpecW Tc wc),
    1 / 2 ≤ (graphLaw S.R S.rt.k).P {nbr | BatchW.GraphOK S.m S.rt.hh nbr} ∧
    ∀ n : ℕ,
      (attLaw (graphLaw S.R S.rt.k) n).E (retryCost (fun _ => 1) (BatchW.GraphOK S.m S.rt.hh) n)
        ≤ 2 ∧
      (attLaw (graphLaw S.R S.rt.k) n).P
        {x | firstAcc (BatchW.GraphOK S.m S.rt.hh) n x = none} ≤ (1 / 2) ^ n) ∧
  (∀ {M R h k : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (hh : h ≤ 2 ^ k)
      (nbr : Fin R → Fin 3 → (Fin k → Bool)),
      (BatchW.GraphOK m hh nbr ↔ (BatchW.checkBank m (Router.ofGraph hh nbr)).isSome) ∧
      ∀ asg, BatchW.checkBank m (Router.ofGraph hh nbr) = some asg → ∀ a,
        Function.Injective (fun j => nbr (BatchW.lstL m a j) ((asg a).1 j)) ∧
        Function.Injective (fun j => nbr (BatchW.lstR m a j) ((asg a).2 j))) ∧
    ∀ M h : ℕ, BatchW.checkOps M h ≤ 60 * M * (h + 1) ^ 4

/-- **One run of the compiler without its routing graphs** (`one_run`): one finite
law of `P + 1` dependent stages, with its failure probability, its expected bit cost at the
certified sizes of the residuals it visits, and, on every returned outcome, the identification of
the circuit's programs with the run's accepted attempts and the circuit itself (logical unitary
`Vrun` of the outcome, `T, W ≤ CrunT ε₀ N`, description `≤ CrunD ε₀ N⁴`, `ε₀`-close to every
admissible unitary). -/
def OneRunStatement (ε₀ : ℝ) : Prop :=
  ∀ {N : ℕ}, 2 ≤ N → ∀ {eM wM : ℕ} (M : Matrix (Fin N) (Fin N) ℂ), MatRE eM wM M →
    (∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) → ∀ (τ : ℕ → ℝ)
    (wt : (Sq (Fintype.card (Fin (qRun N)))).WordTests cC)
    (K : Finset (Sq (Fintype.card (Fin (qRun N)))).Key)
    (accM : Mat (Sq (Fintype.card (Fin (qRun N)))).shape (Sq (Fintype.card (Fin (qRun N)))).L →
      Prop) [DecidablePred accM], GapTest (7 * cC / 40) (cC / 4) accM → ∀ m : ℕ,
        (runLaw ε₀ M τ wt K accM m).P {h | RunFails ε₀ M τ wt K accM m h} ≤
          (PofG kStart ε₀ + 1 : ℕ) * (1 / 2) ^ m ∧
        (runLaw ε₀ M τ wt K accM m).E (runCost ε₀ M τ wt K accM m eM wM) ≤
          (PofG kStart ε₀ + 1 : ℕ) * (8 * (Fintype.card (Fin (qRun N)) + 1 : ℕ) *
            (((Fintype.card (Fin (qRun N)) + 1 : ℕ) : ℝ) + 1) * 4 ^ (Fintype.card (Fin (qRun N)) + 1) *
            BitsMax (Sq (Fintype.card (Fin (qRun N)))) cC (runE ε₀ (N := N) eM)
              (runW ε₀ (N := N) eM wM)) ∧
        (∀ h, ∀ Y ∈ stageStates (nextTgt accM (σC (hSrun N) τ) wt K m) (runY0 ε₀ M)
            (PofG kStart ε₀ + 1) h,
          ‖Y‖ ≤ 1 ∧ MatRE (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM) (((cC : ℝ) : ℂ) • Y)) ∧
        ∀ h, ¬ RunFails ε₀ M τ wt K accM m h →
          (∀ j ≤ PofG kStart ε₀,
            Xt (hSrun N) (runX (hSrun N) τ
                (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
                (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
                (X0 ε₀ (qRun N) M) j) =
              stageAt (nextTgt accM (σC (hSrun N) τ) wt K m) (runY0 ε₀ M) (PofG kStart ε₀ + 1) h j ∧
            ∃ i, firstAcc (accR accM (σC (hSrun N) τ) wt K
                (stageAt (nextTgt accM (σC (hSrun N) τ) wt K m) (runY0 ε₀ M) (PofG kStart ε₀ + 1) h j))
                m (outAt (attD (dPair (hSrun N) τ wt K) m) (PofG kStart ε₀ + 1) h j) =
              some (i, runPair (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h j)) ∧
          ∃ (t : ℕ) (circ : Circ ((Fin (qRun N) ⊕ Anc (PofG kStart ε₀)
              (concWork (Fintype.card (Fin (qRun N))))) ⊕
              Tmp (PofG kStart ε₀) (LofG kStart ε₀) t (concWork (Fintype.card (Fin (qRun N)))))),
            Implements circ (cleanEmb _ _) (Vrun (hSrun N) τ
              (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
              (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
              (X0 ε₀ (qRun N) M) ε₀) ∧
            (circ.tcount : ℝ) ≤ CrunT ε₀ * N ∧
            (Fintype.card ((Fin (qRun N) ⊕ Anc (PofG kStart ε₀)
              (concWork (Fintype.card (Fin (qRun N))))) ⊕
              Tmp (PofG kStart ε₀) (LofG kStart ε₀) t (concWork (Fintype.card (Fin (qRun N))))) : ℝ) ≤
              CrunT ε₀ * N ∧
            Nonempty (Describes circ (CrunD ε₀ * N ^ 4)) ∧
            ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ rhoD ε₀ →
              DiamondLE (Vrun (hSrun N) τ
                  (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
                  (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
                  (X0 ε₀ (qRun N) M) ε₀ *
                  dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))))
                (dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))) *
                  U) ε₀

/-- **Part 4 of `compiler_theorem`**: one run of the compiler on a dyadic input, **with its routing
graphs** (`one_run_graphs`). One finite law `runGLaw`: the graph draws of the run's
tower description (`m` per coded level) and, independently, the `P + 1` dependent stages. Its
failure probability, its expected bit cost at the certified sizes of the residuals it visits and
its expected number of graph draws are bounded; and on every returned outcome `p`, with accepted
graphs `ρ`, the stage programs are identified with the run's accepted attempts and the
**explicit** circuit `runCircOut … p ρ = runCircG ε₀ M τ (runθ p.2) (runω p.2) ρ`, built from
`ρ` and the accepted words and samples, implements `Vrun` with `T, W ≤ CrunTG ε₀ N` and
full-output error `ε₀` for every admissible unitary, and the emitted description `emitOut … p ρ`
decodes to it and has size `≤ CrunDG ε₀ N⁴`.
(`OneRunStatement` above is the corresponding statement without the graph draws and with an
existential circuit.) -/
def RunStatement (ε₀ : ℝ) : Prop :=
  ∀ {N : ℕ}, 2 ≤ N → ∀ {eM wM : ℕ} (M : Matrix (Fin N) (Fin N) ℂ), MatRE eM wM M →
    (∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) → ∀ (τ : ℕ → ℝ)
    (wt : (Sq (Fintype.card (Fin (qRun N)))).WordTests cC)
    (K : Finset (Sq (Fintype.card (Fin (qRun N)))).Key)
    (accM : Mat (Sq (Fintype.card (Fin (qRun N)))).shape (Sq (Fintype.card (Fin (qRun N)))).L →
      Prop) [DecidablePred accM], GapTest (7 * cC / 40) (cC / 4) accM → ∀ m : ℕ,
        (runGLaw ε₀ M τ wt K accM m).P {p | RunGFails ε₀ M τ wt K accM m p} ≤
          (PofG kStart ε₀ + 1 : ℕ) * (1 / 2) ^ m + nLev (runD N) * (9 / 70) ^ m ∧
        (runGLaw ε₀ M τ wt K accM m).E (fun p => runCost ε₀ M τ wt K accM m eM wM p.2) ≤
          (PofG kStart ε₀ + 1 : ℕ) * (8 * (Fintype.card (Fin (qRun N)) + 1 : ℕ) *
            (((Fintype.card (Fin (qRun N)) + 1 : ℕ) : ℝ) + 1) * 4 ^ (Fintype.card (Fin (qRun N)) + 1) *
            BitsMax (Sq (Fintype.card (Fin (qRun N)))) cC (runE ε₀ (N := N) eM)
              (runW ε₀ (N := N) eM wM)) ∧
        (runGLaw ε₀ M τ wt K accM m).E (fun p => drawCount m (runD N) p.1) ≤
          nLev (runD N) * (70 / 61) ∧
        (runGLaw ε₀ M τ wt K accM m).E (fun p => checkCount m (runD N) p.1) ≤
          70 / 61 * (CchkG * N ^ 7) ∧
        (∀ p : Draws m (runD N) × RunOut ε₀ (N := N) K m,
          ∀ Y ∈ stageStates (nextTgt accM (σC (hSrun N) τ) wt K m) (runY0 ε₀ M)
            (PofG kStart ε₀ + 1) p.2,
          ‖Y‖ ≤ 1 ∧ MatRE (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM) (((cC : ℝ) : ℂ) • Y)) ∧
        ∀ (p : Draws m (runD N) × RunOut ε₀ (N := N) K m) (ρ : RouteChoice (runD N)),
          routeOf m (runD N) p.1 = some ρ → ¬ RunFails ε₀ M τ wt K accM m p.2 →
          (∀ j ≤ PofG kStart ε₀,
            Xt (hSrun N) (runX (hSrun N) τ
                (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
                (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
                (X0 ε₀ (qRun N) M) j) =
              stageAt (nextTgt accM (σC (hSrun N) τ) wt K m) (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2 j ∧
            ∃ i, firstAcc (accR accM (σC (hSrun N) τ) wt K
                (stageAt (nextTgt accM (σC (hSrun N) τ) wt K m) (runY0 ε₀ M) (PofG kStart ε₀ + 1)
                  p.2 j))
                m (outAt (attD (dPair (hSrun N) τ wt K) m) (PofG kStart ε₀ + 1) p.2 j) =
              some (i, runPair (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2 j)) ∧
          Implements (runCircOut ε₀ M τ wt K accM m p ρ) (cleanEmb _ _) (Vrun (hSrun N) τ
              (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
              (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
              (X0 ε₀ (qRun N) M) ε₀) ∧
          ((runCircOut ε₀ M τ wt K accM m p ρ).tcount : ℝ) ≤ CrunTG ε₀ * N ∧
          (Fintype.card ((Fin (qRun N) ⊕ Anc (PofG kStart ε₀)
            (concWork (Fintype.card (Fin (qRun N))))) ⊕
            Tmp (PofG kStart ε₀) (LofG kStart ε₀)
              (runTG ε₀ M τ (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
                (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2) ρ)
              (concWork (Fintype.card (Fin (qRun N))))) : ℝ) ≤ CrunTG ε₀ * N ∧
          (emitOut ε₀ M τ wt K accM m p ρ).circ = runCircOut ε₀ M τ wt K accM m p ρ ∧
          ((emitOut ε₀ M τ wt K accM m p ρ).size : ℝ) ≤ CrunDG ε₀ * N ^ 4 ∧
          ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ rhoD ε₀ →
            DiamondLE (Vrun (hSrun N) τ
                (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
                (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
                (X0 ε₀ (qRun N) M) ε₀ *
                dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))))
              (dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))) *
                U) ε₀

theorem returnedCircuits {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) (q₁ : ℕ) :
    ReturnedCircuits ε₀ q₁ :=
  compile_fixed_error hε0 hε q₁

theorem compilerStages : CompilerStages eStart kStart :=
  compiler_stages eStart_ge kStart_ge kStart_spec

theorem oneRunStatement {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) : OneRunStatement ε₀ :=
  fun {_} hN {_} {_} M hMd hM τ wt K accM _ hT m => one_run hε0 hε hN M hMd hM τ wt K accM hT m

theorem runStatement {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) : RunStatement ε₀ :=
  fun {_} hN {_} {_} M hMd hM τ wt K accM _ hT m => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := one_run_graphs hε0 hε hN M hMd hM τ wt K accM hT m
    exact ⟨h1, h2, h3, run_checks ε₀ hN M τ wt K accM m, h4, h5⟩

theorem routingGraphs : RoutingGraphs := by
  refine ⟨towerCounts_routes, fun S => ⟨?_, fun n => ⟨?_, ?_⟩⟩,
    fun m hh nbr => ⟨BatchW.graphOK_iff_check m hh nbr, fun _ hc a => BatchW.checkBank_spec hc a⟩,
    BatchW.checkOps_le⟩
  · exact le_trans (by norm_num) S.P_graph_ge
  · exact (S.E_draws_le n).trans (by norm_num)
  · obtain ⟨h1, h2⟩ := S.P_draws_fail n
    exact h1.trans h2

/-- **Formalised parts of Theorem 1.2** including the returned circuits (correctness, linear
counts, `O(N⁴)` description), the stages of the compiler for the schedule of the construction
(expected bit cost, return probability, soundness), the routing graphs (the tower bounds for
every tested choice, success probability `≥ 1/2` and at most two draws in expectation), and one
run of the compiler on a dyadic input **with its routing graphs** (one law: return probability,
expected bit cost at the certified sizes of its residuals, expected number of graph draws, and
the explicit circuit of every returned outcome, built from its accepted graphs, words and
samples). -/
theorem compiler_theorem {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) (q₁ : ℕ) :
    ReturnedCircuits ε₀ q₁ ∧ CompilerStages eStart kStart ∧ RoutingGraphs ∧
      RunStatement ε₀ :=
  ⟨returnedCircuits hε0 hε q₁, compilerStages, routingGraphs, runStatement hε0 hε⟩

end Compile

end Graded
