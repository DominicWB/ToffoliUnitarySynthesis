import GradedSynthesis.Compile.OneRun
import GradedSynthesis.Compile.RunG
import GradedSynthesis.Tower.Draws

/-!
# Theorem 1.2: one run of the compiler, with the routing graphs that it accepts

One run of the compiler of Theorem 1.2 on a dyadic input `M`, including its routing graphs, is one
finite law `runGLaw`: the graph draws of the run's tower description `runD N` (`m` independent
uniform draws at every coded level, `Tower.drawLaw`), independent of the `P + 1` dependent stages
of `runLaw` (`Compile/OneRun.lean`). From an outcome `p`:

* `routeOf m (runD N) p.1`: the accepted routing graphs (the first passing draw at every coded
  level);
* `runθ p.2`, `runω p.2`: the words of the accepted tables and the accepted samples of the stages;
* **`runCircG ε₀ M τ (runθ p.2) (runω p.2) ρ`**: the circuit built from these data
  (`Compile/RunG.lean`): the tower `(runD N).reroute ρ` with the accepted graphs, its level
  circuits `Tower.towerCons` (every coded call is `CodedCall.circ` of its spec with the accepted
  graph of its level, `Call.codedCallsD_c`), the explicit family circuits and the amplified
  circuit.

**`one_run_graphs`** (Theorem 1.2 for one run): for every `N ≥ 2`, every dyadic `M` (exponent
`eM`, width `wM`) within `ρ₀` of a unitary, all public data and every gap root test, the **same**
law satisfies

1. the run fails to return (some coded level has no passing graph, or some stage has no accepted
   attempt) with probability at most `(P + 1) 2^{−m} + nLev · (9/70)^m`;
2. its expected bit cost (`runCost`, the cost model at the certified sizes of the visited
   residuals) is at most `(P + 1) · 8n(n + 1) 4^n BitsMax(runE, runW)`;
3. its expected number of graph draws is at most `nLev · 70/61` (`nLev` coded levels);
4. every visited root target `c Y` has exponent `runE` and width at most `runW`;
5. on **every** returned outcome `p`, with accepted graphs `ρ`: the targets of the stage
   programmes are those visited by the run, each stage uses the words and sample of its accepted
   attempt, and the circuit **`runCircG … ρ`** implements `Vrun (runθ p.2) (runω p.2)` exactly,
   with `T, W ≤ CrunTG ε₀ · N`, the emitted description `emitOut` (decoding to it, size at most
   `CrunDG ε₀ · N⁴`), and full-output
   channel `ε₀`-close to the ideal clean output of every unitary within `ρ₀` of `M`.

The circuit of part 5 is not a witness of an existential statement: it is the explicit function
`runCircG` of the outcome's accepted graphs, words and samples.
-/

open Matrix Filter
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Compile

open Prog Root Count Sec4 Sec5 Layout Exact Tower

section RunGraphs

variable (ε₀ : ℝ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (τ : ℕ → ℝ)
  (wt : (Sq (Fintype.card (Fin (qRun N)))).WordTests cC)
  (K : Finset (Sq (Fintype.card (Fin (qRun N)))).Key)
  (accM : Mat (Sq (Fintype.card (Fin (qRun N)))).shape (Sq (Fintype.card (Fin (qRun N)))).L → Prop)
  [DecidablePred accM] (m : ℕ)

/-- The outcomes of the stages of a run. -/
abbrev RunOut : Type :=
  Att (Att ((Sq (Fintype.card (Fin (qRun N)))).Tab K ×
    Samp (Sq (Fintype.card (Fin (qRun N)))).shape (Sq (Fintype.card (Fin (qRun N)))).L) m)
    (PofG kStart ε₀ + 1)

/-- **The law of one run with its routing graphs**: the graph draws of the run's tower
description (`m` per coded level) and, independently, the `P + 1` stages. -/
noncomputable def runGLaw : FinLaw (Draws m (runD N) × RunOut ε₀ (N := N) K m) :=
  (drawLaw m (runD N)).prod (runLaw ε₀ M τ wt K accM m)

/-- **The run fails to return**: some coded level has no passing graph, or some stage has `m`
rejected attempts. -/
def RunGFails (p : Draws m (runD N) × RunOut ε₀ (N := N) K m) : Prop :=
  routeOf m (runD N) p.1 = none ∨ RunFails ε₀ M τ wt K accM m p.2

/-- **The circuit of an outcome** with accepted graphs `ρ`: built from `ρ` and from the words and
samples accepted in the outcome's stages. -/
noncomputable def runCircOut (p : Draws m (runD N) × RunOut ε₀ (N := N) K m)
    (ρ : RouteChoice (runD N)) :=
  runCircG ε₀ M τ (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
    (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2) ρ

/-- **The description emitted for a returned outcome** `p` with accepted graphs `ρ`
(`emitRun` at the outcome's stage data). -/
noncomputable def emitOut (p : Draws m (runD N) × RunOut ε₀ (N := N) K m)
    (ρ : RouteChoice (runD N)) :=
  emitRun ε₀ M τ (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
    (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2) ρ

end RunGraphs

set_option maxHeartbeats 2000000 in
/-- **Theorem 1.2 for one run of the compiler, with its routing graphs.** For every
`ε₀ ∈ (0, 1/2]`, every `N ≥ 2`, every `N × N` matrix `M` with dyadic coordinates (exponent `eM`,
width `wM`) within the dyadic radius `ρ₀` of a unitary, all public data (`τ`, `wt`, `K`), every
root test with the gap `[7c/40, c/4]` and every cap `m` on the attempts, the law `runGLaw`
satisfies: failure to return with probability at most `(P + 1) 2^{−m} + nLev · (9/70)^m`;
expected bit cost at most `(P + 1) · 8n(n + 1) 4^n BitsMax(runE, runW)` (`n = qRun N + 1`);
expected number of graph draws at most `nLev · 70/61`; every visited root target of size
`(runE, runW)`; and on every returned outcome, with accepted graphs `ρ`, the identification of the
stage programmes with the run and the properties of the explicit circuit
`runCircOut … p ρ = runCircG ε₀ M τ (runθ p.2) (runω p.2) ρ`. -/
theorem one_run_graphs {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N)
    {eM wM : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hMd : MatRE eM wM M)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) (τ : ℕ → ℝ)
    (wt : (Sq (Fintype.card (Fin (qRun N)))).WordTests cC)
    (K : Finset (Sq (Fintype.card (Fin (qRun N)))).Key)
    (accM : Mat (Sq (Fintype.card (Fin (qRun N)))).shape (Sq (Fintype.card (Fin (qRun N)))).L →
      Prop) [DecidablePred accM] (hT : GapTest (7 * cC / 40) (cC / 4) accM) (m : ℕ) :
    (runGLaw ε₀ M τ wt K accM m).P {p | RunGFails ε₀ M τ wt K accM m p} ≤
      (PofG kStart ε₀ + 1 : ℕ) * (1 / 2) ^ m + nLev (runD N) * (9 / 70) ^ m ∧
    (runGLaw ε₀ M τ wt K accM m).E (fun p => runCost ε₀ M τ wt K accM m eM wM p.2) ≤
      (PofG kStart ε₀ + 1 : ℕ) * (8 * (Fintype.card (Fin (qRun N)) + 1 : ℕ) *
        (((Fintype.card (Fin (qRun N)) + 1 : ℕ) : ℝ) + 1) * 4 ^ (Fintype.card (Fin (qRun N)) + 1) *
        BitsMax (Sq (Fintype.card (Fin (qRun N)))) cC (runE ε₀ (N := N) eM)
          (runW ε₀ (N := N) eM wM)) ∧
    (runGLaw ε₀ M τ wt K accM m).E (fun p => drawCount m (runD N) p.1) ≤
      nLev (runD N) * (70 / 61) ∧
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
            U) ε₀ := by
  obtain ⟨hF, hE, hY, hret⟩ := one_run hε0 hε hN M hMd hM τ wt K accM hT m
  refine ⟨?_, ?_, ?_, fun p => hY p.2, fun p ρ _ hR => ?_⟩
  · -- failure: the union bound over the two coordinates
    have hsub : {p | RunGFails ε₀ M τ wt K accM m p} ⊆
        {p : Draws m (runD N) × RunOut ε₀ (N := N) K m |
          p.1 ∈ {d | routeOf m (runD N) d = none}} ∪
        {p : Draws m (runD N) × RunOut ε₀ (N := N) K m |
          p.2 ∈ {h | RunFails ε₀ M τ wt K accM m h}} := fun p hp => hp
    calc (runGLaw ε₀ M τ wt K accM m).P {p | RunGFails ε₀ M τ wt K accM m p}
        ≤ (runGLaw ε₀ M τ wt K accM m).P
            ({p : Draws m (runD N) × RunOut ε₀ (N := N) K m |
              p.1 ∈ {d | routeOf m (runD N) d = none}} ∪
            {p : Draws m (runD N) × RunOut ε₀ (N := N) K m |
              p.2 ∈ {h | RunFails ε₀ M τ wt K accM m h}}) := FinLaw.P_mono _ hsub
      _ ≤ (runGLaw ε₀ M τ wt K accM m).P
            {p : Draws m (runD N) × RunOut ε₀ (N := N) K m |
              p.1 ∈ {d | routeOf m (runD N) d = none}} +
          (runGLaw ε₀ M τ wt K accM m).P
            {p : Draws m (runD N) × RunOut ε₀ (N := N) K m |
              p.2 ∈ {h | RunFails ε₀ M τ wt K accM m h}} := FinLaw.P_union_two _ _ _
      _ = (drawLaw m (runD N)).P {d | routeOf m (runD N) d = none} +
          (runLaw ε₀ M τ wt K accM m).P {h | RunFails ε₀ M τ wt K accM m h} := by
          unfold runGLaw
          rw [FinLaw.P_prod_fst, FinLaw.P_prod_snd]
      _ ≤ nLev (runD N) * (9 / 70) ^ m + (PofG kStart ε₀ + 1 : ℕ) * (1 / 2) ^ m :=
          add_le_add (P_routeOf_none m (runD N)) hF
      _ = (PofG kStart ε₀ + 1 : ℕ) * (1 / 2) ^ m + nLev (runD N) * (9 / 70) ^ m := by ring
  · -- the bit cost
    unfold runGLaw
    rw [FinLaw.E_prod_snd]
    exact hE
  · -- the graph draws
    unfold runGLaw
    rw [FinLaw.E_prod_fst]
    exact E_drawCount m (runD N)
  · -- the circuit of a returned outcome
    obtain ⟨hident, -⟩ := hret p.2 hR
    have hqr := Qrun_le N
    have hst : Qst ≤ Fintype.card (Fin (qRun N)) + 1 := by unfold Qrun at hqr; omega
    have hqb : QbE ≤ Fintype.card (Fin (qRun N)) := by unfold Qrun at hqr; omega
    have hqt : Qtab ≤ Fintype.card (Fin (qRun N)) := by unfold Qrun at hqr; omega
    obtain ⟨U₀, hU₀, hMU₀⟩ := hM
    have hNk := (Params.clog_facts hN).1
    have hNq : N ≤ 2 ^ qRun N := hNk.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    have hY₀ : ‖runY0 ε₀ M‖ ≤ 1 := by
      unfold runY0
      rw [norm_Xt]
      exact (X0_facts (q := qRun N) hε0 hε hNq (M := M)).1 U₀ hU₀ hMU₀
    have hA₀ : MatRE (runE ε₀ (N := N) eM) (runW0 ε₀ (N := N) eM wM)
        (((cC : ℝ) : ℂ) • runY0 ε₀ M) := by
      unfold runY0
      rw [← Xt_smul]
      have h1 := MatRE_Xt (hSrun N) (X0_exact ε₀ (q := qRun N) hMd)
      have h2 := h1.lift_le (le_max_left (sExp ε₀ + eM) (Eb (Sq (Fintype.card (Fin (qRun N)))) cC
        (Sq (Fintype.card (Fin (qRun N)))).L))
      exact h2.mono (le_max_left _ _)
    have hE' : Eb (Sq (Fintype.card (Fin (qRun N)))) cC (Sq (Fintype.card (Fin (qRun N)))).L ≤
        runE ε₀ (N := N) eM := le_max_right _ _
    have hw : Wb (Sq (Fintype.card (Fin (qRun N)))) cC (Sq (Fintype.card (Fin (qRun N)))).L +
        (runE ε₀ (N := N) eM - Eb (Sq (Fintype.card (Fin (qRun N)))) cC
          (Sq (Fintype.card (Fin (qRun N)))).L) ≤ runW0 ε₀ (N := N) eM wM := le_max_right _ _
    obtain ⟨-, -, h3⟩ := (compiler_stages_exact eStart_ge kStart_ge kStart_spec).choose_spec
      (Fintype.card (Fin (qRun N)) + 1) hst (σC (hSrun N) τ) wt K accM hT (PofG kStart ε₀ + 1) m
      (runE ε₀ (N := N) eM) (runW0 ε₀ (N := N) eM wM) hE' hw (runY0 ε₀ M) hY₀ hA₀
    have hθ : ∀ T : (Sq (Fintype.card (Fin (qRun N)))).Tab K,
        (Sq (Fintype.card (Fin (qRun N)))).WordsOK (σC (hSrun N) τ)
          ((Sq (Fintype.card (Fin (qRun N)))).tabWC wt (σC (hSrun N) τ) K T) cC :=
      fun T => wordsOK_tab_Sq.choose_spec _ hqt _ wt K T
    have hid := run_identify (hSrun N) hqb τ wt K accM m (X0 ε₀ (qRun N) M)
      (PofG kStart ε₀ + 1) p.2 hR hθ (fun Y hY => (h3 p.2 Y hY).1)
      (fun Y hY => (h3 p.2 Y hY).2.2.2)
    exact ⟨hident, (compile_runG hε0 hε hN M ⟨U₀, hU₀, hMU₀⟩ τ
      (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2) (fun j => hθ _)
      (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) p.2)
      (fun j hj => (hid j (by omega)).2.2) ρ).2⟩

end Compile

end Graded
