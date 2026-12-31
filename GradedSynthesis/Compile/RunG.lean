import GradedSynthesis.Compile.Run

/-!
# Theorem 2.2: the circuit of one run, built from the routing graphs that it accepted

`Compile.compile_run` states that the circuit of a run **exists**. Here it is an explicit
function of the run's data, including the routing graphs:

* `runD N`: the tower description of the programs on `qRun N` data qubits (public data, from
  `Count.towerCounts_routes`); `runD_spec`: the bounds of Section 7 hold for `(runD N).reroute ρ`
  for **every** choice `ρ` of tested routing graphs;
* `runCF`, `runCA`: the explicit family circuits of a run (`Root.famCF`, `Root.famCA`) on the
  tower `(runD N).reroute ρ`, whose level circuits are `Tower.towerCons` of that tower: every
  coded call is `CodedCall.circ` of its spec with the graph of `ρ` at its level;
* **`runCircG ε₀ M τ θ ω ρ`**: the circuit of the run with stage data `(θ, ω)` and routing graphs
  `ρ`: the relabelled amplified circuit of the two family circuits (`runCircOf`);
* **`compile_runG`**: for every choice `ρ` of tested graphs, `runCircG` implements `Vrun` exactly,
  with `T, W ≤ CrunTG ε₀ · N`, the emitted description `emitRun` (it decodes to the
  circuit and has size at most `CrunDG ε₀ · N⁴`), and full-output
  error `ε₀` for every unitary within `ρ₀` of `M`.

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Filter
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Compile

open Prog Root Count Sec4 Sec4.Sched Layout Tower Node

/-! ### The tower description of a run -/

lemma routes_spec : ∀ q, QtG ≤ q → (Sq q).OK → ∃ (T w : ℕ) (D : TDq q T w),
    ∀ ρ : RouteChoice D, TowerBoundD q CtG (D.reroute ρ) :=
  Count.towerCounts_routes.choose_spec.choose_spec.2

lemma QtG_le (N : ℕ) : QtG ≤ Fintype.card (Fin (qRun N)) := by
  have := Qrun_le N; unfold Qrun at this; omega

lemma QfC_le (N : ℕ) : QfC ≤ Fintype.card (Fin (qRun N)) := by
  have := Qrun_le N; unfold Qrun at this; omega

/-- The triple count of the top level of the tower description of a run. -/
noncomputable def runTT (N : ℕ) : ℕ := (routes_spec _ (QtG_le N) (hSrun N)).choose

/-- The event width of the top level of the tower description of a run. -/
noncomputable def runTW (N : ℕ) : ℕ := (routes_spec _ (QtG_le N) (hSrun N)).choose_spec.choose

/-- **The tower description of a run** on `qRun N` data qubits: public data (the levels'
tilings, banks and sizes), with routing graphs of its own that a run replaces by the graphs it
accepts. -/
noncomputable def runD (N : ℕ) : TDq (Fintype.card (Fin (qRun N))) (runTT N) (runTW N) :=
  (routes_spec _ (QtG_le N) (hSrun N)).choose_spec.choose_spec.choose

/-- **The bounds of Section 7 for every choice of tested routing graphs.** -/
lemma runD_spec (N : ℕ) (ρ : RouteChoice (runD N)) :
    TowerBoundD (Fintype.card (Fin (qRun N))) CtG ((runD N).reroute ρ) :=
  (routes_spec _ (QtG_le N) (hSrun N)).choose_spec.choose_spec.choose_spec ρ

/-! ### The circuit of a run -/

/-- The value at the stage selected by a label (`labW`). -/
noncomputable def labSel (ε₀ : ℝ) {α : Type*} (f : ℕ → α) (x : Bits (Fin (LofG kStart ε₀))) : α :=
  f (min (labelDec x) (PofG kStart ε₀))

section RunG

variable (ε₀ : ℝ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (τ : ℕ → ℝ)
  (θ : ℕ → (Sq (Fintype.card (Fin (qRun N)))).WC)
  (ω : ℕ → Sec5.Samp (Sq (Fintype.card (Fin (qRun N)))).shape
    (Sq (Fintype.card (Fin (qRun N)))).L)
  (ρ : RouteChoice (runD N))

/-- The targets of the label family of a run. -/
noncomputable def runTgt (x : Bits (Fin (LofG kStart ε₀))) :
    Matrix (Bits (Fin (qRun N))) (Bits (Fin (qRun N))) ℂ :=
  runX (hSrun N) τ θ ω (X0 ε₀ (qRun N) M) (min (labelDec x) (PofG kStart ε₀))

/-- **The consumption data of the tower of a run with the graphs `ρ`.** -/
noncomputable def runCons : ConsFam (towq ((runD N).reroute ρ)) :=
  towerCons (Sq (Fintype.card (Fin (qRun N)))).bexp
    ((Sq (Fintype.card (Fin (qRun N)))).gexp cC) (nbW (Sq (Fintype.card (Fin (qRun N)))).n)
    ((runD N).reroute ρ)

/-- The temporaries of the family circuits of a run. -/
noncomputable def runTG : ℕ :=
  famTF (hSrun N) τ ((runD N).reroute ρ) (runTgt ε₀ M τ θ ω) (labSel ε₀ θ) (labSel ε₀ ω)
      (runCons ρ) false +
    famTF (hSrun N) τ ((runD N).reroute ρ) (runTgt ε₀ M τ θ ω) (labSel ε₀ θ) (labSel ε₀ ω)
      (runCons ρ) true

/-- **The forward family circuit of a run**, on the tower with the graphs `ρ`. -/
noncomputable def runCF : Circ ((Fin (LofG kStart ε₀) ⊕ Q (qRun N)
    (concWork (Fintype.card (Fin (qRun N))))) ⊕ Fin (runTG ε₀ M τ θ ω ρ)) :=
  famCF (hSrun N) τ ((runD N).reroute ρ) (runTgt ε₀ M τ θ ω) (labSel ε₀ θ) (labSel ε₀ ω)
    (runCons ρ)

/-- **The actual-adjoint family circuit of a run**, on the tower with the graphs `ρ`. -/
noncomputable def runCA : Circ ((Fin (LofG kStart ε₀) ⊕ Q (qRun N)
    (concWork (Fintype.card (Fin (qRun N))))) ⊕ Fin (runTG ε₀ M τ θ ω ρ)) :=
  famCA (hSrun N) τ ((runD N).reroute ρ) (runTgt ε₀ M τ θ ω) (labSel ε₀ θ) (labSel ε₀ ω)
    (runCons ρ)

/-- **The circuit of a run** with stage data `(θ, ω)` and routing graphs `ρ`: the relabelled
`k`-fold cubic amplification of the combination circuits of the two family circuits. -/
noncomputable def runCircG :
    Circ ((Fin (qRun N) ⊕ Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))) ⊕
      Tmp (PofG kStart ε₀) (LofG kStart ε₀) (runTG ε₀ M τ θ ω ρ)
        (concWork (Fintype.card (Fin (qRun N))))) :=
  runCircOf ε₀ (runCF ε₀ M τ θ ω ρ) (runCA ε₀ M τ θ ω ρ)

end RunG

/-! ### The constants -/

/-- The family constant of a run with explicit circuits. -/
noncomputable def C0G : ℝ := max Cwork (100 * CtG + CwC + 100)

/-- The description constant of the family circuits of a run with explicit circuits. -/
noncomputable def CdG : ℝ := 9 * CtG + 32 * CtG ^ 2

/-- **The count constant of a run with explicit circuits**: `T, W ≤ CrunTG ε₀ · N`. -/
noncomputable def CrunTG (ε₀ : ℝ) : ℝ := CfixG kStart C0G Qrun ε₀

/-- **The description constant of a run with explicit circuits**: size `≤ CrunDG ε₀ · N⁴`. -/
noncomputable def CrunDG (ε₀ : ℝ) : ℝ := CdescG kStart C0G CdG Qrun ε₀

/-! ### The description emitter -/

section Emit

variable (ε₀ : ℝ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (τ : ℕ → ℝ)
  (θ : ℕ → (Sq (Fintype.card (Fin (qRun N)))).WC)
  (ω : ℕ → Sec5.Samp (Sq (Fintype.card (Fin (qRun N)))).shape
    (Sq (Fintype.card (Fin (qRun N)))).L)
  (ρ : RouteChoice (runD N))

/-- The description bound of the family circuits of a run (additional to Proposition 7.6, for the
tower bounds of `runD N`). -/
lemma runFam_desc_le :
    prepSz (LofG kStart ε₀) (towq (q := Fintype.card (Fin (qRun N))) ((runD N).reroute ρ)).width +
        (towq (q := Fintype.card (Fin (qRun N))) ((runD N).reroute ρ)).scost (LofG kStart ε₀ / 2)
          ((LofG kStart ε₀ + 1) / 2) ≤
      CdG * (2 ^ qRun N) ^ 4 * 2 ^ LofG kStart ε₀ := by
  have h := family_desc_le (D := Fin (qRun N)) ((runD N).reroute ρ) CtG_nonneg (runD_spec N ρ)
    (LofG kStart ε₀)
  have e : (2 : ℝ) ^ Fintype.card (Fin (qRun N)) = 2 ^ qRun N := by rw [Fintype.card_fin]
  rw [e] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **The description of the forward family circuit of a run** (`famDescF`), with its
description bound for the tower bounds of `runD N`. -/
noncomputable def runDF :
    Describes (runCF ε₀ M τ θ ω ρ) (CdG * (2 ^ qRun N) ^ 4 * 2 ^ LofG kStart ε₀) :=
  Describes.mono (c := runCF ε₀ M τ θ ω ρ)
    (famDescF (hSrun N) τ ((runD N).reroute ρ) (runTgt ε₀ M τ θ ω) (labSel ε₀ θ) (labSel ε₀ ω)
      (runCons ρ)) (runFam_desc_le ε₀ ρ)

set_option maxHeartbeats 1000000 in
/-- **The description of the actual-adjoint family circuit of a run** (`famDescA`). -/
noncomputable def runDA :
    Describes (runCA ε₀ M τ θ ω ρ) (CdG * (2 ^ qRun N) ^ 4 * 2 ^ LofG kStart ε₀) :=
  Describes.mono (c := runCA ε₀ M τ θ ω ρ)
    (famDescA (hSrun N) τ ((runD N).reroute ρ) (runTgt ε₀ M τ θ ω) (labSel ε₀ θ) (labSel ε₀ ω)
      (runCons ρ)) (runFam_desc_le ε₀ ρ)

/-- The description of the circuit of a run: the description of the `k`-fold cubic
amplification of the two family descriptions, relabelled. -/
noncomputable def runDesc :=
  (describes_ampC (two_le_PofG ε₀) (runDF ε₀ M τ θ ω ρ) (runDA ε₀ M τ θ ω ρ) kStart).1.map
    (Sum.map relabel id)

/-- **The description emitter of a run**: the description (gate lists,
teleportations with their correction rules given by binary polynomials, sequencing) of the
circuit of a run, an explicit function of the public data `runD N`, the accepted routing graphs
`ρ` (whose links are those found by the routing checker) and the stage data `(θ, ω)`. It
contains the correction rules, not their values on the records. -/
noncomputable def emitRun := (runDesc ε₀ M τ θ ω ρ).D

/-- **The emitted description decodes to the circuit of the run.** -/
theorem emitRun_circ : (emitRun ε₀ M τ θ ω ρ).circ = runCircG ε₀ M τ θ ω ρ :=
  (runDesc ε₀ M τ θ ω ρ).circ_eq

end Emit

/-! ### Theorem 2.2 for the circuit of a run -/

set_option maxHeartbeats 1000000 in
/-- **The circuit of a returned run, built from its accepted routing graphs** (Theorem 2.2). For
every `N ≥ 2`, every `N × N` matrix `M` within the dyadic radius `ρ₀` of a unitary, all stage
data `(θ, ω)` on `qRun N` data qubits with admissible word choices whose `P + 1` clean blocks pass
`‖B_j − c X_j‖ ≤ c/4`, and **every** choice `ρ` of routing graphs passing the tests of the coded
levels of `runD N`: the explicit circuit `runCircG ε₀ M τ θ ω ρ` implements `Vrun` exactly, has
worst-record non-Clifford count and width at most `CrunTG ε₀ · N`, the emitted description
`emitRun ε₀ M τ θ ω ρ` decodes to it and has size at
most `CrunDG ε₀ · N⁴`, and its full-output channel is `ε₀`-close to the ideal clean output of
every unitary `U` with `‖M − U‖ ≤ ρ₀`. -/
theorem compile_runG {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N)
    (M : Matrix (Fin N) (Fin N) ℂ)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) (τ : ℕ → ℝ)
    (θ : ℕ → (Sq (Fintype.card (Fin (qRun N)))).WC)
    (hθ : ∀ j, (Sq (Fintype.card (Fin (qRun N)))).WordsOK (σC (hSrun N) τ) (θ j) cC)
    (ω : ℕ → Sec5.Samp (Sq (Fintype.card (Fin (qRun N)))).shape
      (Sq (Fintype.card (Fin (qRun N)))).L)
    (hroot : ∀ j ≤ PofG kStart ε₀,
      ‖cblk (runProg (hSrun N) τ θ ω (X0 ε₀ (qRun N) M) j) -
        ((cC : ℝ) : ℂ) • runX (hSrun N) τ θ ω (X0 ε₀ (qRun N) M) j‖ ≤ cC / 4)
    (ρ : RouteChoice (runD N)) :
    N ≤ 2 ^ qRun N ∧
    Implements (runCircG ε₀ M τ θ ω ρ) (cleanEmb _ _)
      (Vrun (hSrun N) τ θ ω (X0 ε₀ (qRun N) M) ε₀) ∧
    ((runCircG ε₀ M τ θ ω ρ).tcount : ℝ) ≤ CrunTG ε₀ * N ∧
    (Fintype.card ((Fin (qRun N) ⊕ Anc (PofG kStart ε₀)
      (concWork (Fintype.card (Fin (qRun N))))) ⊕
      Tmp (PofG kStart ε₀) (LofG kStart ε₀) (runTG ε₀ M τ θ ω ρ)
        (concWork (Fintype.card (Fin (qRun N))))) : ℝ) ≤ CrunTG ε₀ * N ∧
    (emitRun ε₀ M τ θ ω ρ).circ = runCircG ε₀ M τ θ ω ρ ∧
    ((emitRun ε₀ M τ θ ω ρ).size : ℝ) ≤ CrunDG ε₀ * N ^ 4 ∧
    ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ rhoD ε₀ →
      DiamondLE (Vrun (hSrun N) τ θ ω (X0 ε₀ (qRun N) M) ε₀ *
          dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))))
        (dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))) *
          U) ε₀ := by
  obtain ⟨hNk, hlt, -⟩ := Params.clog_facts hN
  have hNq : N ≤ 2 ^ qRun N := hNk.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have h2q : 2 ^ qRun N ≤ 2 * N + 2 ^ Qrun := by
    have hg : 0 < 2 ^ Qrun := pow_pos (by norm_num) _
    rcases le_total (Nat.clog 2 N) Qrun with h | h
    · rw [qRun, max_eq_right h]; omega
    · rw [qRun, max_eq_left h]; omega
  -- the targets of the label family are contractions
  have hc : 0 < cC := cAmp_pos kStart
  obtain ⟨U₀, hU₀, hMU₀⟩ := hM
  obtain ⟨hX1', -⟩ := X0_facts (q := qRun N) hε0 hε hNq (M := M)
  have hX₀1 : ‖X0 ε₀ (qRun N) M‖ ≤ 1 := hX1' U₀ hU₀ hMU₀
  have hB : ∀ j ≤ PofG kStart ε₀, ‖cblk (runProg (hSrun N) τ θ ω (X0 ε₀ (qRun N) M) j) -
      ((cC : ℝ) : ℂ) • residS cC (fun j => cblk (runProg (hSrun N) τ θ ω (X0 ε₀ (qRun N) M) j))
        (X0 ε₀ (qRun N) M) j‖ ≤ cC / 4 := by
    intro j hj
    rw [← runX_eq]
    exact hroot j hj
  obtain ⟨hcontr, -⟩ :=
    residS_contr hc (fun j => cblk (runProg (hSrun N) τ θ ω (X0 ε₀ (qRun N) M) j)) hX₀1 hB
  have htgt : ∀ x : Bits (Fin (LofG kStart ε₀)), ‖runTgt ε₀ M τ θ ω x‖ ≤ 1 := by
    intro x
    unfold runTgt
    rw [runX_eq]
    exact hcontr _ (by omega)
  -- the explicit family circuits on the tower with the graphs `ρ`
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := sampFamilyC.choose_spec.choose_spec.2 CtG CtG_nonneg
    (Fin (qRun N)) (QfC_le N) (hSrun N) ((runD N).reroute ρ) (runD_spec N ρ) (runCons ρ) τ
    (LofG kStart ε₀) (runTgt ε₀ M τ θ ω) htgt (labSel ε₀ θ) (fun x => hθ _) (labSel ε₀ ω)
  have hcard : (2 : ℝ) ^ Fintype.card (Fin (qRun N)) = 2 ^ qRun N := by rw [Fintype.card_fin]
  rw [hcard] at h3 h4 h5
  have hpos : 0 ≤ (2 : ℝ) ^ qRun N * Real.sqrt (2 ^ LofG kStart ε₀) := by positivity
  have hC := mul_le_mul_of_nonneg_right (le_max_right Cwork (100 * CtG + CwC + 100)) hpos
  have har0 : (concWork (Fintype.card (Fin (qRun N))) : ℝ) ≤ C0G * 2 ^ qRun N := by
    have h := concWork_le.choose_spec.2 (Fintype.card (Fin (qRun N)))
    rw [hcard] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨g1, g2, g3, g4, g5⟩ := compile_runQC hε0 hε hN (hSrun N) hNq h2q M ⟨U₀, hU₀, hMU₀⟩ τ θ
    ω hroot (runCF ε₀ M τ θ ω ρ) (runCA ε₀ M τ θ ω ρ) h1 h2 (h3.trans hC) (h4.trans hC)
    (h5.trans hC) (runDF ε₀ M τ θ ω ρ) (runDA ε₀ M τ θ ω ρ) har0
  exact ⟨hNq, g1, g2, g3, emitRun_circ ε₀ M τ θ ω ρ, g4, g5⟩

end Compile

end Graded
