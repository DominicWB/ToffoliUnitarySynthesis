import GradedSynthesis.Tower.Reroute

/-!
# The public layout and the attached routers

A coded call spec (`SpecW`) contains, besides its public layout (the tiling, the bank and the
number `k` of intermediate positions), a routing graph `rt` that passes the bank's tests. Here the
two are separated:

* `LayoutW`: **the public layout** of a coded level — everything of a spec but the graph, with
  the size condition `30 R h ≤ 4^k` of the routing lemma;
* `LayoutW.passes g`: **the routing checker** (bipartite matching, `Router.check`) on both lists
  of every alternative of the bank, a Boolean; `passes_iff`: it decides the tests;
* **`LayoutW.attach g hg`**: the spec obtained by attaching a graph that passes the checker;
  `LayoutW.P_passes`: a uniformly random graph passes with probability at least `61/70`;
* `SpecW.layout`; **`SpecW.reroute_eq_attach`**: rerouting a spec with a tested graph is
  attaching that graph to its layout, and `attach_own`: every spec is its layout with its own
  graph attached;
* the same for towers: `TL` (the public layout of a tower description), `TD.layout`,
  `TL.attach` (a passing graph at every coded level), **`TD.attach_eq_reroute`**: attaching any
  passing graphs to the layout of `D` gives `D.reroute ρ` for the route choice `ρ` of these
  graphs. Every statement proved for the rerouted towers (`tower_costs_reroute`, the compiler's
  circuits for `routeOf … = some ρ`) therefore holds for the layout with **any** graphs that pass
  the checker; no particular graph (in particular not the one stored in `runD`) is used.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Tower

open Node Call Prog LeafCall Bank

/-- **The public layout of a coded level**: a spec without its routing graph. -/
structure LayoutW (Tc wc : ℕ) where
  q : ℕ
  qt : ℕ
  M : ℕ
  R : ℕ
  h : ℕ
  hq : 0 < q
  hqt : 0 < qt
  τ : Fin h ≃ Bank.TileIdx (encWT Tc wc q) qt
  m : Fin (nGrp M q) → Fin h → Fin R × Fin R
  hm : Bank.IsBank m
  k : ℕ
  hh : h ≤ 2 ^ k
  hdraw : 30 * R * h ≤ 4 ^ k

namespace LayoutW

variable {Tc wc : ℕ} (Lw : LayoutW Tc wc)

/-- The graphs on the public intermediate positions: three neighbours per bank position. -/
abbrev Graph : Type := Fin Lw.R → Fin 3 → (Fin Lw.k → Bool)

/-- **The routing checker of the layout**: bipartite matching on both lists of every
alternative of the bank. -/
def passes (g : Lw.Graph) : Bool :=
  decide (∀ a : Fin (nGrp Lw.M Lw.q),
    ((Router.ofGraph Lw.hh g).check (BatchW.lstL Lw.m a)).isSome = true ∧
      ((Router.ofGraph Lw.hh g).check (BatchW.lstR Lw.m a)).isSome = true)

/-- **The checker decides the bank's tests.** -/
theorem passes_iff (g : Lw.Graph) : Lw.passes g = true ↔ BatchW.GraphOK Lw.m Lw.hh g := by
  unfold passes BatchW.GraphOK BatchW.Tests
  simp only [decide_eq_true_eq, Router.check_isSome_iff]

/-- **The spec of a graph that passes the checker.** -/
@[reducible] def attach (g : Lw.Graph) (hg : Lw.passes g = true) : SpecW Tc wc where
  q := Lw.q
  qt := Lw.qt
  M := Lw.M
  R := Lw.R
  h := Lw.h
  hq := Lw.hq
  hqt := Lw.hqt
  τ := Lw.τ
  m := Lw.m
  hm := Lw.hm
  rt := Router.ofGraph Lw.hh g
  hrt := (Lw.passes_iff g).1 hg
  hdraw := Lw.hdraw

/-- **A uniformly random graph passes the checker with probability at least `61/70`.** -/
theorem P_passes : 61 / 70 ≤ (graphLaw Lw.R Lw.k).P {g | Lw.passes g = true} := by
  refine (BatchW.P_tests_ge Lw.m Lw.hm Lw.hdraw Lw.hh).trans (FinLaw.P_mono _ fun g hg => ?_)
  exact (Lw.passes_iff g).2 hg

end LayoutW

/-- **The public layout of a spec.** -/
@[reducible] def SpecW.layout {Tc wc : ℕ} (S : SpecW Tc wc) : LayoutW Tc wc where
  q := S.q
  qt := S.qt
  M := S.M
  R := S.R
  h := S.h
  hq := S.hq
  hqt := S.hqt
  τ := S.τ
  m := S.m
  hm := S.hm
  k := S.rt.k
  hh := S.rt.hh
  hdraw := S.hdraw

/-- **Rerouting a spec with a tested graph is attaching the graph to its layout.** -/
theorem SpecW.reroute_eq_attach {Tc wc : ℕ} (S : SpecW Tc wc) (g : S.Graph) :
    S.reroute g = S.layout.attach g.1 ((S.layout.passes_iff g.1).2 g.2) := rfl

/-- **Every spec is its layout with its own graph attached.** -/
theorem SpecW.attach_own {Tc wc : ℕ} (S : SpecW Tc wc) :
    S.layout.attach S.rt.nbr ((S.layout.passes_iff S.rt.nbr).2 S.hrt) = S := rfl

/-- The layout of an attached spec is the layout. -/
theorem LayoutW.layout_attach {Tc wc : ℕ} (Lw : LayoutW Tc wc) (g : Lw.Graph)
    (hg : Lw.passes g = true) : (Lw.attach g hg).layout = Lw := rfl

/-! ### Towers -/

variable {K : ℕ} {hc jc : ℕ → ℕ}

/-- **The public layout of a tower description**: the leaf and the public layouts of its coded
levels. -/
inductive TL (K : ℕ) (hc jc : ℕ → ℕ) : ℕ → ℕ → ℕ → Type
  | leaf (ah al : ℕ) (eAd : AdG (hc 0) (jc 0) ≃ Fin ah ⊕ Fin al) :
      TL K hc jc 1 ((csOf (hc 0)).length * Fintype.card (Fin 2)) (wd ah al K)
  | node {H Tc wc : ℕ} (D : TL K hc jc H Tc wc) (Lw : LayoutW Tc wc)
      (hM : Lw.M = Fintype.card (AltG (hc H) (jc H))) :
      TL K hc jc (H + 1) (csOf (hc H)).length (Lw.R * Lw.qt)

/-- **The public layout of a tower description.** -/
def TD.layout : {H T w : ℕ} → TD K hc jc H T w → TL K hc jc H T w
  | _, _, _, .leaf ah al eAd => .leaf ah al eAd
  | _, _, _, .node D S hM => .node D.layout S.layout hM

/-- A graph for every coded level of a layout. -/
def TL.Graphs : {H T w : ℕ} → TL K hc jc H T w → Type
  | _, _, _, .leaf _ _ _ => Unit
  | _, _, _, .node D Lw _ => TL.Graphs D × Lw.Graph

/-- The graphs pass the checker at every coded level. -/
def TL.Passes : {H T w : ℕ} → (L : TL K hc jc H T w) → L.Graphs → Prop
  | _, _, _, .leaf _ _ _, _ => True
  | _, _, _, .node D Lw _, gs => TL.Passes D gs.1 ∧ Lw.passes gs.2 = true

/-- **The tower description of a layout with graphs that pass the checker.** -/
def TL.attach : {H T w : ℕ} → (L : TL K hc jc H T w) → (gs : L.Graphs) → L.Passes gs →
    TD K hc jc H T w
  | _, _, _, .leaf ah al eAd, _, _ => .leaf ah al eAd
  | _, _, _, .node D Lw hM, gs, hgs => .node (TL.attach D gs.1 hgs.1) (Lw.attach gs.2 hgs.2) hM

/-- The route choice of passing graphs. -/
def TD.choiceOf : {H T w : ℕ} → (D : TD K hc jc H T w) → (gs : D.layout.Graphs) →
    D.layout.Passes gs → RouteChoice D
  | _, _, _, .leaf _ _ _, _, _ => ()
  | _, _, _, .node D S _, gs, hgs =>
    (TD.choiceOf D gs.1 hgs.1, ⟨gs.2, (S.layout.passes_iff gs.2).1 hgs.2⟩)

/-- **Attaching any graphs that pass the checker to the layout of `D` is rerouting `D`.** -/
theorem TD.attach_eq_reroute : ∀ {H T w : ℕ} (D : TD K hc jc H T w) (gs : D.layout.Graphs)
    (hgs : D.layout.Passes gs), D.layout.attach gs hgs = D.reroute (D.choiceOf gs hgs)
  | _, _, _, .leaf _ _ _, _, _ => rfl
  | _, _, _, .node D S hM, gs, hgs => by
    show TD.node (D.layout.attach gs.1 hgs.1) (S.layout.attach gs.2 hgs.2) hM =
      TD.node (D.reroute (D.choiceOf gs.1 hgs.1)) (S.reroute ⟨gs.2, _⟩) hM
    rw [TD.attach_eq_reroute D gs.1 hgs.1]

/-- The own graphs of a tower description pass the checker. -/
def TD.ownGraphs : {H T w : ℕ} → (D : TD K hc jc H T w) → D.layout.Graphs
  | _, _, _, .leaf _ _ _ => ()
  | _, _, _, .node D S _ => (D.ownGraphs, S.rt.nbr)

theorem TD.ownGraphs_pass : ∀ {H T w : ℕ} (D : TD K hc jc H T w), D.layout.Passes D.ownGraphs
  | _, _, _, .leaf _ _ _ => trivial
  | _, _, _, .node D S _ => ⟨TD.ownGraphs_pass D, (S.layout.passes_iff S.rt.nbr).2 S.hrt⟩

/-- **Every tower description is its layout with its own graphs attached.** -/
theorem TD.attach_own : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    D.layout.attach D.ownGraphs D.ownGraphs_pass = D
  | _, _, _, .leaf _ _ _ => rfl
  | _, _, _, .node D S hM => by
    show TD.node (D.layout.attach D.ownGraphs D.ownGraphs_pass) (S.layout.attach S.rt.nbr _) hM = _
    rw [TD.attach_own D]

end Tower

end Graded
