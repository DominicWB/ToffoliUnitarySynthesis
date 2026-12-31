import GradedSynthesis.Tower.Tower
import GradedSynthesis.Bank.RouteDraw

/-!
# The tower for any routing graph with the tested property (the routing lemma and the compiler)

The compiler draws the routing graph of every coded level at random and uses it only after its
tests have passed (`Bank.BatchW.Tests`, the assignments of all occurring lists). Every
correctness statement of a coded level uses only these tests (`SpecW.hrt`), so the tower can be
built from **any** graphs that pass them:

* `SpecW.Graph S`: the graphs with three neighbours per bank position among the spec's `2^k`
  intermediate positions that pass the spec's tests (`Bank.BatchW.GraphOK`).
* `SpecW.reroute S g`: the spec with the graph `g` (same tiling, bank and `k`).
* `RouteChoice D`: a tested graph for every coded level of the tower description `D`;
  `TD.reroute D ρ`: the tower description with these graphs (`RouteChoice.own D`: its own graphs,
  `reroute_own`).
* **`tower_costs_reroute`**: the levels of `D.reroute ρ` have the non-Clifford, width and
  description cost functions of the levels of `D`. With the triple counts and widths (indices of
  `TD`), every bound proved for the tower holds for every choice of tested graphs.
* **`SpecW.P_graph_ge`**, `SpecW.E_draws_le`, `SpecW.P_draws_fail`: at every coded level a
  uniformly random graph passes the tests with probability at least `61/70 ≥ 1/2`; the expected
  number of draws is at most `70/61 < 2`, and `n` draws all fail with probability at most
  `(9/70)^n ≤ 2^{-n}` (the size condition `SpecW.hdraw : 30 R h ≤ 4^k` is part of every spec).
  The first accepted draw is a tested graph of its level (`SpecW.graphOfDraw`).

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Tower

open Node Call Bank

/-! ### Tested graphs of a spec -/

/-- **The tested graphs of a coded call spec**: three neighbours for every bank position among
the `2^k` intermediate positions of the spec (`k = S.rt.k`), passing the spec's bank tests. -/
def SpecW.Graph {Tc wc : ℕ} (S : SpecW Tc wc) : Type :=
  {nbr : Fin S.R → Fin 3 → (Fin S.rt.k → Bool) // BatchW.GraphOK S.m S.rt.hh nbr}

/-- The spec's own graph. -/
def SpecW.ownGraph {Tc wc : ℕ} (S : SpecW Tc wc) : S.Graph := ⟨S.rt.nbr, S.hrt⟩

/-- **The spec with another tested graph**: the same tiling, bank and number of intermediate
positions; only the routing graph changes. -/
@[reducible] def SpecW.reroute {Tc wc : ℕ} (S : SpecW Tc wc) (g : S.Graph) : SpecW Tc wc where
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
  rt := Router.ofGraph S.rt.hh g.1
  hrt := g.2
  hdraw := S.hdraw

lemma SpecW.reroute_rt {Tc wc : ℕ} (S : SpecW Tc wc) (g : S.Graph) :
    (S.reroute g).rt = ⟨S.rt.k, g.1, S.rt.hh⟩ := rfl

lemma SpecW.reroute_ng {Tc wc : ℕ} (S : SpecW Tc wc) (g : S.Graph) :
    (S.reroute g).ng = S.ng := rfl

lemma SpecW.reroute_own {Tc wc : ℕ} (S : SpecW Tc wc) : S.reroute S.ownGraph = S := rfl

/-! ### Tested graphs of a tower -/

variable {K : ℕ} {hc jc : ℕ → ℕ}

/-- **A choice of tested graphs for all coded levels of a tower description.** -/
def RouteChoice : {H T w : ℕ} → TD K hc jc H T w → Type
  | _, _, _, .leaf _ _ _ => Unit
  | _, _, _, .node D S _ => RouteChoice D × S.Graph

/-- **The tower description with the routing graphs `ρ`.** -/
def TD.reroute : {H T w : ℕ} → (D : TD K hc jc H T w) → RouteChoice D → TD K hc jc H T w
  | _, _, _, .leaf ah al eAd, _ => .leaf ah al eAd
  | _, _, _, .node D S hM, ρ => .node (TD.reroute D ρ.1) (S.reroute ρ.2) hM

/-- The tower's own graphs. -/
def RouteChoice.own : {H T w : ℕ} → (D : TD K hc jc H T w) → RouteChoice D
  | _, _, _, .leaf _ _ _ => ()
  | _, _, _, .node D S _ => (RouteChoice.own D, S.ownGraph)

/-- With its own graphs, a tower description is unchanged. -/
theorem TD.reroute_own : ∀ {H T w : ℕ} (D : TD K hc jc H T w), D.reroute (RouteChoice.own D) = D
  | _, _, _, .leaf _ _ _ => rfl
  | _, _, _, .node D S hM =>
    congrArg (fun X => TD.node X (S.reroute S.ownGraph) hM) (TD.reroute_own D)

/-! ### The costs do not depend on the graphs -/

variable (bexp m nb : ℕ)

/-- The total width of the events of a level does not depend on the routing graphs. -/
lemma sum_width_reroute : ∀ {H T w : ℕ} (D : TD K hc jc H T w) (ρ : RouteChoice D),
    ∑ e, (4 * ((tower bexp m nb (D.reroute ρ)).width e : ℝ)) =
      ∑ e, (4 * ((tower bexp m nb D).width e : ℝ))
  | _, _, _, .leaf _ _ _, _ => rfl
  | _, _, _, .node _ _ _, _ => rfl

set_option maxHeartbeats 1000000 in
/-- **The levels of a tower with any tested graphs have the same costs**: non-Clifford count,
width and description size of one invocation. -/
theorem tower_costs_reroute : ∀ {H T w : ℕ} (D : TD K hc jc H T w) (ρ : RouteChoice D),
    (tower bexp m nb (D.reroute ρ)).tcost = (tower bexp m nb D).tcost ∧
    (tower bexp m nb (D.reroute ρ)).wcost = (tower bexp m nb D).wcost ∧
    (tower bexp m nb (D.reroute ρ)).scost = (tower bexp m nb D).scost
  | _, _, _, .leaf _ _ _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, .node (H := H) D S hM, ρ => by
    obtain ⟨ht, hw, hs⟩ := tower_costs_reroute D ρ.1
    have hW := sum_width_reroute bexp m nb D ρ.1
    have kT : (CallProvider.ofCoded (tower bexp m nb (D.reroute ρ.1))
        (towerTriple bexp m nb (D.reroute ρ.1)).toTriple
        ((S.reroute ρ.2).toCoded (towerTriple bexp m nb (D.reroute ρ.1)))).tcostc =
        (CallProvider.ofCoded (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
          (S.toCoded (towerTriple bexp m nb D))).tcostc := by
      funext a b c
      show codedTcost _ _ _ a b c = codedTcost _ _ _ a b c
      unfold codedTcost
      rw [ht]
    have kW : (CallProvider.ofCoded (tower bexp m nb (D.reroute ρ.1))
        (towerTriple bexp m nb (D.reroute ρ.1)).toTriple
        ((S.reroute ρ.2).toCoded (towerTriple bexp m nb (D.reroute ρ.1)))).wcostc =
        (CallProvider.ofCoded (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
          (S.toCoded (towerTriple bexp m nb D))).wcostc := by
      funext a b c
      show codedWcost _ _ _ a b c = codedWcost _ _ _ a b c
      unfold codedWcost
      rw [hw, hW]
    have kS : (CallProvider.ofCoded (tower bexp m nb (D.reroute ρ.1))
        (towerTriple bexp m nb (D.reroute ρ.1)).toTriple
        ((S.reroute ρ.2).toCoded (towerTriple bexp m nb (D.reroute ρ.1)))).scostc =
        (CallProvider.ofCoded (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
          (S.toCoded (towerTriple bexp m nb D))).scostc := by
      funext a b c
      show codedScost _ _ _ a b c = codedScost _ _ _ a b c
      unfold codedScost codedSextra
      rw [hs, hW]
    refine ⟨funext fun lz => funext fun lw => ?_, funext fun lz => funext fun lw => ?_,
      funext fun lz => funext fun lw => ?_⟩
    · show (tower bexp m nb (TD.node (D.reroute ρ.1) (S.reroute ρ.2) hM)).tcost lz lw =
        (tower bexp m nb (TD.node D S hM)).tcost lz lw
      rw [tower_node, tower_node, gnodeLevelCoded, gnodeLevelCoded, gnodeLevel_tcost,
        gnodeLevel_tcost, kT]
      all_goals rfl
    · show (tower bexp m nb (TD.node (D.reroute ρ.1) (S.reroute ρ.2) hM)).wcost lz lw =
        (tower bexp m nb (TD.node D S hM)).wcost lz lw
      rw [tower_node, tower_node, gnodeLevelCoded, gnodeLevelCoded, gnodeLevel_wcost,
        gnodeLevel_wcost, kW]
    · show (tower bexp m nb (TD.node (D.reroute ρ.1) (S.reroute ρ.2) hM)).scost lz lw =
        (tower bexp m nb (TD.node D S hM)).scost lz lw
      rw [tower_node, tower_node, gnodeLevelCoded, gnodeLevelCoded, gnodeLevel_scost,
        gnodeLevel_scost, kS]
      all_goals rfl

/-! ### Random graphs pass the tests -/

namespace SpecW

variable {Tc wc : ℕ} (S : SpecW Tc wc)

/-- **At every coded level a uniformly random graph passes the tests with probability at least
`61/70`** (the routing lemma and the compiler; in particular at least `1/2`). -/
theorem P_graph_ge :
    61 / 70 ≤ (graphLaw S.R S.rt.k).P {nbr | BatchW.GraphOK S.m S.rt.hh nbr} :=
  BatchW.P_tests_ge S.m S.hm S.hdraw S.rt.hh

/-- **The expected number of draws** of a coded level's graph, until it passes the tests (among
at most `n` draws), is at most `70/61 < 2`. -/
theorem E_draws_le (n : ℕ) :
    (attLaw (graphLaw S.R S.rt.k) n).E (retryCost (fun _ => 1) (BatchW.GraphOK S.m S.rt.hh) n) ≤
      70 / 61 :=
  BatchW.E_draws_le S.m S.hm S.hdraw S.rt.hh n

/-- **`n` independent draws of a coded level's graph all fail the tests** with probability at
most `(9/70)^n ≤ 2^{-n}`. -/
theorem P_draws_fail (n : ℕ) :
    (attLaw (graphLaw S.R S.rt.k) n).P
        {x | firstAcc (BatchW.GraphOK S.m S.rt.hh) n x = none} ≤ (9 / 70) ^ n ∧
      (9 / 70 : ℝ) ^ n ≤ (1 / 2) ^ n :=
  BatchW.P_draws_fail S.m S.hm S.hdraw S.rt.hh n

/-- **A successful draw is a tested graph of the spec**, usable at the spec's level
(`SpecW.reroute`). -/
def graphOfDraw {n : ℕ} (a : Att (Fin S.R → Fin 3 → (Fin S.rt.k → Bool)) n)
    (p : ℕ × (Fin S.R → Fin 3 → (Fin S.rt.k → Bool)))
    (hp : firstAcc (BatchW.GraphOK S.m S.rt.hh) n a = some p) : S.Graph :=
  ⟨p.2, acc_of_firstAcc _ n a p hp⟩

end SpecW

end Tower

end Graded
