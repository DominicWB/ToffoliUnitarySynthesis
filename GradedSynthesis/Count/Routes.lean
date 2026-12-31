import GradedSynthesis.Count.Final
import GradedSynthesis.Tower.Reroute

/-!
# The tower counts for every choice of tested routing graphs

The tower descriptions of `Count.towerCounts` carry, at every coded level, a routing graph chosen
by the counting proof of the routing lemma at one bank. The compiler instead uses the graphs it
draws, once their tests have passed. The bounds of the tower counts hold for every such choice:

* `TowerBoundD q C D`: the bounds of `Root.TowerBound` for one tower description `D`
  (`towerBound_iff`).
* `towerBoundD_reroute`: they hold for `D.reroute ρ` whenever they hold for `D`, for every choice
  `ρ` of tested graphs (`Tower.tower_costs_reroute`; the triple counts and widths are indices of
  the description).
* **`towerCounts_routes`**: for all large `q` there is a tower description of the schedule `Sq q`
  whose levels satisfy the bounds of `TowerBound`, with one constant, **for every choice of
  tested routing graphs**; at every coded level a random graph passes the tests with probability
  at least `61/70` (`Tower.SpecW.P_graph_ge`).

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Finset Filter

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Root

open Prog Tower Sec4 Sec4.Sched

/-- **The bounds of `TowerBound` for one tower description** `D` of the programs on `q` data
qubits. -/
def TowerBoundD (q : ℕ) (C : ℝ) {T w : ℕ} (D : TDq q T w) : Prop :=
  (∀ lz lw, (towq D).tcost lz lw ≤ C * 2 ^ q * (2 ^ lz + 2 ^ lw)) ∧
  (∀ lz lw, (towq D).wcost lz lw ≤ C * 2 ^ q * (2 ^ lz + 2 ^ lw)) ∧
  ((T * 3 : ℕ) : ℝ) ≤ C ∧ ((T * 3 : ℕ) : ℝ) * (w : ℝ) ^ 2 ≤ C * 4 ^ q ∧
  (∀ lz lw, (towq D).scost lz lw ≤ C * (2 ^ q) ^ 4 * (2 ^ lz * 2 ^ lw))

lemma towerBound_iff {q : ℕ} {C : ℝ} :
    TowerBound q C ↔ ∃ (T w : ℕ) (D : TDq q T w), TowerBoundD q C D := Iff.rfl

/-- **The bounds of a tower hold for every choice of tested routing graphs.** -/
theorem towerBoundD_reroute {q T w : ℕ} {C : ℝ} {D : TDq q T w} (h : TowerBoundD q C D)
    (ρ : RouteChoice D) : TowerBoundD q C (D.reroute ρ) := by
  obtain ⟨ht, hw, hs⟩ := tower_costs_reroute (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D ρ
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨fun lz lw => (congrFun (congrFun ht lz) lw).le.trans (h1 lz lw),
    fun lz lw => (congrFun (congrFun hw lz) lw).le.trans (h2 lz lw), h3, h4,
    fun lz lw => (congrFun (congrFun hs lz) lw).le.trans (h5 lz lw)⟩

end Root

namespace Count

open Root Tower Prog Sec4

/-- **The tower counts for every choice of tested routing graphs**: for all large `q`, the schedule
`Sq q` has a tower description `D` such that, for every choice `ρ` of graphs passing the tests of
its coded levels, the tower `D.reroute ρ` satisfies the bounds of `TowerBound` (one constant). -/
theorem towerCounts_routes : ∃ (q₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q, q₀ ≤ q → (Sq q).OK →
    ∃ (T w : ℕ) (D : TDq q T w), ∀ ρ : RouteChoice D, TowerBoundD q C (D.reroute ρ) := by
  obtain ⟨q₀, C, hC, h⟩ := towerCounts
  refine ⟨q₀, C, hC, fun q hq hS => ?_⟩
  obtain ⟨T, w, D, hD⟩ := towerBound_iff.1 (h q hq hS)
  exact ⟨T, w, D, fun ρ => towerBoundD_reroute hD ρ⟩

end Count

end Graded
