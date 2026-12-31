import GradedSynthesis.Gen.BasicReg
import GradedSynthesis.Phys.OpAlg

/-!
# Counted generation of exact adjoints of gate lists (Theorem 2.2)

`S1.adjG g` is the inverse gate of `g` (`S ↔ S†`, `T ↔ T†`, every other gate is its own inverse)
and `S1.adjL gs` the reversed list of inverse gates, whose matrix is the adjoint of the matrix of
`gs` (`S1.listOp_adjL`). Their generators on wire numbers: `S1.adjGR` (a match on the gate, not
charged) and `S1.adjLR` (one operation per gate for the map and one for the reversal).
-/

namespace Graded

namespace Gen

open Exec

namespace S1

section Adj

variable {ι : Type*}

/-- **The counted inverse gate** (`S1.adjG`): a match on the constructor, not charged. -/
def adjGR (g : Gate ℕ) : Cnt (Gate ℕ) := pure (S1.adjG g)

/-- The inverse gate relabelled by `f`. -/
theorem adjGR_val (f : ι → ℕ) (g : Gate ι) : (adjGR (g.map f)).val = (S1.adjG g).map f := by
  rw [adjGR, val_pure, S1.map_adjG]

@[simp] lemma adjGR_cost (g : Gate ℕ) : (adjGR g).cost = 0 := rfl

/-- **The counted adjoint gate list** (`S1.adjL`): the inverse gates, reversed. -/
def adjLR (gs : List (Gate ℕ)) : Cnt (List (Gate ℕ)) := do
  let l ← mapC adjGR gs
  reverseC l

/-- The adjoint gate list relabelled by `f`. -/
theorem adjLR_val (f : ι → ℕ) (gs : List (Gate ι)) :
    (adjLR (gs.map (Gate.map f))).val = (S1.adjL gs).map (Gate.map f) := by
  rw [S1.map_adjL]
  simp only [adjLR, val_bind, mapC_val, reverseC_val, S1.adjL, adjGR, val_pure]

/-- The adjoint gate list costs two operations per gate. -/
@[simp] lemma adjLR_cost (gs : List (Gate ℕ)) : (adjLR gs).cost = 2 * gs.length := by
  simp only [adjLR, cost_bind, reverseC_cost, mapC_val, List.length_map, mapC_cost, adjGR_cost,
    List.map_const', List.sum_replicate, smul_eq_mul, mul_zero, zero_add]
  ring

lemma length_adjLR (gs : List (Gate ℕ)) : (adjLR gs).val.length = gs.length := by
  simp [adjLR]

end Adj

end S1

end Gen

end Graded
