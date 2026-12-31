import GradedSynthesis.Semantics.Enum

/-!
# The elements of a ranked type in rank order

`Rk.elems α`: the elements of a ranked type (`Rk`), listed in the order of their ranks, as an
opaque list; `mem_elems`, `nodup_elems`, `length_elems`, `map_rk_elems` (the ranks are
`0, 1, …, card − 1`) and `sum_map_elems`. Generic definitions over a ranked wire type use it so
that the order of their gates is explicit.
-/

namespace Graded

namespace Rk

universe u

variable {α : Type u}

/-- **The elements of a ranked type in the order of their ranks**, as an opaque list
(`elems_eq` unfolds it). -/
def elems (α : Type u) [Rk α] : List α := (List.finRange (card α)).map unrk

lemma elems_eq [Rk α] : elems α = (List.finRange (card α)).map unrk := rfl

attribute [irreducible] elems

lemma mem_elems [Rk α] (a : α) : a ∈ elems α := by
  rw [elems_eq]
  exact List.mem_map.2 ⟨rk a, List.mem_finRange _, unrk_rk a⟩

lemma nodup_elems [Rk α] : (elems α).Nodup := by
  rw [elems_eq]
  refine (List.nodup_finRange _).map ?_
  intro i j hij
  have := congrArg rk hij
  simpa [rk_unrk] using this

lemma length_elems [Rk α] [Fintype α] : (elems α).length = Fintype.card α := by
  rw [elems_eq, List.length_map, List.length_finRange, card_eq_fintypeCard]

lemma map_rk_elems [Rk α] : (elems α).map (fun a => ((rk a : Fin (card α)) : ℕ)) =
    List.range (card α) := by
  rw [elems_eq, List.map_map]
  have : ((fun a => ((rk a : Fin (card α)) : ℕ)) ∘ (unrk : Fin (card α) → α)) = Fin.val := by
    funext i; simp [rk_unrk]
  rw [this, List.map_coe_finRange_eq_range]

lemma sum_map_elems [Rk α] [Fintype α] {M : Type*} [AddCommMonoid M] (f : α → M) :
    ((elems α).map f).sum = ∑ a, f a := by
  classical
  rw [← List.sum_toFinset f nodup_elems]
  congr 1
  ext a
  simp [mem_elems a]

end Rk

end Graded
