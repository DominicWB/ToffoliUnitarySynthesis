import GradedSynthesis.Semantics.Classical

/-!
# The global sign

`negGadget w` is the gate list `X, Z, X, Z` on one wire, which implements the scalar `-1`.
-/

open Matrix

namespace Graded

open Circ

/-! ### The global sign -/

/-- `X, Z, X, Z` on one wire: the operator `(ZX)² = -1`. -/
def negGadget {ι : Type*} (w : ι) : List (Gate ι) := [Gate.x w, Gate.z w, Gate.x w, Gate.z w]

lemma negGadget_listOp {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι) :
    listOp (negGadget w) = -1 := by
  have h : NoH (negGadget w) := by
    intro g hg
    simp only [negGadget, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rfl
  rw [listOp_eq_mono _ h]
  have hφ : listFn (negGadget w) = id := by
    funext y
    simp only [negGadget, listFn_cons, listFn_nil, Function.comp_apply, Gate.fn, id]
    exact xFun_involutive w y
  have hθ : listPh (negGadget w) = fun _ => -1 := by
    funext y
    simp only [negGadget, listPh, Gate.fn, Gate.ph, id]
    rw [xFun_involutive w y]
    simp only [phaseOn, xFun, Function.update_self]
    cases y w <;> simp
  rw [hφ, hθ]
  ext x y
  simp only [mono_apply, id, Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma negGadget_implements {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
    (w : ι) (E : Matrix (Bits ι) K ℂ) :
    Implements (ofList (negGadget w)) E (-1) := by
  apply implements_of_recs (recs_ofList _)
  rw [negGadget_listOp]
  simp

lemma tcount_negGadget {ι : Type*} [DecidableEq ι] (w : ι) : (ofList (negGadget w)).tcount = 0 := by
  rw [tcount_ofList]; simp [negGadget, Gate.cost]

end Graded
