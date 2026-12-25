import GradedSynthesis.Sec2.Colour

/-!
# Ordered products

`oprod p M = M_{p-1} ⋯ M_1 M_0` is the ordered product (index `p - 1` leftmost). It is
multilinear (`sum_oprod`), scalars factor out (`oprod_smul`), and `‖oprod p M‖ ≤ ∏ ‖M_j‖`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec2

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The ordered product `M_{p-1} ⋯ M_0`. -/
def oprod : (p : ℕ) → (Fin p → Matrix α α ℂ) → Matrix α α ℂ
  | 0, _ => 1
  | p + 1, M => M (Fin.last p) * oprod p (fun j => M j.castSucc)

lemma oprod_succ (p : ℕ) (M : Fin (p + 1) → Matrix α α ℂ) :
    oprod (p + 1) M = M (Fin.last p) * oprod p (fun j => M j.castSucc) := rfl

/-- Multilinearity of the ordered product. -/
lemma sum_oprod {ι : Type*} [Fintype ι] : ∀ (p : ℕ) (f : Fin p → ι → Matrix α α ℂ),
    ∑ t : Fin p → ι, oprod p (fun j => f j (t j)) = oprod p (fun j => ∑ x, f j x)
  | 0, f => by simp [oprod]
  | p + 1, f => by
    have key : ∀ x : ι × (Fin p → ι),
        oprod (p + 1) (fun j => f j ((Fin.snocEquiv (fun _ : Fin (p + 1) => ι)) x j)) =
          f (Fin.last p) x.1 * oprod p (fun j => f j.castSucc (x.2 j)) := by
      intro x
      rw [oprod_succ]
      simp [Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc]
    calc ∑ t : Fin (p + 1) → ι, oprod (p + 1) (fun j => f j (t j))
        = ∑ x : ι × (Fin p → ι),
            oprod (p + 1) (fun j => f j ((Fin.snocEquiv (fun _ : Fin (p + 1) => ι)) x j)) :=
          (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (p + 1) => ι)) _ _
            (fun x => rfl)).symm
      _ = ∑ x : ι × (Fin p → ι), f (Fin.last p) x.1 * oprod p (fun j => f j.castSucc (x.2 j)) :=
          Finset.sum_congr rfl fun x _ => key x
      _ = ∑ a : ι, ∑ t : Fin p → ι, f (Fin.last p) a * oprod p (fun j => f j.castSucc (t j)) :=
          Fintype.sum_prod_type _
      _ = ∑ a : ι, f (Fin.last p) a * oprod p (fun j => ∑ x, f j.castSucc x) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Matrix.mul_sum, sum_oprod p (fun j x => f j.castSucc x)]
      _ = oprod (p + 1) (fun j => ∑ x, f j x) := by
          rw [oprod_succ, Finset.sum_mul]

lemma oprod_smul : ∀ (p : ℕ) (c : Fin p → ℂ) (M : Fin p → Matrix α α ℂ),
    oprod p (fun j => c j • M j) = (∏ j, c j) • oprod p M
  | 0, c, M => by simp [oprod]
  | p + 1, c, M => by
    rw [oprod_succ, oprod_succ, oprod_smul p, Fin.prod_univ_castSucc, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_comm]

lemma norm_oprod_le : ∀ (p : ℕ) (M : Fin p → Matrix α α ℂ), ‖oprod p M‖ ≤ ∏ j, ‖M j‖
  | 0, M => by simp [oprod]; exact opNorm_one_le
  | p + 1, M => by
    rw [oprod_succ, Fin.prod_univ_castSucc]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_oprod_le p _) (norm_nonneg _)

end Graded.Sec2
