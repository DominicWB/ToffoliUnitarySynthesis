import GradedSynthesis.Round.FinCore
import GradedSynthesis.Walsh.Lemma41

/-!
# The bounds on all targets in Proposition 5.1

The first sentence of Proposition 5.1: for every matrix `A` with `‖A‖ ≤ c = 2^{-10}` the changes
of basis of Section 5.1, products of Walsh-Hadamard transforms and diagonal matrices of signs, can
be chosen so that **every** target matrix, at every depth and at the leaves, satisfies both the
bound on its operator norm (Eq. (100)) and the bound on its normalised Frobenius norm (Eq. (101)).

* `BothBounds`: both bounds for all the targets of a tree of bases;
* `exists_bases`: a tree of seeds of the Walsh-Hadamard construction whose bases satisfy them.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded.Paper.TargetBounds

open Round Prog Logical Sec5 Depth Precision Walsh

/-- Both bounds, on the operator norm and on the normalised Frobenius norm, for the matrix `A` and
for every target below it, the leaves included. -/
def BothBounds (l : ℕ) : (h : ℕ) → Bases (shp l) (cbS l) h → Mat (shp l) h → Prop
  | 0, _, A => ‖A‖ ≤ aS l 0 ∧ tau ((shp l).dim 0) A ≤ tauS l 0
  | h + 1, B, A => (‖A‖ ≤ aS l (h + 1) ∧ tau ((shp l).dim (h + 1)) A ≤ tauS l (h + 1)) ∧
      ∀ c, BothBounds l h (B.2 c) (tgt (alS l) B.1 A c)

/-- If every pair of bases passes the two tests of Lemma 5.2, both bounds pass from a matrix to all
the targets below it. -/
theorem bothBounds_of_tests {l : ℕ} (hl : 4095 ≤ l) : ∀ h ≤ kk l + 1,
    ∀ (B : Bases (shp l) (cbS l) h) (A : Mat (shp l) h), Bal (alS l) h B A →
      BalF (alS l) ((l + 1 : ℕ) : ℝ) h B A → ‖A‖ ≤ aS l h →
      tau ((shp l).dim h) A ≤ tauS l h → BothBounds l h B A := by
  intro h
  induction h with
  | zero => intro _ B A _ _ h1 h2; exact ⟨h1, h2⟩
  | succ h ih =>
    intro hh B A hb hf h1 h2
    have hn : (0 : ℝ) ≤ 1 + 1 / ((l + 1 : ℕ) : ℝ) := by positivity
    exact ⟨⟨h1, h2⟩, fun c => ih (by omega) (B.2 c) _ (hb.2 c) (hf.2 c)
      (tgt_norm_le (by omega) B.1 A c (hb.1 c) h1)
      (tau_tgt_le (Depth.al_pos _ _) (tauS_rel hl (by omega)) hn B.1 A c (hf.1 c) h2)⟩

/-- **Proposition 5.1, the choice of the bases.** For `d = 2^l`, `l ≥ 4095`, and every `d × d`
matrix `A` with `‖A‖ ≤ 2^{-10}` there is a tree `T` of seeds, one pair at every matrix that is
subdivided, for the changes of basis of Section 5.1. Each seed gives the signs of one product of
Walsh-Hadamard transforms and diagonal sign matrices (`walshFam l`, which is `walshFamily hl`
here), and `basesT hl _ T` is the resulting tree of bases. These bases are unitary, they have the
colouring of the construction, and every target matrix, at every depth and at the leaves, satisfies
both bounds, Eqs. (100) and (101), at its depth. -/
theorem exists_bases {l : ℕ} (hl : 4095 ≤ l) (A : Mat (shp l) (kk l + 1))
    (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    ∃ T : STree (walshFam l) (kk l + 1), Uni (kk l + 1) (basesT hl (kk l + 1) T) ∧
      ColL hl (basesT hl (kk l + 1) T) ∧
      BothBounds l (kk l + 1) (basesT hl (kk l + 1) T) A := by
  have key : ∀ h ≤ kk l + 1, ∀ M : Mat (shp l) h, ‖M‖ ≤ aS l h →
      tau ((shp l).dim h) M ≤ tauS l h →
      ∃ T : STree (walshFam l) h, BothBounds l h (basesT hl h T) M := by
    intro h
    induction h with
    | zero => intro _ M h1 h2; exact ⟨(), h1, h2⟩
    | succ h ih =>
      intro hh M h1 h2
      obtain ⟨sd, hsd⟩ := absSupply_walshFam l hl h (by omega) M h1 h2
      choose S hS using fun c => ih (by omega) (tgt (alS l) (nodeT hl sd) M c) (hsd c).1 (hsd c).2
      exact ⟨(sd, S), ⟨h1, h2⟩, hS⟩
  have hτ : tau ((shp l).dim (kk l + 1)) A ≤ tauS l (kk l + 1) := by
    refine (tau_le_opNorm A).trans (hA.trans ?_)
    unfold tauS
    rw [Nat.sub_self, pow_zero, one_mul, lamS_root]
  obtain ⟨T, hT⟩ := key (kk l + 1) le_rfl A (by rw [aS_root]; exact hA) hτ
  exact ⟨T, uni_basesT hl _ T, colOK_basesT hl _ T, hT⟩

end Graded.Paper.TargetBounds
