import GradedSynthesis.Prog.Tree
import GradedSynthesis.Haar.Fnorm

/-!
# The interval condition at the leaves (Eq. (136))

For a leaf target `A` on the grid `g = 2^{-m}`, every rounded coefficient satisfies
`|n_q| ≤ |x_q|/g + 1`. By Cauchy–Schwarz over the `2b²` real coordinates,
`∑_q |x_q| ≤ √(2b²) ‖A‖_F`, so

`∑_q |n_q| ≤ (√(2b²) ‖A‖_F + 2b² g)/g`  (Eq. (136) divided by `g`).

`tot_le_of_mass`: if `√(2b²) ‖A‖_F + 2b² g ≤ 1`, the intervals fit into the `2^m` addresses,
for **every** rounding outcome.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace Prog

variable {bexp m : ℕ} {hc jc : ℕ → ℕ} {sh : Sec5.Shape}
variable (enc0 : Bits (Fin bexp) ≃ Fin sh.b) (D : Sec5.Data sh)

lemma abs_nq_le (hg : 0 < D.g) (A : Sec5.Mat sh 0) (ω : Sec5.LQ sh → Bool) (q : LQb bexp) :
    ((nqOf enc0 D A ω q).natAbs : ℝ) ≤
      |Sec5.coord A (enc0 q.1, enc0 q.2.1, q.2.2)| / D.g + 1 := by
  unfold nqOf
  set x := Sec5.coord A (enc0 q.1, enc0 q.2.1, q.2.2) / D.g with hx
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have habs : |Sec5.coord A (enc0 q.1, enc0 q.2.1, q.2.2)| / D.g = |x| := by
    rw [hx, abs_div, abs_of_pos hg]
  rw [habs]
  have hn := neg_abs_le x
  have hp := le_abs_self x
  rw [Nat.cast_natAbs, Int.cast_abs, abs_le]
  split_ifs
  · push_cast
    constructor <;> linarith
  · push_cast
    constructor <;> linarith

/-- The `ℓ¹` mass of the real coordinates is at most `√(2b²) ‖A‖_F`. -/
lemma sum_abs_coord_le (A : Sec5.Mat sh 0) :
    ∑ q : Sec5.LQ sh, |Sec5.coord A q| ≤
      Real.sqrt (Fintype.card (Sec5.LQ sh)) * fnorm A := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Sec5.LQ sh)))
    (f := fun q => |Sec5.coord A q|)
  have hsq : ∑ q : Sec5.LQ sh, |Sec5.coord A q| ^ 2 = fnorm A ^ 2 := by
    rw [fnorm, Real.sq_sqrt (by positivity), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a' _
    rw [Fintype.sum_bool]
    simp only [Sec5.coord, if_true, Bool.false_eq_true, if_false, sq_abs]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h0 : 0 ≤ ∑ q : Sec5.LQ sh, |Sec5.coord A q| := Finset.sum_nonneg fun q _ => abs_nonneg _
  have h1 : (∑ q : Sec5.LQ sh, |Sec5.coord A q|) ^ 2 ≤
      (Real.sqrt (Fintype.card (Sec5.LQ sh)) * fnorm A) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← hsq]
    simpa using hcs
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq h0, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (fnorm_nonneg _))] at h2

/-- The coordinates on qubits and on the data index. -/
def eLQ : LQb bexp ≃ Sec5.LQ sh :=
  Equiv.prodCongr enc0 (Equiv.prodCongr enc0 (Equiv.refl Bool))

/-- **Eq. (136)**: the intervals of every rounding outcome fit into the `2^m` addresses. -/
theorem tot_le_of_mass (hg : D.g = (1 / 2 : ℝ) ^ m) (A : Sec5.Mat sh 0)
    (hmass : Real.sqrt (Fintype.card (Sec5.LQ sh)) * fnorm A +
      Fintype.card (Sec5.LQ sh) * D.g ≤ 1) (ω : Sec5.LQ sh → Bool) :
    tot (nqOf (bexp := bexp) enc0 D A ω) ≤ 2 ^ m := by
  have hgpos : 0 < D.g := by rw [hg]; positivity
  have hcard : Fintype.card (LQb bexp) = Fintype.card (Sec5.LQ sh) :=
    Fintype.card_congr (eLQ enc0)
  have e1 : (tot (nqOf (bexp := bexp) enc0 D A ω) : ℝ) =
      ∑ q : LQb bexp, ((nqOf enc0 D A ω q).natAbs : ℝ) := by
    unfold tot
    push_cast
    rfl
  have e2 : ∑ q : LQb bexp, |Sec5.coord A (enc0 q.1, enc0 q.2.1, q.2.2)| =
      ∑ q : Sec5.LQ sh, |Sec5.coord A q| :=
    (eLQ enc0).sum_comp (fun q => |Sec5.coord A q|)
  have h1 : (tot (nqOf (bexp := bexp) enc0 D A ω) : ℝ) ≤
      (∑ q : Sec5.LQ sh, |Sec5.coord A q|) / D.g + Fintype.card (Sec5.LQ sh) := by
    rw [e1, ← e2, Finset.sum_div, ← hcard]
    have : (Fintype.card (LQb bexp) : ℝ) = ∑ _q : LQb bexp, (1 : ℝ) := by simp
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => abs_nq_le enc0 D hgpos A ω q
  have h2 := sum_abs_coord_le A
  have h3 : (tot (nqOf (bexp := bexp) enc0 D A ω) : ℝ) ≤ 1 / D.g := by
    have h4 : (∑ q : Sec5.LQ sh, |Sec5.coord A q|) / D.g ≤
        (1 - Fintype.card (Sec5.LQ sh) * D.g) / D.g := by
      apply div_le_div_of_nonneg_right _ hgpos.le
      linarith
    have h5 : (1 - Fintype.card (Sec5.LQ sh) * D.g) / D.g + Fintype.card (Sec5.LQ sh) =
        1 / D.g := by
      field_simp; ring
    linarith
  have h6 : 1 / D.g = (2 : ℝ) ^ m := by
    rw [hg, _root_.one_div_pow, one_div_one_div]
  rw [h6] at h3
  exact_mod_cast h3

/-- The unary length of a leaf: `Σ |n_q| ≤ √(2b²) ‖A‖_F / g + 2b²` (Eq. (136)). -/
theorem tot_le_mass (hgpos : 0 < D.g) (A : Sec5.Mat sh 0) (ω : Sec5.LQ sh → Bool) :
    (tot (nqOf (bexp := bexp) enc0 D A ω) : ℝ) ≤
      Real.sqrt (Fintype.card (Sec5.LQ sh)) * fnorm A / D.g + Fintype.card (Sec5.LQ sh) := by
  have hcard : Fintype.card (LQb bexp) = Fintype.card (Sec5.LQ sh) :=
    Fintype.card_congr (eLQ enc0)
  have e1 : (tot (nqOf (bexp := bexp) enc0 D A ω) : ℝ) =
      ∑ q : LQb bexp, ((nqOf enc0 D A ω q).natAbs : ℝ) := by
    unfold tot
    push_cast
    rfl
  have e2 : ∑ q : LQb bexp, |Sec5.coord A (enc0 q.1, enc0 q.2.1, q.2.2)| =
      ∑ q : Sec5.LQ sh, |Sec5.coord A q| :=
    (eLQ enc0).sum_comp (fun q => |Sec5.coord A q|)
  have h1 : (tot (nqOf (bexp := bexp) enc0 D A ω) : ℝ) ≤
      (∑ q : Sec5.LQ sh, |Sec5.coord A q|) / D.g + Fintype.card (Sec5.LQ sh) := by
    rw [e1, ← e2, Finset.sum_div, ← hcard]
    have : (Fintype.card (LQb bexp) : ℝ) = ∑ _q : LQb bexp, (1 : ℝ) := by simp
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => abs_nq_le enc0 D hgpos A ω q
  have h2 := sum_abs_coord_le A
  have h3 : (∑ q : Sec5.LQ sh, |Sec5.coord A q|) / D.g ≤
      Real.sqrt (Fintype.card (Sec5.LQ sh)) * fnorm A / D.g :=
    div_le_div_of_nonneg_right h2 hgpos.le
  linarith

end Prog

end Graded
