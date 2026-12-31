import GradedSynthesis.Sec2.Oprod

/-!
# The polynomial `P(Y) = (I + iY)(I − Y²/2)` (Section 4.2, Eq. (58))

* `Pp Y = (I + iY)(I − Y²/2)`;
* **contraction** (`norm_Pp_le_one`): for Hermitian `Y` with `‖Y‖ ≤ √3`, `‖P(Y)‖ ≤ 1`, from
  `‖P(Y)v‖² = ‖v‖² − ¾‖Y²v‖² + ¼‖Y³v‖²`.

The colour factors `H(B)_t` of the graded product have norm at most `1/2`, so every factor of the
product is a contraction and the actual block of a node is a contraction for every realisation.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec2

variable {α : Type*} [Fintype α]

/-- `P(Y) = (I + iY)(I − Y²/2)` (Eq. (58)). -/
noncomputable def Pp [DecidableEq α] (Y : Matrix α α ℂ) : Matrix α α ℂ :=
  (1 + Complex.I • Y) * (1 - (1 / 2 : ℂ) • (Y * Y))

/-! ### Vector identities -/

/-- `‖x‖² = Re⟨x, x⟩`. -/
lemma sumSq_eq_re (x : α → ℂ) : ∑ i, ‖x i‖ ^ 2 = (star x ⬝ᵥ x).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : star (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  rw [this, Complex.ofReal_re]

lemma dot_herm {Y : Matrix α α ℂ} (hY : Yᴴ = Y) (x y : α → ℂ) :
    star x ⬝ᵥ (Y *ᵥ y) = star (Y *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hY]

lemma sumSq_add (x y : α → ℂ) :
    ∑ i, ‖(x + y) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 + ∑ i, ‖y i‖ ^ 2 + 2 * (star x ⬝ᵥ y).re := by
  rw [sumSq_eq_re, sumSq_eq_re, sumSq_eq_re]
  have h1 : star (x + y) ⬝ᵥ (x + y) = star x ⬝ᵥ x + star y ⬝ᵥ y + star x ⬝ᵥ y + star y ⬝ᵥ x := by
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring
  have h2 : (star y ⬝ᵥ x).re = (star x ⬝ᵥ y).re := by
    have : star y ⬝ᵥ x = star (star x ⬝ᵥ y) := Matrix.star_dotProduct y x
    rw [this, Complex.star_def, Complex.conj_re]
  rw [h1, Complex.add_re, Complex.add_re, Complex.add_re, h2]
  ring

lemma sumSq_smul (a : ℂ) (x : α → ℂ) : ∑ i, ‖(a • x) i‖ ^ 2 = ‖a‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- For Hermitian `Y`, `⟨x, Y x⟩` is real. -/
lemma im_dot_herm {Y : Matrix α α ℂ} (hY : Yᴴ = Y) (x : α → ℂ) :
    (star x ⬝ᵥ (Y *ᵥ x)).im = 0 := by
  have h1 : star x ⬝ᵥ (Y *ᵥ x) = star (star (Y *ᵥ x) ⬝ᵥ x) := Matrix.star_dotProduct x (Y *ᵥ x)
  rw [← dot_herm hY] at h1
  rw [Complex.star_def] at h1
  exact Complex.conj_eq_iff_im.1 h1.symm

/-- `Re⟨x, Y(Y x)⟩ = ‖Y x‖²` for Hermitian `Y`. -/
lemma re_dot_sq {Y : Matrix α α ℂ} (hY : Yᴴ = Y) (x : α → ℂ) :
    (star x ⬝ᵥ (Y *ᵥ (Y *ᵥ x))).re = ∑ i, ‖(Y *ᵥ x) i‖ ^ 2 := by
  rw [dot_herm hY, sumSq_eq_re]

/-- **`P(Y)` is a contraction** for Hermitian `Y` with `‖Y‖² ≤ 3`. -/
theorem norm_Pp_le_one [DecidableEq α] {Y : Matrix α α ℂ} (hY : Yᴴ = Y) (hn : ‖Y‖ ^ 2 ≤ 3) :
    ‖Pp Y‖ ≤ 1 := by
  apply opNorm_le_of_sumSq zero_le_one
  intro v
  set w : α → ℂ := v - (1 / 2 : ℂ) • (Y *ᵥ (Y *ᵥ v)) with hw
  have hPv : Pp Y *ᵥ v = w + Complex.I • (Y *ᵥ w) := by
    rw [Pp, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec]
  -- `‖w + iYw‖² = ‖w‖² + ‖Yw‖²`
  have h1 : ∑ i, ‖(Pp Y *ᵥ v) i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 + ∑ i, ‖(Y *ᵥ w) i‖ ^ 2 := by
    rw [hPv, sumSq_add, sumSq_smul, Complex.norm_I, one_pow, one_mul, dotProduct_smul,
      smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, im_dot_herm hY]
    ring
  -- expand `‖w‖²` and `‖Yw‖²`
  set a := ∑ i, ‖v i‖ ^ 2
  set b := ∑ i, ‖(Y *ᵥ v) i‖ ^ 2
  set c := ∑ i, ‖(Y *ᵥ (Y *ᵥ v)) i‖ ^ 2
  set e := ∑ i, ‖(Y *ᵥ (Y *ᵥ (Y *ᵥ v))) i‖ ^ 2
  have hw2 : ∑ i, ‖w i‖ ^ 2 = a + c / 4 - b := by
    have : w = v + (-(1 / 2 : ℂ)) • (Y *ᵥ (Y *ᵥ v)) := by
      rw [hw, neg_smul, sub_eq_add_neg]
    rw [this, sumSq_add, sumSq_smul, dotProduct_smul, smul_eq_mul]
    have hn2 : ‖(-(1 / 2 : ℂ))‖ ^ 2 = 1 / 4 := by norm_num
    rw [hn2]
    have hre : ((-(1 / 2 : ℂ)) * (star v ⬝ᵥ (Y *ᵥ (Y *ᵥ v)))).re = -(1 / 2) * b := by
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
        re_dot_sq hY]
    rw [hre]; ring
  have hYw : Y *ᵥ w = Y *ᵥ v + (-(1 / 2 : ℂ)) • (Y *ᵥ (Y *ᵥ (Y *ᵥ v))) := by
    rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, neg_smul, sub_eq_add_neg]
  have hYw2 : ∑ i, ‖(Y *ᵥ w) i‖ ^ 2 = b + e / 4 - c := by
    rw [hYw, sumSq_add, sumSq_smul, dotProduct_smul, smul_eq_mul]
    have hn2 : ‖(-(1 / 2 : ℂ))‖ ^ 2 = 1 / 4 := by norm_num
    rw [hn2]
    have hre : ((-(1 / 2 : ℂ)) * (star (Y *ᵥ v) ⬝ᵥ (Y *ᵥ (Y *ᵥ (Y *ᵥ v))))).re = -(1 / 2) * c := by
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
        re_dot_sq hY]
    rw [hre]; ring
  -- `‖Y³v‖² ≤ ‖Y‖² ‖Y²v‖²`
  have he : e ≤ ‖Y‖ ^ 2 * c := sumSq_mulVec_le Y _
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => by positivity
  rw [h1, hw2, hYw2, one_pow, one_mul]
  nlinarith

end Graded.Sec2
