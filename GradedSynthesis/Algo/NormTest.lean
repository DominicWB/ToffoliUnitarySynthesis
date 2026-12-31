import GradedSynthesis.Algo.PsdSize
import GradedSynthesis.Semantics.Enum
import GradedSynthesis.Prob.RandMat
import GradedSynthesis.Haar.Fnorm

/-!
# Exact operator-norm and Frobenius tests for Gaussian dyadic matrices (Section 8)

For a matrix `Y` whose entries are Gaussian dyadics `(a + b i)/2^e` (`GD e w`: `|a|, |b| < 2^w`)
and a threshold `θ ≥ 0` with rational square `θ² = num/den`:

* `realEmb Y = [[Re Y, −Im Y], [Im Y, Re Y]]`, the real form of `Y`; `norm_le_iff_real`:
  `‖Y‖ ≤ θ` iff the real quadratic form of `θ² I − realEmb(Y)ᵀ realEmb(Y)` is nonnegative;
* `hintF Y e num den`: the **integer** matrix `num 4^e I − den Gᵀ G` with `G = 2^e realEmb(Y)`,
  reindexed by `Fin (2 n)`; it is a positive multiple of `θ² I − realEmb(Y)ᵀ realEmb(Y)`;
* **`normTest_iff`**: the exact test `Psd.psdQ` on `hintF` decides `‖Y‖ ≤ θ`, **equality
  included**;
* **`normTest_cost`**: the test costs at most `5 (2n)³ cQ(4σ)` bit operations, with `σ` from the
  entry bound `num 4^e + den · 2n · 4^w` (`Psd.psdCost_le`);
* `frobTest_iff`: `τ_z(Y) ≤ τ` iff the integer `den ∑ (a² + b²)` is at most `z num 4^e`, an exact
  comparison of integers (charged in `nodeArith`).
-/

set_option linter.unusedSectionVars false

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace Graded

namespace Algo

/-- **A Gaussian dyadic** `(a + b i)/2^e` with `|a|, |b| < 2^w`. -/
def GD (e w : ℕ) (z : ℂ) : Prop :=
  ∃ a b : ℤ, z = ((a : ℂ) + (b : ℂ) * Complex.I) / 2 ^ e ∧ |a| < 2 ^ w ∧ |b| < 2 ^ w

lemma GD.re_mul {e w : ℕ} {z : ℂ} (h : GD e w z) : ∃ a : ℤ, z.re * 2 ^ e = a ∧ |a| < 2 ^ w := by
  obtain ⟨a, b, rfl, ha, -⟩ := h
  refine ⟨a, ?_, ha⟩
  have h2 : ((2 : ℂ) ^ e) = ((2 ^ e : ℝ) : ℂ) := by push_cast; ring
  rw [h2, Complex.div_ofReal_re]
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  field_simp

lemma GD.im_mul {e w : ℕ} {z : ℂ} (h : GD e w z) : ∃ b : ℤ, z.im * 2 ^ e = b ∧ |b| < 2 ^ w := by
  obtain ⟨a, b, rfl, -, hb⟩ := h
  refine ⟨b, ?_, hb⟩
  have h2 : ((2 : ℂ) ^ e) = ((2 ^ e : ℝ) : ℂ) := by push_cast; ring
  rw [h2, Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  field_simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The real form -/

/-- The real form `[[Re Y, −Im Y], [Im Y, Re Y]]` of a complex matrix. -/
noncomputable def realEmb (Y : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (Y.map Complex.re) (-(Y.map Complex.im)) (Y.map Complex.im) (Y.map Complex.re)

/-- The real coordinates of a complex vector. -/
def rv (v : ι → ℂ) : ι ⊕ ι → ℝ := Sum.elim (fun i => (v i).re) (fun i => (v i).im)

/-- The complex vector of real coordinates. -/
noncomputable def cv (x : ι ⊕ ι → ℝ) : ι → ℂ := fun i => ⟨x (Sum.inl i), x (Sum.inr i)⟩

lemma rv_cv (x : ι ⊕ ι → ℝ) : rv (cv x) = x := by
  funext k; rcases k with i | i <;> rfl

lemma sumSq_rv (v : ι → ℂ) : ∑ j, ‖v j‖ ^ 2 = ∑ k, rv v k ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp only [rv, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma realEmb_mulVec (Y : Matrix ι ι ℂ) (v : ι → ℂ) : realEmb Y *ᵥ rv v = rv (Y *ᵥ v) := by
  funext k
  rcases k with i | i
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, realEmb,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.map_apply, Matrix.neg_apply,
      rv, Sum.elim_inl, Sum.elim_inr, Complex.re_sum, Complex.mul_re]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, realEmb,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply,
      rv, Sum.elim_inl, Sum.elim_inr, Complex.im_sum, Complex.mul_im]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **The operator norm through the real form**: `‖Y‖ ≤ θ` iff `‖Rx‖² ≤ θ² ‖x‖²` for every real
vector `x`, `R = realEmb Y`. -/
lemma norm_le_iff_real (Y : Matrix ι ι ℂ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖Y‖ ≤ θ ↔ ∀ x : ι ⊕ ι → ℝ, ∑ k, (realEmb Y *ᵥ x) k ^ 2 ≤ θ ^ 2 * ∑ k, x k ^ 2 := by
  constructor
  · intro h x
    have h1 := sumSq_mulVec_le Y (cv x)
    rw [sumSq_rv, sumSq_rv, rv_cv, ← realEmb_mulVec, rv_cv] at h1
    calc ∑ k, (realEmb Y *ᵥ x) k ^ 2 ≤ ‖Y‖ ^ 2 * ∑ k, x k ^ 2 := h1
      _ ≤ θ ^ 2 * ∑ k, x k ^ 2 := by
        gcongr
  · intro h
    refine opNorm_le_of_sumSq hθ fun v => ?_
    rw [sumSq_rv, sumSq_rv, ← realEmb_mulVec]
    exact h (rv v)

/-! ### The integer test matrix -/

/-- The integer numerators of the real and imaginary parts at exponent `e`. -/
noncomputable def numRe (Y : Matrix ι ι ℂ) (e : ℕ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => ⌊(Y i j).re * 2 ^ e⌋

noncomputable def numIm (Y : Matrix ι ι ℂ) (e : ℕ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => ⌊(Y i j).im * 2 ^ e⌋

/-- The integer real form `2^e realEmb(Y)`. -/
noncomputable def gR (Y : Matrix ι ι ℂ) (e : ℕ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ :=
  Matrix.fromBlocks (numRe Y e) (-(numIm Y e)) (numIm Y e) (numRe Y e)

/-- **The explicit numbering of the real coordinates** `ι ⊕ ι` by their ranks. -/
def realIdx (ι : Type) [Fintype ι] [Rk ι] : ι ⊕ ι ≃ Fin (Fintype.card (ι ⊕ ι)) :=
  Rk.eqvOfCard Rk.card_eq_fintypeCard

/-- **The integer test matrix** `num 4^e I − den Gᵀ G`, `G = 2^e realEmb(Y)`, reindexed. -/
noncomputable def hintF [Rk ι] (Y : Matrix ι ι ℂ) (e num den : ℕ) :
    Matrix (Fin (Fintype.card (ι ⊕ ι))) (Fin (Fintype.card (ι ⊕ ι))) ℤ :=
  ((num * 4 ^ e : ℤ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) - (den : ℤ) • ((gR Y e)ᵀ * gR Y e)).submatrix
    (realIdx ι).symm (realIdx ι).symm

lemma realEmb_eq (Y : Matrix ι ι ℂ) {e w : ℕ} (hY : ∀ i j, GD e w (Y i j)) (k l : ι ⊕ ι) :
    realEmb Y k l = (gR Y e k l : ℝ) / 2 ^ e := by
  have hre : ∀ i j, ((numRe Y e i j : ℤ) : ℝ) = (Y i j).re * 2 ^ e := by
    intro i j
    obtain ⟨a, ha, -⟩ := (hY i j).re_mul
    simp only [numRe, Matrix.of_apply, ha, Int.floor_intCast]
  have him : ∀ i j, ((numIm Y e i j : ℤ) : ℝ) = (Y i j).im * 2 ^ e := by
    intro i j
    obtain ⟨b, hb, -⟩ := (hY i j).im_mul
    simp only [numIm, Matrix.of_apply, hb, Int.floor_intCast]
  have h2 : (2 : ℝ) ^ e ≠ 0 := by positivity
  rcases k with i | i <;> rcases l with j | j <;>
    simp only [realEmb, gR, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply,
      Int.cast_neg, hre, him] <;> field_simp

lemma symm_hint [Rk ι] (Y : Matrix ι ι ℂ) (e num den : ℕ) :
    Psd.Symm (Psd.ofInt (hintF Y e num den)) := by
  have hs : ((num * 4 ^ e : ℤ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) -
      (den : ℤ) • ((gR Y e)ᵀ * gR Y e)).IsSymm :=
    (Matrix.isSymm_one.smul _).sub ((Matrix.isSymm_transpose_mul_self _).smul _)
  intro i j
  simp only [Psd.ofInt, hintF, Matrix.map_apply, Matrix.submatrix_apply]
  rw [hs.apply]

/-- The quadratic form as a dot product. -/
lemma qf_eq_dot {m : ℕ} (H : Matrix (Fin m) (Fin m) ℚ) (x : Fin m → ℝ) :
    Psd.qf H x = x ⬝ᵥ (H.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by
  simp only [Psd.qf, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The quadratic form of a reindexed integer matrix. -/
lemma qf_ofInt_submatrix {κ : Type} [Fintype κ] {m : ℕ} (G : Matrix κ κ ℤ) (e : κ ≃ Fin m)
    (x : Fin m → ℝ) :
    Psd.qf (Psd.ofInt (G.submatrix e.symm e.symm)) x =
      (x ∘ e) ⬝ᵥ (G.map (Int.cast : ℤ → ℝ) *ᵥ (x ∘ e)) := by
  simp only [Psd.qf, Psd.ofInt, dotProduct, mulVec, Matrix.map_apply, Matrix.submatrix_apply,
    Function.comp_apply, Rat.cast_intCast, Finset.mul_sum]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

/-- The quadratic form of the integer test matrix in the real coordinates of `ι ⊕ ι`. -/
lemma qf_hint [Rk ι] (Y : Matrix ι ι ℂ) {e w : ℕ} (hY : ∀ i j, GD e w (Y i j)) (num den : ℕ)
    (x : Fin (Fintype.card (ι ⊕ ι)) → ℝ) :
    Psd.qf (Psd.ofInt (hintF Y e num den)) x =
      4 ^ e * (num * ∑ k, (x ∘ realIdx ι) k ^ 2 -
        den * ∑ k, (realEmb Y *ᵥ (x ∘ realIdx ι)) k ^ 2) := by
  set y := x ∘ realIdx ι
  rw [hintF, qf_ofInt_submatrix]
  set G := (gR Y e).map (Int.cast : ℤ → ℝ) with hGdef
  have hG : G = (2 ^ e : ℝ) • realEmb Y := by
    ext k l
    simp only [hGdef, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [realEmb_eq Y hY]
    field_simp
  have hmap : ((num * 4 ^ e : ℤ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) -
      (den : ℤ) • ((gR Y e)ᵀ * gR Y e)).map (Int.cast : ℤ → ℝ) =
      ((num : ℝ) * 4 ^ e) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) - (den : ℝ) • (Gᵀ * G) := by
    ext k l
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, hGdef]
    push_cast
    split_ifs <;> simp
  rw [hmap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hG, Matrix.smul_mulVec]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [show (4 : ℝ) ^ e = 2 ^ e * 2 ^ e by rw [← mul_pow]; norm_num]
  simp only [Finset.mul_sum]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by ring

/-- **The exact operator-norm test**: for a Gaussian dyadic `Y` at exponent `e` and `θ ≥ 0` with
`θ² = num/den`, the test `psdQ` on the integer matrix `hintF` decides `‖Y‖ ≤ θ`, equality
included. -/
theorem normTest_iff [Rk ι] (Y : Matrix ι ι ℂ) {e w : ℕ} (hY : ∀ i j, GD e w (Y i j)) {θ : ℝ}
    (hθ : 0 ≤ θ) {num den : ℕ} (hden : 0 < den) (hq : θ ^ 2 = num / den) :
    Psd.psdQ _ (Psd.ofInt (hintF Y e num den)) = true ↔ ‖Y‖ ≤ θ := by
  rw [Psd.psdQ_iff _ _ (symm_hint Y e num den), norm_le_iff_real Y hθ]
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  have h4 : (0 : ℝ) < 4 ^ e := by positivity
  set eq := realIdx ι
  constructor
  · intro h y
    have := h (y ∘ eq.symm)
    rw [qf_hint Y hY] at this
    have hc : (y ∘ eq.symm) ∘ eq = y := by funext t; simp
    rw [hc] at this
    have h1 : 0 ≤ (num : ℝ) * ∑ k, y k ^ 2 - den * ∑ k, (realEmb Y *ᵥ y) k ^ 2 := by
      by_contra hneg
      push Not at hneg
      have : 4 ^ e * ((num : ℝ) * ∑ k, y k ^ 2 - den * ∑ k, (realEmb Y *ᵥ y) k ^ 2) < 0 :=
        mul_neg_of_pos_of_neg h4 hneg
      linarith
    rw [hq]
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  · intro h x
    rw [qf_hint Y hY]
    have := h (x ∘ eq)
    rw [hq, div_mul_eq_mul_div, le_div_iff₀ hd] at this
    have : 0 ≤ (num : ℝ) * ∑ k, (x ∘ eq) k ^ 2 - den * ∑ k, (realEmb Y *ᵥ (x ∘ eq)) k ^ 2 := by
      linarith
    positivity

/-- The bound on the entries of the integer test matrix. -/
def hintBound (n e w num den : ℕ) : ℕ := num * 4 ^ e + den * (2 * n) * 4 ^ w

lemma abs_gR_le (Y : Matrix ι ι ℂ) {e w : ℕ} (hY : ∀ i j, GD e w (Y i j)) (k l : ι ⊕ ι) :
    |gR Y e k l| < 2 ^ w := by
  have hre : ∀ i j, |numRe Y e i j| < 2 ^ w := by
    intro i j
    obtain ⟨a, ha, hab⟩ := (hY i j).re_mul
    simp only [numRe, Matrix.of_apply, ha, Int.floor_intCast]; exact hab
  have him : ∀ i j, |numIm Y e i j| < 2 ^ w := by
    intro i j
    obtain ⟨b, hb, hbb⟩ := (hY i j).im_mul
    simp only [numIm, Matrix.of_apply, hb, Int.floor_intCast]; exact hbb
  rcases k with i | i <;> rcases l with j | j <;>
    simp only [gR, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, abs_neg] <;>
    first | exact hre i j | exact him i j

lemma abs_hint_le [Rk ι] (Y : Matrix ι ι ℂ) {e w : ℕ} (hY : ∀ i j, GD e w (Y i j)) (num den : ℕ)
    (k l : Fin (Fintype.card (ι ⊕ ι))) :
    |hintF Y e num den k l| ≤ (hintBound (Fintype.card ι) e w num den : ℕ) := by
  set eq := realIdx ι
  simp only [hintF, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, hintBound]
  have hsum : |∑ m, gR Y e m (eq.symm k) * gR Y e m (eq.symm l)| ≤ (2 * Fintype.card ι) * 4 ^ w := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m, |gR Y e m (eq.symm k) * gR Y e m (eq.symm l)| ≤ ∑ _m : ι ⊕ ι, (4 : ℤ) ^ w := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [abs_mul, show (4 : ℤ) ^ w = 2 ^ w * 2 ^ w by rw [← mul_pow]; norm_num]
          exact mul_le_mul (abs_gR_le Y hY _ _).le (abs_gR_le Y hY _ _).le (abs_nonneg _)
            (by positivity)
      _ = (2 * Fintype.card ι) * 4 ^ w := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, nsmul_eq_mul]; push_cast; ring
  push_cast
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> simp [abs_of_nonneg (show (0 : ℤ) ≤ num * 4 ^ e by positivity)]
  · rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ den by positivity)]
    calc (den : ℤ) * |∑ m, gR Y e m (eq.symm k) * gR Y e m (eq.symm l)|
        ≤ (den : ℤ) * ((2 * Fintype.card ι) * 4 ^ w) :=
          mul_le_mul_of_nonneg_left hsum (Int.natCast_nonneg _)
      _ = (den : ℤ) * (2 * Fintype.card ι) * 4 ^ w := by ring

/-- **The bit cost of the exact operator-norm test** is polynomial in the order and the sizes. -/
theorem normTest_cost [Rk ι] (Y : Matrix ι ι ℂ) {e w : ℕ} (hY : ∀ i j, GD e w (Y i j)) (num den : ℕ) :
    Psd.psdCost _ (Psd.ofInt (hintF Y e num den)) ≤
      5 * (Fintype.card (ι ⊕ ι)) ^ 3 *
        Psd.cQ (4 * Psd.sig (Fintype.card (ι ⊕ ι)) (hintBound (Fintype.card ι) e w num den)) :=
  Psd.psdCost_le (hintF Y e num den) (abs_hint_le Y hY num den)

/-! ### The Frobenius test -/

/-- **The exact Frobenius test**: `τ_z(Y) = ‖Y‖_F/√z ≤ τ` iff `‖Y‖_F² ≤ z τ²`. With `τ² = num/den`
and Gaussian dyadic entries at exponent `e` this is the comparison of the integers
`den ∑ (a² + b²)` and `z · num · 4^e`. -/
theorem frobTest_iff (Y : Matrix ι ι ℂ) {e w : ℕ} (hY : ∀ i j, GD e w (Y i j)) (z : ℕ)
    (hz : 0 < z) {τ : ℝ} (hτ : 0 ≤ τ) {num den : ℕ} (hden : 0 < den) (hq : τ ^ 2 = num / den) :
    fnorm Y / Real.sqrt z ≤ τ ↔
      (den : ℤ) * ∑ i, ∑ j, ((numRe Y e i j) ^ 2 + (numIm Y e i j) ^ 2) ≤ z * num * 4 ^ e := by
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.2 hz'
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  have h4 : (0 : ℝ) < 4 ^ e := by positivity
  have hsum : ∑ i, ∑ j, ‖Y i j‖ ^ 2 =
      (∑ i, ∑ j, (((numRe Y e i j) ^ 2 + (numIm Y e i j) ^ 2 : ℤ) : ℝ)) / 4 ^ e := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨a, ha, -⟩ := (hY i j).re_mul
    obtain ⟨b, hb, -⟩ := (hY i j).im_mul
    have hre : ((numRe Y e i j : ℤ) : ℝ) = (Y i j).re * 2 ^ e := by
      simp only [numRe, Matrix.of_apply, ha, Int.floor_intCast]
    have him : ((numIm Y e i j : ℤ) : ℝ) = (Y i j).im * 2 ^ e := by
      simp only [numIm, Matrix.of_apply, hb, Int.floor_intCast]
    push_cast
    rw [hre, him, Complex.sq_norm, Complex.normSq_apply,
      show (4 : ℝ) ^ e = 2 ^ e * 2 ^ e by rw [← mul_pow]; norm_num]
    field_simp
  unfold fnorm
  rw [div_le_iff₀ hsz, Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hz'.le, hq, hsum]
  have hτz : 0 ≤ τ * Real.sqrt z := by positivity
  simp only [hτz, true_and]
  rw [div_le_iff₀ h4, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd]
  constructor
  · intro h
    have : ((den * ∑ i, ∑ j, ((numRe Y e i j) ^ 2 + (numIm Y e i j) ^ 2) : ℤ) : ℝ) ≤
        ((z * num * 4 ^ e : ℤ) : ℝ) := by
      push_cast at h ⊢; linarith
    exact_mod_cast this
  · intro h
    have h' : ((den * ∑ i, ∑ j, ((numRe Y e i j) ^ 2 + (numIm Y e i j) ^ 2) : ℤ) : ℝ) ≤
        ((z * num * 4 ^ e : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith

end Algo

end Graded
