import GradedSynthesis.Algo.XArith
import GradedSynthesis.Algo.Dyadic

/-!
# Gaussian dyadic matrices at a fixed exponent, executed (Section 8)

The compiler of Theorem 2.2 keeps every matrix as the integer numerators of its entries at a
common exponent: `X : DM m n` stands for the matrix `toC e X` with entries `(a + b i)/2^e`,
`(a, b) = X i j` (`Algo/Dyadic.lean`: `GD`, `MGD`). `Bnd w X`: all numerators are below `2^w`
in absolute value, so `toC e X` is `MGD e w` (`mgd_toC`); conversely every `MGD e w` matrix has
such numerators (`toC_ofM`, `bnd_ofM`).

**Counted operations** (all arithmetic through the counted integer operations of
`Algo/XArith.lean`, one more operation per cell produced), each with its value against the
complex matrices, the width of its result and its cost:

* `addD`, `subD`, `negD`: sum, difference, negation at a common exponent (width `+1`);
* `shlD k`: scaling by `2^k` (`toC e (shlD k X) = 2^k • toC e X`), equivalently the exponent
  change `e ↦ e + k` (`toC_shlD`); `alignD e E`: alignment to an exponent `E ≥ e`; `shrD k`:
  exact division by `2^k`; an exponent change without arithmetic is `toC_exp`; `addAD`,
  `subAD`: sum and difference at different exponents, aligned to the larger one;
* `mulD`: product, exponents add, width `w + w' + 1 + ⌈log₂ n⌉` (as `MGD.mul`);
* `ctD`: conjugate transpose; `subMD`: submatrix (`toC_submatrix_finSum`: the four blocks of a
  matrix over `Fin (m₁ + m₂) × Fin (n₁ + n₂)`); `blocksD`: the block matrix `Matrix.fromBlocks`
  reindexed along `Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂)`; `oneD`: identity.

The cost of an operation producing an `m × n` matrix with at most `B` per cell is at most
`m (n (B + 1) + 1)` (`tab2C_cost_le`); with operands below `2^Z` every integer operation costs
at most `cB Z = 4 (2Z + 1)²`.
-/

open Matrix
open scoped BigOperators

namespace Graded

namespace Algo

namespace X

open Exec

variable {α : Type} {m n p : ℕ}

/-! ### Counted tabulation of matrices -/

/-- **A counted tabulation of a matrix**, row by row, one more operation per cell and row. -/
def tab2C (m n : ℕ) (f : Fin m → Fin n → Cnt α) : Cnt (Fin m → Fin n → α) :=
  tabC m fun i => tabC n fun j => f i j

@[simp] lemma tab2C_val (m n : ℕ) (f : Fin m → Fin n → Cnt α) :
    (tab2C m n f).val = fun i j => (f i j).val := by
  simp [tab2C]

/-- A uniform bound on a counted tabulation of a matrix. -/
lemma tab2C_cost_le {B : ℕ} (f : Fin m → Fin n → Cnt α) (h : ∀ i j, (f i j).cost ≤ B) :
    (tab2C m n f).cost ≤ m * (n * (B + 1) + 1) :=
  tabC_cost_le _ fun i => tabC_cost_le _ fun j => h i j

/-- **A counted concatenation** of two rows (`Fin.append`), one operation per cell. -/
def catC {a b : ℕ} (u : Fin a → α) (v : Fin b → α) : Cnt (Fin (a + b) → α) := do
  let u' ← tabC a fun i => pure (u i)
  let v' ← tabC b fun j => pure (v j)
  pure (Fin.append u' v')

@[simp] lemma catC_val {a b : ℕ} (u : Fin a → α) (v : Fin b → α) :
    (catC u v).val = Fin.append u v := by
  simp [catC]

@[simp] lemma catC_cost {a b : ℕ} (u : Fin a → α) (v : Fin b → α) : (catC u v).cost = a + b := by
  simp [catC, tabC_cost]

/-! ### The representation -/

/-- **Numerators of a Gaussian dyadic matrix**: the entry `(a, b)` stands for `(a + b i)/2^e`. -/
abbrev DM (m n : ℕ) := Fin m → Fin n → ℤ × ℤ

/-- The Gaussian dyadic `(a + b i)/2^e`. -/
noncomputable def gdv (e : ℕ) (q : ℤ × ℤ) : ℂ := ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) / 2 ^ e

/-- **The value of a representation at exponent `e`.** -/
noncomputable def toC (e : ℕ) (X : DM m n) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => gdv e (X i j)

@[simp] lemma toC_apply (e : ℕ) (X : DM m n) (i : Fin m) (j : Fin n) :
    toC e X i j = gdv e (X i j) := rfl

/-- All numerators are below `2^w` in absolute value. -/
def Bnd (w : ℕ) (X : DM m n) : Prop := ∀ i j, |(X i j).1| < 2 ^ w ∧ |(X i j).2| < 2 ^ w

lemma two_pow_le_two_pow {w w' : ℕ} (h : w ≤ w') : (2 : ℤ) ^ w ≤ 2 ^ w' :=
  pow_le_pow_right₀ (by norm_num) h

lemma Bnd.mono {w w' : ℕ} {X : DM m n} (h : w ≤ w') (hX : Bnd w X) : Bnd w' X := fun i j =>
  ⟨(hX i j).1.trans_le (two_pow_le_two_pow h), (hX i j).2.trans_le (two_pow_le_two_pow h)⟩

lemma gdv_re (e : ℕ) (q : ℤ × ℤ) : (gdv e q).re * 2 ^ e = q.1 := by
  have h2 : ((2 : ℂ) ^ e) = ((2 ^ e : ℝ) : ℂ) := by push_cast; ring
  rw [gdv, h2, Complex.div_ofReal_re]
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  field_simp

lemma gdv_im (e : ℕ) (q : ℤ × ℤ) : (gdv e q).im * 2 ^ e = q.2 := by
  have h2 : ((2 : ℂ) ^ e) = ((2 ^ e : ℝ) : ℂ) := by push_cast; ring
  rw [gdv, h2, Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  field_simp

lemma gdv_add (e : ℕ) (a b c d : ℤ) : gdv e (a + c, b + d) = gdv e (a, b) + gdv e (c, d) := by
  simp only [gdv]; push_cast; ring

lemma gdv_sub (e : ℕ) (a b c d : ℤ) : gdv e (a - c, b - d) = gdv e (a, b) - gdv e (c, d) := by
  simp only [gdv]; push_cast; ring

lemma gdv_neg (e : ℕ) (a b : ℤ) : gdv e (-a, -b) = -gdv e (a, b) := by
  simp only [gdv]; push_cast; ring

lemma gdv_shl (e k : ℕ) (a b : ℤ) : gdv (e + k) (a * 2 ^ k, b * 2 ^ k) = gdv e (a, b) := by
  simp only [gdv, pow_add]; push_cast; field_simp

lemma gdv_exp (e k : ℕ) (q : ℤ × ℤ) : gdv (e + k) q = ((2 : ℂ) ^ k)⁻¹ * gdv e q := by
  simp only [gdv, pow_add]; field_simp

lemma gdv_mul (e e' : ℕ) (a b c d : ℤ) :
    gdv (e + e') (a * c - b * d, a * d + b * c) = gdv e (a, b) * gdv e' (c, d) := by
  simp only [gdv, pow_add, div_mul_div_comm]
  congr 1
  push_cast
  linear_combination (-(b * d : ℂ)) * Complex.I_sq

lemma gdv_sum (e : ℕ) (q r : Fin n → ℤ) :
    gdv e (∑ j, q j, ∑ j, r j) = ∑ j, gdv e (q j, r j) := by
  simp only [gdv, ← Finset.sum_div]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]

lemma gdv_star (e : ℕ) (a b : ℤ) : star (gdv e (a, b)) = gdv e (a, -b) := by
  simp [gdv, star_div₀, Complex.conj_I]

/-- **The represented matrix is Gaussian dyadic** at exponent `e` and width `w`. -/
lemma mgd_toC {w : ℕ} (e : ℕ) {X : DM m n} (hX : Bnd w X) : MGD e w (toC e X) := fun i j =>
  ⟨(X i j).1, (X i j).2, rfl, (hX i j).1, (hX i j).2⟩

/-- The real numerators of `numRe` are the first numerators. -/
lemma numRe_toC (e : ℕ) (X : DM n n) (i j : Fin n) : numRe (toC e X) e i j = (X i j).1 := by
  simp only [numRe, Matrix.of_apply, toC_apply, gdv_re, Int.floor_intCast]

/-- The imaginary numerators of `numIm` are the second numerators. -/
lemma numIm_toC (e : ℕ) (X : DM n n) (i j : Fin n) : numIm (toC e X) e i j = (X i j).2 := by
  simp only [numIm, Matrix.of_apply, toC_apply, gdv_im, Int.floor_intCast]

/-- The numerators of a matrix at exponent `e`. -/
noncomputable def ofM (e : ℕ) (Y : Matrix (Fin m) (Fin n) ℂ) : DM m n :=
  fun i j => (⌊(Y i j).re * 2 ^ e⌋, ⌊(Y i j).im * 2 ^ e⌋)

lemma ofM_spec {e w : ℕ} {Y : Matrix (Fin m) (Fin n) ℂ} (hY : MGD e w Y) (i : Fin m) (j : Fin n) :
    gdv e (ofM e Y i j) = Y i j ∧ |(ofM e Y i j).1| < 2 ^ w ∧ |(ofM e Y i j).2| < 2 ^ w := by
  obtain ⟨a, b, hab, ha, hb⟩ := hY i j
  have hY' : Y i j = gdv e (a, b) := hab
  have h1 : (ofM e Y i j) = (a, b) := by
    simp only [ofM, hY']
    rw [gdv_re, gdv_im, Int.floor_intCast, Int.floor_intCast]
  rw [h1, hY']
  exact ⟨rfl, ha, hb⟩

/-- **Every `MGD e w` matrix is represented** at exponent `e`. -/
lemma toC_ofM {e w : ℕ} {Y : Matrix (Fin m) (Fin n) ℂ} (hY : MGD e w Y) : toC e (ofM e Y) = Y := by
  ext i j; exact (ofM_spec hY i j).1

lemma bnd_ofM {e w : ℕ} {Y : Matrix (Fin m) (Fin n) ℂ} (hY : MGD e w Y) : Bnd w (ofM e Y) :=
  fun i j => (ofM_spec hY i j).2

/-- Every representation has numerators below `2^w` for some `w`. -/
lemma exists_bnd (X : DM m n) : ∃ w, Bnd w X := by
  set S := ∑ i, ∑ j, ((X i j).1.natAbs + (X i j).2.natAbs)
  refine ⟨S, fun i j => ?_⟩
  have h1 : (X i j).1.natAbs + (X i j).2.natAbs ≤
      ∑ j', ((X i j').1.natAbs + (X i j').2.natAbs) :=
    Finset.single_le_sum (f := fun j' => (X i j').1.natAbs + (X i j').2.natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : ∑ j', ((X i j').1.natAbs + (X i j').2.natAbs) ≤ S :=
    Finset.single_le_sum (f := fun i' => ∑ j', ((X i' j').1.natAbs + (X i' j').2.natAbs))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hS : S < 2 ^ S := Nat.lt_two_pow_self
  have ha : (X i j).1.natAbs < 2 ^ S := by omega
  have hb : (X i j).2.natAbs < 2 ^ S := by omega
  constructor
  · rw [← Int.natCast_natAbs]; exact_mod_cast ha
  · rw [← Int.natCast_natAbs]; exact_mod_cast hb

/-- **An exponent change without arithmetic**: `toC (e + k) X = 2^{−k} toC e X`. -/
lemma toC_exp (e k : ℕ) (X : DM m n) : toC (e + k) X = ((2 : ℂ) ^ k)⁻¹ • toC e X := by
  ext i j; simp [gdv_exp]

/-! ### Bounds on integers -/

lemma abs_lt_max_left {a : ℤ} {w : ℕ} (w' : ℕ) (h : |a| < 2 ^ w) : |a| < 2 ^ max w w' :=
  h.trans_le (two_pow_le_two_pow (le_max_left _ _))

lemma abs_lt_max_right {a : ℤ} {w' : ℕ} (w : ℕ) (h : |a| < 2 ^ w') : |a| < 2 ^ max w w' :=
  h.trans_le (two_pow_le_two_pow (le_max_right _ _))

lemma abs_lt_mono {a : ℤ} {w w' : ℕ} (h : |a| < 2 ^ w) (hw : w ≤ w') : |a| < 2 ^ w' :=
  h.trans_le (two_pow_le_two_pow hw)

lemma abs_sub_lt {a b : ℤ} {w w' : ℕ} (ha : |a| < 2 ^ w) (hb : |b| < 2 ^ w') :
    |a - b| < 2 ^ (max w w' + 1) := by
  rw [sub_eq_add_neg]
  exact GD.abs_add_lt ha (by rwa [abs_neg])

lemma abs_mul_lt {a b : ℤ} {w w' : ℕ} (ha : |a| < 2 ^ w) (hb : |b| < 2 ^ w') :
    |a * b| < 2 ^ (w + w') := by
  rw [abs_mul, pow_add]
  exact mul_lt_mul'' ha hb (abs_nonneg _) (abs_nonneg _)

lemma abs_shl_lt {a : ℤ} {w : ℕ} (ha : |a| < 2 ^ w) (k : ℕ) : |a * 2 ^ k| < 2 ^ (w + k) :=
  GD.abs_mul_two_pow_lt ha k

/-! ### Sum, difference, negation -/

/-- **A counted sum** at a common exponent. -/
def addD (X Y : DM m n) : Cnt (DM m n) :=
  tab2C m n fun i j => do
    let a ← addZ (X i j).1 (Y i j).1
    let b ← addZ (X i j).2 (Y i j).2
    pure (a, b)

/-- **A counted difference** at a common exponent. -/
def subD (X Y : DM m n) : Cnt (DM m n) :=
  tab2C m n fun i j => do
    let a ← subZ (X i j).1 (Y i j).1
    let b ← subZ (X i j).2 (Y i j).2
    pure (a, b)

/-- **A counted negation.** -/
def negD (X : DM m n) : Cnt (DM m n) :=
  tab2C m n fun i j => do
    let a ← negZ (X i j).1
    let b ← negZ (X i j).2
    pure (a, b)

lemma addD_val (X Y : DM m n) : (addD X Y).val = fun i j => ((X i j).1 + (Y i j).1,
    (X i j).2 + (Y i j).2) := by
  simp [addD]

lemma subD_val (X Y : DM m n) : (subD X Y).val = fun i j => ((X i j).1 - (Y i j).1,
    (X i j).2 - (Y i j).2) := by
  simp [subD]

lemma negD_val (X : DM m n) : (negD X).val = fun i j => (-(X i j).1, -(X i j).2) := by
  simp [negD]

@[simp] lemma toC_addD (e : ℕ) (X Y : DM m n) : toC e (addD X Y).val = toC e X + toC e Y := by
  ext i j; simp [addD_val, gdv_add]

@[simp] lemma toC_subD (e : ℕ) (X Y : DM m n) : toC e (subD X Y).val = toC e X - toC e Y := by
  ext i j; simp [subD_val, gdv_sub]

@[simp] lemma toC_negD (e : ℕ) (X : DM m n) : toC e (negD X).val = -toC e X := by
  ext i j; simp [negD_val, gdv_neg]

lemma bnd_addD {w w' : ℕ} {X Y : DM m n} (hX : Bnd w X) (hY : Bnd w' Y) :
    Bnd (max w w' + 1) (addD X Y).val := fun i j => by
  rw [addD_val]
  exact ⟨GD.abs_add_lt (hX i j).1 (hY i j).1, GD.abs_add_lt (hX i j).2 (hY i j).2⟩

lemma bnd_subD {w w' : ℕ} {X Y : DM m n} (hX : Bnd w X) (hY : Bnd w' Y) :
    Bnd (max w w' + 1) (subD X Y).val := fun i j => by
  rw [subD_val]
  exact ⟨abs_sub_lt (hX i j).1 (hY i j).1, abs_sub_lt (hX i j).2 (hY i j).2⟩

lemma bnd_negD {w : ℕ} {X : DM m n} (hX : Bnd w X) : Bnd w (negD X).val := fun i j => by
  rw [negD_val]
  simp only [abs_neg]
  exact hX i j

lemma addD_cost_le {w w' : ℕ} {X Y : DM m n} (hX : Bnd w X) (hY : Bnd w' Y) :
    (addD X Y).cost ≤ m * (n * (2 * cB (max w w') + 1) + 1) := by
  refine tab2C_cost_le _ fun i j => ?_
  simp only [cost_bind, addZ_cost, cost_pure, add_zero]
  have h1 := cZ_le (abs_lt_max_left w' (hX i j).1) (abs_lt_max_right w (hY i j).1)
  have h2 := cZ_le (abs_lt_max_left w' (hX i j).2) (abs_lt_max_right w (hY i j).2)
  omega

lemma subD_cost_le {w w' : ℕ} {X Y : DM m n} (hX : Bnd w X) (hY : Bnd w' Y) :
    (subD X Y).cost ≤ m * (n * (2 * cB (max w w') + 1) + 1) := by
  refine tab2C_cost_le _ fun i j => ?_
  simp only [cost_bind, subZ_cost, cost_pure, add_zero]
  have h1 := cZ_le (abs_lt_max_left w' (hX i j).1) (abs_lt_max_right w (hY i j).1)
  have h2 := cZ_le (abs_lt_max_left w' (hX i j).2) (abs_lt_max_right w (hY i j).2)
  omega

lemma negD_cost_le {w : ℕ} {X : DM m n} (hX : Bnd w X) :
    (negD X).cost ≤ m * (n * (2 * cB w + 1) + 1) := by
  refine tab2C_cost_le _ fun i j => ?_
  simp only [cost_bind, negZ_cost, cost_pure, add_zero]
  have h1 := cZ0_le (hX i j).1
  have h2 := cZ0_le (hX i j).2
  omega

/-! ### Scaling by powers of two and exponent changes -/

/-- **A counted scaling by `2^k`**: both numerators shifted by `k` places. -/
def shlD (k : ℕ) (X : DM m n) : Cnt (DM m n) :=
  tab2C m n fun i j => do
    let a ← shlZ (X i j).1 k
    let b ← shlZ (X i j).2 k
    pure (a, b)

/-- **The counted alignment** of a matrix at exponent `e` to the exponent `E ≥ e`. -/
def alignD (e E : ℕ) (X : DM m n) : Cnt (DM m n) := shlD (E - e) X

/-- **A counted exact division by `2^k`** of both numerators. -/
def shrD (k : ℕ) (X : DM m n) : Cnt (DM m n) :=
  tab2C m n fun i j => do
    let a ← shrZ (X i j).1 k
    let b ← shrZ (X i j).2 k
    pure (a, b)

lemma shlD_val (k : ℕ) (X : DM m n) :
    (shlD k X).val = fun i j => ((X i j).1 * 2 ^ k, (X i j).2 * 2 ^ k) := by
  simp [shlD]

lemma shrD_val (k : ℕ) (X : DM m n) :
    (shrD k X).val = fun i j => ((X i j).1 / 2 ^ k, (X i j).2 / 2 ^ k) := by
  simp [shrD]

/-- **The scaled numerators at exponent `e + k` represent the same matrix.** -/
@[simp] lemma toC_shlD (e k : ℕ) (X : DM m n) : toC (e + k) (shlD k X).val = toC e X := by
  ext i j; simp [shlD_val, gdv_shl]

/-- **Scaling by `2^k`.** -/
lemma toC_shlD' (e k : ℕ) (X : DM m n) : toC e (shlD k X).val = (2 : ℂ) ^ k • toC e X := by
  have h := toC_exp e k (shlD k X).val
  rw [toC_shlD] at h
  rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

/-- **Alignment to a common exponent.** -/
lemma toC_alignD {e E : ℕ} (h : e ≤ E) (X : DM m n) : toC E (alignD e E X).val = toC e X := by
  have := toC_shlD e (E - e) X
  rwa [Nat.add_sub_cancel' h] at this

/-- **The exact division by `2^k`** lowers the exponent by `k`. -/
lemma toC_shrD (e k : ℕ) {X : DM m n}
    (h : ∀ i j, (2 : ℤ) ^ k ∣ (X i j).1 ∧ (2 : ℤ) ^ k ∣ (X i j).2) :
    toC e (shrD k X).val = toC (e + k) X := by
  ext i j
  simp only [toC_apply, shrD_val]
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h i j
  have e1 : (X i j) = (a * 2 ^ k, b * 2 ^ k) := by
    ext
    · rw [ha]; ring
    · rw [hb]; ring
  rw [e1, gdv_shl]
  simp only
  rw [Int.mul_ediv_cancel _ (by positivity), Int.mul_ediv_cancel _ (by positivity)]

lemma bnd_shlD {w : ℕ} (k : ℕ) {X : DM m n} (hX : Bnd w X) : Bnd (w + k) (shlD k X).val :=
  fun i j => by
    rw [shlD_val]
    exact ⟨abs_shl_lt (hX i j).1 k, abs_shl_lt (hX i j).2 k⟩

lemma bnd_alignD {w : ℕ} (e E : ℕ) {X : DM m n} (hX : Bnd w X) :
    Bnd (w + (E - e)) (alignD e E X).val := bnd_shlD (E - e) hX

lemma shlD_cost_le {w : ℕ} (k : ℕ) {X : DM m n} (hX : Bnd w X) :
    (shlD k X).cost ≤ m * (n * (2 * cB (w + k + 1) + 1) + 1) := by
  refine tab2C_cost_le _ fun i j => ?_
  simp only [cost_bind, shlZ_cost, cost_pure, add_zero]
  have h1 := cZs_le (abs_lt_mono (hX i j).1 (by omega : w ≤ w + k + 1)) (by omega : k < w + k + 1)
  have h2 := cZs_le (abs_lt_mono (hX i j).2 (by omega : w ≤ w + k + 1)) (by omega : k < w + k + 1)
  omega

lemma alignD_cost_le {w : ℕ} (e E : ℕ) {X : DM m n} (hX : Bnd w X) :
    (alignD e E X).cost ≤ m * (n * (2 * cB (w + (E - e) + 1) + 1) + 1) :=
  shlD_cost_le (E - e) hX

lemma shrD_cost_le {w : ℕ} (k : ℕ) {X : DM m n} (hX : Bnd w X) :
    (shrD k X).cost ≤ m * (n * (2 * cB (w + k + 1) + 1) + 1) := by
  refine tab2C_cost_le _ fun i j => ?_
  simp only [cost_bind, shrZ_cost, cost_pure, add_zero]
  have h1 := cZs_le (abs_lt_mono (hX i j).1 (by omega : w ≤ w + k + 1)) (by omega : k < w + k + 1)
  have h2 := cZs_le (abs_lt_mono (hX i j).2 (by omega : w ≤ w + k + 1)) (by omega : k < w + k + 1)
  omega

/-! ### Sums at different exponents -/

/-- **A counted sum at different exponents**: both aligned to `max e e'`, then added. -/
def addAD (e e' : ℕ) (X Y : DM m n) : Cnt (DM m n) := do
  let X' ← alignD e (max e e') X
  let Y' ← alignD e' (max e e') Y
  addD X' Y'

/-- **A counted difference at different exponents**: both aligned to `max e e'`, then
subtracted. -/
def subAD (e e' : ℕ) (X Y : DM m n) : Cnt (DM m n) := do
  let X' ← alignD e (max e e') X
  let Y' ← alignD e' (max e e') Y
  subD X' Y'

@[simp] lemma toC_addAD (e e' : ℕ) (X Y : DM m n) :
    toC (max e e') (addAD e e' X Y).val = toC e X + toC e' Y := by
  simp only [addAD, val_bind, toC_addD, toC_alignD (le_max_left e e'),
    toC_alignD (le_max_right e e')]

@[simp] lemma toC_subAD (e e' : ℕ) (X Y : DM m n) :
    toC (max e e') (subAD e e' X Y).val = toC e X - toC e' Y := by
  simp only [subAD, val_bind, toC_subD, toC_alignD (le_max_left e e'),
    toC_alignD (le_max_right e e')]

lemma bnd_addAD {w w' : ℕ} (e e' : ℕ) {X Y : DM m n} (hX : Bnd w X) (hY : Bnd w' Y) :
    Bnd (max w w' + (max e e' - min e e') + 1) (addAD e e' X Y).val := by
  have h := bnd_addD (bnd_alignD e (max e e') hX) (bnd_alignD e' (max e e') hY)
  exact h.mono (by omega)

lemma bnd_subAD {w w' : ℕ} (e e' : ℕ) {X Y : DM m n} (hX : Bnd w X) (hY : Bnd w' Y) :
    Bnd (max w w' + (max e e' - min e e') + 1) (subAD e e' X Y).val := by
  have h := bnd_subD (bnd_alignD e (max e e') hX) (bnd_alignD e' (max e e') hY)
  exact h.mono (by omega)

lemma addAD_cost_le {w w' : ℕ} (e e' : ℕ) {X Y : DM m n} (hX : Bnd w X) (hY : Bnd w' Y) :
    (addAD e e' X Y).cost ≤
      3 * (m * (n * (2 * cB (max w w' + (max e e' - min e e') + 1) + 1) + 1)) := by
  set W := max w w' + (max e e' - min e e') + 1
  have h1 : (alignD e (max e e') X).cost ≤ m * (n * (2 * cB W + 1) + 1) :=
    (alignD_cost_le e _ hX).trans (by gcongr; exact cB_mono (by omega))
  have h2 : (alignD e' (max e e') Y).cost ≤ m * (n * (2 * cB W + 1) + 1) :=
    (alignD_cost_le e' _ hY).trans (by gcongr; exact cB_mono (by omega))
  have h3 : (addD (alignD e (max e e') X).val (alignD e' (max e e') Y).val).cost ≤
      m * (n * (2 * cB W + 1) + 1) :=
    (addD_cost_le (bnd_alignD e _ hX) (bnd_alignD e' _ hY)).trans
      (by gcongr; exact cB_mono (by omega))
  simp only [addAD, cost_bind]
  omega

lemma subAD_cost_le {w w' : ℕ} (e e' : ℕ) {X Y : DM m n} (hX : Bnd w X) (hY : Bnd w' Y) :
    (subAD e e' X Y).cost ≤
      3 * (m * (n * (2 * cB (max w w' + (max e e' - min e e') + 1) + 1) + 1)) := by
  set W := max w w' + (max e e' - min e e') + 1
  have h1 : (alignD e (max e e') X).cost ≤ m * (n * (2 * cB W + 1) + 1) :=
    (alignD_cost_le e _ hX).trans (by gcongr; exact cB_mono (by omega))
  have h2 : (alignD e' (max e e') Y).cost ≤ m * (n * (2 * cB W + 1) + 1) :=
    (alignD_cost_le e' _ hY).trans (by gcongr; exact cB_mono (by omega))
  have h3 : (subD (alignD e (max e e') X).val (alignD e' (max e e') Y).val).cost ≤
      m * (n * (2 * cB W + 1) + 1) :=
    (subD_cost_le (bnd_alignD e _ hX) (bnd_alignD e' _ hY)).trans
      (by gcongr; exact cB_mono (by omega))
  simp only [subAD, cost_bind]
  omega

/-! ### Product -/

/-- The real part of the `j`-th term of entry `(i, k)` of a product, counted. -/
def reTerm (X : DM m n) (Y : DM n p) (i : Fin m) (k : Fin p) (j : Fin n) : Cnt ℤ := do
  let t ← mulZ (X i j).1 (Y j k).1
  let u ← mulZ (X i j).2 (Y j k).2
  subZ t u

/-- The imaginary part of the `j`-th term of entry `(i, k)` of a product, counted. -/
def imTerm (X : DM m n) (Y : DM n p) (i : Fin m) (k : Fin p) (j : Fin n) : Cnt ℤ := do
  let t ← mulZ (X i j).1 (Y j k).2
  let u ← mulZ (X i j).2 (Y j k).1
  addZ t u

/-- **A counted product**: the exponents add. -/
def mulD (X : DM m n) (Y : DM n p) : Cnt (DM m p) :=
  tab2C m p fun i k => do
    let a ← sumZC n (reTerm X Y i k)
    let b ← sumZC n (imTerm X Y i k)
    pure (a, b)

@[simp] lemma reTerm_val (X : DM m n) (Y : DM n p) (i : Fin m) (k : Fin p) (j : Fin n) :
    (reTerm X Y i k j).val = (X i j).1 * (Y j k).1 - (X i j).2 * (Y j k).2 := rfl

@[simp] lemma imTerm_val (X : DM m n) (Y : DM n p) (i : Fin m) (k : Fin p) (j : Fin n) :
    (imTerm X Y i k j).val = (X i j).1 * (Y j k).2 + (X i j).2 * (Y j k).1 := rfl

lemma mulD_val (X : DM m n) (Y : DM n p) : (mulD X Y).val = fun i k =>
    (∑ j, ((X i j).1 * (Y j k).1 - (X i j).2 * (Y j k).2),
      ∑ j, ((X i j).1 * (Y j k).2 + (X i j).2 * (Y j k).1)) := by
  simp [mulD]

/-- **The product of the represented matrices**, at the sum of the exponents. -/
@[simp] lemma toC_mulD (e e' : ℕ) (X : DM m n) (Y : DM n p) :
    toC (e + e') (mulD X Y).val = toC e X * toC e' Y := by
  ext i k
  rw [mulD_val, toC_apply, gdv_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toC_apply, toC_apply, gdv_mul]

lemma abs_reTerm_lt {w w' : ℕ} {X : DM m n} {Y : DM n p} (hX : Bnd w X) (hY : Bnd w' Y)
    (i : Fin m) (k : Fin p) (j : Fin n) : |(reTerm X Y i k j).val| < 2 ^ (w + w' + 1) := by
  have := abs_sub_lt (abs_mul_lt (hX i j).1 (hY j k).1) (abs_mul_lt (hX i j).2 (hY j k).2)
  rwa [max_self] at this

lemma abs_imTerm_lt {w w' : ℕ} {X : DM m n} {Y : DM n p} (hX : Bnd w X) (hY : Bnd w' Y)
    (i : Fin m) (k : Fin p) (j : Fin n) : |(imTerm X Y i k j).val| < 2 ^ (w + w' + 1) := by
  have := GD.abs_add_lt (abs_mul_lt (hX i j).1 (hY j k).2) (abs_mul_lt (hX i j).2 (hY j k).1)
  rwa [max_self] at this

lemma clog_le (n w : ℕ) : n * 2 ^ w ≤ 2 ^ (w + Nat.clog 2 n) := by
  rw [pow_add, mul_comm (2 ^ w)]
  exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) n)

/-- **Width of a product**: `w + w' + 1 + ⌈log₂ n⌉`. -/
lemma bnd_mulD {w w' : ℕ} {X : DM m n} {Y : DM n p} (hX : Bnd w X) (hY : Bnd w' Y) :
    Bnd (w + w' + 1 + Nat.clog 2 n) (mulD X Y).val := fun i k => by
  have h1 := abs_sumZC_lt (reTerm X Y i k) (abs_reTerm_lt hX hY i k) (clog_le n _)
  have h2 := abs_sumZC_lt (imTerm X Y i k) (abs_imTerm_lt hX hY i k) (clog_le n _)
  simp only [sumZC_val] at h1 h2
  rw [mulD_val]
  exact ⟨h1, h2⟩

lemma reTerm_cost_le {w w' : ℕ} {X : DM m n} {Y : DM n p} (hX : Bnd w X) (hY : Bnd w' Y)
    (i : Fin m) (k : Fin p) (j : Fin n) :
    (reTerm X Y i k j).cost ≤ 3 * cB (w + w' + 1 + Nat.clog 2 n) := by
  set Z := w + w' + 1 + Nat.clog 2 n
  simp only [reTerm, cost_bind, mulZ_cost, subZ_cost, mulZ_val]
  have h1 := cZ_le (abs_lt_mono (hX i j).1 (by omega : w ≤ Z)) (abs_lt_mono (hY j k).1
    (by omega : w' ≤ Z))
  have h2 := cZ_le (abs_lt_mono (hX i j).2 (by omega : w ≤ Z)) (abs_lt_mono (hY j k).2
    (by omega : w' ≤ Z))
  have h3 := cZ_le (abs_lt_mono (abs_mul_lt (hX i j).1 (hY j k).1) (by omega : w + w' ≤ Z))
    (abs_lt_mono (abs_mul_lt (hX i j).2 (hY j k).2) (by omega : w + w' ≤ Z))
  omega

lemma imTerm_cost_le {w w' : ℕ} {X : DM m n} {Y : DM n p} (hX : Bnd w X) (hY : Bnd w' Y)
    (i : Fin m) (k : Fin p) (j : Fin n) :
    (imTerm X Y i k j).cost ≤ 3 * cB (w + w' + 1 + Nat.clog 2 n) := by
  set Z := w + w' + 1 + Nat.clog 2 n
  simp only [imTerm, cost_bind, mulZ_cost, addZ_cost, mulZ_val]
  have h1 := cZ_le (abs_lt_mono (hX i j).1 (by omega : w ≤ Z)) (abs_lt_mono (hY j k).2
    (by omega : w' ≤ Z))
  have h2 := cZ_le (abs_lt_mono (hX i j).2 (by omega : w ≤ Z)) (abs_lt_mono (hY j k).1
    (by omega : w' ≤ Z))
  have h3 := cZ_le (abs_lt_mono (abs_mul_lt (hX i j).1 (hY j k).2) (by omega : w + w' ≤ Z))
    (abs_lt_mono (abs_mul_lt (hX i j).2 (hY j k).1) (by omega : w + w' ≤ Z))
  omega

/-- **The cost of a product**: at most `8 n` integer operations per entry, each on numbers below
`2^Z`, `Z = w + w' + 1 + ⌈log₂ n⌉`. -/
lemma mulD_cost_le {w w' : ℕ} {X : DM m n} {Y : DM n p} (hX : Bnd w X) (hY : Bnd w' Y) :
    (mulD X Y).cost ≤ m * (p * (8 * n * cB (w + w' + 1 + Nat.clog 2 n) + 1) + 1) := by
  refine tab2C_cost_le _ fun i k => ?_
  simp only [cost_bind, cost_pure, add_zero]
  have h1 := sumZC_cost_le n (reTerm X Y i k) (abs_reTerm_lt hX hY i k)
    (reTerm_cost_le hX hY i k) (clog_le n _)
  have h2 := sumZC_cost_le n (imTerm X Y i k) (abs_imTerm_lt hX hY i k)
    (imTerm_cost_le hX hY i k) (clog_le n _)
  have e : 8 * n * cB (w + w' + 1 + Nat.clog 2 n) =
      n * (3 * cB (w + w' + 1 + Nat.clog 2 n) + cB (w + w' + 1 + Nat.clog 2 n)) +
      n * (3 * cB (w + w' + 1 + Nat.clog 2 n) + cB (w + w' + 1 + Nat.clog 2 n)) := by ring
  omega

/-! ### Conjugate transpose, submatrices, blocks, identity -/

/-- **A counted conjugate transpose**: one negation per entry. -/
def ctD (X : DM m n) : Cnt (DM n m) :=
  tab2C n m fun i j => do
    let b ← negZ (X j i).2
    pure ((X j i).1, b)

lemma ctD_val (X : DM m n) : (ctD X).val = fun i j => ((X j i).1, -(X j i).2) := by
  simp [ctD]

@[simp] lemma toC_ctD (e : ℕ) (X : DM m n) : toC e (ctD X).val = (toC e X)ᴴ := by
  ext i j
  rw [ctD_val, toC_apply, Matrix.conjTranspose_apply, toC_apply, gdv_star]

lemma bnd_ctD {w : ℕ} {X : DM m n} (hX : Bnd w X) : Bnd w (ctD X).val := fun i j => by
  rw [ctD_val]
  simp only [abs_neg]
  exact hX j i

lemma ctD_cost_le {w : ℕ} {X : DM m n} (hX : Bnd w X) : (ctD X).cost ≤ n * (m * (cB w + 1) + 1) :=
  tab2C_cost_le _ fun i j => by
    simp only [cost_bind, negZ_cost, cost_pure, add_zero]
    exact cZ0_le (hX j i).2

/-- **A counted submatrix** (rows `f`, columns `g`): one operation per cell. -/
def subMD {m' n' : ℕ} (f : Fin m' → Fin m) (g : Fin n' → Fin n) (X : DM m n) : Cnt (DM m' n') :=
  tab2C m' n' fun i j => pure (X (f i) (g j))

lemma subMD_val {m' n' : ℕ} (f : Fin m' → Fin m) (g : Fin n' → Fin n) (X : DM m n) :
    (subMD f g X).val = fun i j => X (f i) (g j) := by
  simp [subMD]

@[simp] lemma toC_subMD (e : ℕ) {m' n' : ℕ} (f : Fin m' → Fin m) (g : Fin n' → Fin n)
    (X : DM m n) : toC e (subMD f g X).val = (toC e X).submatrix f g := by
  ext i j; simp [subMD_val]

lemma bnd_subMD {w m' n' : ℕ} (f : Fin m' → Fin m) (g : Fin n' → Fin n) {X : DM m n}
    (hX : Bnd w X) : Bnd w (subMD f g X).val := fun i j => by
  rw [subMD_val]; exact hX (f i) (g j)

lemma subMD_cost_le {m' n' : ℕ} (f : Fin m' → Fin m) (g : Fin n' → Fin n) (X : DM m n) :
    (subMD f g X).cost ≤ m' * (n' + 1) := by
  have := tab2C_cost_le (B := 0) (fun i j => (pure (X (f i) (g j)) : Cnt (ℤ × ℤ)))
    fun _ _ => le_refl _
  simpa [subMD] using this

/-- **A counted block matrix** `[[A, B], [C, D]]` over `Fin (m₁ + m₂) × Fin (n₁ + n₂)`. -/
def blocksD {m₁ m₂ n₁ n₂ : ℕ} (A : DM m₁ n₁) (B : DM m₁ n₂) (C : DM m₂ n₁) (D : DM m₂ n₂) :
    Cnt (DM (m₁ + m₂) (n₁ + n₂)) := do
  let top ← tabC m₁ fun i => catC (A i) (B i)
  let bot ← tabC m₂ fun i => catC (C i) (D i)
  catC top bot

lemma blocksD_val {m₁ m₂ n₁ n₂ : ℕ} (A : DM m₁ n₁) (B : DM m₁ n₂) (C : DM m₂ n₁)
    (D : DM m₂ n₂) : (blocksD A B C D).val =
      Fin.append (fun i => Fin.append (A i) (B i)) (fun i => Fin.append (C i) (D i)) := by
  simp [blocksD]

/-- **The block matrix**: reindexed along `Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂)`, the represented
matrix is `Matrix.fromBlocks`. -/
lemma toC_blocksD_submatrix (e : ℕ) {m₁ m₂ n₁ n₂ : ℕ} (A : DM m₁ n₁) (B : DM m₁ n₂)
    (C : DM m₂ n₁) (D : DM m₂ n₂) :
    (toC e (blocksD A B C D).val).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (toC e A) (toC e B) (toC e C) (toC e D) := by
  ext (i | i) (j | j) <;>
    simp [blocksD_val, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

@[simp] lemma toC_blocksD (e : ℕ) {m₁ m₂ n₁ n₂ : ℕ} (A : DM m₁ n₁) (B : DM m₁ n₂)
    (C : DM m₂ n₁) (D : DM m₂ n₂) :
    toC e (blocksD A B C D).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (toC e A) (toC e B) (toC e C) (toC e D)) := by
  rw [← toC_blocksD_submatrix, Matrix.reindex_apply, Matrix.submatrix_submatrix]
  ext i j
  simp

/-- **The blocks of a matrix over `Fin (m₁ + m₂) × Fin (n₁ + n₂)`** are its submatrices along
`Fin.castAdd` and `Fin.natAdd`. -/
lemma toC_submatrix_finSum (e : ℕ) {m₁ m₂ n₁ n₂ : ℕ} (X : DM (m₁ + m₂) (n₁ + n₂)) :
    (toC e X).submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks
      (toC e (subMD (Fin.castAdd m₂) (Fin.castAdd n₂) X).val)
      (toC e (subMD (Fin.castAdd m₂) (Fin.natAdd n₁) X).val)
      (toC e (subMD (Fin.natAdd m₁) (Fin.castAdd n₂) X).val)
      (toC e (subMD (Fin.natAdd m₁) (Fin.natAdd n₁) X).val) := by
  ext (i | i) (j | j) <;>
    simp [subMD_val, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

lemma bnd_blocksD {w m₁ m₂ n₁ n₂ : ℕ} {A : DM m₁ n₁} {B : DM m₁ n₂} {C : DM m₂ n₁}
    {D : DM m₂ n₂} (hA : Bnd w A) (hB : Bnd w B) (hC : Bnd w C) (hD : Bnd w D) :
    Bnd w (blocksD A B C D).val := by
  intro i j
  rw [blocksD_val]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [Fin.append_left, Fin.append_right]
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

lemma blocksD_cost {m₁ m₂ n₁ n₂ : ℕ} (A : DM m₁ n₁) (B : DM m₁ n₂) (C : DM m₂ n₁)
    (D : DM m₂ n₂) : (blocksD A B C D).cost = (m₁ + m₂) * (n₁ + n₂ + 2) := by
  simp only [blocksD, cost_bind, catC_cost, tabC_cost, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- **The counted identity**: one comparison of indices per cell. -/
def oneD (n : ℕ) : Cnt (DM n n) :=
  tab2C n n fun i j => do
    let t ← eqN i.val j.val
    pure (if t then (1, 0) else (0, 0))

lemma oneD_val (n : ℕ) : (oneD n).val = fun i j => if i = j then (1, 0) else (0, 0) := by
  funext i j
  simp only [oneD, tab2C_val, val_bind, Gen.eqN_val, val_pure, decide_eq_true_eq, Fin.val_inj]

@[simp] lemma toC_oneD (n : ℕ) : toC 0 (oneD n).val = 1 := by
  ext i j
  rw [oneD_val, toC_apply, Matrix.one_apply]
  split_ifs <;> simp [gdv]

lemma bnd_oneD (n : ℕ) : Bnd 1 (oneD n).val := fun i j => by
  simp only [oneD_val]
  split_ifs <;> norm_num

lemma oneD_cost_le (n : ℕ) : (oneD n).cost ≤ n * (n * (cN n n + 1) + 1) :=
  tab2C_cost_le _ fun i j => by
    simp only [cost_bind, Gen.eqN_cost, cost_pure, add_zero]
    exact Gen.cN_mono i.isLt.le j.isLt.le

end X

end Algo

end Graded
