import GradedSynthesis.Semantics.Control
import GradedSynthesis.Semantics.Implements
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.BigOperators.Field

/-!
# The ring `ℤ[ζ, 1/2]` and sizes of its elements (the compiler, "Arithmetic")

`ζ₈ = e^{iπ/4}` is the phase of the `T` gate (`omega8`). An element of `ℛ = ℤ[ζ, 1/2]` is
represented by four integer coordinates and a denominator exponent (`RQ`):
`(a + bζ + cζ² + dζ³)/2^e` (`RQ.val`).

* **Operations on representations** (computable): `RQ.mul` (the product of numerators, reduced by
  `ζ⁴ = −1`, with the sum of the exponents), `RQ.lift` (a larger exponent, the same value),
  `RQ.add` (the denominators are aligned to the larger exponent, as the compiler does),
  `RQ.neg`, `RQ.conj` (complex conjugation: `ζ̄ = −ζ³`), `RQ.shift` (division by `2^t`), with
  `val_mul`, `val_add`, `val_lift`, `val_neg`, `val_conj`, `val_shift`.
* **Uniqueness** (`num_eq_zero_iff`, `RQ.eq_of_val_eq`): `1, ζ, ζ², ζ³` are linearly independent
  over `ℤ` (by the irrationality of `√2`), so at a fixed exponent the representation of a value
  is unique. Hence a computation that keeps public exponents produces exactly the representations
  whose sizes are bounded below.
* **Sizes** (`InRE e w z`): `z` has a representation with exponent `e` whose four coordinates
  have absolute value below `2^w` (bit length at most `w`). Closure with explicit growth: sums
  (`InRE.add`, `InRE.sum_univ`: `+ ⌈log₂ N⌉` for `N` terms), products (`InRE.mul`: exponents add,
  widths add `+ 2`), conjugation, alignment (`InRE.lift`), dyadic scaling (`InRE.div_two_pow`,
  `InRE.mul_two_pow`), and the constants (`1`, `i`, `ζ`, `1/√2`, `2^{−t}`, Gaussian integers).

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Complex

namespace Graded.Exact

/-! ### The eighth root of unity -/

/-- `ζ₈ = e^{iπ/4}`, the phase of the `T` gate. -/
noncomputable abbrev ζ₈ : ℂ := omega8

lemma ζ₈_eq : ζ₈ = invSqrt2 * (1 + I) := omega8_eq

lemma ζ₈_sq : ζ₈ ^ 2 = I := by
  rw [ζ₈_eq, mul_pow, sq invSqrt2, invSqrt2_mul_self]
  linear_combination (1 / 2 : ℂ) * I_sq

lemma ζ₈_cube : ζ₈ ^ 3 = I * ζ₈ := by rw [pow_succ, ζ₈_sq]

lemma ζ₈_pow_four : ζ₈ ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ζ₈_sq, I_sq]

lemma star_ζ₈ : star ζ₈ = -ζ₈ ^ 3 := by
  rw [ζ₈_cube, ζ₈_eq, star_mul', star_invSqrt2]
  simp only [star_add, star_one, Complex.star_def, Complex.conj_I]
  linear_combination invSqrt2 * I_sq

lemma invSqrt2_eq : invSqrt2 = (ζ₈ - ζ₈ ^ 3) / 2 := by
  rw [ζ₈_cube, ζ₈_eq]
  linear_combination (invSqrt2 / 2) * I_sq

lemma invSqrt2_re : invSqrt2.re = Real.sqrt 2 / 2 := by
  unfold invSqrt2
  rw [Complex.ofReal_re]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h3 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [inv_eq_one_div, div_eq_div_iff h2 two_ne_zero]
  linarith

lemma invSqrt2_im : invSqrt2.im = 0 := by
  unfold invSqrt2; rw [Complex.ofReal_im]

/-! ### Numerators -/

/-- The numerator `a + bζ + cζ² + dζ³`. -/
noncomputable def num (a b c d : ℤ) : ℂ := (a : ℂ) + b * ζ₈ + c * ζ₈ ^ 2 + d * ζ₈ ^ 3

lemma num_eq (a b c d : ℤ) :
    num a b c d = (a : ℂ) + c * I + invSqrt2 * ((b - d : ℤ) + (b + d : ℤ) * I) := by
  unfold num
  rw [ζ₈_cube, ζ₈_sq, ζ₈_eq]
  push_cast
  linear_combination ((d : ℂ) * invSqrt2) * I_sq

lemma num_re (a b c d : ℤ) : (num a b c d).re = a + (b - d) * (Real.sqrt 2 / 2) := by
  rw [num_eq]
  simp only [add_re, intCast_re, mul_re, intCast_im, I_re, I_im, invSqrt2_re, invSqrt2_im]
  push_cast
  ring

lemma num_im (a b c d : ℤ) : (num a b c d).im = c + (b + d) * (Real.sqrt 2 / 2) := by
  rw [num_eq]
  simp only [add_im, intCast_re, mul_im, intCast_im, I_re, I_im, invSqrt2_re, invSqrt2_im,
    add_re, mul_re]
  push_cast
  ring

/-- `p + q √2 / 2 = 0` with integers forces `p = q = 0`. -/
lemma int_add_sqrt_eq_zero {p q : ℤ} (h : (p : ℝ) + q * (Real.sqrt 2 / 2) = 0) :
    p = 0 ∧ q = 0 := by
  have hs : Irrational (Real.sqrt 2) := irrational_sqrt_two
  by_cases hp : p = 0
  · subst hp
    refine ⟨rfl, ?_⟩
    push_cast at h
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have : (q : ℝ) * Real.sqrt 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact_mod_cast h
    · exact absurd h h2
  · exfalso
    -- `p √2 = -q` after multiplying by `√2`
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h3 : (p : ℝ) * Real.sqrt 2 = -q := by
      linear_combination (Real.sqrt 2) * h - ((q : ℝ) / 2) * h2
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    have h4 : Real.sqrt 2 = ((-q : ℤ) : ℝ) / ((p : ℤ) : ℝ) := by
      rw [eq_div_iff hp']; push_cast; linarith
    exact hs.ne_rational (-q) p h4

/-- **Linear independence of `1, ζ, ζ², ζ³` over `ℤ`.** -/
theorem num_eq_zero_iff {a b c d : ℤ} : num a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    rw [num_re, Complex.zero_re] at hr
    rw [num_im, Complex.zero_im] at hi
    obtain ⟨ha, hbd⟩ := int_add_sqrt_eq_zero (p := a) (q := b - d) (by push_cast; linarith)
    obtain ⟨hc, hbd'⟩ := int_add_sqrt_eq_zero (p := c) (q := b + d) (by push_cast; linarith)
    refine ⟨ha, by omega, hc, by omega⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp [num]

lemma num_sub (a b c d a' b' c' d' : ℤ) :
    num a b c d - num a' b' c' d' = num (a - a') (b - b') (c - c') (d - d') := by
  unfold num; push_cast; ring

theorem num_inj {a b c d a' b' c' d' : ℤ} (h : num a b c d = num a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h0 : num (a - a') (b - b') (c - c') (d - d') = 0 := by rw [← num_sub, h, sub_self]
  obtain ⟨h1, h2, h3, h4⟩ := num_eq_zero_iff.1 h0
  omega

lemma num_mul (a b c d a' b' c' d' : ℤ) :
    num a b c d * num a' b' c' d' =
      num (a * a' - b * d' - c * c' - d * b') (a * b' + b * a' - c * d' - d * c')
        (a * c' + b * b' + c * a' - d * d') (a * d' + b * c' + c * b' + d * a') := by
  have h4 := ζ₈_pow_four
  unfold num
  push_cast
  linear_combination ((b : ℂ) * d' + c * c' + d * b' + (c * d' + d * c') * ζ₈ +
    d * d' * ζ₈ ^ 2) * h4

lemma star_num (a b c d : ℤ) : star (num a b c d) = num a (-d) (-c) (-b) := by
  have h4 := ζ₈_pow_four
  unfold num
  simp only [star_add, star_mul', star_pow, star_intCast, star_ζ₈]
  push_cast
  linear_combination ((c : ℂ) * ζ₈ ^ 2 - (d : ℂ) * ζ₈ * (ζ₈ ^ 4 - 1)) * h4

/-! ### Representations -/

/-- A representation `(a + bζ + cζ² + dζ³)/2^e` of an element of `ℤ[ζ, 1/2]`. -/
structure RQ where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℕ
  deriving DecidableEq, Repr

namespace RQ

/-- The value in `ℂ`. -/
noncomputable def val (x : RQ) : ℂ := num x.a x.b x.c x.d / 2 ^ x.e

/-- The product: numerators multiplied and reduced by `ζ⁴ = −1`, exponents added. -/
def mul (x y : RQ) : RQ :=
  ⟨x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b, x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
    x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d, x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a,
    x.e + y.e⟩

/-- The same value at the exponent `e + t`. -/
def lift (t : ℕ) (x : RQ) : RQ := ⟨x.a * 2 ^ t, x.b * 2 ^ t, x.c * 2 ^ t, x.d * 2 ^ t, x.e + t⟩

/-- Coordinatewise sum (meaningful at a common exponent). -/
def addE (x y : RQ) : RQ := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e⟩

/-- The sum: the denominators are first aligned to the larger exponent. -/
def add (x y : RQ) : RQ := addE (lift (max x.e y.e - x.e) x) (lift (max x.e y.e - y.e) y)

def neg (x : RQ) : RQ := ⟨-x.a, -x.b, -x.c, -x.d, x.e⟩

/-- Complex conjugation: `ζ̄ = −ζ³`, `ζ̄² = −ζ²`, `ζ̄³ = −ζ`. -/
def conj (x : RQ) : RQ := ⟨x.a, -x.d, -x.c, -x.b, x.e⟩

/-- Division by `2^t`. -/
def shift (t : ℕ) (x : RQ) : RQ := ⟨x.a, x.b, x.c, x.d, x.e + t⟩

/-- An integer, at exponent `0`. -/
def ofInt (k : ℤ) : RQ := ⟨k, 0, 0, 0, 0⟩

lemma val_mul (x y : RQ) : (mul x y).val = x.val * y.val := by
  unfold val mul
  rw [div_mul_div_comm, num_mul, pow_add]

lemma val_lift (t : ℕ) (x : RQ) : (lift t x).val = x.val := by
  unfold val lift
  have h : num (x.a * 2 ^ t) (x.b * 2 ^ t) (x.c * 2 ^ t) (x.d * 2 ^ t) =
      num x.a x.b x.c x.d * 2 ^ t := by unfold num; push_cast; ring
  rw [h, pow_add]
  have h2 : (2 : ℂ) ^ t ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

lemma val_addE (x y : RQ) (h : x.e = y.e) : (addE x y).val = x.val + y.val := by
  unfold val addE
  rw [← h, ← add_div]
  congr 1
  unfold num; push_cast; ring

lemma val_add (x y : RQ) : (add x y).val = x.val + y.val := by
  unfold add
  rw [val_addE _ _ (by simp only [lift]; omega), val_lift, val_lift]

lemma add_e (x y : RQ) : (add x y).e = max x.e y.e := by
  simp only [add, addE, lift]; omega

lemma val_neg (x : RQ) : (neg x).val = -x.val := by
  unfold val neg num; push_cast; ring

lemma val_conj (x : RQ) : (conj x).val = star x.val := by
  unfold val conj
  rw [star_div₀, star_num, star_pow, show star (2 : ℂ) = 2 from by simp]

lemma val_shift (t : ℕ) (x : RQ) : (shift t x).val = x.val / 2 ^ t := by
  unfold val shift; rw [pow_add, div_div]

lemma val_ofInt (k : ℤ) : (ofInt k).val = k := by
  unfold val ofInt num; simp

/-- **Uniqueness at a fixed exponent.** -/
theorem eq_of_val_eq {x y : RQ} (he : x.e = y.e) (h : x.val = y.val) : x = y := by
  unfold val at h
  rw [he] at h
  have h2 : (2 : ℂ) ^ y.e ≠ 0 := pow_ne_zero _ two_ne_zero
  have h' : num x.a x.b x.c x.d = num y.a y.b y.c y.d := by
    have := congrArg (· * (2 : ℂ) ^ y.e) h
    simp only [div_mul_cancel₀ _ h2] at this
    exact this
  obtain ⟨ha, hb, hc, hd⟩ := num_inj h'
  cases x; cases y
  simp only at ha hb hc hd he
  subst ha hb hc hd he
  rfl

/-- All four coordinates have absolute value below `2^w`. -/
def Fits (w : ℕ) (x : RQ) : Prop :=
  |x.a| < 2 ^ w ∧ |x.b| < 2 ^ w ∧ |x.c| < 2 ^ w ∧ |x.d| < 2 ^ w

instance (w : ℕ) (x : RQ) : Decidable (x.Fits w) := by unfold Fits; infer_instance

end RQ

/-! ### Sizes of values -/

/-- **`z` has a representation with exponent `e` and coordinates below `2^w`.** -/
def InRE (e w : ℕ) (z : ℂ) : Prop := ∃ x : RQ, x.e = e ∧ x.Fits w ∧ x.val = z

namespace InRE

variable {e e' w w' : ℕ} {z z' : ℂ}

lemma two_pow_pos' (w : ℕ) : (0 : ℤ) < 2 ^ w := pow_pos two_pos w

lemma zero (e w : ℕ) : InRE e w 0 := by
  refine ⟨⟨0, 0, 0, 0, e⟩, rfl, ?_, ?_⟩
  · simp only [RQ.Fits, abs_zero]
    exact ⟨two_pow_pos' w, two_pow_pos' w, two_pow_pos' w, two_pow_pos' w⟩
  · simp [RQ.val, num]

lemma mono (h : w ≤ w') (hz : InRE e w z) : InRE e w' z := by
  obtain ⟨x, he, ⟨h1, h2, h3, h4⟩, hv⟩ := hz
  have hw : (2 : ℤ) ^ w ≤ 2 ^ w' := pow_le_pow_right₀ (by norm_num) h
  exact ⟨x, he, ⟨h1.trans_le hw, h2.trans_le hw, h3.trans_le hw, h4.trans_le hw⟩, hv⟩

lemma abs_mul_two_pow_lt {a : ℤ} {w : ℕ} (h : |a| < 2 ^ w) (t : ℕ) :
    |a * 2 ^ t| < 2 ^ (w + t) := by
  have ht : (0 : ℤ) < 2 ^ t := pow_pos (by norm_num) t
  rw [abs_mul, abs_of_pos ht, pow_add]
  exact mul_lt_mul_of_pos_right h ht

/-- **Alignment**: the same value at a larger exponent. -/
lemma lift (t : ℕ) (hz : InRE e w z) : InRE (e + t) (w + t) z := by
  obtain ⟨x, he, ⟨h1, h2, h3, h4⟩, hv⟩ := hz
  refine ⟨RQ.lift t x, by simp [RQ.lift, he], ?_, by rw [RQ.val_lift, hv]⟩
  exact ⟨abs_mul_two_pow_lt h1 t, abs_mul_two_pow_lt h2 t, abs_mul_two_pow_lt h3 t,
    abs_mul_two_pow_lt h4 t⟩

lemma lift_le (h : e ≤ e') (hz : InRE e w z) : InRE e' (w + (e' - e)) z := by
  have := lift (e' - e) hz
  rwa [Nat.add_sub_cancel' h] at this

lemma abs_add_lt {a b : ℤ} {w w' : ℕ} (ha : |a| < 2 ^ w) (hb : |b| < 2 ^ w') :
    |a + b| < 2 ^ (max w w' + 1) := by
  have h1 : (2 : ℤ) ^ w ≤ 2 ^ max w w' := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have h2 : (2 : ℤ) ^ w' ≤ 2 ^ max w w' := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  calc |a + b| ≤ |a| + |b| := abs_add_le _ _
    _ < 2 ^ max w w' + 2 ^ max w w' := by linarith
    _ = 2 ^ (max w w' + 1) := by rw [pow_succ]; ring

/-- **Sums at a common exponent** add one bit. -/
lemma add (hz : InRE e w z) (hz' : InRE e w' z') : InRE e (max w w' + 1) (z + z') := by
  obtain ⟨x, he, ⟨h1, h2, h3, h4⟩, hv⟩ := hz
  obtain ⟨y, he', ⟨h1', h2', h3', h4'⟩, hv'⟩ := hz'
  refine ⟨RQ.addE x y, by simp [RQ.addE, he], ?_, ?_⟩
  · exact ⟨abs_add_lt h1 h1', abs_add_lt h2 h2', abs_add_lt h3 h3', abs_add_lt h4 h4'⟩
  · rw [RQ.val_addE _ _ (he.trans he'.symm), hv, hv']

lemma neg (hz : InRE e w z) : InRE e w (-z) := by
  obtain ⟨x, he, ⟨h1, h2, h3, h4⟩, hv⟩ := hz
  refine ⟨RQ.neg x, he, ?_, by rw [RQ.val_neg, hv]⟩
  exact ⟨by simpa [RQ.neg] using h1, by simpa [RQ.neg] using h2, by simpa [RQ.neg] using h3,
    by simpa [RQ.neg] using h4⟩

lemma sub (hz : InRE e w z) (hz' : InRE e w' z') : InRE e (max w w' + 1) (z - z') := by
  rw [sub_eq_add_neg]; exact add hz hz'.neg

lemma star (hz : InRE e w z) : InRE e w (star z) := by
  obtain ⟨x, he, ⟨h1, h2, h3, h4⟩, hv⟩ := hz
  refine ⟨RQ.conj x, he, ?_, by rw [RQ.val_conj, hv]⟩
  exact ⟨by simpa [RQ.conj] using h1, by simpa [RQ.conj] using h4, by simpa [RQ.conj] using h3,
    by simpa [RQ.conj] using h2⟩

lemma abs_mul4_lt {a b c d a' b' c' d' : ℤ} {w w' : ℕ}
    (ha : |a| < 2 ^ w) (hb : |b| < 2 ^ w) (hc : |c| < 2 ^ w) (hd : |d| < 2 ^ w)
    (ha' : |a'| < 2 ^ w') (hb' : |b'| < 2 ^ w') (hc' : |c'| < 2 ^ w') (hd' : |d'| < 2 ^ w')
    (s₁ s₂ s₃ : ℤ) (hs₁ : |s₁| = 1) (hs₂ : |s₂| = 1) (hs₃ : |s₃| = 1) :
    |a * a' + s₁ * (b * d') + s₂ * (c * c') + s₃ * (d * b')| < 2 ^ (w + w' + 2) := by
  have P : ∀ {x y : ℤ}, |x| < 2 ^ w → |y| < 2 ^ w' → |x * y| < 2 ^ (w + w') := by
    intro x y hx hy
    rw [abs_mul, pow_add]
    exact mul_lt_mul'' hx hy (abs_nonneg _) (abs_nonneg _)
  have Q : ∀ {s x : ℤ}, |s| = 1 → |s * x| = |x| := by
    intro s x hs; rw [abs_mul, hs, one_mul]
  have e4 : (2 : ℤ) ^ (w + w' + 2) = 4 * 2 ^ (w + w') := by rw [pow_add]; ring
  rw [e4]
  calc |a * a' + s₁ * (b * d') + s₂ * (c * c') + s₃ * (d * b')|
      ≤ |a * a'| + |s₁ * (b * d')| + |s₂ * (c * c')| + |s₃ * (d * b')| := by
        have t1 := abs_add_le (a * a' + s₁ * (b * d') + s₂ * (c * c')) (s₃ * (d * b'))
        have t2 := abs_add_le (a * a' + s₁ * (b * d')) (s₂ * (c * c'))
        have t3 := abs_add_le (a * a') (s₁ * (b * d'))
        linarith
    _ = |a * a'| + |b * d'| + |c * c'| + |d * b'| := by rw [Q hs₁, Q hs₂, Q hs₃]
    _ < 4 * 2 ^ (w + w') := by
        have := P ha ha'; have := P hb hd'; have := P hc hc'; have := P hd hb'; linarith

/-- **Products**: exponents add, widths add two bits. -/
lemma mul (hz : InRE e w z) (hz' : InRE e' w' z') : InRE (e + e') (w + w' + 2) (z * z') := by
  obtain ⟨x, he, ⟨h1, h2, h3, h4⟩, hv⟩ := hz
  obtain ⟨y, he', ⟨h1', h2', h3', h4'⟩, hv'⟩ := hz'
  refine ⟨RQ.mul x y, by simp [RQ.mul, he, he'], ?_, by rw [RQ.val_mul, hv, hv']⟩
  simp only [RQ.mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := abs_mul4_lt h1 h2 h3 h4 h1' h2' h3' h4' (-1) (-1) (-1) (by norm_num) (by norm_num)
      (by norm_num)
    convert this using 2; ring
  · have := abs_mul4_lt h1 h2 h3 h4 h2' h3' h4' h1' 1 (-1) (-1) (by norm_num) (by norm_num)
      (by norm_num)
    convert this using 2; ring
  · have := abs_mul4_lt h1 h2 h3 h4 h3' h4' h1' h2' 1 1 (-1) (by norm_num) (by norm_num)
      (by norm_num)
    convert this using 2; ring
  · have := abs_mul4_lt h1 h2 h3 h4 h4' h1' h2' h3' 1 1 1 (by norm_num) (by norm_num)
      (by norm_num)
    convert this using 2; ring

/-- **Division by `2^t`** raises the exponent. -/
lemma div_two_pow (t : ℕ) (hz : InRE e w z) : InRE (e + t) w (z / 2 ^ t) := by
  obtain ⟨x, he, hf, hv⟩ := hz
  exact ⟨RQ.shift t x, by simp [RQ.shift, he], hf, by rw [RQ.val_shift, hv]⟩

/-- **Multiplication by `2^t`** widens the coordinates. -/
lemma mul_two_pow (t : ℕ) (hz : InRE e w z) : InRE e (w + t) (z * 2 ^ t) := by
  obtain ⟨x, he, ⟨h1, h2, h3, h4⟩, hv⟩ := hz
  refine ⟨⟨x.a * 2 ^ t, x.b * 2 ^ t, x.c * 2 ^ t, x.d * 2 ^ t, x.e⟩, he, ?_, ?_⟩
  · exact ⟨abs_mul_two_pow_lt h1 t, abs_mul_two_pow_lt h2 t, abs_mul_two_pow_lt h3 t,
      abs_mul_two_pow_lt h4 t⟩
  · rw [← hv]; unfold RQ.val num; push_cast; ring

/-- **Sums of `N` terms** at a common exponent add `⌈log₂ N⌉` bits. -/
lemma sum_univ {ι : Type*} [Fintype ι] {f : ι → ℂ} (hf : ∀ i, InRE e w (f i)) :
    InRE e (w + Nat.clog 2 (Fintype.card ι)) (∑ i, f i) := by
  classical
  choose x hxe hxf hxv using hf
  refine ⟨⟨∑ i, (x i).a, ∑ i, (x i).b, ∑ i, (x i).c, ∑ i, (x i).d, e⟩, rfl, ?_, ?_⟩
  · -- the bound
    have hN : (Fintype.card ι : ℤ) ≤ 2 ^ Nat.clog 2 (Fintype.card ι) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) _
    have key : ∀ g : ι → ℤ, (∀ i, |g i| < 2 ^ w) →
        |∑ i, g i| < 2 ^ (w + Nat.clog 2 (Fintype.card ι)) := by
      intro g hg
      rcases isEmpty_or_nonempty ι with hι | hι
      · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero]
        exact pow_pos two_pos _
      · have h1 : |∑ i, g i| ≤ ∑ i, |g i| := Finset.abs_sum_le_sum_abs _ _
        have h2 : ∑ i, |g i| < ∑ _i : ι, (2 : ℤ) ^ w :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hg i
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
        rw [pow_add]
        calc |∑ i, g i| < (Fintype.card ι : ℤ) * 2 ^ w := h1.trans_lt h2
          _ ≤ 2 ^ Nat.clog 2 (Fintype.card ι) * 2 ^ w :=
            mul_le_mul_of_nonneg_right hN (pow_pos two_pos w).le
          _ = 2 ^ w * 2 ^ Nat.clog 2 (Fintype.card ι) := mul_comm _ _
    exact ⟨key _ fun i => (hxf i).1, key _ fun i => (hxf i).2.1, key _ fun i => (hxf i).2.2.1,
      key _ fun i => (hxf i).2.2.2⟩
  · have hv : ∀ i, f i = num (x i).a (x i).b (x i).c (x i).d / 2 ^ e := by
      intro i; rw [← hxv i, RQ.val, hxe i]
    rw [Finset.sum_congr rfl fun i _ => hv i, ← Finset.sum_div]
    unfold RQ.val
    dsimp only
    congr 1
    unfold num
    push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_mul]

/-! ### Constants -/

lemma of_RQ (x : RQ) {w : ℕ} (h : x.Fits w) : InRE x.e w x.val := ⟨x, rfl, h, rfl⟩

lemma one : InRE 0 1 1 := by
  refine ⟨RQ.ofInt 1, rfl, ?_, by rw [RQ.val_ofInt, Int.cast_one]⟩
  simp [RQ.Fits, RQ.ofInt]

lemma intCast (k : ℤ) {w : ℕ} (hk : |k| < 2 ^ w) : InRE 0 w k := by
  refine ⟨RQ.ofInt k, rfl, ?_, RQ.val_ofInt k⟩
  simp only [RQ.Fits, RQ.ofInt, abs_zero]
  exact ⟨hk, two_pow_pos' w, two_pow_pos' w, two_pow_pos' w⟩

lemma I_mem : InRE 0 1 I := by
  refine ⟨⟨0, 0, 1, 0, 0⟩, rfl, by simp [RQ.Fits], ?_⟩
  simp [RQ.val, num, ζ₈_sq]

lemma ζ₈_mem : InRE 0 1 ζ₈ := by
  refine ⟨⟨0, 1, 0, 0, 0⟩, rfl, by simp [RQ.Fits], ?_⟩
  simp [RQ.val, num]

lemma invSqrt2_mem : InRE 1 1 invSqrt2 := by
  refine ⟨⟨0, 1, 0, -1, 1⟩, rfl, by simp [RQ.Fits], ?_⟩
  rw [invSqrt2_eq]
  simp [RQ.val, num]
  ring

/-- A Gaussian integer `p + q i` divided by `2^e`. -/
lemma gauss (p q : ℤ) {e w : ℕ} (hp : |p| < 2 ^ w) (hq : |q| < 2 ^ w) :
    InRE e w (((p : ℂ) + q * I) / 2 ^ e) := by
  refine ⟨⟨p, 0, q, 0, e⟩, rfl, ?_, ?_⟩
  · simp only [RQ.Fits, abs_zero]
    exact ⟨hp, two_pow_pos' w, hq, two_pow_pos' w⟩
  · simp [RQ.val, num, ζ₈_sq]

end InRE

end Graded.Exact
