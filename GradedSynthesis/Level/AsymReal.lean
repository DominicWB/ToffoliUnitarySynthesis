import GradedSynthesis.Level.AsymO3

/-!
# Real estimates for the bounds of Eqs. (43)–(44)

For a label of `L` bits split into `L_r = L - ⌊L/2⌋` row bits and `L_c = ⌊L/2⌋` column bits, with
`m = 2^L`, `d = 2^l`, `X = 2^{L_r}`, `Y = 2^{L_c}`:

* `two_pow_Lr_le`, `two_pow_Lc_le`, `one_le_sqrt_two_pow`: `X ≤ 2 √m`, `Y ≤ √m`, `1 ≤ √m`;
  `Q_le_sqrt`: `(1 + X + Y) d ≤ 4 d √m`;
* `logb_le_add`, `one_le_logb_two_add`, `le_logb_two_add`: `log₂(2 + d m) ≤ l + L + 1`,
  `log₂(2 + x) ≥ 1` and `log₂(2 + x) ≥ c` for `x ≥ 2^c`;
* the four comparisons with `T = d² m / log₂(2 + d m)` used for the operations:
  `Q_le_T` (`(1 + X + Y) d ≤ 6 T`), `dsq_div_n_le_T` (`d² / n ≤ T`),
  `abSum_div_le_T` (`m d² / (n max(1, L_c)) ≤ 4 T`) and `root_div_le_T`
  (`m d² / (L_c + ⌊l/5⌋) ≤ 6 T`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

section Split

variable (L : ℕ)

lemma two_pow_mul_split : (2 : ℝ) ^ (L - L / 2) * 2 ^ (L / 2) = 2 ^ L := by
  rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self L 2)]

lemma one_le_sqrt_two_pow : (1 : ℝ) ≤ Real.sqrt (2 ^ L) := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))

lemma two_pow_Lc_le : (2 : ℝ) ^ (L / 2) ≤ Real.sqrt (2 ^ L) := by
  have h0 : (0 : ℝ) ≤ 2 ^ (L / 2) := by positivity
  rw [← Real.sqrt_sq h0]
  apply Real.sqrt_le_sqrt
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma two_pow_Lr_le : (2 : ℝ) ^ (L - L / 2) ≤ 2 * Real.sqrt (2 ^ L) := by
  have h0 : (0 : ℝ) ≤ 2 ^ (L - L / 2) := by positivity
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e : Real.sqrt (4 * 2 ^ L) = 2 * Real.sqrt (2 ^ L) := by
    rw [Real.sqrt_mul (by norm_num), h4]
  rw [← e, ← Real.sqrt_sq h0]
  apply Real.sqrt_le_sqrt
  rw [← pow_mul]
  calc (2 : ℝ) ^ ((L - L / 2) * 2) ≤ 2 ^ (L + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 4 * 2 ^ L := by rw [pow_add]; ring

/-- `(1 + 2^{L_r} + 2^{L_c}) d ≤ 4 d √m`. -/
lemma Q_le_sqrt (d : ℝ) (hd : 0 ≤ d) :
    (1 + (2 : ℝ) ^ (L - L / 2) + 2 ^ (L / 2)) * d ≤ 4 * (d * Real.sqrt (2 ^ L)) := by
  have h1 := one_le_sqrt_two_pow L
  have h2 := two_pow_Lr_le L
  have h3 := two_pow_Lc_le L
  have : 1 + (2 : ℝ) ^ (L - L / 2) + 2 ^ (L / 2) ≤ 4 * Real.sqrt (2 ^ L) := by linarith
  nlinarith

end Split

section Logs

/-- `log₂(2 + 2^l 2^L) ≤ l + L + 1` for `l ≥ 1`. -/
lemma logb_le_add (l L : ℕ) (hl : 1 ≤ l) :
    Real.logb 2 (2 + 2 ^ l * 2 ^ L) ≤ (l : ℝ) + L + 1 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  have e : (2 : ℝ) ^ ((l : ℝ) + L + 1) = 2 ^ (l + L + 1) := by
    rw [← Real.rpow_natCast]; push_cast; ring_nf
  rw [e, pow_succ, pow_add]
  have h1 : (2 : ℝ) ≤ 2 ^ l := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
  have h2 : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  nlinarith

lemma one_le_logb_two_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.logb 2 (2 + x) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  linarith

lemma le_logb_two_add {c : ℕ} {x : ℝ} (hx : (2 : ℝ) ^ c ≤ x) : (c : ℝ) ≤ Real.logb 2 (2 + x) := by
  have h0 : (0 : ℝ) < 2 ^ c := by positivity
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_natCast]
  linarith

lemma logb_pos_two_add (l L : ℕ) : 0 < Real.logb 2 (2 + 2 ^ l * 2 ^ L) :=
  lt_of_lt_of_le one_pos (one_le_logb_two_add (by positivity))

end Logs

section Compare

variable (l L : ℕ) (hl : 1 ≤ l)
include hl

/-- `l + 1 ≤ 2^l` and `L + 1 ≤ 2 · 2^{L_c}` as real numbers. -/
lemma n_le_d : (l : ℝ) + 1 ≤ 2 ^ l := by
  have : l + 1 ≤ 2 ^ l := Nat.lt_two_pow_self
  exact_mod_cast this

omit hl in
lemma L_le_Y : (L : ℝ) + 1 ≤ 2 * 2 ^ (L / 2) := by
  have h1 : L / 2 + 1 ≤ 2 ^ (L / 2) := Nat.lt_two_pow_self
  have h2 : L + 1 ≤ 2 * 2 ^ (L / 2) := by omega
  exact_mod_cast h2

/-- **`(1 + X + Y) d ≤ 6 T`** with `T = d² m / log₂(2 + d m)`. -/
lemma Q_le_T :
    (1 + (2 : ℝ) ^ (L - L / 2) + 2 ^ (L / 2)) * 2 ^ l ≤
      6 * (((2 : ℝ) ^ l) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ l * 2 ^ L)) := by
  have hΛ := logb_le_add l L hl
  have hΛ0 := logb_pos_two_add l L
  have hn := n_le_d l hl
  have hY := L_le_Y L
  have hm := two_pow_mul_split L
  have hX1 : (1 : ℝ) ≤ 2 ^ (L / 2) := one_le_pow₀ (by norm_num)
  have hXY : (2 : ℝ) ^ (L / 2) ≤ 2 ^ (L - L / 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hd : (0 : ℝ) < 2 ^ l := by positivity
  set X := (2 : ℝ) ^ (L - L / 2)
  set Y := (2 : ℝ) ^ (L / 2)
  set d := (2 : ℝ) ^ l
  set Λ := Real.logb 2 (2 + 2 ^ l * 2 ^ L)
  rw [mul_div_assoc', le_div_iff₀ hΛ0, ← hm]
  -- `(1 + X + Y) d Λ ≤ 3 X d (l + L + 1) ≤ 3 X d · 2 d Y`
  have h1 : (1 + X + Y) ≤ 3 * X := by linarith
  have h2 : (l : ℝ) + L + 1 ≤ 2 * d * Y := by nlinarith
  have hX0 : 0 ≤ X := by positivity
  calc (1 + X + Y) * d * Λ ≤ (3 * X) * d * ((l : ℝ) + L + 1) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 hd.le) hΛ hΛ0.le (by positivity)
    _ ≤ (3 * X) * d * (2 * d * Y) := by
        apply mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 6 * (d ^ 2 * (X * Y)) := by ring

/-- **`d² / n ≤ T`**. -/
lemma dsq_div_n_le_T :
    ((2 : ℝ) ^ l) ^ 2 / ((l : ℝ) + 1) ≤
      ((2 : ℝ) ^ l) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ l * 2 ^ L) := by
  have hΛ := logb_le_add l L hl
  have hΛ0 := logb_pos_two_add l L
  have hL : (L : ℝ) + 1 ≤ 2 ^ L := by
    have : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    exact_mod_cast this
  have hn0 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hn0 hΛ0]
  have hd : (0 : ℝ) ≤ ((2 : ℝ) ^ l) ^ 2 := by positivity
  have h1 : Real.logb 2 (2 + 2 ^ l * 2 ^ L) ≤ ((l : ℝ) + 1) * 2 ^ L := by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith
  calc ((2 : ℝ) ^ l) ^ 2 * Real.logb 2 (2 + 2 ^ l * 2 ^ L) ≤
      ((2 : ℝ) ^ l) ^ 2 * (((l : ℝ) + 1) * 2 ^ L) := mul_le_mul_of_nonneg_left h1 hd
    _ = _ := by ring

/-- **`m d² / (n max(1, L_c)) ≤ 4 T`**: `log₂(2 + d m) ≤ l + L + 1 ≤ 4 n max(1, L_c)`. -/
lemma abSum_div_le_T :
    (2 : ℝ) ^ L * ((2 : ℝ) ^ l) ^ 2 / (((l : ℝ) + 1) * max 1 ((L / 2 : ℕ) : ℝ)) ≤
      4 * (((2 : ℝ) ^ l) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ l * 2 ^ L)) := by
  have hΛ := logb_le_add l L hl
  have hΛ0 := logb_pos_two_add l L
  have hm0 : (0 : ℝ) < max 1 ((L / 2 : ℕ) : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hn0 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have key : Real.logb 2 (2 + 2 ^ l * 2 ^ L) ≤ 4 * (((l : ℝ) + 1) * max 1 ((L / 2 : ℕ) : ℝ)) := by
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    rcases Nat.lt_or_ge L 2 with hL | hL
    · have hL' : (L : ℝ) ≤ 1 := by exact_mod_cast (by omega : L ≤ 1)
      have : (1 : ℝ) ≤ max 1 ((L / 2 : ℕ) : ℝ) := le_max_left _ _
      nlinarith
    · have hc : (1 : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L / 2)
      have hc' : (L : ℝ) ≤ 3 * ((L / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : L ≤ 3 * (L / 2))
      have : ((L / 2 : ℕ) : ℝ) ≤ max 1 ((L / 2 : ℕ) : ℝ) := le_max_right _ _
      nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hΛ0]
  have hd : (0 : ℝ) ≤ 2 ^ L * ((2 : ℝ) ^ l) ^ 2 := by positivity
  calc 2 ^ L * ((2 : ℝ) ^ l) ^ 2 * Real.logb 2 (2 + 2 ^ l * 2 ^ L) ≤
      2 ^ L * ((2 : ℝ) ^ l) ^ 2 * (4 * (((l : ℝ) + 1) * max 1 ((L / 2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left key hd
    _ = _ := by ring

/-- **The root map**: `m d² / (L_c + ⌊l/5⌋) ≤ 6 T` for `l ≥ 35`. -/
lemma root_div_le_T (hl35 : 35 ≤ l) :
    (2 : ℝ) ^ L * ((2 : ℝ) ^ l) ^ 2 / (((L / 2 : ℕ) : ℝ) + ((l / 5 : ℕ) : ℝ)) ≤
      6 * (((2 : ℝ) ^ l) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ l * 2 ^ L)) := by
  have hΛ := logb_le_add l L hl
  have hΛ0 := logb_pos_two_add l L
  have h5 : (1 : ℝ) ≤ ((l / 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l / 5)
  have hc0 : (0 : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : Real.logb 2 (2 + 2 ^ l * 2 ^ L) ≤ 6 * (((L / 2 : ℕ) : ℝ) + ((l / 5 : ℕ) : ℝ)) := by
    have h1 : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : L ≤ 2 * (L / 2) + 1)
    have h2 : (l : ℝ) + 2 ≤ 6 * ((l / 5 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : l + 2 ≤ 6 * (l / 5))
    linarith
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hΛ0]
  have hd : (0 : ℝ) ≤ 2 ^ L * ((2 : ℝ) ^ l) ^ 2 := by positivity
  calc 2 ^ L * ((2 : ℝ) ^ l) ^ 2 * Real.logb 2 (2 + 2 ^ l * 2 ^ L) ≤
      2 ^ L * ((2 : ℝ) ^ l) ^ 2 * (6 * (((L / 2 : ℕ) : ℝ) + ((l / 5 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left key hd
    _ = _ := by ring

end Compare

end Level

end Graded
