import GradedSynthesis.Sec3.Design
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The numbers of the two-sided balancing lemma

Parameters for `n = 1 + log₂ d`. The vector moment is `m = 100 n²`, with `θ = 1/(3n)` and
`γ = 1/n`. The design order is `t = 100 n²` and its precision `ε = 2^{−(400 n³ + 16 n)}`. The
subspace statistic has order `k = 2^{l+1} ∈ [16 n, 32 n]`, and `K = 2 √C_net`. For `z ≤ 2^n` and
`b ≥ n⁵`, each test fails with probability at most `5 e^{−10n}` (`vec_num`) or `8 e^{−10n}`
(`sub_num`). There are at most `2 z³` tests, so the union bound is below one (`union_num`).

The balancing lemma here is that of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md).
-/

open Real

namespace Graded.Sec3

/-- `(1 − y)^m ≤ e^{−ym}`. -/
lemma one_sub_pow_le_exp {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (m : ℕ) :
    (1 - y) ^ m ≤ Real.exp (-(y * m)) := by
  have h1 : 1 - y ≤ Real.exp (-y) := by
    have := Real.add_one_le_exp (-y); linarith
  calc (1 - y) ^ m ≤ Real.exp (-y) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    _ = Real.exp (-(y * m)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- `(1/2)^k ≤ e^{−10n}` for `k ≥ 15n`. -/
lemma half_pow_le_exp {k n : ℕ} (hk : 15 * n ≤ k) :
    (1 / 2 : ℝ) ^ k ≤ Real.exp (-(10 * n)) := by
  have hl := Real.log_two_gt_d9
  have e : (1 / 2 : ℝ) ^ k = Real.exp (-(k * Real.log 2)) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num]
    rw [← Real.exp_nat_mul]; ring_nf
  rw [e, Real.exp_le_exp]
  have hk' : (15 * n : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- `(1/2)^{a} · 2^{c} = (1/2)^{a − c}` for `c ≤ a`. -/
lemma half_pow_mul_two_pow {a c : ℕ} (h : c ≤ a) :
    (1 / 2 : ℝ) ^ a * 2 ^ c = (1 / 2 : ℝ) ^ (a - c) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = c + d := ⟨a - c, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, mul_comm ((1 / 2 : ℝ) ^ c), mul_assoc, ← mul_pow]
  norm_num

/-- **The vector test.** -/
lemma vec_num {n : ℕ} (hn : 307200 ≤ n) {z b : ℝ} (hz1 : 1 ≤ z) (hz : z ≤ 2 ^ n)
    (hb : (n : ℝ) ^ 5 ≤ b) {Bv : ℝ} (hBv0 : 0 ≤ Bv) (hBv : Bv ≤ (b * z) ^ (100 * n ^ 2)) :
    ((1 + 1 / (3 * (n : ℝ))) ^ (2 * (100 * n ^ 2)) * (b / z) ^ (100 * n ^ 2) +
        3 * (1 + 1 / (1 / (3 * (n : ℝ)))) ^ (2 * (100 * n ^ 2)) *
          (96 * ((100 * n ^ 2 : ℕ) : ℝ) / z) ^ (100 * n ^ 2) +
        (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ (100 * n ^ 2) * Bv) /
      ((1 + 1 / (n : ℝ)) * (b / z)) ^ (100 * n ^ 2) ≤ 5 * Real.exp (-(10 * n)) := by
  set m := 100 * n ^ 2 with hm
  set N : ℝ := (n : ℝ) with hN
  have hN1 : (307200 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hz0 : 0 < z := by linarith
  set r := b / z with hr
  have hr0 : 0 < r := by positivity
  set g : ℝ := 1 + 1 / N with hg
  have hg1 : 1 ≤ g := by
    rw [hg]
    have : 0 < 1 / N := by positivity
    linarith
  have hgr : r ^ m ≤ (g * r) ^ m := pow_le_pow_left₀ hr0.le (by nlinarith) m
  have hgr0 : 0 < (g * r) ^ m := by positivity
  have hm15 : 15 * n ≤ m := by
    rw [hm]; nlinarith [Nat.le_of_lt_succ (Nat.lt_succ_of_le hn)]
  rw [add_div, add_div]
  -- the main term
  have t1 : (1 + 1 / (3 * N)) ^ (2 * m) * r ^ m / (g * r) ^ m ≤ Real.exp (-(10 * n)) := by
    have hq : (1 + 1 / (3 * N)) ^ 2 / g ≤ 1 - 1 / (9 * N) := by
      rw [div_le_iff₀ (by linarith), hg]
      set x := 1 / N with hx
      have hx0 : 0 < x := by positivity
      have hx1 : x ≤ 1 := by rw [hx, div_le_one hN0]; linarith
      have e1 : 1 / (3 * N) = x / 3 := by rw [hx]; field_simp
      have e2 : 1 / (9 * N) = x / 9 := by rw [hx]; field_simp
      rw [e1, e2]
      nlinarith
    have e : (1 + 1 / (3 * N)) ^ (2 * m) * r ^ m / (g * r) ^ m =
        ((1 + 1 / (3 * N)) ^ 2 / g) ^ m := by
      rw [pow_mul, ← mul_pow, ← div_pow]
      congr 1
      exact mul_div_mul_right _ _ hr0.ne'
    rw [e]
    have hy0 : 0 ≤ 1 / (9 * N) := by positivity
    have hy1 : 1 / (9 * N) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hpos : 0 ≤ (1 + 1 / (3 * N)) ^ 2 / g := by positivity
    calc ((1 + 1 / (3 * N)) ^ 2 / g) ^ m ≤ (1 - 1 / (9 * N)) ^ m := pow_le_pow_left₀ hpos hq m
      _ ≤ Real.exp (-(1 / (9 * N) * m)) := one_sub_pow_le_exp hy0 hy1 m
      _ ≤ Real.exp (-(10 * n)) := by
          rw [Real.exp_le_exp]
          have : (m : ℝ) = 100 * N ^ 2 := by rw [hm, hN]; push_cast; ring
          rw [this]
          have : 1 / (9 * N) * (100 * N ^ 2) = 100 / 9 * N := by field_simp
          rw [this, ← hN]
          nlinarith
  -- the concentration term
  have t2 : 3 * (1 + 1 / (1 / (3 * N))) ^ (2 * m) * (96 * (m : ℝ) / z) ^ m / (g * r) ^ m ≤
      3 * Real.exp (-(10 * n)) := by
    have hpos : 0 ≤ 3 * (1 + 1 / (1 / (3 * N))) ^ (2 * m) * (96 * (m : ℝ) / z) ^ m := by
      positivity
    have h1 : 3 * (1 + 1 / (1 / (3 * N))) ^ (2 * m) * (96 * (m : ℝ) / z) ^ m / (g * r) ^ m ≤
        3 * (1 + 1 / (1 / (3 * N))) ^ (2 * m) * (96 * (m : ℝ) / z) ^ m / r ^ m :=
      div_le_div_of_nonneg_left hpos (by positivity) hgr
    have e : 3 * (1 + 1 / (1 / (3 * N))) ^ (2 * m) * (96 * (m : ℝ) / z) ^ m / r ^ m =
        3 * ((1 + 3 * N) ^ 2 * (96 * m) / b) ^ m := by
      rw [one_div_one_div, pow_mul, mul_assoc 3, ← mul_pow, mul_div_assoc, ← div_pow, hr]
      congr 2
      field_simp
    have hq : (1 + 3 * N) ^ 2 * (96 * m) / b ≤ 1 / 2 := by
      have hmm : (m : ℝ) = 100 * N ^ 2 := by rw [hm, hN]; push_cast; ring
      rw [hmm, div_le_iff₀ hb0]
      have h16 : (1 + 3 * N) ^ 2 ≤ 16 * N ^ 2 := by nlinarith
      have hN5 : N ^ 5 ≤ b := by rw [hN]; exact hb
      have h4 : 0 ≤ N ^ 4 := by positivity
      calc (1 + 3 * N) ^ 2 * (96 * (100 * N ^ 2)) ≤ 16 * N ^ 2 * (96 * (100 * N ^ 2)) := by
            gcongr
        _ = 153600 * N ^ 4 := by ring
        _ ≤ 1 / 2 * N ^ 5 := by
            have : 153600 * N ^ 4 ≤ 1 / 2 * N * N ^ 4 := by nlinarith
            calc 153600 * N ^ 4 ≤ 1 / 2 * N * N ^ 4 := this
              _ = 1 / 2 * N ^ 5 := by ring
        _ ≤ 1 / 2 * b := by linarith
    calc _ ≤ _ := h1
      _ = 3 * ((1 + 3 * N) ^ 2 * (96 * m) / b) ^ m := e
      _ ≤ 3 * (1 / 2) ^ m := by
          have hq0 : 0 ≤ (1 + 3 * N) ^ 2 * (96 * m) / b := by positivity
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq m) (by norm_num)
      _ ≤ 3 * Real.exp (-(10 * n)) :=
          mul_le_mul_of_nonneg_left (half_pow_le_exp hm15) (by norm_num)
  -- the design term
  have t3 : (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ m * Bv / (g * r) ^ m ≤
      Real.exp (-(10 * n)) := by
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ m * Bv := by positivity
    have h1 := div_le_div_of_nonneg_left hpos (by positivity) hgr
    refine h1.trans ?_
    have h2 : (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ m * Bv / r ^ m ≤
        (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ (3 * m) := by
      rw [div_le_iff₀ (by positivity)]
      have : z ^ m * Bv ≤ z ^ (3 * m) * r ^ m := by
        calc z ^ m * Bv ≤ z ^ m * (b * z) ^ m := mul_le_mul_of_nonneg_left hBv (by positivity)
          _ = z ^ (3 * m) * r ^ m := by
              rw [hr, div_pow, mul_pow, show 3 * m = m + m + m by ring, pow_add, pow_add]
              field_simp
      calc (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ m * Bv
          = (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * (z ^ m * Bv) := by ring
        _ ≤ (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * (z ^ (3 * m) * r ^ m) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    refine h2.trans ?_
    have h3 : z ^ (3 * m) ≤ (2 : ℝ) ^ (300 * n ^ 3) := by
      calc z ^ (3 * m) ≤ ((2 : ℝ) ^ n) ^ (3 * m) := pow_le_pow_left₀ hz0.le hz _
        _ = (2 : ℝ) ^ (300 * n ^ 3) := by rw [← pow_mul, hm]; ring_nf
    calc (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ (3 * m)
        ≤ (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * (2 : ℝ) ^ (300 * n ^ 3) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (1 / 2 : ℝ) ^ (100 * n ^ 3 + 16 * n) := by
          rw [half_pow_mul_two_pow (by nlinarith)]
          congr 1; omega
      _ ≤ (1 / 2 : ℝ) ^ (16 * n) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ Real.exp (-(10 * n)) := half_pow_le_exp (by omega)
  have e96 : ((100 * n ^ 2 : ℕ) : ℝ) = (m : ℝ) := by rw [hm]
  rw [e96]
  linarith

/-- **The subspace test.** -/
lemma sub_num {n : ℕ} (hn : 3 ≤ n) {z b : ℝ} (hz1 : 1 ≤ z) (hz : z ≤ 2 ^ n)
    (hb : (n : ℝ) ^ 5 ≤ b) (hbz : b ≤ z) {l : ℕ} (hl1 : 16 * n ≤ 2 ^ (l + 1))
    (hl2 : 2 ^ (l + 1) ≤ 32 * n) {Bs : ℝ} (hBs0 : 0 ≤ Bs)
    (hBs : Bs ≤ z * (z * z ^ 2) ^ (2 * 2 ^ l)) :
    (b * (7 * (Net.Cnet * (b + 2 ^ (l + 1)) / z) ^ 2 ^ (l + 1)) +
        (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ (100 * n ^ 2) * Bs) /
      (2 * Real.sqrt Net.Cnet * Real.sqrt (b / z)) ^ 2 ^ (l + 2) ≤ 8 * Real.exp (-(10 * n)) := by
  set k := 2 ^ (l + 1) with hk
  set N : ℝ := (n : ℝ) with hN
  have hN3 : (3 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hn
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hz0 : 0 < z := by linarith
  have hC : (0 : ℝ) < Net.Cnet := by unfold Net.Cnet; norm_num
  have hC1 : (1 : ℝ) ≤ Net.Cnet := by unfold Net.Cnet; norm_num
  -- the denominator
  have hden : (2 * Real.sqrt Net.Cnet * Real.sqrt (b / z)) ^ 2 ^ (l + 2) =
      (4 * Net.Cnet * (b / z)) ^ k := by
    rw [show 2 ^ (l + 2) = 2 * k by rw [hk]; ring, pow_mul]
    congr 1
    rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt (by positivity)]
    ring
  have hkc : ((k : ℕ) : ℝ) = (2 : ℝ) ^ (l + 1) := by rw [hk]; push_cast; ring
  rw [hden, add_div, ← hkc]
  have hd0 : 0 < (4 * Net.Cnet * (b / z)) ^ k := by positivity
  have hkb : (k : ℝ) ≤ b := by
    have hk32 : (k : ℝ) ≤ 32 * N := by rw [hN]; exact_mod_cast hl2
    have : 32 * N ≤ N ^ 5 := by nlinarith [sq_nonneg (N ^ 2), pow_pos (by linarith : (0:ℝ) < N) 3]
    linarith
  -- the Haar term
  have t4 : b * (7 * (Net.Cnet * (b + k) / z) ^ k) / (4 * Net.Cnet * (b / z)) ^ k ≤
      7 * Real.exp (-(10 * n)) := by
    have core : (Net.Cnet * (b + k) / z) ^ k / (4 * Net.Cnet * (b / z)) ^ k =
        ((b + k) / (4 * b)) ^ k := by
      rw [← div_pow]
      congr 1
      field_simp
    have e : b * (7 * (Net.Cnet * (b + k) / z) ^ k) / (4 * Net.Cnet * (b / z)) ^ k =
        7 * b * ((b + k) / (4 * b)) ^ k := by
      rw [← core]; ring
    rw [e]
    have hq : (b + k) / (4 * b) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hq0 : 0 ≤ (b + k) / (4 * b) := by positivity
    have hb2 : b ≤ (2 : ℝ) ^ n := hbz.trans hz
    calc 7 * b * ((b + k) / (4 * b)) ^ k ≤ 7 * (2 : ℝ) ^ n * (1 / 2) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb2 (by norm_num)) (pow_le_pow_left₀ hq0 hq k)
            (by positivity) (by positivity)
      _ ≤ 7 * (2 : ℝ) ^ n * (1 / 2) ^ (16 * n) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl1)
            (by positivity)
      _ = 7 * (1 / 2 : ℝ) ^ (15 * n) := by
          rw [mul_assoc, mul_comm ((2 : ℝ) ^ n), half_pow_mul_two_pow (by omega)]
          congr 2; omega
      _ ≤ 7 * Real.exp (-(10 * n)) := by gcongr; exact half_pow_le_exp le_rfl
  -- the design term
  have t5 : (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ (100 * n ^ 2) * Bs /
      (4 * Net.Cnet * (b / z)) ^ k ≤ Real.exp (-(10 * n)) := by
    have hk2 : 2 * 2 ^ l = k := by rw [hk]; ring
    rw [hk2] at hBs
    have hb1 : (1 : ℝ) ≤ b := le_trans (one_le_pow₀ (by linarith)) hb
    have hden2 : z⁻¹ ^ k ≤ (4 * Net.Cnet * (b / z)) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      rw [inv_eq_one_div, mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hz0.le
      nlinarith
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ (100 * n ^ 2) * Bs := by positivity
    calc (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ (100 * n ^ 2) * Bs /
          (4 * Net.Cnet * (b / z)) ^ k
        ≤ (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ (100 * n ^ 2) * Bs / z⁻¹ ^ k :=
          div_le_div_of_nonneg_left hpos (by positivity) hden2
      _ ≤ (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ (100 * n ^ 2 + 1 + 4 * k) := by
          rw [div_le_iff₀ (by positivity)]
          have : z ^ (100 * n ^ 2) * Bs ≤ z ^ (100 * n ^ 2 + 1 + 4 * k) * z⁻¹ ^ k := by
            calc z ^ (100 * n ^ 2) * Bs ≤ z ^ (100 * n ^ 2) * (z * (z * z ^ 2) ^ k) :=
                  mul_le_mul_of_nonneg_left hBs (by positivity)
              _ = z ^ (100 * n ^ 2 + 1 + 4 * k) * z⁻¹ ^ k := by
                  rw [inv_pow]
                  field_simp
                  ring
          calc (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * z ^ (100 * n ^ 2) * Bs
              = (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * (z ^ (100 * n ^ 2) * Bs) := by ring
            _ ≤ (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * (z ^ (100 * n ^ 2 + 1 + 4 * k) * z⁻¹ ^ k) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
      _ ≤ (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n) * (2 : ℝ) ^ (n * (100 * n ^ 2 + 1 + 128 * n)) := by
          gcongr
          calc z ^ (100 * n ^ 2 + 1 + 4 * k) ≤ ((2 : ℝ) ^ n) ^ (100 * n ^ 2 + 1 + 4 * k) :=
                pow_le_pow_left₀ hz0.le hz _
            _ = (2 : ℝ) ^ (n * (100 * n ^ 2 + 1 + 4 * k)) := by rw [← pow_mul]
            _ ≤ (2 : ℝ) ^ (n * (100 * n ^ 2 + 1 + 128 * n)) := by
                apply pow_le_pow_right₀ (by norm_num)
                have : 4 * k ≤ 128 * n := by omega
                exact Nat.mul_le_mul_left _ (by omega)
      _ = (1 / 2 : ℝ) ^ (400 * n ^ 3 + 16 * n - n * (100 * n ^ 2 + 1 + 128 * n)) := by
          have e : n * (100 * n ^ 2 + 1 + 128 * n) = 100 * n ^ 3 + n + 128 * n ^ 2 := by ring
          have h2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
          rw [half_pow_mul_two_pow (by rw [e]; omega)]
      _ ≤ (1 / 2 : ℝ) ^ (15 * n) := by
          apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
          have h1 : n * (100 * n ^ 2 + 1 + 128 * n) = 100 * n ^ 3 + n + 128 * n ^ 2 := by ring
          have h2 : 128 * n ^ 2 ≤ 300 * n ^ 3 := by nlinarith
          omega
      _ ≤ Real.exp (-(10 * n)) := half_pow_le_exp le_rfl
  linarith

/-- **The union bound.** At most `2 z³` tests, each failing with probability at most
`8 e^{−10n}`, with `z ≤ 2^n`. -/
lemma union_num {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 2 ^ n) :
    2 * z ^ 3 * (8 * Real.exp (-(10 * n))) < 1 := by
  have h1 : z ^ 3 ≤ (8 : ℝ) ^ n := by
    calc z ^ 3 ≤ ((2 : ℝ) ^ n) ^ 3 := pow_le_pow_left₀ hz0 hz 3
      _ = (8 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : Real.exp (-(10 * n)) = (Real.exp (-10)) ^ n := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp (-10) < 1 / 128 := by
    have := Real.exp_one_gt_d9
    have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    have : (128 : ℝ) < Real.exp 10 := by
      rw [h10]
      calc (128 : ℝ) < 2.7182818283 ^ 10 := by norm_num
        _ < Real.exp 1 ^ 10 := by gcongr
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith
  have h4 : (8 : ℝ) ^ n * Real.exp (-10) ^ n < (1 / 16) ^ n := by
    rw [← mul_pow]
    apply pow_lt_pow_left₀ _ (by positivity) (by omega)
    nlinarith [Real.exp_pos (-10)]
  have h5 : (1 / 16 : ℝ) ^ n ≤ 1 / 16 := by
    calc (1 / 16 : ℝ) ^ n ≤ (1 / 16) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ = 1 / 16 := by norm_num
  rw [h2]
  have : z ^ 3 * Real.exp (-10) ^ n < 1 / 16 := by
    calc z ^ 3 * Real.exp (-10) ^ n ≤ (8 : ℝ) ^ n * Real.exp (-10) ^ n :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ < 1 / 16 := lt_of_lt_of_le h4 h5
  nlinarith

end Graded.Sec3
