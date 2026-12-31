import GradedSynthesis.Exact.Scales

/-!
# Additional bounds for the explicit schedule

For the explicit schedule (`sched e₀ n`, the lattice point `u₀ = e₀ ln 2`), the paragraph “Choosing
the dimensions and summing the errors” of the description gives the following bounds. Each
inequality holds for all large `n`, each `O(·)` holds as `n → ∞`, and each holds under the premise
on `e₀` (and `c`) given with it:

* "The prefix has `J = O(ln ln n)` and `2 ln n ≤ u_J < 3 ln n`" (`J_sched_isBigO`, for every
  `e₀ : ℕ`; `uJ_sched_bounds`, for `e₀ ≥ 2`; the strict `2^{e_J} < n³` in integer powers is
  `pow_pre_Jn_lt`, for every `e₀ : ℕ`, the non-strict `pow_pre_Jn_le` of `Exact/Sched.lean` (for
  `e₀ ≥ 179`) being the form used downstream);
* "`a_L ≤ n^{−10}`" (`Exact.amp_sched_le_fixed`, `Exact/Scales.lean`, for `e₀ ≥ 179` and each
  fixed `c > 0`);
* "`∑_j ln σ_j = O(ln n)`" (`sum_log_σ_sched_le` with the explicit constant `211`, and
  `sum_log_σ_sched_isBigO`, both for `e₀ ≥ 179`);
* "`min_j λ_j ≥ n^{−C_3}` for a fixed `C_3`" (`Exact.lam_sched_ge_fixed`, `C_3 = 212`, for
  `e₀ ≥ 179` and each fixed `c > 0`);
* "These bounds hold for each fixed positive `c`": `sched_bounds` collects the four bounds in the
  description's form, for `e₀ ≥ 179` and each fixed `c > 0`.

Here `u_j = e_j ln 2`, `J` is the first index with `u_J ≥ 2 ln n` when one exists and `0`
otherwise (`Sec4.Jn`; `e₀ ≥ 2` guarantees existence, and for `e₀ ≤ 1`, `n ≥ 2` there is none),
`σ_j = s_j/√D_j` (`Sec4.Sched.σ`) for the `L` levels `j < L`, `a_j` and `λ_j` are
`Sec4.Sched.amp c j` and
`Sec4.Sched.lam c j` for the root amplitude `c`, and the minimum runs over `j ≤ L`.

The proof of Theorem 1.1 of the cubic notes does not depend on this file.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Finset Filter Asymptotics

namespace Graded.Exact

open Sec4

/-- For `e₀ ≤ 1` the prefix exponents stay at most `1`. -/
private lemma pre_le_one {e₀ : ℕ} (h : e₀ ≤ 1) : ∀ j, pre e₀ j ≤ 1
  | 0 => by rw [pre_zero]; exact h
  | j + 1 => by rw [pre_succ]; have := pre_le_one h j; omega

/-- For `e₀ ≤ 1` and `n ≥ 2` the prefix is empty: `Jn e₀ n = 0`. -/
private lemma Jn_eq_zero {e₀ n : ℕ} (he : e₀ ≤ 1) (hn : 2 ≤ n) : Jn e₀ n = 0 := by
  classical
  unfold Jn
  rw [dif_neg]
  rintro ⟨j, hj⟩
  have h1 : 2 ^ pre e₀ j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (pre_le_one he j)
  have h2 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  omega

/-- `Jn_min` without a premise on `e₀`: if `Jn e₀ n ≥ 1` then `2^{e_{J−1}} < n²`. -/
private lemma Jn_min' {e₀ n : ℕ} (h1 : 1 ≤ Jn e₀ n) : 2 ^ pre e₀ (Jn e₀ n - 1) < n ^ 2 := by
  classical
  by_cases h : ∃ j, n ^ 2 ≤ 2 ^ pre e₀ j
  · have hJ : Jn e₀ n = Nat.find h := by unfold Jn; rw [dif_pos h]
    exact not_le.1 (Nat.find_min h (show Jn e₀ n - 1 < Nat.find h by omega))
  · have : Jn e₀ n = 0 := by unfold Jn; rw [dif_neg h]
    omega

/-- Growth of the prefix for `e₀ ≥ 2`: `2 · 4^j ≤ 3^j · e_j`. -/
private lemma pre_growth {e₀ : ℕ} (he : 2 ≤ e₀) : ∀ j, 2 * 4 ^ j ≤ 3 ^ j * pre e₀ j
  | 0 => by rw [pre_zero]; omega
  | j + 1 => by
    have ih := pre_growth he j
    have h4 : 4 * pre e₀ j ≤ 3 * pre e₀ (j + 1) := by
      rw [pre_succ]; have := pre_ge e₀ j; omega
    calc 2 * 4 ^ (j + 1) = 4 * (2 * 4 ^ j) := by ring
      _ ≤ 4 * (3 ^ j * pre e₀ j) := Nat.mul_le_mul_left 4 ih
      _ = 3 ^ j * (4 * pre e₀ j) := by ring
      _ ≤ 3 ^ j * (3 * pre e₀ (j + 1)) := Nat.mul_le_mul_left _ h4
      _ = 3 ^ (j + 1) * pre e₀ (j + 1) := by ring

/-- **`2^{e_J} < n³`**, the strict upper end `u_J < 3 ln n` of the prefix of the explicit schedule,
in integer powers: for every `e₀ : ℕ` (no premise) and all large `n`, the exponent `e_J = pre e₀ J`
at the end `J = Jn e₀ n` of the prefix satisfies `2^{e_J} < n³`. (For `J ≥ 1`, which for `n ≥ 2`
forces `e₀ ≥ 2`, `2 e_J ≤ 3 e_{J−1}` and `2^{e_{J−1}} < n²`; for `J = 0`, `2^{e₀} < n³` once
`n > 2^{e₀}`.) -/
lemma pow_pre_Jn_lt (e₀ : ℕ) : ∀ᶠ n : ℕ in atTop, 2 ^ pre e₀ (Jn e₀ n) < n ^ 3 := by
  filter_upwards [eventually_ge_atTop (2 ^ e₀ + 1)] with n hn
  rcases Nat.eq_zero_or_pos (Jn e₀ n) with h0 | hJ
  · rw [h0, pre_zero]
    calc 2 ^ e₀ < n := by omega
      _ ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  · have hmin := Jn_min' hJ
    have hup := pre_up e₀ (Jn e₀ n - 1)
    rw [Nat.sub_add_cancel hJ] at hup
    have hsq : (2 ^ pre e₀ (Jn e₀ n)) ^ 2 < (n ^ 3) ^ 2 := calc
      (2 ^ pre e₀ (Jn e₀ n)) ^ 2 = 2 ^ (2 * pre e₀ (Jn e₀ n)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (3 * pre e₀ (Jn e₀ n - 1)) := Nat.pow_le_pow_right two_pos hup
      _ = (2 ^ pre e₀ (Jn e₀ n - 1)) ^ 3 := by rw [mul_comm, pow_mul]
      _ < (n ^ 2) ^ 3 := Nat.pow_lt_pow_left hmin (by norm_num)
      _ = (n ^ 3) ^ 2 := by ring
    exact (Nat.pow_lt_pow_iff_left two_ne_zero).1 hsq

/-- **`2 ln n ≤ u_J < 3 ln n`** of the description ("The prefix has `J = O(ln ln n)` and
`2 ln n ≤ u_J < 3 ln n`"), with `u_J = e_J ln 2`: for the explicit schedule with `e₀ ≥ 2`
(premise `he : 2 ≤ e₀`, which makes the prefix reach `2 ln n`) and all large `n`, the exponent
`e_J = (sched e₀ n).e (sched e₀ n).J` at the end `J` of the prefix satisfies
`2 ln n ≤ e_J ln 2` and `e_J ln 2 < 3 ln n`. -/
theorem uJ_sched_bounds {e₀ : ℕ} (he : 2 ≤ e₀) :
    ∀ᶠ n : ℕ in atTop,
      2 * Real.log n ≤ ((sched e₀ n).e (sched e₀ n).J : ℝ) * Real.log 2 ∧
        ((sched e₀ n).e (sched e₀ n).J : ℝ) * Real.log 2 < 3 * Real.log n := by
  filter_upwards [pow_pre_Jn_lt e₀, eventually_ge_atTop 1] with n hlt hn
  have hJ : (sched e₀ n).e (sched e₀ n).J = pre e₀ (Jn e₀ n) :=
    eC_pre (e₀ := e₀) (n := n) (j := Jn e₀ n) (by omega)
  rw [hJ]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · have h : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ pre e₀ (Jn e₀ n) := by exact_mod_cast Jn_spec e₀ n he
    have := log_le_of_pow_le (by positivity) h
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  · have h : (2 : ℝ) ^ pre e₀ (Jn e₀ n) < (n : ℝ) ^ 3 := by exact_mod_cast hlt
    have := lt_log_of_lt_pow h
    rw [Real.log_pow] at this
    push_cast at this
    linarith

/-- **`J = O(ln ln n)`** of the description ("The prefix has `J = O(ln ln n)`"): for every
`e₀ : ℕ` (no premise), the end `J = (sched e₀ n).J` of the prefix of the explicit schedule
satisfies `J = O(ln ln n)` as `n → ∞`. (For `J = 0` there is nothing to show, and for `n ≥ 2`,
`J ≥ 1` forces `e₀ ≥ 2`; then `2 (4/3)^{J−1} ≤ e_{J−1}` and `2^{e_{J−1}} < n²` give
`(4/3)^{J−1} < log₂ n`.) -/
theorem J_sched_isBigO (e₀ : ℕ) :
    (fun n : ℕ => ((sched e₀ n).J : ℝ)) =O[atTop] fun n : ℕ => Real.log (Real.log n) := by
  refine Asymptotics.IsBigO.of_bound 9 ?_
  have hll : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (Real.log n) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hll, eventually_ge_atTop 2] with n hll hn2
  have hJdef : (sched e₀ n).J = Jn e₀ n := rfl
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith), hJdef]
  rcases Nat.eq_zero_or_pos (Jn e₀ n) with h0 | hJ1
  · rw [h0]; push_cast; linarith
  · have he : 2 ≤ e₀ := by
      by_contra h
      have := Jn_eq_zero (e₀ := e₀) (by omega) hn2
      omega
    set m := Jn e₀ n - 1 with hm
    have hJm : Jn e₀ n = m + 1 := by omega
    have hmin : 2 ^ pre e₀ m < n ^ 2 := Jn_min' hJ1
    have hg := pre_growth he m
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hl2 := log_two_bounds
    have h1 : (pre e₀ m : ℝ) * Real.log 2 < 2 * Real.log n := by
      have h : (2 : ℝ) ^ pre e₀ m < (n : ℝ) ^ 2 := by exact_mod_cast hmin
      have := lt_log_of_lt_pow h
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have h2 : 2 * (4 / 3 : ℝ) ^ m ≤ pre e₀ m := by
      have h : (2 : ℝ) * 4 ^ m ≤ 3 ^ m * pre e₀ m := by exact_mod_cast hg
      rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    have h3 : (4 / 3 : ℝ) ^ m * Real.log 2 < Real.log n := by nlinarith
    have hpos : 0 < (4 / 3 : ℝ) ^ m * Real.log 2 := by positivity
    have h4 := Real.log_lt_log hpos h3
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow] at h4
    have h43 : 1 / 4 ≤ Real.log (4 / 3 : ℝ) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      norm_num at this ⊢
      linarith
    have hll2 : -1 ≤ Real.log (Real.log 2) := by
      have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < Real.log 2)
      have hinv : (Real.log 2)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h5 : (m : ℝ) < 4 * (Real.log (Real.log n) + 1) := by nlinarith
    rw [hJm]
    push_cast
    linarith

/-- **`∑_j ln σ_j ≤ 211 ln n`**, the bound `∑_j ln σ_j = O(ln n)` of the description with
an explicit constant: for the explicit schedule with `e₀ ≥ 179` (premise `he : 179 ≤ e₀`, the
schedule's `u₀ ≥ 179 ln 2`) and all large `n`, the multipliers `σ_j = s_j/√D_j` of the `L` levels
`j < L` satisfy `∑_{j<L} ln σ_j ≤ 211 ln n`. (From `∏_j σ_j² ≤ 2^{82L} 2^{e_0 + ⋯ + e_J}`,
`prod_σ_sq_le`, for a schedule with `Sched.OK`, which `Sec4.sched_OK` gives here for `e₀ ≥ 179`
and large `n`; `2^L ≤ n⁵`, `pow_L_sched_le`; and `2^{e_0 + ⋯ + e_J} ≤ n^{12}`,
`pow_prefix_sched_le`, both for `e₀ ≥ 179` and large `n`.) -/
theorem sum_log_σ_sched_le {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in atTop,
      ∑ j ∈ range (sched e₀ n).L, Real.log ((sched e₀ n).σ j) ≤ 211 * Real.log n := by
  filter_upwards [sched_OK e₀ he, pow_prefix_sched_le he, pow_L_sched_le he,
    eventually_ge_atTop 1] with n hOK hP hL hn
  set S := sched e₀ n with hS
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod := prod_σ_sq_le hOK.1
  rw [← Real.log_prod fun j _ => (S.σ_pos j).ne']
  have hP0 : 0 < ∏ j ∈ range S.L, S.σ j := prod_pos fun j _ => S.σ_pos j
  have hL' : (2 : ℝ) ^ S.L ≤ (n : ℝ) ^ 5 := by exact_mod_cast hL
  have hP' : (2 : ℝ) ^ (∑ j ∈ range (S.J + 1), S.e j) ≤ (n : ℝ) ^ 12 := by exact_mod_cast hP
  have h2 : (∏ j ∈ range S.L, S.σ j) ^ 2 ≤ (n : ℝ) ^ 422 := by
    rw [← prod_pow]
    refine hprod.trans ?_
    rw [pow_add, mul_comm 82, pow_mul]
    calc ((2 : ℝ) ^ S.L) ^ 82 * 2 ^ (∑ j ∈ range (S.J + 1), S.e j)
        ≤ ((n : ℝ) ^ 5) ^ 82 * (n : ℝ) ^ 12 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hL' 82) hP' (by positivity)
            (by positivity)
      _ = (n : ℝ) ^ 422 := by ring
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow] at h3
  push_cast at h3
  linarith

/-- **`∑_j ln σ_j = O(ln n)`** of the description ("In the other direction
`∑_j ln σ_j = O(ln n)`"): for the explicit schedule with `e₀ ≥ 179` (premise
`he : 179 ≤ e₀`), the sum over the `L` levels `j < L` of `ln σ_j`, `σ_j = s_j/√D_j`, is
`O(ln n)` as `n → ∞` (from `sum_log_σ_sched_le` and `σ_j ≥ 2^{40} > 1`). -/
theorem sum_log_σ_sched_isBigO {e₀ : ℕ} (he : 179 ≤ e₀) :
    (fun n : ℕ => ∑ j ∈ range (sched e₀ n).L, Real.log ((sched e₀ n).σ j)) =O[atTop]
      fun n : ℕ => Real.log n := by
  refine Asymptotics.IsBigO.of_bound 211 ?_
  filter_upwards [sum_log_σ_sched_le he, sched_OK e₀ he, eventually_ge_atTop 1] with n h hOK hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 ≤ ∑ j ∈ range (sched e₀ n).L, Real.log ((sched e₀ n).σ j) := by
    refine sum_nonneg fun j hj => Real.log_nonneg ?_
    have := (sched e₀ n).σ_ge hOK.1 j (mem_range.mp hj)
    have h1 : (1 : ℝ) ≤ 2 ^ pσ := one_le_pow₀ (by norm_num)
    linarith
  rw [Real.norm_of_nonneg hs0, Real.norm_of_nonneg (Real.log_nonneg hn1)]
  exact h

/-- **The four schedule bounds of the description**, in its form ("These bounds hold
for each fixed positive `c`"): for the explicit schedule with `e₀ ≥ 179` (premise
`he : 179 ≤ e₀`) and each fixed root amplitude `c > 0` (premise `hc : 0 < c`),
* `J = O(ln ln n)` (`J_sched_isBigO`);
* `a_L ≤ n^{−10}` for all large `n` (`amp_sched_le_fixed`);
* `∑_{j<L} ln σ_j = O(ln n)` (`sum_log_σ_sched_isBigO`);
* `min_{j ≤ L} λ_j ≥ n^{−C_3}` with `C_3 = 212` for all large `n` (`lam_sched_ge_fixed`). -/
theorem sched_bounds {e₀ : ℕ} (he : 179 ≤ e₀) {c : ℝ} (hc : 0 < c) :
    ((fun n : ℕ => ((sched e₀ n).J : ℝ)) =O[atTop] fun n : ℕ => Real.log (Real.log n)) ∧
      (∀ᶠ n : ℕ in atTop, (sched e₀ n).amp c (sched e₀ n).L ≤ (n : ℝ) ^ (-10 : ℤ)) ∧
      ((fun n : ℕ => ∑ j ∈ range (sched e₀ n).L, Real.log ((sched e₀ n).σ j)) =O[atTop]
        fun n : ℕ => Real.log n) ∧
      (∀ᶠ n : ℕ in atTop, ∀ j ≤ (sched e₀ n).L, (n : ℝ) ^ (-212 : ℤ) ≤ (sched e₀ n).lam c j) := by
  refine ⟨J_sched_isBigO e₀, ?_, sum_log_σ_sched_isBigO he, ?_⟩
  · filter_upwards [amp_sched_le_fixed he hc, eventually_gt_atTop 0] with n h hn
    have hn0 : (0 : ℝ) < (n : ℝ) ^ 10 := by positivity
    rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div,
      le_div_iff₀ hn0]
    exact h
  · filter_upwards [lam_sched_ge_fixed he hc, eventually_gt_atTop 0] with n h hn j hj
    have hn0 : (0 : ℝ) < (n : ℝ) ^ 212 := by positivity
    rw [show (-212 : ℤ) = -((212 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div,
      div_le_iff₀ hn0]
    exact h j hj

end Graded.Exact
