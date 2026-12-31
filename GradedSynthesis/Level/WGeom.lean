import GradedSynthesis.Level.WWidth

/-!
# Elementary summation estimates for the resource bounds (Section 7)

* `geom_tail_sum`: if `x_{j+1} ≤ ρ x_j` for `j < k` and `x_{j+1} ≤ x_j/2` for `J ≤ j < k`, then
  `Σ_{j ≤ k} x_j ≤ 2 (2ρ)^J x_0`: a bounded number of initial ratios is absorbed in the constant
  (the argument after Eq. (213)).
* `poly_le_two_pow`: `(m + 1)^p ≤ 2^{p+1} p! 2^m`, so polynomial factors are dominated by any
  exponential.
* `le_mul_of_pow_le`: `x^n ≤ A y^n` with `n ≥ 1` gives `x ≤ A y`.
* `pow_four_mul_le`: `n⁴ 4^L ≤ d` for `l ≥ 4095` (`4^L ≤ d^{98/100}`, `L = ⌊(49/100) l⌋`).
* `four_pow_LL_le_rpow`: `4^L ≤ d^{98/100}` as real numbers.
-/

namespace Graded.Level.Pub

open Finset Depth

/-- **A geometric tail**: if `x_{j+1} ≤ ρ x_j` for `j < k` and `x_{j+1} ≤ x_j/2` for
`J ≤ j < k`, then `Σ_{j ≤ k} x_j ≤ 2 (2ρ)^J x_0`. -/
lemma geom_tail_sum {x : ℕ → ℝ} {k J : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ) (hx : ∀ j, 0 ≤ x j)
    (h1 : ∀ j < k, x (j + 1) ≤ ρ * x j) (h2 : ∀ j < k, J ≤ j → x (j + 1) ≤ x j / 2) :
    ∑ j ∈ range (k + 1), x j ≤ 2 * (2 * ρ) ^ J * x 0 := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ2 : 1 ≤ 2 * ρ := by linarith
  have hx0 := hx 0
  have key : ∀ j ≤ k, x j ≤ (2 * ρ) ^ min j J * (1 / 2) ^ j * x 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      by_cases hJ : j < J
      · rw [min_eq_left (by omega : j + 1 ≤ J)]
        rw [min_eq_left hJ.le] at ih'
        calc x (j + 1) ≤ ρ * x j := h1 j (by omega)
          _ ≤ ρ * ((2 * ρ) ^ j * (1 / 2) ^ j * x 0) := mul_le_mul_of_nonneg_left ih' hρ0
          _ = (2 * ρ) ^ (j + 1) * (1 / 2) ^ (j + 1) * x 0 := by ring
      · push Not at hJ
        rw [min_eq_right (by omega : J ≤ j + 1)]
        rw [min_eq_right hJ] at ih'
        calc x (j + 1) ≤ x j / 2 := h2 j (by omega) hJ
          _ ≤ ((2 * ρ) ^ J * (1 / 2) ^ j * x 0) / 2 := by gcongr
          _ = (2 * ρ) ^ J * (1 / 2) ^ (j + 1) * x 0 := by ring
  have key2 : ∀ j ≤ k, x j ≤ (2 * ρ) ^ J * x 0 * (1 / 2) ^ j := by
    intro j hj
    have hm : (2 * ρ) ^ min j J ≤ (2 * ρ) ^ J := pow_le_pow_right₀ hρ2 (min_le_right _ _)
    calc x j ≤ (2 * ρ) ^ min j J * (1 / 2) ^ j * x 0 := key j hj
      _ ≤ (2 * ρ) ^ J * (1 / 2) ^ j * x 0 := by gcongr
      _ = (2 * ρ) ^ J * x 0 * (1 / 2) ^ j := by ring
  have hgeom : ∑ j ∈ range (k + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := k + 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [range_eq_Ico]
    norm_num at this ⊢
    linarith
  calc ∑ j ∈ range (k + 1), x j ≤ ∑ j ∈ range (k + 1), (2 * ρ) ^ J * x 0 * (1 / 2) ^ j :=
        sum_le_sum fun j hj => key2 j (by have := mem_range.1 hj; omega)
    _ = (2 * ρ) ^ J * x 0 * ∑ j ∈ range (k + 1), (1 / 2 : ℝ) ^ j := by rw [mul_sum]
    _ ≤ (2 * ρ) ^ J * x 0 * 2 := by gcongr
    _ = 2 * (2 * ρ) ^ J * x 0 := by ring

/-- **Polynomials are dominated by `2^m`**: `(m + 1)^p ≤ 2^{p+1} p! 2^m`. -/
lemma poly_le_two_pow (p m : ℕ) : (m + 1) ^ p ≤ 2 ^ (p + 1) * Nat.factorial p * 2 ^ m := by
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hx : (0 : ℝ) ≤ (m + 1) * Real.log 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hx p
  have h2 : Real.exp ((m + 1 : ℝ) * Real.log 2) = (2 : ℝ) ^ (m + 1) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  rw [h2] at h1
  have hf : (0 : ℝ) < Nat.factorial p := by exact_mod_cast Nat.factorial_pos p
  rw [div_le_iff₀ hf] at h1
  have h3 : ((m + 1 : ℝ) * (1 / 2)) ^ p ≤ ((m + 1 : ℝ) * Real.log 2) ^ p := by
    gcongr
  have e : ((m + 1 : ℝ) * (1 / 2)) ^ p = (m + 1 : ℝ) ^ p / 2 ^ p := by
    rw [mul_pow, div_pow, one_pow]
    ring
  rw [e] at h3
  have h5 : (m + 1 : ℝ) ^ p / 2 ^ p ≤ 2 ^ (m + 1) * Nat.factorial p := le_trans h3 h1
  rw [div_le_iff₀ (by positivity)] at h5
  have h4 : (((m + 1) ^ p : ℕ) : ℝ) ≤ ((2 ^ (p + 1) * Nat.factorial p * 2 ^ m : ℕ) : ℝ) := by
    push_cast
    calc (m + 1 : ℝ) ^ p ≤ 2 ^ (m + 1) * Nat.factorial p * 2 ^ p := h5
      _ = 2 ^ (p + 1) * Nat.factorial p * 2 ^ m := by ring
  exact_mod_cast h4

/-- `x^n ≤ A y^n` with `n ≥ 1` gives `x ≤ A y`. -/
lemma le_mul_of_pow_le {x y A n : ℕ} (hn : n ≠ 0) (h : x ^ n ≤ A * y ^ n) : x ≤ A * y := by
  by_contra hc
  push Not at hc
  have h1 : (A * y) ^ n < x ^ n := Nat.pow_lt_pow_left hc hn
  have h2 : A * y ^ n ≤ (A * y) ^ n := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow hn A)
  omega

variable {l : ℕ}

/-- **`n⁴ 4^L ≤ d`** for `l ≥ 4095`, `n = l + 1`, `L = ⌊(49/100) l⌋`. -/
lemma pow_four_mul_le (hl : 4095 ≤ l) : (l + 1) ^ 4 * 4 ^ LL l ≤ 2 ^ l := by
  obtain ⟨m, hm1, hm2⟩ : ∃ m, 2 ^ m ≤ l + 1 ∧ l + 1 < 2 ^ (m + 1) :=
    ⟨Nat.log 2 (l + 1), Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
  have hm : 12 ≤ m := by
    by_contra h
    have : 2 ^ (m + 1) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have key : ∀ i : ℕ, 200 * (12 + i) + 201 ≤ 2 ^ (12 + i) := by
    intro i
    induction i with
    | zero => norm_num
    | succ i ih => rw [← Nat.add_assoc, pow_succ]; omega
  have h3 := key (m - 12)
  rw [show 12 + (m - 12) = m by omega] at h3
  have hLL := LL_le l
  have hexp : 4 * (m + 1) + 2 * LL l ≤ l := by omega
  calc (l + 1) ^ 4 * 4 ^ LL l ≤ (2 ^ (m + 1)) ^ 4 * 4 ^ LL l :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm2.le 4)
    _ = 2 ^ (4 * (m + 1) + 2 * LL l) := by
        rw [← pow_mul, pow_add, pow_mul 2 2, mul_comm (m + 1) 4]
        norm_num
    _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hexp

/-- `4^L ≤ d^{98/100}` as real numbers. -/
lemma four_pow_LL_le_rpow (l : ℕ) : (4 : ℝ) ^ LL l ≤ ((2 : ℝ) ^ l) ^ ((98 : ℝ) / 100) := by
  have hLL := LL_le l
  rw [← Real.rpow_natCast (2 : ℝ) l, ← Real.rpow_mul (by norm_num)]
  have e : (4 : ℝ) ^ LL l = (2 : ℝ) ^ ((2 * LL l : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_mul]
    norm_num
  rw [e]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : ((100 * LL l : ℕ) : ℝ) ≤ ((49 * l : ℕ) : ℝ) := by exact_mod_cast hLL
  push_cast at this ⊢
  linarith

end Graded.Level.Pub
