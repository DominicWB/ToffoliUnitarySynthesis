import GradedSynthesis.BankD.Hyp

/-!
# Bin sizes and the integer hypotheses of the bank construction

Auxiliary facts for the parameter choice of the deterministic bank construction with bins
(`Graded.BankD.params_sharp`):

* the exponent `k = kB R` of the number of bins satisfies `k 2^k ≤ R < (k + 1) 2^{k+1}`
  (`kB_mul_le`, `lt_kB_succ`), so the bin size is logarithmic,
  `binSz R ≤ 2 kB R + 2 ≤ 2 ⌊log₂ R⌋ + 2` for `R ≥ 1` (`binSz_le_kB`, `binSz_le_log`), and the
  refinement factor `2 binSz R − 1` of the class loss is at most `12 Λ` once `R ≤ 2 e^Λ` and
  `Λ ≥ 3` (`binW_le`);
* the real forms of the two hypotheses (those of `Graded.Bank.bank_of_params`, the class loss
  carrying the extra factor `2 binSz R − 1`) give the integer forms `H1` and `H2`
  (`H1_of_real`, and `H2_of_real`, which multiplies by `(2q+1)^{2d}`);
* a dimension `d ≤ ln (M h)` satisfies `d ≤ ⌊log₂ (M h)⌋ + 1` (`d_le_log`).
-/

namespace Graded.BankD.Rate

open Graded.BankD

/-- The exponent `k = kB R` of the number of bins satisfies `k 2^k ≤ R`. -/
theorem kB_mul_le (R : ℕ) : kB R * 2 ^ kB R ≤ R :=
  Nat.findGreatest_spec (P := fun k => k * 2 ^ k ≤ R) (Nat.zero_le R) (by simp)

/-- Maximality of `k = kB R`: for `R ≥ 1`, `R < (k + 1) 2^{k+1}`. -/
theorem lt_kB_succ (R : ℕ) (hR : 1 ≤ R) : R < (kB R + 1) * 2 ^ (kB R + 1) := by
  have hle : kB R ≤ R := Nat.findGreatest_le R
  have hlt : kB R < R := by
    rcases Nat.lt_or_ge (kB R) R with h | h
    · exact h
    · exfalso
      have h1 := kB_mul_le R
      have h2 : kB R = R := le_antisymm hle h
      rw [h2] at h1
      have h3 : 2 ≤ 2 ^ R := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
      have h4 := Nat.mul_le_mul_left R h3
      linarith
  have := Nat.findGreatest_is_greatest (P := fun k => k * 2 ^ k ≤ R) (Nat.lt_succ_self (kB R)) hlt
  simp only [not_le] at this
  exact this

/-- The bin size `⌈R / 2^k⌉`, `k = kB R`, is at most `2k + 2` for `R ≥ 1`. -/
theorem binSz_le_kB (R : ℕ) (hR : 1 ≤ R) : binSz R ≤ 2 * kB R + 2 := by
  have hpos : 0 < 2 ^ kB R := by positivity
  have h := lt_kB_succ R hR
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ kB R := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = (2 * kB R + 2) * P := ⟨_, rfl⟩
  have e1 : (kB R + 1) * 2 ^ (kB R + 1) = X := by rw [hX, hP]; ring
  have e2 : (2 * kB R + 3) * P = X + P := by rw [hX]; ring
  rw [e1] at h
  have hlt : (R + 2 ^ kB R - 1) / 2 ^ kB R < 2 * kB R + 3 := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← hP, e2]
    rw [← hP] at hpos
    omega
  unfold binSz binsOf
  omega

/-- `kB R ≤ ⌊log₂ R⌋`. -/
theorem kB_le_log (R : ℕ) : kB R ≤ Nat.log 2 R := by
  have h1 := kB_mul_le R
  rcases Nat.eq_zero_or_pos (kB R) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have h2 : 2 ^ kB R ≤ R := le_trans (Nat.le_mul_of_pos_left _ hpos) h1
    exact Nat.le_log_of_pow_le (by norm_num) h2

/-- **The bin size is logarithmic**: `binSz R ≤ 2 ⌊log₂ R⌋ + 2` for `R ≥ 1`. -/
theorem binSz_le_log (R : ℕ) (hR : 1 ≤ R) : binSz R ≤ 2 * Nat.log 2 R + 2 := by
  have := binSz_le_kB R hR
  have := kB_le_log R
  omega

/-- The refinement factor of the class loss: `2 binSz R − 1 ≤ 12 Λ` when `1 ≤ R ≤ 2 e^Λ` and
`Λ ≥ 3` (from `binSz_le_log` and `⌊log₂ R⌋ ln 2 ≤ ln 2 + Λ`). -/
theorem binW_le (R : ℕ) (Λ : ℝ) (hR : 1 ≤ R) (hRe : (R : ℝ) ≤ 2 * Real.exp Λ) (hΛ : 3 ≤ Λ) :
    ((2 * binSz R - 1 : ℕ) : ℝ) ≤ 12 * Λ := by
  have hb := binSz_le_log R hR
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = Nat.log 2 R := ⟨_, rfl⟩
  rw [← hk] at hb
  have hw : 2 * binSz R - 1 ≤ 4 * k + 4 := by omega
  have hwr : ((2 * binSz R - 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) + 4 := by exact_mod_cast hw
  have hpow : 2 ^ k ≤ R := by rw [hk]; exact Nat.pow_log_le_self 2 (by omega)
  have hpowr : (2 : ℝ) ^ k ≤ R := by exact_mod_cast hpow
  have hlog : (k : ℝ) * Real.log 2 ≤ Real.log 2 + Λ := by
    have h1 : Real.log ((2 : ℝ) ^ k) ≤ Real.log (2 * Real.exp Λ) :=
      Real.log_le_log (by positivity) (le_trans hpowr hRe)
    rw [Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos Λ).ne', Real.log_exp] at h1
    exact h1
  have hl1 : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk2 : (k : ℝ) / 2 ≤ (k : ℝ) * Real.log 2 := by nlinarith
  linarith

/-- `H1` from its real form `(d q² + 1) R ≤ (2q+1)^d`. -/
theorem H1_of_real (q d R : ℕ)
    (H : ((d * q ^ 2 + 1 : ℕ) : ℝ) * R ≤ ((2 * q + 1 : ℕ) : ℝ) ^ d) : H1 q d R := by
  unfold H1
  exact_mod_cast H

/-- `H2` from its real form: the edge count of `Graded.Bank.bank_of_params` with the class loss
multiplied by `2 binSz R − 1`, `((M + (4q+1)^d (ball + 1)(2 binSz R − 1)) h + R +
2 bad (d q² + 1)² R² / (2q+1)^{2d} ≤ R²`; multiply by `(2q+1)^{2d}`. -/
theorem H2_of_real (q d : ℕ) (T : ℤ) (R M h : ℕ)
    (H : ((M : ℝ) + ((4 * q + 1 : ℕ) : ℝ) ^ d * ((ballN q d T : ℝ) + 1) *
            ((2 * binSz R - 1 : ℕ) : ℝ)) * h + R +
          2 * (badN q d T : ℝ) * ((d * q ^ 2 + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) ^ 2 /
            ((2 * q + 1 : ℕ) : ℝ) ^ (2 * d) ≤ (R : ℝ) ^ 2) :
    H2 q d T R M h := by
  unfold H2
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = 2 * binSz R - 1 := ⟨_, rfl⟩
  rw [← hw] at H ⊢
  have hN : (0 : ℝ) < ((2 * q + 1 : ℕ) : ℝ) ^ (2 * d) := by positivity
  have H' := mul_le_mul_of_nonneg_right H hN.le
  rw [add_mul, div_mul_cancel₀ _ hN.ne'] at H'
  have key : ((((M + (4 * q + 1) ^ d * (ballN q d T + 1) * w) * h + R) * (2 * q + 1) ^ (2 * d) +
      2 * badN q d T * (d * q ^ 2 + 1) ^ 2 * R ^ 2 : ℕ) : ℝ) ≤
      ((R ^ 2 * (2 * q + 1) ^ (2 * d) : ℕ) : ℝ) := by
    push_cast at H' ⊢
    linarith
  exact_mod_cast key

/-- A dimension `d ≤ ln (M h)` (natural logarithm) satisfies `d ≤ ⌊log₂ (M h)⌋ + 1`, as
`M h < 2^{⌊log₂ (M h)⌋ + 1}` and `ln 2 < 1`. -/
theorem d_le_log (d M h : ℕ) (hM : 0 < M) (hh : 0 < h)
    (hd : (d : ℝ) ≤ Real.log ((M : ℝ) * h)) : d ≤ Nat.log 2 (M * h) + 1 := by
  have h1 : M * h < 2 ^ (Nat.log 2 (M * h) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : ((M * h : ℕ) : ℝ) < ((2 ^ (Nat.log 2 (M * h) + 1) : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  have hpos : (0 : ℝ) < (M : ℝ) * h := by positivity
  have h3 := Real.log_lt_log hpos h2
  rw [Real.log_pow] at h3
  have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hl0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hk0 : (0 : ℝ) ≤ ((Nat.log 2 (M * h) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 : ((Nat.log 2 (M * h) + 1 : ℕ) : ℝ) * Real.log 2 ≤
      ((Nat.log 2 (M * h) + 1 : ℕ) : ℝ) := by
    nlinarith
  have h5 : (d : ℝ) < ((Nat.log 2 (M * h) + 1 : ℕ) : ℝ) := by
    push_cast at h3 h4 ⊢
    linarith
  exact_mod_cast h5.le

end Graded.BankD.Rate
