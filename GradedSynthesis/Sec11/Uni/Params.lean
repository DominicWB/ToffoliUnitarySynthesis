import GradedSynthesis.Endpoint

/-!
# Parameter arithmetic for the uniform-precision construction

`q = max ⌈log₂ N⌉ q₀` data qubits, `P = ⌈ℓ⌉ + 4k` coins (`k` amplification rounds) and
`L = ⌈log₂ (P + 1)⌉` label bits.
-/

namespace Graded

namespace Params

lemma one_le_ell {ε : ℝ} (h0 : 0 < ε) (h : ε ≤ 1 / 2) : 1 ≤ ell ε := by
  unfold ell
  have h2 : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ h0]; linarith
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (1 / ε) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

/-- `2^{-p} ≤ ε` as soon as `p ≥ log₂(1/ε)`. -/
lemma half_pow_le {ε : ℝ} (h0 : 0 < ε) {p : ℕ} (hp : ell ε ≤ p) : (1 / 2 : ℝ) ^ p ≤ ε := by
  have h1 : 1 / ε ≤ (2 : ℝ) ^ p := by
    have e : (2 : ℝ) ^ (ell ε) = 1 / ε :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    rw [← e, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  rw [div_pow, one_pow, div_le_iff₀ h2p]
  have := mul_le_mul_of_nonneg_left h1 h0.le
  rw [mul_one_div_cancel h0.ne'] at this
  linarith

/-- Facts about `k = ⌈log₂ N⌉`. -/
lemma clog_facts {N : ℕ} (hN : 2 ≤ N) :
    N ≤ 2 ^ Nat.clog 2 N ∧ 2 ^ Nat.clog 2 N < 2 * N ∧ 1 ≤ Nat.clog 2 N := by
  have hpos := Nat.clog_pos (b := 2) (by norm_num) (n := N) (by omega)
  refine ⟨Nat.le_pow_clog (by norm_num) N, ?_, hpos⟩
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := N) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, Nat.clog 2 N = m + 1 := ⟨Nat.clog 2 N - 1, by omega⟩
  rw [hm] at h ⊢
  rw [Nat.pred_succ] at h
  rw [pow_succ]
  omega

/-- Facts about `L = ⌈log₂ (P + 1)⌉`. -/
lemma label_facts {P : ℕ} (hP : 1 ≤ P) :
    P < 2 ^ Nat.clog 2 (P + 1) ∧ 2 ^ Nat.clog 2 (P + 1) ≤ 2 * P := by
  have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (P + 1)
  have h2 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := P + 1) (by omega)
  have hpos := Nat.clog_pos (b := 2) (by norm_num) (n := P + 1) (by omega)
  refine ⟨by omega, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.clog 2 (P + 1) = m + 1 := ⟨Nat.clog 2 (P + 1) - 1, by omega⟩
  rw [hm] at h2 ⊢
  rw [Nat.pred_succ] at h2
  rw [pow_succ]
  omega

/-- A quadratic is dominated by an exponential. -/
lemma quad_le_pow {k : ℕ} (hk : 1 ≤ k) : (k + 6) * (k + 7) ≤ 28 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

end Params

end Graded
