import GradedSynthesis.Sec4.Scales

/-!
# Accumulation of the fifth-order errors (Lemma 5.3)

For `d = 2^l` with `l ≥ 4095` the dimensions of Eqs. (121)–(124) and the numbers of colours of
Eq. (126) are, at depth `j`,

* `z_j = 2^{zexp l j}` for `0 ≤ j ≤ k + 1`, with `k = kk l`;
* `u_j = uu l j = log₂ D_j` with `D_j = z_j / z_{j+1}` for `j ≤ k` (`z_eq_D_mul`);
* `s_j = 2^{ff (uu l j)}`, `r_j = 1 + log₂ s_j = rr (uu l) j`, `a_j = aa (uu l) j` and
  `t_j = δ_j / λ_j = tt (uu l) j`.

`accumulation` is Lemma 5.3 with all its clauses, the sum over the deeper levels written as in
the paper.
-/

namespace Graded.Paper.ErrorAccumulation

open Depth Finset

variable {l : ℕ}

/-- `z_j = D_j z_{j+1}` for `j ≤ k`: the number `2^{uu l j}` is the ratio `D_j` of two successive
dimensions. -/
theorem z_eq_D_mul (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) :
    (2 : ℝ) ^ zexp l j = Dd (uu l) j * 2 ^ zexp l (j + 1) := by
  rw [zexp_succ hl hj, pow_add, Dd]

/-- The nested form of the transported sum is the sum over the levels from `w` to `w + i`, with
the factor `√(z_w / z_j)` of Eq. (129) at depth `j`. -/
theorem tsum_eq_sum (hl : 4095 ≤ l) : ∀ i w : ℕ, w + i ≤ kk l →
    Depth.tsum (uu l) i w = ∑ j ∈ Icc w (w + i),
      Real.sqrt ((2 : ℝ) ^ zexp l w / 2 ^ zexp l j) * tt (uu l) j
  | 0, w, _ => by
    rw [Nat.add_zero, Icc_self, sum_singleton, div_self (by positivity), Real.sqrt_one, one_mul,
      Depth.tsum]
  | i + 1, w, h => by
    rw [← insert_Icc_add_one_left_eq_Icc (show w ≤ w + (i + 1) by omega),
      sum_insert (by simp), div_self (by positivity), Real.sqrt_one, one_mul, Depth.tsum,
      tsum_eq_sum hl i (w + 1) (by omega), mul_sum, show w + 1 + i = w + (i + 1) by omega]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← Real.sqrt_mul (Dd_pos _ _).le, z_eq_D_mul hl (show w ≤ kk l by omega),
      mul_div_assoc]

/-- **Lemma 5.3 (accumulation of the fifth-order errors).** For `d = 2^l` with `l ≥ 4095`:

* `36 ≤ u_0 < 108`;
* for `0 ≤ j ≤ k` the number of colours `s_j` divides `D_j` and `5 r_j a_j ≤ 1/2`;
* `1.9 ≤ u_{j+1} / u_j ≤ 2.09` for `0 ≤ j < k`, Eq. (130);
* `∑_{j=w}^{k} √(z_w / z_j) t_j ≤ 2 t_w ≤ 1/8` for `0 ≤ w ≤ k`, Eq. (131). -/
theorem accumulation (hl : 4095 ≤ l) :
    (36 ≤ uu l 0 ∧ uu l 0 < 108) ∧
    (∀ j ≤ kk l, 2 ^ ff (uu l j) ∣ 2 ^ uu l j ∧
      5 * (rr (uu l) j : ℝ) * aa (uu l) j ≤ 1 / 2) ∧
    (∀ j < kk l, (1.9 : ℝ) ≤ (uu l (j + 1) : ℝ) / uu l j ∧
      (uu l (j + 1) : ℝ) / uu l j ≤ 2.09) ∧
    ∀ w ≤ kk l,
      ∑ j ∈ Icc w (kk l), Real.sqrt ((2 : ℝ) ^ zexp l w / 2 ^ zexp l j) * tt (uu l) j ≤
          2 * tt (uu l) w ∧
        2 * tt (uu l) w ≤ 1 / 8 := by
  have h := ratios hl
  refine ⟨⟨h.lo_zero, h.hi_zero⟩, fun j hj => ⟨pow_dvd_pow 2 (ff_le (h.le j hj)), rr_aa_le h hj⟩,
    fun j hj => ?_, fun w hw => ⟨?_, tt_le h hw⟩⟩
  · have h0 : (0 : ℝ) < uu l j := by
      exact_mod_cast (show 0 < uu l j by have := h.le j hj.le; omega)
    have h1 : (19 : ℝ) * uu l j ≤ 10 * uu l (j + 1) := by exact_mod_cast h.lo j hj
    have h2 : (100 : ℝ) * uu l (j + 1) ≤ 209 * uu l j := by exact_mod_cast h.hi j hj
    rw [le_div_iff₀ h0, div_le_iff₀ h0]
    constructor <;> linarith
  · have h1 := tsum_le h (kk l - w) w (by omega)
    rwa [tsum_eq_sum hl _ _ (by omega), Nat.add_sub_cancel' hw] at h1

end Graded.Paper.ErrorAccumulation
