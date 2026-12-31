import GradedSynthesis.Prob.Net
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Nets with the sharper constant, and the numbers of Eq. (B14)

* `DAux.opNorm_le_of_net_sharp`: with a covering radius `1/8` and net points in the unit ball,
  `|⟨v, T z⟩| ≤ τ` on the net gives `‖T‖ ≤ 4τ/3` (the proof of `DAux.opNorm_le_of_net` reaches
  `‖T‖ ≤ τ + ‖T‖/4`). `DAux.opNorm_le_of_netSet_sharp` is the matrix form.
* `net_union_le`: `4 · 9^{4z} e^{−16z} ≤ e^{−z}` for `z ≥ 1` (Eq. (B14)), and
  `net_union_netSet_le`: `4 · 2^{40z} e^{−36z} ≤ 4 · 9^{4z} e^{−16z}`, so the union bound over the
  net `DAux.netSet` (at most `2^{20z}` points) with tests of exponent `36z` is also at most
  `e^{−z}`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace DAux

/-- **Norm from a net, with the sharp constant** `4/3`. -/
lemma opNorm_le_of_net_sharp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (N : Set E) (hcov : ∀ u : E, ‖u‖ = 1 → ∃ v ∈ N, ‖u - v‖ ≤ 1 / 8)
    (hN : ∀ v ∈ N, ‖v‖ ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ v ∈ N, ∀ z ∈ N, ‖inner ℂ v (T z)‖ ≤ τ) : ‖T‖ ≤ 4 / 3 * τ := by
  have key : ∀ x : E, ‖x‖ = 1 → ‖T x‖ ≤ τ + ‖T‖ / 4 := by
    intro x hx
    rcases eq_or_ne (T x) 0 with h0 | h0
    · rw [h0, norm_zero]; positivity
    have hy : 0 < ‖T x‖ := norm_pos_iff.2 h0
    set u : E := ((‖T x‖⁻¹ : ℝ) : ℂ) • T x with hudef
    have hu : ‖u‖ = 1 := by
      rw [hudef, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hy.ne']
    obtain ⟨v, hvN, hv⟩ := hcov u hu
    obtain ⟨z, hzN, hz⟩ := hcov x hx
    have e1 : ‖T x‖ = ‖inner ℂ u (T x)‖ := by
      rw [hudef, inner_smul_left, inner_self_eq_norm_sq_to_K]
      simp only [Complex.conj_ofReal, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_norm, RCLike.norm_ofReal]
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hy.ne', one_mul]
    have e2 : inner ℂ u (T x) = inner ℂ v (T z) + inner ℂ (u - v) (T x) +
        inner ℂ v (T (x - z)) := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    have b1 : ‖inner ℂ (u - v) (T x)‖ ≤ ‖T‖ / 8 := by
      calc ‖inner ℂ (u - v) (T x)‖ ≤ ‖u - v‖ * ‖T x‖ := norm_inner_le_norm _ _
        _ ≤ (1 / 8) * (‖T‖ * ‖x‖) := by
            gcongr
            exact T.le_opNorm x
        _ = ‖T‖ / 8 := by rw [hx]; ring
    have b2 : ‖inner ℂ v (T (x - z))‖ ≤ ‖T‖ / 8 := by
      calc ‖inner ℂ v (T (x - z))‖ ≤ ‖v‖ * ‖T (x - z)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖T‖ * ‖x - z‖) := by
            gcongr
            · exact hN v hvN
            · exact T.le_opNorm _
        _ ≤ 1 * (‖T‖ * (1 / 8)) := by gcongr
        _ = ‖T‖ / 8 := by ring
    calc ‖T x‖ = ‖inner ℂ u (T x)‖ := e1
      _ ≤ ‖inner ℂ v (T z)‖ + ‖inner ℂ (u - v) (T x)‖ + ‖inner ℂ v (T (x - z))‖ := by
          rw [e2]; exact norm_add₃_le
      _ ≤ τ + ‖T‖ / 8 + ‖T‖ / 8 := by
          gcongr
          exact h v hvN z hzN
      _ = τ + ‖T‖ / 4 := by ring
  have h2 : ‖T‖ ≤ τ + ‖T‖ / 4 :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) key
  linarith [norm_nonneg T]

/-- **Norm of a matrix from the net, with the sharp constant**:
`‖R‖ ≤ (4/3) max_{t₁,t₂ ∈ netSet} |⟨v_{t₁}, R v_{t₂}⟩|`. -/
lemma opNorm_le_of_netSet_sharp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : 0 < Fintype.card ι) (R : Matrix ι ι ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ t₁ ∈ netSet ι, ∀ t₂ ∈ netSet ι,
      ‖(R *ᵥ netVec ι t₂) ⬝ᵥ star (netVec ι t₁)‖ ≤ τ) : ‖R‖ ≤ 4 / 3 * τ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine opNorm_le_of_net_sharp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) R)
    {v | ∃ t ∈ netSet ι, v = WithLp.toLp 2 (netVec ι t)} ?_ ?_ hτ ?_
  · intro u hu
    obtain ⟨t, ht, hc⟩ := netSet_cover_euclid ι hd u hu.le
    exact ⟨_, ⟨t, ht, rfl⟩, hc⟩
  · rintro v ⟨t, ht, rfl⟩
    exact norm_netVec_le ι t ht
  · rintro v ⟨t₁, ht₁, rfl⟩ z ⟨t₂, ht₂, rfl⟩
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
    exact h t₁ ht₁ t₂ ht₂

end DAux

/-! ### The numbers of Eq. (B14) -/

lemma exp_ge_eight_thirds : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have := Real.exp_one_gt_d9
  norm_num at this ⊢
  linarith

/-- **Eq. (B14)**: `4 · 9^{4z} e^{−16z} ≤ e^{−z}` for `z ≥ 1`. -/
theorem net_union_le {z : ℕ} (hz : 1 ≤ z) :
    4 * (9 : ℝ) ^ (4 * z) * Real.exp (-(16 * z)) ≤ Real.exp (-z) := by
  have he := exp_ge_eight_thirds
  have h15 : (26244 : ℝ) ≤ Real.exp 15 := by
    have : (8 / 3 : ℝ) ^ 15 ≤ Real.exp 1 ^ 15 := pow_le_pow_left₀ (by norm_num) he 15
    rw [← Real.exp_nat_mul] at this
    norm_num at this ⊢
    linarith
  have h1 : 4 * (9 : ℝ) ^ (4 * z) ≤ (26244 : ℝ) ^ z := by
    rw [pow_mul]
    have : (4 : ℝ) ≤ 4 ^ z := by
      calc (4 : ℝ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ z := pow_le_pow_right₀ (by norm_num) hz
    calc 4 * ((9 : ℝ) ^ 4) ^ z ≤ 4 ^ z * (9 ^ 4) ^ z := by gcongr
      _ = (26244 : ℝ) ^ z := by rw [← mul_pow]; norm_num
  have h2 : (26244 : ℝ) ^ z ≤ Real.exp (15 * z) := by
    calc (26244 : ℝ) ^ z ≤ Real.exp 15 ^ z := pow_le_pow_left₀ (by norm_num) h15 z
      _ = Real.exp (z * 15) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (15 * z) := by rw [mul_comm]
  have e : Real.exp (-(z : ℝ)) = Real.exp (15 * z) * Real.exp (-(16 * z)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le

/-- A net of at most `2^{20z}` points with tests of exponent `36z` gives no more than the bound of
Eq. (B14): `4 · 2^{40z} e^{−36z} ≤ 4 · 9^{4z} e^{−16z}`, since `2^{40} < 9^4 e^{20}`. -/
theorem net_union_netSet_le (z : ℕ) :
    4 * (2 : ℝ) ^ (40 * z) * Real.exp (-(36 * z)) ≤
      4 * (9 : ℝ) ^ (4 * z) * Real.exp (-(16 * z)) := by
  have he := exp_ge_eight_thirds
  have h20 : (2 : ℝ) ^ 40 ≤ 9 ^ 4 * Real.exp 20 := by
    have : (8 / 3 : ℝ) ^ 20 ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) he 20
    rw [← Real.exp_nat_mul] at this
    norm_num at this ⊢
    linarith
  have h1 : (2 : ℝ) ^ (40 * z) ≤ (9 : ℝ) ^ (4 * z) * Real.exp (20 * z) := by
    rw [pow_mul, pow_mul, show (20 : ℝ) * z = z * 20 by ring, Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) h20 z
  have e : Real.exp (-(16 * (z : ℝ))) = Real.exp (20 * z) * Real.exp (-(36 * z)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have h3 := Real.exp_pos (-(36 * (z : ℝ)))
  nlinarith

end Graded
