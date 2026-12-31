import GradedSynthesis.Algo.Bounds

/-!
# Polynomial bounds (Section 8)

The public sizes of the layout are polynomial in `d = 2^l`: the dimensions, the splitting ratios,
the number of nodes and leaves, the seeds, the colour bits and the grid exponent
(`dim_le`, `R_le`, `nodes_le_aux`, `leaves_le_aux`, `gridExp_le`, `sum_cb_le`, ...). The size
recursions of Eq. (247) multiply by at most `8 s_j` per level, and `∏_j 8 s_j ≤ d²`
(`eB_le`, `U_le`): the bit lengths are polynomial in `d`. All charges are then bounded by powers
of `Z = d⁵ (p + |M| + 2)` (`Pb`), and `d ≤ 2^{4095} N`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Round Sec5 Depth Prog Precision Upper

/-! ### The public sizes of the layout -/

section Sched

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

lemma pow5_le : (l + 1) ^ 5 ≤ 2 ^ l :=
  (pow_five_le l).trans (Nat.pow_le_pow_right (by norm_num) (by have := bexp_lt hl; omega))

lemma lt_D : l + 1 < 2 ^ l := by
  have := pow5_le hl
  have h1 : l + 1 < (l + 1) ^ 5 := by
    calc l + 1 = (l + 1) ^ 1 := (pow_one _).symm
      _ < (l + 1) ^ 5 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  omega

lemma dim_le {h : ℕ} (hh : h ≤ kk l + 1) : (shp l).dim h ≤ 2 ^ l := by
  rw [dim_shp hl h hh]
  exact Nat.pow_le_pow_right (by norm_num) (zexp_le l _ hl)

lemma card_Ix_le {h : ℕ} (hh : h ≤ kk l + 1) : Fintype.card (Ix (shp l) h) ≤ 2 ^ l := by
  rw [card_Ix]; exact dim_le hl hh

lemma uu_le {j : ℕ} (hj : j ≤ kk l) : uu l j ≤ l := by
  have := sum_uu hl
  have h1 : uu l j ≤ ∑ i ∈ Finset.range (kk l + 1), uu l i :=
    Finset.single_le_sum (f := fun i => uu l i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  omega

lemma R_le (h : ℕ) : (shp l).R h ≤ 2 ^ l := by
  show 2 ^ uu l (kk l - h) ≤ 2 ^ l
  exact Nat.pow_le_pow_right (by norm_num) (uu_le hl (Nat.sub_le _ _))

lemma cb_le (h : ℕ) : cbS l h ≤ l := (ff_le_uu hl h).trans (uu_le hl (Nat.sub_le _ _))

lemma jcL_le (h : ℕ) : jcL l h ≤ l := by
  unfold jcL; have := uu_le hl (Nat.sub_le (kk l) h); omega

lemma sumF_le_sumU {j : ℕ} (hj : j ≤ kk l + 1) : sumF l j ≤ sumU l j := by
  unfold sumF sumU
  refine Finset.sum_le_sum fun i hi => ff_le ((ratios hl).le i ?_)
  have := Finset.mem_range.1 hi; omega

lemma sumU_le {j : ℕ} (hj : j ≤ kk l + 1) : sumU l j ≤ l := by
  have := sum_uu_range hl j hj
  unfold sumU; omega

lemma sum_cb_le : ∑ h ∈ Finset.range (kk l + 1), cbS l h ≤ l := by
  have e : ∑ h ∈ Finset.range (kk l + 1), cbS l h = sumF l (kk l + 1) := by
    unfold cbS sumF
    rw [← Finset.sum_range_reflect (fun j => ff (uu l j)) (kk l + 1)]
    refine Finset.sum_congr rfl fun h hh => ?_
    have := Finset.mem_range.1 hh
    congr 2
  rw [e]
  exact (sumF_le_sumU hl le_rfl).trans (sumU_le hl le_rfl)

lemma pow_kk_le : 8 ^ (kk l + 1) ≤ 2 ^ l := by
  have h1 := two_pow_kk_le l
  have h3 : (2 ^ kk l) ^ 3 = 8 ^ kk l := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : 8 ^ (kk l + 1) = 8 * (2 ^ kk l) ^ 3 := by rw [h3, pow_succ, mul_comm]
  rw [h2]
  calc 8 * (2 ^ kk l) ^ 3 ≤ 8 * (l + 1) ^ 3 := by gcongr
    _ ≤ (l + 1) ^ 2 * (l + 1) ^ 3 := by gcongr; nlinarith
    _ = (l + 1) ^ 5 := by ring
    _ ≤ 2 ^ l := pow5_le hl

lemma kk_le : kk l + 1 ≤ l := by
  have h1 := two_pow_kk_le l
  have h2 : kk l < 2 ^ kk l := Nat.lt_two_pow_self
  rcases Nat.lt_or_ge (kk l + 1) (l + 1) with h | h
  · omega
  · exfalso
    have e : kk l = l := by omega
    rw [e] at h1
    have := lt_D hl
    omega

lemma clog_dim_le {h : ℕ} (hh : h ≤ kk l + 1) : Nat.clog 2 ((shp l).dim h) ≤ l := by
  rw [dim_shp hl h hh, Nat.clog_pow 2 _ (by norm_num)]
  exact zexp_le l _ hl

lemma clog_two_dim_le {h : ℕ} (hh : h ≤ kk l + 1) : Nat.clog 2 (2 * (shp l).dim h) ≤ l + 1 := by
  rw [dim_shp hl h hh, ← pow_succ', Nat.clog_pow 2 _ (by norm_num)]
  have := zexp_le l (kk l + 1 - h) hl; omega

omit hl in
lemma nodes_le_aux : ∀ h, nodes l h ≤ h * ((shp l).dim h) ^ 2
  | 0 => by simp [nodes]
  | h + 1 => by
    have ih := nodes_le_aux h
    have hd : 1 ≤ (shp l).dim (h + 1) := dim_pos _ _
    show 1 + (shp l).R h * (shp l).R h * nodes l h ≤ (h + 1) * ((shp l).R h * (shp l).dim h) ^ 2
    calc 1 + (shp l).R h * (shp l).R h * nodes l h
        ≤ 1 + (shp l).R h * (shp l).R h * (h * ((shp l).dim h) ^ 2) := by gcongr
      _ = 1 + h * ((shp l).R h * (shp l).dim h) ^ 2 := by ring
      _ ≤ ((shp l).R h * (shp l).dim h) ^ 2 + h * ((shp l).R h * (shp l).dim h) ^ 2 := by
          gcongr
          have : 1 ≤ (shp l).R h * (shp l).dim h := hd
          nlinarith
      _ = (h + 1) * ((shp l).R h * (shp l).dim h) ^ 2 := by ring

omit hl in
lemma leaves_le_aux : ∀ h, leaves l h ≤ ((shp l).dim h) ^ 2
  | 0 => by
    have : 1 ≤ (shp l).dim 0 := dim_pos _ _
    show 1 ≤ _; nlinarith
  | h + 1 => by
    have ih := leaves_le_aux h
    show (shp l).R h * (shp l).R h * leaves l h ≤ ((shp l).R h * (shp l).dim h) ^ 2
    calc (shp l).R h * (shp l).R h * leaves l h ≤ (shp l).R h * (shp l).R h * ((shp l).dim h) ^ 2 := by
          gcongr
      _ = ((shp l).R h * (shp l).dim h) ^ 2 := by ring

lemma cardLQ_le : Fintype.card (Sec5.LQ (shp l)) ≤ 2 * (2 ^ l) ^ 2 := by
  have h0 := dim_le hl (Nat.zero_le (kk l + 1))
  have : Fintype.card (Sec5.LQ (shp l)) = (shp l).dim 0 * (shp l).dim 0 * 2 := by
    simp only [Sec5.LQ, Fintype.card_prod, Fintype.card_bool]
    rw [card_Ix]; ring
  rw [this]
  calc (shp l).dim 0 * (shp l).dim 0 * 2 ≤ 2 ^ l * 2 ^ l * 2 := by gcongr
    _ = 2 * (2 ^ l) ^ 2 := by ring

lemma r_le {h : ℕ} (hh : h < kk l + 1) : (walshFam l).r h ≤ 2 ^ l := by
  have h1 : (walshFam l).r h ≤ 68 * (l + 1) ^ 3 := by
    rw [walshFam_eq hl]; exact walshFamily_r_le hl hh
  refine h1.trans ?_
  calc 68 * (l + 1) ^ 3 ≤ (l + 1) ^ 2 * (l + 1) ^ 3 := by gcongr; nlinarith
    _ = (l + 1) ^ 5 := by ring
    _ ≤ 2 ^ l := pow5_le hl

omit hl in
/-- The Frobenius envelope at the leaves is at least `2^{−10 − Σ f}`. -/
lemma lam_lower : ∀ j, j ≤ kk l + 1 → (1 / 2 : ℝ) ^ (10 + sumF l j) ≤ Depth.lam (uu l) j
  | 0, _ => by simp [sumF, Depth.lam]
  | j + 1, hj => by
    have ih := lam_lower j (by omega)
    have hsg : Depth.sg (uu l) j ≤ 2 ^ ff (uu l j) := by
      unfold Depth.sg Depth.ss Depth.Dd
      have h1 : (1 : ℝ) ≤ Real.sqrt (2 ^ uu l j) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))
      exact div_le_self (by positivity) h1
    have hsg0 := Depth.sg_pos (uu l) j
    have e : sumF l (j + 1) = sumF l j + ff (uu l j) := by
      unfold sumF; rw [Finset.sum_range_succ]
    show (1 / 2 : ℝ) ^ (10 + sumF l (j + 1)) ≤ 4 / Depth.sg (uu l) j * Depth.lam (uu l) j
    rw [e, show 10 + (sumF l j + ff (uu l j)) = (10 + sumF l j) + ff (uu l j) by ring, pow_add]
    have h4 : (1 / 2 : ℝ) ^ ff (uu l j) ≤ 4 / Depth.sg (uu l) j := by
      rw [le_div_iff₀ hsg0]
      calc (1 / 2 : ℝ) ^ ff (uu l j) * Depth.sg (uu l) j
          ≤ (1 / 2) ^ ff (uu l j) * 2 ^ ff (uu l j) := by gcongr
        _ = 1 := by rw [← mul_pow]; simp
        _ ≤ 4 := by norm_num
    calc (1 / 2 : ℝ) ^ (10 + sumF l j) * (1 / 2) ^ ff (uu l j)
        = (1 / 2) ^ ff (uu l j) * (1 / 2) ^ (10 + sumF l j) := by ring
      _ ≤ 4 / Depth.sg (uu l) j * Depth.lam (uu l) j := by
          gcongr

/-- **The grid exponent is at most `2l + 16`.** -/
lemma gridExp_le : gridExp l ≤ 2 * l + 16 := by
  have hg := (grid_spec l).1
  have hlam := lam_lower (l := l) (kk l + 1) le_rfl
  have hF := (sumF_le_sumU hl le_rfl).trans (sumU_le hl le_rfl)
  have hb : ((shp l).b : ℝ) ≤ 2 ^ l := by
    have := dim_le hl (Nat.zero_le (kk l + 1))
    exact_mod_cast this
  have hb1 : (1 : ℝ) ≤ (shp l).b := by exact_mod_cast (shp l).hb
  have h2l : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have hsb : Real.sqrt (shp l).b ≤ 2 ^ l := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hX : (1 / 2 : ℝ) ^ (16 + 2 * l) ≤ gridX l := by
    unfold gridX lamS
    rw [Nat.sub_zero]
    have h1 : (1 / 2 : ℝ) ^ (10 + l) ≤ Depth.lam (uu l) (kk l + 1) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hlam
    have hsp : 0 < Real.sqrt (shp l).b := Real.sqrt_pos.2 (by linarith)
    rw [le_div_iff₀ (by positivity)]
    calc (1 / 2 : ℝ) ^ (16 + 2 * l) * (64 * Real.sqrt (shp l).b)
        ≤ (1 / 2) ^ (16 + 2 * l) * (64 * 2 ^ l) := by gcongr
      _ = (1 / 2) ^ (10 + l) := by
          have e : (64 : ℝ) * 2 ^ l = 2 ^ (6 + l) := by rw [pow_add]; norm_num
          rw [e, show 16 + 2 * l = (10 + l) + (6 + l) by ring, pow_add, mul_assoc, ← mul_pow]
          norm_num
      _ ≤ Depth.lam (uu l) (kk l + 1) := h1
  have h2 : (1 / 2 : ℝ) ^ (17 + 2 * l) < (1 / 2 : ℝ) ^ gridExp l := by
    have e1 : (1 / 2 : ℝ) ^ (17 + 2 * l) = (1 / 2) ^ (16 + 2 * l) / 2 := by
      rw [show 17 + 2 * l = (16 + 2 * l) + 1 by ring, pow_succ]; ring
    have e2 : (2⁻¹ : ℝ) ^ gridExp l = (1 / 2) ^ gridExp l := by norm_num
    rw [e1]; rw [e2] at hg; linarith
  have := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).1 h2
  omega

end Sched

end Algo

end Graded
