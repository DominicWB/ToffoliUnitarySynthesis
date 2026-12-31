import GradedSynthesis.Level.WGeom

/-!
# The total phase width consumed by all calls (Eqs. (208) and (212)–(214))

With `E_0 = 1`, `E_{j+1} = 3 s_j E_j` (`EE`), the calls at depth `j ≤ k` consume `E_{j+1}` phase
occurrences of width `w_j` (two per call at depth `k`, one lookup to load and one to erase the
leaf string). The manuscript bounds these by the work scale `B_j = E_j z_j √s_j` (the `𝒲_j` of
Eqs. (212)–(213)).

* `yy l j = B_j² = E_j² s_j z_j²`; `yy_succ`: `B_{j+1}² D_j² = 9 s_j s_{j+1} B_j²`.
* `yy_succ_le`: `B_{j+1}² ≤ 9 · 2^{18} B_j²` (from `Depth.gap`), and `four_yy_succ_le`:
  `4 B_{j+1}² ≤ B_j²` once `u_j ≥ 1708` (`Depth.work_tail_int`), which holds for `j ≥ 7`
  (`uu_ge_of_seven`).
* `EE_ww_sq_le`: `(E_{j+1} w_j)² ≤ 3 C_W1 B_j²` by the bit estimate `PP_le`.
* `sum_EE_ww_le`: **Eq. (208)**, `Σ_{j ≤ k} E_{j+1} w_j ≤ C_W2 d` with
  `C_W2 = ⌈6 C_W1 · 3072^7 · 2^{39}⌉`; `sum_occ_le`: the same for all `3 H_j E_j` occurrences of
  width `w_j` (`≤ 2 C_W2 d`); `sum_ww_le`: `Σ_{j ≤ k} w_j ≤ C_W2 d`.
-/

namespace Graded.Level.Pub

open Finset Depth

variable {l : ℕ}

/-- `B_j² = E_j² s_j z_j²`, the square of the work scale `B_j = E_j z_j √s_j` (Eq. (213)). -/
def yy (l j : ℕ) : ℕ := EE l j ^ 2 * 2 ^ fc l j * (2 ^ zexp l j) ^ 2

/-- `B_{j+1}² D_j² = 9 s_j s_{j+1} B_j²` for `j < k`. -/
lemma yy_succ (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) :
    yy l (j + 1) * 2 ^ (2 * uu l j) = 9 * 2 ^ (fc l j + fc l (j + 1)) * yy l j := by
  unfold yy
  have e : (2 : ℕ) ^ (2 * uu l j) = 2 ^ uu l j * 2 ^ uu l j := by rw [← pow_add, two_mul]
  rw [EE_succ, zexp_succ hl hj.le, e, pow_add 2 (uu l j), pow_add 2 (fc l j)]
  ring

/-- `B_{j+1}² ≤ 9 · 2^{18} B_j²`: `f_j + f_{j+1} ≤ 2 u_j + 18`. -/
lemma yy_succ_le (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) :
    yy l (j + 1) ≤ 9 * 2 ^ 18 * yy l j := by
  have hg := gap ((ratios hl).hi j hj)
  have h1 : fc l j + fc l (j + 1) ≤ 18 + 2 * uu l j := by unfold fc; omega
  have h2 := yy_succ hl hj
  have h3 : 2 ^ (fc l j + fc l (j + 1)) ≤ 2 ^ 18 * 2 ^ (2 * uu l j) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) h1
  have h4 : yy l (j + 1) * 2 ^ (2 * uu l j) ≤ (9 * 2 ^ 18 * yy l j) * 2 ^ (2 * uu l j) := by
    rw [h2]
    calc 9 * 2 ^ (fc l j + fc l (j + 1)) * yy l j ≤ 9 * (2 ^ 18 * 2 ^ (2 * uu l j)) * yy l j := by
          gcongr
      _ = (9 * 2 ^ 18 * yy l j) * 2 ^ (2 * uu l j) := by ring
  exact Nat.le_of_mul_le_mul_right h4 (by positivity)

/-- `4 B_{j+1}² ≤ B_j²` once `u_j ≥ 1708` (Eq. (214)). -/
lemma four_yy_succ_le (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) (hu : 1708 ≤ uu l j) :
    4 * yy l (j + 1) ≤ yy l j := by
  have h1 := work_tail_int hu ((ratios hl).hi j hj)
  have h2 := yy_succ hl hj
  have h4 : 4 * yy l (j + 1) * 2 ^ (2 * uu l j) ≤ yy l j * 2 ^ (2 * uu l j) := by
    calc 4 * yy l (j + 1) * 2 ^ (2 * uu l j) = 4 * (yy l (j + 1) * 2 ^ (2 * uu l j)) := by ring
      _ = 36 * 2 ^ (ff (uu l j) + ff (uu l (j + 1))) * yy l j := by rw [h2]; unfold fc; ring
      _ ≤ 2 ^ (2 * uu l j) * yy l j := Nat.mul_le_mul_right _ h1
      _ = yy l j * 2 ^ (2 * uu l j) := by ring
  exact Nat.le_of_mul_le_mul_right h4 (by positivity)

/-- `u_j ≥ 1708` for `7 ≤ j ≤ k`, since `u_j ≥ 36 (1.9)^j`. -/
lemma uu_ge_of_seven (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) (h7 : 7 ≤ j) : 1708 ≤ uu l j := by
  have h := (ratios hl).geom j hj
  have key : ∀ i, 7 ≤ i → 1708 * 10 ^ i ≤ 36 * 19 ^ i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => norm_num
    | succ i _ ih => rw [pow_succ, pow_succ]; omega
  have h2 : 1708 * 10 ^ j ≤ uu l j * 10 ^ j := (key j h7).trans h
  exact Nat.le_of_mul_le_mul_right h2 (by positivity)

/-- `(E_{j+1} w_j)² ≤ 3 C_W1 B_j²` for `j ≤ k`. -/
lemma EE_ww_sq_le (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) :
    (EE l (j + 1) * ww l j) ^ 2 ≤ 3 * CW1 * yy l j := by
  have h := three_s_w_sq_le hl hj
  unfold yy
  calc (EE l (j + 1) * ww l j) ^ 2 = 3 * 2 ^ fc l j * EE l j ^ 2 * (3 * 2 ^ fc l j * ww l j ^ 2) := by
        rw [EE_succ]; ring
    _ ≤ 3 * 2 ^ fc l j * EE l j ^ 2 * (CW1 * (2 ^ zexp l j) ^ 2) := Nat.mul_le_mul_left _ h
    _ = 3 * CW1 * (EE l j ^ 2 * 2 ^ fc l j * (2 ^ zexp l j) ^ 2) := by ring

/-- The constant of the width sum: `C_W2 = ⌈6 C_W1 · 3072^7 · 2^{39}⌉`. -/
noncomputable def CW2 : ℕ := ⌈(3 * (CW1 : ℝ)) * (2 * (2 * 1536) ^ 7 * 2 ^ 39)⌉₊

/-- **Eq. (208)**: the phase widths consumed by all calls, `Σ_{j ≤ k} E_{j+1} w_j ≤ C_W2 d`. -/
theorem sum_EE_ww_le (hl : 4095 ≤ l) :
    ∑ j ∈ range (kk l + 1), EE l (j + 1) * ww l j ≤ CW2 * 2 ^ l := by
  set x : ℕ → ℝ := fun j => Real.sqrt (yy l j) with hx
  have hx0 : ∀ j, 0 ≤ x j := fun j => Real.sqrt_nonneg _
  -- the ratios of the work scales
  have h1 : ∀ j < kk l, x (j + 1) ≤ 1536 * x j := by
    intro j hj
    have h := yy_succ_le hl hj
    have hr : (yy l (j + 1) : ℝ) ≤ (1536 : ℝ) ^ 2 * yy l j := by
      have : ((yy l (j + 1) : ℕ) : ℝ) ≤ ((9 * 2 ^ 18 * yy l j : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this
      linarith
    simp only [hx]
    calc Real.sqrt (yy l (j + 1)) ≤ Real.sqrt ((1536 : ℝ) ^ 2 * yy l j) := Real.sqrt_le_sqrt hr
      _ = 1536 * Real.sqrt (yy l j) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h2 : ∀ j < kk l, 7 ≤ j → x (j + 1) ≤ x j / 2 := by
    intro j hj h7
    have h := four_yy_succ_le hl hj (uu_ge_of_seven hl hj.le h7)
    have hr : (2 : ℝ) ^ 2 * yy l (j + 1) ≤ yy l j := by
      have : ((4 * yy l (j + 1) : ℕ) : ℝ) ≤ ((yy l j : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this
      linarith
    simp only [hx]
    have := Real.sqrt_le_sqrt hr
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at this
    linarith
  have hsum := geom_tail_sum (by norm_num) hx0 h1 h2
  -- the first scale: `B_0 = √s_0 d ≤ 2^{39} d`
  have hB0 : x 0 ≤ 2 ^ 39 * 2 ^ l := by
    have hf := fc_zero_le hl
    have hy : (yy l 0 : ℝ) ≤ ((2 : ℝ) ^ 39 * 2 ^ l) ^ 2 := by
      have : yy l 0 ≤ (2 ^ 39 * 2 ^ l) ^ 2 := by
        unfold yy
        rw [EE_zero, zexp_zero]
        have : 2 ^ fc l 0 ≤ 2 ^ 78 := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 1 ^ 2 * 2 ^ fc l 0 * (2 ^ l) ^ 2 ≤ 2 ^ 78 * (2 ^ l) ^ 2 := by
              rw [one_pow, one_mul]; exact Nat.mul_le_mul_right _ this
          _ = (2 ^ 39 * 2 ^ l) ^ 2 := by ring
      exact_mod_cast this
    simp only [hx]
    calc Real.sqrt (yy l 0) ≤ Real.sqrt (((2 : ℝ) ^ 39 * 2 ^ l) ^ 2) := Real.sqrt_le_sqrt hy
      _ = 2 ^ 39 * 2 ^ l := Real.sqrt_sq (by positivity)
  -- each consumed width is at most `√(3 C_W1) B_j`
  have hc : (1 : ℝ) ≤ 3 * CW1 := by
    have := one_le_CW1
    have : (1 : ℝ) ≤ CW1 := by exact_mod_cast this
    linarith
  have hterm : ∀ j ≤ kk l, ((EE l (j + 1) * ww l j : ℕ) : ℝ) ≤ (3 * CW1) * x j := by
    intro j hj
    have h := EE_ww_sq_le hl hj
    have hr : (((EE l (j + 1) * ww l j : ℕ) : ℝ)) ^ 2 ≤ (3 * CW1 : ℝ) * yy l j := by
      exact_mod_cast h
    have h3 : ((EE l (j + 1) * ww l j : ℕ) : ℝ) ≤ Real.sqrt (3 * CW1) * x j := by
      simp only [hx]
      rw [← Real.sqrt_mul (by positivity)]
      calc ((EE l (j + 1) * ww l j : ℕ) : ℝ) = Real.sqrt ((((EE l (j + 1) * ww l j : ℕ) : ℝ)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (3 * CW1 * yy l j) := Real.sqrt_le_sqrt hr
    have h4 : Real.sqrt (3 * CW1) ≤ 3 * CW1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    calc ((EE l (j + 1) * ww l j : ℕ) : ℝ) ≤ Real.sqrt (3 * CW1) * x j := h3
      _ ≤ (3 * CW1) * x j := mul_le_mul_of_nonneg_right h4 (hx0 j)
  have hreal : (((∑ j ∈ range (kk l + 1), EE l (j + 1) * ww l j : ℕ)) : ℝ) ≤
      ((CW2 * 2 ^ l : ℕ) : ℝ) := by
    push_cast
    calc ∑ j ∈ range (kk l + 1), ((EE l (j + 1) : ℝ) * ww l j)
        ≤ ∑ j ∈ range (kk l + 1), (3 * CW1) * x j := by
          apply sum_le_sum
          intro j hj
          have := hterm j (by have := mem_range.1 hj; omega)
          push_cast at this
          exact this
      _ = (3 * CW1) * ∑ j ∈ range (kk l + 1), x j := by rw [mul_sum]
      _ ≤ (3 * CW1) * (2 * (2 * 1536) ^ 7 * x 0) := by gcongr
      _ ≤ (3 * CW1) * (2 * (2 * 1536) ^ 7 * (2 ^ 39 * 2 ^ l)) := by gcongr
      _ = ((3 * (CW1 : ℝ)) * (2 * (2 * 1536) ^ 7 * 2 ^ 39)) * 2 ^ l := by ring
      _ ≤ (CW2 : ℝ) * 2 ^ l := by
          gcongr
          exact Nat.le_ceil _
  exact_mod_cast hreal

/-- `Σ_{j ≤ k} w_j ≤ C_W2 d`. -/
theorem sum_ww_le (hl : 4095 ≤ l) : ∑ j ∈ range (kk l + 1), ww l j ≤ CW2 * 2 ^ l := by
  calc ∑ j ∈ range (kk l + 1), ww l j ≤ ∑ j ∈ range (kk l + 1), EE l (j + 1) * ww l j :=
        sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (EE_pos l (j + 1))
    _ ≤ CW2 * 2 ^ l := sum_EE_ww_le hl

/-- **All phase occurrences**: the `3 H_j E_j` occurrences of width `w_j` at the depths `j ≤ k`
have total width at most `2 C_W2 d`. -/
theorem sum_occ_le (hl : 4095 ≤ l) :
    ∑ j ∈ range (kk l + 1), 3 * HH l j * EE l j * ww l j ≤ 2 * CW2 * 2 ^ l := by
  calc ∑ j ∈ range (kk l + 1), 3 * HH l j * EE l j * ww l j
      ≤ ∑ j ∈ range (kk l + 1), 2 * (EE l (j + 1) * ww l j) := by
        apply sum_le_sum
        intro j _
        have := HH_le l j
        rw [EE_succ]
        calc 3 * HH l j * EE l j * ww l j ≤ 3 * (2 * 2 ^ fc l j) * EE l j * ww l j := by gcongr
          _ = 2 * (3 * 2 ^ fc l j * EE l j * ww l j) := by ring
    _ = 2 * ∑ j ∈ range (kk l + 1), EE l (j + 1) * ww l j := by rw [mul_sum]
    _ ≤ 2 * (CW2 * 2 ^ l) := Nat.mul_le_mul_left _ (sum_EE_ww_le hl)
    _ = 2 * CW2 * 2 ^ l := by ring

end Graded.Level.Pub
