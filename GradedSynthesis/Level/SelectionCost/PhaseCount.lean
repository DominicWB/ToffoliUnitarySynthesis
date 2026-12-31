import GradedSynthesis.Level.SelectionCost.ScheduledPacking

/-!
# The number of phase coefficients of one program (Lemma 7.3)

A program at depth `j ≤ k` uses `3 L_j` phase operations of width `w_j`, where `w_k` is the lookup
width of Section 7.1 and `w_j = R_j w_{j+1}` for `j < k`. This file bounds the number
`B_j = 3 L_j w_j²` of their binary coefficients by `O(z_j²)`:

* `last_level_bits`: `B_k = 6 s_k w_k² ≤ 252 z_k²` at the last subdivision;
* `per_entry`: `B_j/z_j² = (R_j²/Q_j²) (1 + 2/q_j) B_{j+1}/z_{j+1}²`, the change from one
  level to the next in the proof of Lemma 7.3;
* `sum_loss_le`, `sum_parity_le`: the sums of `D_j^{-γ'}` and of `2/q_j` over the depths are
  bounded independently of `d`, since `u_j ≥ 36 (1.9)^j`;
* `total_bits`: `B_j/z_j² ≤ exp (Σ_{j ≤ i < k} (C_* D_i^{-γ'} + 2/q_i)) B_k/z_k²`, the last
  display in the proof of Lemma 7.3;
* `phase_count_of_packing`: `B_j ≤ B z_j²` with one constant for every choice of the numbers of
  vertices `R_j` that satisfies the packing bound of Lemma 7.2;
* `phase_count`: Lemma 7.3 for the choices of Lemma 7.2.
-/

namespace Graded.Paper.PhaseCount

open Finset Depth Level Level.Pub

variable {l : ℕ}

/-! ### One level -/

/-- **The last subdivision**: `B_k = 6 s_k w_k² ≤ 252 z_k²`. -/
theorem last_level_bits (hl : 4095 ≤ l) :
    3 * (HH l (kk l) : ℝ) * (wk l : ℝ) ^ 2 = 6 * 2 ^ fc l (kk l) * (wk l : ℝ) ^ 2 ∧
    3 * (HH l (kk l) : ℝ) * (wk l : ℝ) ^ 2 ≤ 252 * ((2 : ℝ) ^ zexp l (kk l)) ^ 2 := by
  constructor
  · rw [HH_kk]
    push_cast
    ring
  · have h := PP_kk hl
    unfold PP at h
    rw [ww_kk] at h
    exact_mod_cast h

/-- **One level up**: with `w_j = R w_{j+1}`,
`B_j/z_j² = (R²/Q²) (1 + 2/q_j) B_{j+1}/z_{j+1}²`. The three calls for each colour replace the
three uses of each matrix one level below. -/
theorem per_entry (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) (R w w' : ℕ) (hw : w = R * w') :
    3 * (HH l j : ℝ) * (w : ℝ) ^ 2 / ((2 : ℝ) ^ zexp l j) ^ 2 =
      (R : ℝ) ^ 2 / ((2 : ℝ) ^ ge l j * hv l j) * (1 + 2 / qq l j) *
        (3 * (HH l (j + 1) : ℝ) * (w' : ℝ) ^ 2 / ((2 : ℝ) ^ zexp l (j + 1)) ^ 2) := by
  have hq : (0 : ℝ) < qq l j := by exact_mod_cast qq_pos l j
  have hH : (0 : ℝ) < HH l (j + 1) := by
    exact_mod_cast lt_of_lt_of_le (by positivity) (le_HH l (j + 1))
  have hc : (0 : ℝ) < 1 + 2 / (qq l j : ℝ) := by positivity
  have hD : ((2 : ℝ) ^ uu l j) ^ 2 = 2 ^ fc l j * 2 ^ ae l j := by
    rw [← pow_mul, ← pow_add, fc_add_ae hl hj.le, mul_comm]
  have hz : ((2 : ℝ) ^ zexp l j) ^ 2 =
      2 ^ fc l j * 2 ^ ae l j * ((2 : ℝ) ^ zexp l (j + 1)) ^ 2 := by
    rw [zexp_succ hl hj.le, pow_add, mul_pow, hD]
  rw [ScheduledPacking.blocks_eq hl hj, HH_of_lt hj, hz, hw]
  push_cast
  field_simp

/-! ### The overheads of all levels -/

/-- `u_j ≥ 36 (1.9)^j` for `j ≤ k` (Lemma 5.3). -/
theorem split_growth (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) :
    36 * (1.9 : ℝ) ^ j ≤ uu l j := by
  have h : (36 : ℝ) * 19 ^ j ≤ uu l j * 10 ^ j := by exact_mod_cast (ratios hl).geom j hj
  rw [show (1.9 : ℝ) = 19 / 10 by norm_num, div_pow, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  exact h

/-- `D_j^{-γ'} ≤ 2^{-36 γ' (1.9)^j}`. -/
theorem loss_le_double_exp (hl : 4095 ≤ l) {γ' : ℝ} (hγ : 0 < γ') {j : ℕ} (hj : j ≤ kk l) :
    ((2 : ℝ) ^ uu l j) ^ (-γ') ≤ (2 : ℝ) ^ (-(36 * γ' * (1.9 : ℝ) ^ j)) := by
  rw [← Real.rpow_natCast 2 (uu l j), ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have := mul_le_mul_of_nonneg_left (split_growth hl hj) hγ.le
  linarith

/-- The sum of the packing losses: `1/(1 - 2^{-γ'})`. -/
noncomputable def lossSum (γ' : ℝ) : ℝ := 1 / (1 - (2 : ℝ) ^ (-γ'))

theorem two_rpow_neg_lt_one {γ' : ℝ} (hγ : 0 < γ') : (2 : ℝ) ^ (-γ') < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem lossSum_pos {γ' : ℝ} (hγ : 0 < γ') : 0 < lossSum γ' := by
  have := two_rpow_neg_lt_one hγ
  unfold lossSum
  exact one_div_pos.2 (by linarith)

/-- **The packing losses are summable**:
`Σ_{j ≤ i < k} D_i^{-γ'} ≤ 1/(1 - 2^{-γ'})`, independently of `d`. -/
theorem sum_loss_le (hl : 4095 ≤ l) {γ' : ℝ} (hγ : 0 < γ') (j : ℕ) :
    ∑ i ∈ Ico j (kk l), ((2 : ℝ) ^ uu l i) ^ (-γ') ≤ lossSum γ' := by
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-γ') := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hterm : ∀ i ∈ Ico j (kk l), ((2 : ℝ) ^ uu l i) ^ (-γ') ≤ ((2 : ℝ) ^ (-γ')) ^ i := by
    intro i hi
    have hi' : i ≤ kk l := (mem_Ico.1 hi).2.le
    refine (loss_le_double_exp hl hγ hi').trans ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ')) i, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hb : 1 + (i : ℝ) * 0.9 ≤ (1.9 : ℝ) ^ i := by
      have := one_add_mul_le_pow (a := (0.9 : ℝ)) (by norm_num) i
      norm_num at this ⊢
      exact this
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h1 : (i : ℝ) ≤ 36 * (1.9 : ℝ) ^ i := by linarith
    have := mul_le_mul_of_nonneg_left h1 hγ.le
    linarith
  calc ∑ i ∈ Ico j (kk l), ((2 : ℝ) ^ uu l i) ^ (-γ')
      ≤ ∑ i ∈ Ico j (kk l), ((2 : ℝ) ^ (-γ')) ^ i := sum_le_sum hterm
    _ ≤ ((2 : ℝ) ^ (-γ')) ^ j / (1 - (2 : ℝ) ^ (-γ')) :=
        geom_sum_Ico_le_of_lt_one h0 (two_rpow_neg_lt_one hγ)
    _ ≤ lossSum γ' := by
        unfold lossSum
        have := two_rpow_neg_lt_one hγ
        exact div_le_div_of_nonneg_right (pow_le_one₀ h0 this.le) (by linarith)

/-- **The extra matrices for the row and column parities are summable**:
`Σ_{j ≤ i < k} 2/q_i ≤ 1/324`, since `q_i ≥ u_i²`. -/
theorem sum_parity_le (hl : 4095 ≤ l) (j : ℕ) :
    ∑ i ∈ Ico j (kk l), (2 : ℝ) / qq l i ≤ 1 / 324 := by
  have hsub : Ico j (kk l) ⊆ range (kk l) := fun i hi => mem_range.2 (mem_Ico.1 hi).2
  calc ∑ i ∈ Ico j (kk l), (2 : ℝ) / qq l i ≤ ∑ i ∈ range (kk l), (2 : ℝ) / qq l i :=
        sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity
    _ ≤ ∑ i ∈ range (kk l), (2 : ℝ) / (uu l i : ℝ) ^ 2 := by
        refine sum_le_sum fun i hi => ?_
        have hu : (0 : ℝ) < uu l i := by
          have := u_ge hl (mem_range.1 hi).le
          positivity
        have hq : (uu l i : ℝ) ^ 2 ≤ qq l i := by exact_mod_cast sq_le_qq l i
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hq
    _ ≤ 1 / 324 := sum_two_div_sq_le (ratios hl)

/-! ### All levels -/

/-- **All levels together**: if `R_j²/Q_j² ≤ 1 + C_* D_j^{-γ'}` and
`w_j = R_j w_{j+1}` for `j < k`, then
`B_j/z_j² ≤ exp (Σ_{j ≤ i < k} (C_* D_i^{-γ'} + 2/q_i)) B_k/z_k²` for every `j ≤ k`. -/
theorem total_bits (hl : 4095 ≤ l) {Cstar γ' : ℝ} (hC : 0 ≤ Cstar) {R w : ℕ → ℕ}
    (hR : ∀ j < kk l, (R j : ℝ) ^ 2 / ((2 : ℝ) ^ ge l j * hv l j) ≤
      1 + Cstar * ((2 : ℝ) ^ uu l j) ^ (-γ'))
    (hw : ∀ j < kk l, w j = R j * w (j + 1)) {j : ℕ} (hj : j ≤ kk l) :
    3 * (HH l j : ℝ) * (w j : ℝ) ^ 2 / ((2 : ℝ) ^ zexp l j) ^ 2 ≤
      Real.exp (∑ i ∈ Ico j (kk l), (Cstar * ((2 : ℝ) ^ uu l i) ^ (-γ') + 2 / qq l i)) *
        (3 * (HH l (kk l) : ℝ) * (w (kk l) : ℝ) ^ 2 / ((2 : ℝ) ^ zexp l (kk l)) ^ 2) := by
  induction hj using Nat.decreasingInduction with
  | self => simp
  | of_succ j hj ih =>
    have hj' : j < kk l := hj
    have hloss : 0 ≤ Cstar * ((2 : ℝ) ^ uu l j) ^ (-γ') :=
      mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
    have hq : (0 : ℝ) ≤ 2 / (qq l j : ℝ) := by positivity
    have h1 : (R j : ℝ) ^ 2 / ((2 : ℝ) ^ ge l j * hv l j) ≤
        Real.exp (Cstar * ((2 : ℝ) ^ uu l j) ^ (-γ')) := by
      have := Real.add_one_le_exp (Cstar * ((2 : ℝ) ^ uu l j) ^ (-γ'))
      linarith [hR j hj']
    have h2 : 1 + 2 / (qq l j : ℝ) ≤ Real.exp (2 / qq l j) := by
      have := Real.add_one_le_exp (2 / (qq l j : ℝ))
      linarith
    rw [per_entry hl hj' (R j) (w j) (w (j + 1)) (hw j hj'), sum_eq_sum_Ico_succ_bot hj',
      Real.exp_add, Real.exp_add, mul_assoc (Real.exp _ * Real.exp _)]
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le) ih (by positivity)
      (by positivity)

/-- The constant of the phase count: `252 exp (C_*/(1 - 2^{-γ'}) + 1/324)`. -/
noncomputable def phaseConst (Cstar γ' : ℝ) : ℝ :=
  252 * Real.exp (Cstar * lossSum γ' + 1 / 324)

theorem phaseConst_pos (Cstar γ' : ℝ) : 0 < phaseConst Cstar γ' := by
  unfold phaseConst
  positivity

/-- **The phase count for every choice that satisfies the packing bound**: let `C_* ≥ 0` and
`γ' > 0`. There is one constant `B` such that for every `l ≥ 4095` and all numbers of vertices
`R_j` with `R_j²/Q_j² ≤ 1 + C_* D_j^{-γ'}`, the lookup width `w_k` of Section 7.1 and
`w_j = R_j w_{j+1}` satisfy `B_j = 3 L_j w_j² ≤ B z_j²` at every depth `0 ≤ j ≤ k`. -/
theorem phase_count_of_packing (Cstar γ' : ℝ) (hC : 0 ≤ Cstar) (hγ : 0 < γ') :
    ∃ B : ℝ, 0 < B ∧ ∀ l : ℕ, 4095 ≤ l → ∀ R w : ℕ → ℕ,
      (∀ j < kk l, (R j : ℝ) ^ 2 / ((2 : ℝ) ^ ge l j * hv l j) ≤
        1 + Cstar * ((2 : ℝ) ^ uu l j) ^ (-γ')) →
      w (kk l) = wk l → (∀ j < kk l, w j = R j * w (j + 1)) →
      ∀ j ≤ kk l, 3 * (HH l j : ℝ) * (w j : ℝ) ^ 2 ≤ B * ((2 : ℝ) ^ zexp l j) ^ 2 := by
  refine ⟨phaseConst Cstar γ', phaseConst_pos _ _, fun l hl R w hR hwk hw j hj => ?_⟩
  have h := total_bits hl hC hR hw hj
  have hlast : 3 * (HH l (kk l) : ℝ) * (w (kk l) : ℝ) ^ 2 / ((2 : ℝ) ^ zexp l (kk l)) ^ 2 ≤
      252 := by
    rw [hwk, div_le_iff₀ (by positivity)]
    exact (last_level_bits hl).2
  have hsum : ∑ i ∈ Ico j (kk l), (Cstar * ((2 : ℝ) ^ uu l i) ^ (-γ') + 2 / qq l i) ≤
      Cstar * lossSum γ' + 1 / 324 := by
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (sum_loss_le hl hγ j) hC) (sum_parity_le hl j)
  rw [← div_le_iff₀ (by positivity)]
  calc _ ≤ _ := h
    _ ≤ Real.exp (Cstar * lossSum γ' + 1 / 324) * 252 :=
        mul_le_mul (Real.exp_le_exp.2 hsum) hlast (by positivity) (Real.exp_pos _).le
    _ = phaseConst Cstar γ' := by unfold phaseConst; ring

/-! ### Lemma 7.3 -/

/-- **Lemma 7.3 (number of phase coefficients)**, for the choices of Lemma 7.2: the width of a
program at depth `j` is `w_j = (plan l).wid (k - j)`, with the lookup width `w_k` of Section 7.1 and
`w_j = R_j w_{j+1}` for the numbers of vertices `R_j` of the scheduled matchings. The number of
binary coefficients of its `3 L_j` phase operations is `B_j = 3 L_j w_j² ≤ B z_j²` for
`0 ≤ j ≤ k`, with one constant `B` for all `d = 2^l`, `l ≥ 4095`. -/
theorem phase_count : ∃ B : ℝ, 0 < B ∧ ∀ l : ℕ, 4095 ≤ l →
    (plan l).wid (kk l - kk l) = wk l ∧
    (∀ j < kk l, (plan l).wid (kk l - j) = RR l j * (plan l).wid (kk l - (j + 1))) ∧
    ∀ j ≤ kk l,
      3 * (HH l j : ℝ) * ((plan l).wid (kk l - j) : ℝ) ^ 2 ≤ B * ((2 : ℝ) ^ zexp l j) ^ 2 := by
  obtain ⟨Cstar, γ', _, _, _, hC, hγ, hpack⟩ := ScheduledPacking.recursive_packing.{0}
  obtain ⟨B, hB, h⟩ := phase_count_of_packing Cstar γ' hC.le hγ
  refine ⟨B, hB, fun l hl => ?_⟩
  have hwid : ∀ j ≤ kk l, (plan l).wid (kk l - j) = ww l j := fun j hj => by
    rw [plan_wid hl (Nat.sub_le _ _), Nat.sub_sub_self hj]
  have hk : (plan l).wid (kk l - kk l) = wk l := by rw [hwid _ le_rfl, ww_kk]
  have hs : ∀ j < kk l, (plan l).wid (kk l - j) = RR l j * (plan l).wid (kk l - (j + 1)) :=
    fun j hj => by rw [hwid j hj.le, hwid (j + 1) hj, ww_succ hj]
  exact ⟨hk, hs, h l hl (RR l) (fun j => (plan l).wid (kk l - j))
    (fun j hj => (hpack l j hl hj).2.2.2.2.2.1) hk hs⟩

end Graded.Paper.PhaseCount
