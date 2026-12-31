import GradedSynthesis.Level.SelectionCost.PhaseCount
import GradedSynthesis.Level.AsymMain

/-!
# The sum of the phase widths and the other sums over the calls (Section 7.4)

One application of a program of dimension `d = 2^l` makes `E_j` calls at depth `j`, with
`E_0 = 1` and `E_{j+1} = 3 s_j E_j`, and every call at depth `j ≤ k` uses `3 L_j` phase states of
width `w_j`. This file sums the costs over all the calls, starting from the phase count of
Lemma 7.3:

* `exists_phase_const`: Lemma 7.3 in integer form;
* `sum_work_le`: `Σ_{j ≤ k} W_j = O(d)` for `W_j = E_j z_j √s_j`: the ratio
  `W_{j+1}/W_j = 3 √(s_j s_{j+1})/D_j` is bounded and is at most `1/2` after a constant number of
  levels;
* `sum_phase_widths_le`: `Σ_{j ≤ k} 3 E_j L_j w_j = O(d)`, the first bound of Lemma 7.4, from
  `E_j 3 L_j w_j = E_j √(3 L_j B_j)` and `B_j = O(z_j²)`;
* `root_width_le`: the phase states at the root have width `O(d)`;
* `sum_decoders_le`: the indicators of the groups and of the cells within a group, and the
  routing networks of all calls, have total size `O(d)`;
* `exists_sum_bounds`, `exists_width_bounds`: these sums for the plan of the schedule, with one
  constant.
-/

namespace Graded.Paper.SelectionCost

open Finset Depth Level Level.Pub

/-- **Lemma 7.3 in integer form**: `3 L_j w_j² ≤ B z_j²` at every depth `j ≤ k`, with one integer
constant `B ≥ 1`. -/
theorem exists_phase_const : ∃ B : ℕ, 1 ≤ B ∧ ∀ l : ℕ, 4095 ≤ l → ∀ j ≤ kk l,
    3 * HH l j * ww l j ^ 2 ≤ B * (2 ^ zexp l j) ^ 2 := by
  obtain ⟨B, hB, h⟩ := PhaseCount.phase_count
  refine ⟨⌈B⌉₊, Nat.one_le_ceil_iff.2 hB, fun l hl j hj => ?_⟩
  have h1 := (h l hl).2.2 j hj
  rw [plan_wid hl (Nat.sub_le _ _), Nat.sub_sub_self hj] at h1
  have h2 : 3 * (HH l j : ℝ) * (ww l j : ℝ) ^ 2 ≤ (⌈B⌉₊ : ℝ) * ((2 : ℝ) ^ zexp l j) ^ 2 :=
    h1.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil B) (by positivity))
  exact_mod_cast h2

/-- **The sum of the work scales** `W_j = E_j z_j √s_j` in the proof of Lemma 7.4:
`Σ_{j ≤ k} W_j ≤ 2 · 3072^7 · 2^{39} d`. The successive ratios are at most `3 · 2^9` and are at
most `1/2` from depth seven on, and `W_0 = d √s_0 = O(d)` since `u_0 < 108`. -/
theorem sum_work_le {l : ℕ} (hl : 4095 ≤ l) :
    ∑ j ∈ range (kk l + 1), Real.sqrt (yy l j) ≤ 2 * (2 * 1536) ^ 7 * 2 ^ 39 * 2 ^ l := by
  set x : ℕ → ℝ := fun j => Real.sqrt (yy l j) with hx
  have h1 : ∀ j < kk l, x (j + 1) ≤ 1536 * x j := by
    intro j hj
    have hr : (yy l (j + 1) : ℝ) ≤ (1536 : ℝ) ^ 2 * yy l j := by
      have : ((yy l (j + 1) : ℕ) : ℝ) ≤ ((9 * 2 ^ 18 * yy l j : ℕ) : ℝ) :=
        Nat.cast_le.2 (yy_succ_le hl hj)
      push_cast at this
      linarith
    calc x (j + 1) ≤ Real.sqrt ((1536 : ℝ) ^ 2 * yy l j) := Real.sqrt_le_sqrt hr
      _ = 1536 * x j := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h2 : ∀ j < kk l, 7 ≤ j → x (j + 1) ≤ x j / 2 := by
    intro j hj h7
    have hr : (2 : ℝ) ^ 2 * yy l (j + 1) ≤ yy l j := by
      have : ((4 * yy l (j + 1) : ℕ) : ℝ) ≤ ((yy l j : ℕ) : ℝ) :=
        Nat.cast_le.2 (four_yy_succ_le hl hj (uu_ge_of_seven hl hj.le h7))
      push_cast at this
      linarith
    have := Real.sqrt_le_sqrt hr
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at this
    show Real.sqrt _ ≤ Real.sqrt _ / 2
    linarith
  have h0 : x 0 ≤ 2 ^ 39 * 2 ^ l := by
    have hy : (yy l 0 : ℝ) ≤ ((2 : ℝ) ^ 39 * 2 ^ l) ^ 2 := by
      have : yy l 0 ≤ (2 ^ 39 * 2 ^ l) ^ 2 := by
        unfold yy
        rw [EE_zero, zexp_zero]
        have h3 : 2 ^ fc l 0 ≤ 2 ^ 78 :=
          Nat.pow_le_pow_right (by norm_num) ((fc_zero_le hl).trans (by norm_num))
        calc 1 ^ 2 * 2 ^ fc l 0 * (2 ^ l) ^ 2 ≤ 2 ^ 78 * (2 ^ l) ^ 2 := by
              rw [one_pow, one_mul]
              exact Nat.mul_le_mul_right _ h3
          _ = (2 ^ 39 * 2 ^ l) ^ 2 := by ring
      exact_mod_cast this
    calc x 0 ≤ Real.sqrt (((2 : ℝ) ^ 39 * 2 ^ l) ^ 2) := Real.sqrt_le_sqrt hy
      _ = 2 ^ 39 * 2 ^ l := Real.sqrt_sq (by positivity)
  calc ∑ j ∈ range (kk l + 1), x j ≤ 2 * (2 * 1536) ^ 7 * x 0 :=
        geom_tail_sum (by norm_num) (fun j => Real.sqrt_nonneg _) h1 h2
    _ ≤ 2 * (2 * 1536) ^ 7 * (2 ^ 39 * 2 ^ l) := mul_le_mul_of_nonneg_left h0 (by norm_num)
    _ = _ := by ring

/-- **The sum of the widths of all phase states** (the first bound of Lemma 7.4):
`Σ_{j ≤ k} 3 E_j L_j w_j ≤ C d` with one constant for all `d = 2^l`, `l ≥ 4095`. -/
theorem sum_phase_widths_le : ∃ C : ℕ, ∀ l : ℕ, 4095 ≤ l →
    ∑ j ∈ range (kk l + 1), 3 * EE l j * HH l j * ww l j ≤ C * 2 ^ l := by
  obtain ⟨B, hB1, hB⟩ := exists_phase_const
  refine ⟨6 * B * (2 * (2 * 1536) ^ 7 * 2 ^ 39), fun l hl => ?_⟩
  have hc : (1 : ℝ) ≤ 6 * B := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    linarith
  -- `(3 E_j L_j w_j)² = 3 L_j E_j² B_j ≤ 6 B W_j²`
  have hterm : ∀ j ∈ range (kk l + 1), ((3 * EE l j * HH l j * ww l j : ℕ) : ℝ) ≤
      6 * B * Real.sqrt (yy l j) := by
    intro j hj
    have hj' : j ≤ kk l := by have := mem_range.1 hj; omega
    have h : (3 * EE l j * HH l j * ww l j) ^ 2 ≤ 6 * B * yy l j := by
      unfold yy
      calc (3 * EE l j * HH l j * ww l j) ^ 2 =
            3 * HH l j * EE l j ^ 2 * (3 * HH l j * ww l j ^ 2) := by ring
        _ ≤ 3 * (2 * 2 ^ fc l j) * EE l j ^ 2 * (B * (2 ^ zexp l j) ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (HH_le l j)))
              (hB l hl j hj')
        _ = _ := by ring
    have hr : ((3 * EE l j * HH l j * ww l j : ℕ) : ℝ) ^ 2 ≤ (6 * B : ℝ) * yy l j := by
      exact_mod_cast h
    have h4 : Real.sqrt (6 * B) ≤ 6 * B := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    calc ((3 * EE l j * HH l j * ww l j : ℕ) : ℝ) ≤ Real.sqrt (6 * B * yy l j) :=
          Real.le_sqrt_of_sq_le hr
      _ = Real.sqrt (6 * B) * Real.sqrt (yy l j) := Real.sqrt_mul (by positivity) _
      _ ≤ 6 * B * Real.sqrt (yy l j) := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
  have hreal : ((∑ j ∈ range (kk l + 1), 3 * EE l j * HH l j * ww l j : ℕ) : ℝ) ≤
      ((6 * B * (2 * (2 * 1536) ^ 7 * 2 ^ 39) * 2 ^ l : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc _ ≤ ∑ j ∈ range (kk l + 1), 6 * B * Real.sqrt (yy l j) := sum_le_sum hterm
      _ = 6 * B * ∑ j ∈ range (kk l + 1), Real.sqrt (yy l j) := by rw [mul_sum]
      _ ≤ 6 * B * (2 * (2 * 1536) ^ 7 * 2 ^ 39 * 2 ^ l) :=
          mul_le_mul_of_nonneg_left (sum_work_le hl) (by positivity)
      _ = _ := by push_cast; ring
  exact_mod_cast hreal

/-- **The widths of all calls**: `Σ_{j ≤ k} E_{j+1} w_j ≤ C d`, since `E_{j+1} = 3 s_j E_j` and
`s_j ≤ L_j`. -/
theorem sum_call_widths_le : ∃ C : ℕ, ∀ l : ℕ, 4095 ≤ l →
    ∑ j ∈ range (kk l + 1), EE l (j + 1) * ww l j ≤ C * 2 ^ l := by
  obtain ⟨C, hC⟩ := sum_phase_widths_le
  refine ⟨C, fun l hl => le_trans (sum_le_sum fun j _ => ?_) (hC l hl)⟩
  rw [EE_succ]
  calc 3 * 2 ^ fc l j * EE l j * ww l j ≤ 3 * HH l j * EE l j * ww l j :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_HH l j)))
    _ = 3 * EE l j * HH l j * ww l j := by ring

/-- **The phase states at the root have width `O(d)`**: `w_root = 3 s_0 w_0 ≤ C d`, since the
matrices at the root have `O(d²)` coefficients and `s_0 = O(1)`. -/
theorem root_width_le : ∃ C : ℕ, ∀ l : ℕ, 4095 ≤ l → wroot l ≤ C * 2 ^ l := by
  obtain ⟨B, -, hB⟩ := exists_phase_const
  refine ⟨3 * 2 ^ 77 * B, fun l hl => le_mul_of_sq_le ?_⟩
  have h := hB l hl 0 (Nat.zero_le _)
  rw [zexp_zero] at h
  have h1 : 3 * 2 ^ fc l 0 * ww l 0 ^ 2 ≤ B * (2 ^ l) ^ 2 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_HH l 0))).trans h
  have hs := Nat.pow_le_pow_right (by norm_num : 0 < 2) (fc_zero_le hl)
  unfold wroot
  rw [RRroot_eq, hroot_eq hl]
  calc (3 * 2 ^ fc l 0 * ww l 0) ^ 2 = 3 * 2 ^ fc l 0 * (3 * 2 ^ fc l 0 * ww l 0 ^ 2) := by ring
    _ ≤ 3 * 2 ^ 77 * (B * (2 ^ l) ^ 2) := Nat.mul_le_mul (by omega) h1
    _ = 3 * 2 ^ 77 * B * (2 ^ l) ^ 2 := by ring

/-- **Indicators and routers of all calls**: the indicators of the `M = 2^{g_j}` groups and of the
`q_j²` cells within a group, and the `k_j 2^{k_j} = O(R_j)` switches of the routing networks, of
all the calls at depths `j < k` have total size `Σ_{j<k} E_{j+1} (M + q_j² + k_j 2^{k_j}) ≤ C d`. -/
theorem sum_decoders_le : ∃ C : ℕ, ∀ l : ℕ, 4095 ≤ l →
    ∑ j ∈ range (kk l), EE l (j + 1) *
      (2 ^ ge l j + qq l j ^ 2 + (lev l j).rt.k * 2 ^ (lev l j).rt.k) ≤ C * 2 ^ l := by
  obtain ⟨C, hC⟩ := sum_call_widths_le
  refine ⟨2 + Crt * C, fun l hl => ?_⟩
  have hterm : ∀ j ∈ range (kk l), EE l (j + 1) *
      (2 ^ ge l j + qq l j ^ 2 + (lev l j).rt.k * 2 ^ (lev l j).rt.k) ≤
        2 * ((l + 1) ^ 3 * 4 ^ LL l) + Crt * (EE l (j + 1) * ww l j) := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := ee_le_ae hl hj'.le
    have h2 : ge l j ≤ ae l j := by unfold ge; omega
    have h3 : ae l j ≤ II l (j + 1) := by rw [II_succ]; omega
    have hg : 2 ^ ge l j ≤ 2 ^ II l (j + 1) := Nat.pow_le_pow_right (by norm_num) (h2.trans h3)
    have hq : qq l j ^ 2 ≤ 2 ^ II l (j + 1) := by
      rw [sq, qq_mul_qq]
      exact Nat.pow_le_pow_right (by norm_num) (h1.trans h3)
    have hI := EE_two_pow_II_le hl (j := j + 1) (by omega)
    calc EE l (j + 1) * (2 ^ ge l j + qq l j ^ 2 + (lev l j).rt.k * 2 ^ (lev l j).rt.k)
        ≤ EE l (j + 1) * (2 ^ II l (j + 1) + 2 ^ II l (j + 1) + Crt * ww l j) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hg hq)
            ((rt_le hl hj').trans (Nat.mul_le_mul_left _ (RR_le_ww hj'))))
      _ = 2 * (EE l (j + 1) * 2 ^ II l (j + 1)) + Crt * (EE l (j + 1) * ww l j) := by ring
      _ ≤ 2 * ((l + 1) ^ 3 * 4 ^ LL l) + Crt * (EE l (j + 1) * ww l j) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hI) _
  have hW : ∑ j ∈ range (kk l), EE l (j + 1) * ww l j ≤ C * 2 ^ l :=
    le_trans (sum_le_sum_of_subset (range_subset_range.2 (Nat.le_succ _))) (hC l hl)
  calc _ ≤ ∑ j ∈ range (kk l), (2 * ((l + 1) ^ 3 * 4 ^ LL l) + Crt * (EE l (j + 1) * ww l j)) :=
        sum_le_sum hterm
    _ = kk l * (2 * ((l + 1) ^ 3 * 4 ^ LL l)) + Crt * ∑ j ∈ range (kk l), EE l (j + 1) * ww l j := by
        rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_sum]
    _ ≤ (l + 1) * (2 * ((l + 1) ^ 3 * 4 ^ LL l)) + Crt * (C * 2 ^ l) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (kk_le l)) (Nat.mul_le_mul_left _ hW)
    _ = 2 * ((l + 1) ^ 4 * 4 ^ LL l) + Crt * (C * 2 ^ l) := by ring
    _ ≤ 2 * 2 ^ l + Crt * (C * 2 ^ l) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (pow_four_mul_le hl)) _
    _ = (2 + Crt * C) * 2 ^ l := by ring

/-- **The widths in the plan of the schedule are `O(d)`**: one constant bounds the width of the
root preparation, and the sums over the depths `j ≤ k` of the widths of the calls and of their
child calls, for all `d = 2^l`, `l ≥ 4095`. -/
theorem exists_width_bounds : ∃ A : ℕ, ∀ l : ℕ, 4095 ≤ l →
    (plan l).wid (kk l + 1) ≤ A * 2 ^ l ∧
    ∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1) ≤ A * 2 ^ l ∧
    ∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j) ≤ A * 2 ^ l ∧
    EE l (kk l + 1) * (plan l).wid 0 ≤ A * 2 ^ l := by
  obtain ⟨C, hC⟩ := sum_call_widths_le
  obtain ⟨Cr, hCr⟩ := root_width_le
  refine ⟨C + Cr, fun l hl => ?_⟩
  have hroot : (plan l).wid (kk l + 1) ≤ Cr * 2 ^ l := by
    rw [plan_wid_top hl]
    exact hCr l hl
  have hS := hC l hl
  have e : (C + Cr) * 2 ^ l = C * 2 ^ l + Cr * 2 ^ l := by ring
  have hwid : ∀ j ≤ kk l, (plan l).wid (kk l - j) = ww l j := fun j hj => by
    rw [plan_wid hl (Nat.sub_le _ _), Nat.sub_sub_self hj]
  rw [e]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [sum_range_succ', EE_zero, one_mul, Nat.sub_zero]
    refine Nat.add_le_add ?_ hroot
    calc ∑ i ∈ range (kk l), EE l (i + 1) * (plan l).wid (kk l - (i + 1) + 1) =
          ∑ i ∈ range (kk l), EE l (i + 1) * ww l i := by
          refine sum_congr rfl fun i hi => ?_
          rw [wid_depth hl (mem_range.1 hi)]
      _ ≤ ∑ i ∈ range (kk l + 1), EE l (i + 1) * ww l i :=
          sum_le_sum_of_subset (range_subset_range.2 (Nat.le_succ _))
      _ ≤ C * 2 ^ l := hS
  · calc ∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j) ≤
          ∑ j ∈ range (kk l + 1), EE l (j + 1) * ww l j := by
          refine sum_le_sum fun j hj => ?_
          rw [hwid j (by have := mem_range.1 hj; omega)]
          exact Nat.le_mul_of_pos_left _ (EE_pos l (j + 1))
      _ ≤ C * 2 ^ l := hS
      _ ≤ _ := Nat.le_add_right _ _
  · rw [sum_range_succ] at hS
    have h0 : (plan l).wid 0 = ww l (kk l) := by rw [← hwid _ le_rfl, Nat.sub_self]
    rw [h0]
    omega

/-- **All sums over the calls of the plan of the schedule, with one constant** (Section 7.4): the
indicators, the decoders, the widths of the calls and of the leaf calls, the polynomial costs per
time slot, and the routers. -/
theorem exists_sum_bounds : ∃ A : ℕ, ∀ l, 4095 ≤ l →
    (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) ≤ A * 2 ^ l ∧
    (∑ j ∈ range (kk l + 1), EE l j * (((plan l).sp (kk l - j)).M +
      ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q)) ≤ A * 2 ^ l ∧
    (∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1)) ≤ A * 2 ^ l ∧
    EE l (kk l + 1) * (plan l).wid 0 ≤ A * 2 ^ l ∧
    (∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j) * (l + 1) ^ 11 ≤ A * 2 ^ l ∧
    (∀ h, h ≤ kk l → (plan l).wid h * (((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k) ≤
      A * (plan l).wid (h + 1)) := by
  obtain ⟨C11, hC11⟩ := sum_slots_poly_le 11
  obtain ⟨Cd, hCd⟩ := sum_decoders_le
  obtain ⟨Cw, hCw⟩ := exists_width_bounds
  refine ⟨2 + (Cd + 2) + Cw + C11 + Crt', fun l hl => ?_⟩
  obtain ⟨-, hW, -, hL⟩ := hCw l hl
  have hd : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  refine ⟨?_, ?_, hW.trans (Nat.mul_le_mul_right _ (by omega)),
    hL.trans (Nat.mul_le_mul_right _ (by omega)),
    (hC11 l hl).trans (Nat.mul_le_mul_right _ (by omega)), fun h hh =>
      (wid_rt_le hl hh).trans (Nat.mul_le_mul_right _ (by omega))⟩
  · exact (sum_EE_II_le hl).trans (Nat.mul_le_mul_right _ (by omega))
  · rw [sum_range_succ']
    have h0 : EE l 0 * (((plan l).sp (kk l - 0)).M +
        ((plan l).sp (kk l - 0)).q * ((plan l).sp (kk l - 0)).q) = 2 := by
      rw [EE_zero, one_mul, Nat.sub_zero, dec_top hl]
    rw [h0]
    have h1 : ∑ i ∈ range (kk l), EE l (i + 1) * (((plan l).sp (kk l - (i + 1))).M +
        ((plan l).sp (kk l - (i + 1))).q * ((plan l).sp (kk l - (i + 1))).q) ≤ Cd * 2 ^ l := by
      refine le_trans (sum_le_sum fun i hi => ?_) (hCd l hl)
      have hi' := mem_range.1 hi
      rw [plan_M' hl (j := i) (by omega), plan_q' hl (j := i) (by omega), ← sq]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have h2 : (Cd + 2) * 2 ^ l ≤ (2 + (Cd + 2) + Cw + C11 + Crt') * 2 ^ l :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (Cd + 2) * 2 ^ l = Cd * 2 ^ l + 2 * 2 ^ l := by ring
    omega

end Graded.Paper.SelectionCost
