import GradedSynthesis.Closures.BitMachine.Select.BankChoice

/-!
# Coefficient area bound (Lemma 7.3) and `defaultScheduleBanks`

* `areaBits_step`: exact one-level recurrence for `areaBits bank hl j` for any `bank : BankFamily`.
* `area_bound_of_cutoff`: for `l ≥ 4095` and `j ≤ Depth.kk l`, take any `bank : BankFamily` whose bank size satisfies
  `Rb ≤ (1 + 2 / q_j) Q_j` for `U ≤ u_j` and `Rb ≤ F Q_j` for `u_j < U` (`1 ≤ F`),
  `areaBits bank hl j ≤ (2016 * (F ^ 2) ^ U) * (2^{zexp l j})²`, proved directly via
  `(Depth.prod_extra_schedule hl) ^ 3 ≤ 8` and `(Depth.ratios hl).geom` (no geometric-series
  exponential proof!).
* `defaultScheduleBanks : ScheduleBanks` packaging `defaultBank`, with `area_bound` and
  `ScheduleBanks.wDepth_le` / `wLevH_le` / `route_work_le` corollaries.
-/

namespace Graded.Prop21

/-! ### Exact step recurrence and telescoping -/

/-- Per-level ratio multiplier in Lemma 7.3: `(Rb_i / Q_i)² (1 + 2 / q_i)`. -/
noncomputable def stepRatio (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) (i : ℕ) : ℝ :=
  if hi : i < Depth.kk l then
    ((bank hl i hi).Rb : ℝ) ^ 2 / ((Mgrp l i : ℝ) * (hEv l i : ℝ)) * (1 + 2 / (qSz l i : ℝ))
  else 1

lemma stepRatio_nonneg (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) (i : ℕ) :
    0 ≤ stepRatio bank hl i := by
  unfold stepRatio; split_ifs <;> positivity

/-- Exact step recurrence for the coefficient area at depth `j < kk l`. -/
theorem areaBits_step (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j < Depth.kk l) :
    areaBits bank hl j =
      ((bank hl j hj).Rb : ℝ) ^ 2 / ((Mgrp l j : ℝ) * (hEv l j : ℝ)) *
        (1 + 2 / (qSz l j : ℝ)) * ((2 : ℝ) ^ Depth.uu l j) ^ 2 *
        areaBits bank hl (j + 1) := by
  have hM0 : (0 : ℝ) < Mgrp l j := by exact_mod_cast Mgrp_pos l j
  have hq0 : (0 : ℝ) < qSz l j := by exact_mod_cast qSz_pos l j
  have hn0 : (0 : ℝ) < nTrDepth l (j + 1) := by exact_mod_cast nTrDepth_pos l (j + 1)
  have hev_cast : (hEv l j : ℝ) =
      (nTrDepth l (j + 1) : ℝ) * (qSz l j : ℝ) ^ 2 * (1 + 2 / (qSz l j : ℝ)) := by
    unfold hEv
    rw [Htr_eq_nTrDepth_succ]
    push_cast
    field_simp
    ring
  have hpow_cast : (Mgrp l j : ℝ) * (qSz l j : ℝ) ^ 2 * ((2 : ℝ) ^ Depth.ff (Depth.uu l j)) =
      ((2 : ℝ) ^ Depth.uu l j) ^ 2 := by
    unfold Mgrp qSz
    push_cast
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul, mul_comm (Depth.uu l j) 2]
    congr 1
    have hsum := gExp_add_ff_add_two_aExp hl hj.le
    omega
  unfold areaBits
  rw [nTrDepth_of_lt hj, wDepth_step bank hl hj]
  push_cast
  rw [hev_cast]
  rw [show ((bank hl j hj).Rb : ℝ) ^ 2 /
      ((Mgrp l j : ℝ) * ((nTrDepth l (j + 1) : ℝ) * (qSz l j : ℝ) ^ 2 * (1 + 2 / (qSz l j : ℝ)))) *
      (1 + 2 / (qSz l j : ℝ)) * ((2 : ℝ) ^ Depth.uu l j) ^ 2 *
      (3 * (nTrDepth l (j + 1) : ℝ) * (wDepth bank hl (j + 1) : ℝ) ^ 2) =
      3 * ((2 : ℝ) ^ Depth.ff (Depth.uu l j)) *
        (((bank hl j hj).Rb : ℝ) * (wDepth bank hl (j + 1) : ℝ)) ^ 2 by
    rw [← hpow_cast]
    have h1q : (0 : ℝ) < 1 + 2 / (qSz l j : ℝ) := by positivity
    field_simp]

lemma areaBits_eq_prod (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ Depth.kk l) :
    areaBits bank hl j =
      (∏ i ∈ Finset.Ico j (Depth.kk l), stepRatio bank hl i) *
      (∏ i ∈ Finset.Ico j (Depth.kk l), ((2 : ℝ) ^ Depth.uu l i) ^ 2) *
      areaBits bank hl (Depth.kk l) := by
  obtain ⟨m, hm⟩ : ∃ m, Depth.kk l - j = m := ⟨_, rfl⟩
  induction m generalizing j with
  | zero =>
    have hjk : j = Depth.kk l := by omega
    subst hjk
    simp
  | succ m ih =>
    have hjlt : j < Depth.kk l := by omega
    have hIco : Finset.Ico j (Depth.kk l) = insert j (Finset.Ico (j + 1) (Depth.kk l)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hjnot : j ∉ Finset.Ico (j + 1) (Depth.kk l) := by simp
    rw [areaBits_step bank hl hjlt, ih (by omega) (by omega), hIco,
      Finset.prod_insert hjnot, Finset.prod_insert hjnot]
    simp only [stepRatio, dif_pos hjlt]
    ring

lemma prod_uu_mul_zexp {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ Depth.kk l) :
    (∏ i ∈ Finset.Ico j (Depth.kk l), ((2 : ℝ) ^ Depth.uu l i) ^ 2) *
      ((2 : ℝ) ^ Depth.zexp l (Depth.kk l)) ^ 2 =
    ((2 : ℝ) ^ Depth.zexp l j) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, Depth.kk l - j = m := ⟨_, rfl⟩
  induction m generalizing j with
  | zero =>
    have hjk : j = Depth.kk l := by omega
    subst hjk
    simp
  | succ m ih =>
    have hjlt : j < Depth.kk l := by omega
    have hIco : Finset.Ico j (Depth.kk l) = insert j (Finset.Ico (j + 1) (Depth.kk l)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hjnot : j ∉ Finset.Ico (j + 1) (Depth.kk l) := by simp
    rw [hIco, Finset.prod_insert hjnot, mul_assoc, ih (by omega) (by omega),
      ← mul_pow, ← pow_add, ← Depth.zexp_succ hl hj]

/-! ### Geometric growth cutoff and Lemma 7.3 via `(Depth.prod_extra_schedule)^3 ≤ 8` -/

private lemma succ_mul_ten_pow_le (i : ℕ) : (i + 1) * 10 ^ i ≤ 36 * 19 ^ i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rcases i with _ | i
    · norm_num
    · calc (i + 1 + 1 + 1) * 10 ^ (i + 1 + 1)
          = 10 * (i + 3) * 10 ^ (i + 1) := by rw [pow_succ]; ring
        _ ≤ 19 * (i + 2) * 10 ^ (i + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 19 * ((i + 1 + 1) * 10 ^ (i + 1)) := by ring
        _ ≤ 19 * (36 * 19 ^ (i + 1)) := Nat.mul_le_mul_left 19 ih
        _ = 36 * 19 ^ (i + 1 + 1) := by rw [pow_succ]; ring

/-- By `(Depth.ratios hl).geom`, `u_i < U` can only occur for `i < U`. -/
lemma uu_ge_of_ge {l : ℕ} (hl : 4095 ≤ l) {i U : ℕ} (hi : i ≤ Depth.kk l) (hUi : U ≤ i) :
    U ≤ Depth.uu l i := by
  have hgeom := (Depth.ratios hl).geom i hi
  have h1 : U * 10 ^ i ≤ 36 * 19 ^ i :=
    (Nat.mul_le_mul_right _ (by omega : U ≤ i + 1)).trans (succ_mul_ten_pow_le i)
  exact Nat.le_of_mul_le_mul_right (h1.trans hgeom) (by positivity)

/-- This result holds under the hypotheses of `Graded.Prop21.area_bound_of_cutoff`. General Lemma 7.3 coefficient area bound for any `BankFamily` with cutoff `U` and fallback
factor `F ≥ 1`, proved via `(Depth.prod_extra_schedule hl) ^ 3 ≤ 8`. -/
theorem area_bound_of_cutoff (bank : BankFamily) (U : ℕ) (F : ℝ) (hF : 1 ≤ F)
    (hrouted : ∀ {l : ℕ} (hl : 4095 ≤ l) (i : ℕ) (hi : i < Depth.kk l), U ≤ Depth.uu l i →
      ((bank hl i hi).Rb : ℝ) ≤
        (1 + 2 / (qSz l i : ℝ)) * Real.sqrt ((Mgrp l i : ℝ) * (hEv l i : ℝ)))
    (hfall : ∀ {l : ℕ} (hl : 4095 ≤ l) (i : ℕ) (hi : i < Depth.kk l), Depth.uu l i < U →
      ((bank hl i hi).Rb : ℝ) ≤ F * Real.sqrt ((Mgrp l i : ℝ) * (hEv l i : ℝ)))
    {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ Depth.kk l) :
    areaBits bank hl j ≤ (2016 * (F ^ 2) ^ U) * ((2 : ℝ) ^ Depth.zexp l j) ^ 2 := by
  have hF0 : 0 ≤ F := zero_le_one.trans hF
  have hF2 : 1 ≤ F ^ 2 := one_le_pow₀ hF
  have hstep_le : ∀ i ∈ Finset.Ico j (Depth.kk l),
      stepRatio bank hl i ≤
        (if i < U then F ^ 2 else 1) * (1 + 2 / (qSz l i : ℝ)) ^ 3 := by
    intro i hi_mem
    have hi : i < Depth.kk l := (Finset.mem_Ico.1 hi_mem).2
    have hMh : (0 : ℝ) < (Mgrp l i : ℝ) * (hEv l i : ℝ) := by
      have := Mgrp_pos l i; have := hEv_pos l i; positivity
    have h1q : 1 ≤ 1 + 2 / (qSz l i : ℝ) := by
      have : (0 : ℝ) ≤ 2 / (qSz l i : ℝ) := by positivity
      linarith
    simp only [stepRatio, dif_pos hi]
    by_cases hUi : i < U
    · rw [if_pos hUi]
      by_cases hu : U ≤ Depth.uu l i
      · have hrb := hrouted hl i hi hu
        have hsq : ((bank hl i hi).Rb : ℝ) ^ 2 ≤
            (1 + 2 / (qSz l i : ℝ)) ^ 2 * ((Mgrp l i : ℝ) * (hEv l i : ℝ)) := by
          have := pow_le_pow_left₀ (by positivity) hrb 2
          rw [mul_pow, Real.sq_sqrt hMh.le] at this
          exact this
        have hdiv : ((bank hl i hi).Rb : ℝ) ^ 2 / ((Mgrp l i : ℝ) * (hEv l i : ℝ)) ≤
            (1 + 2 / (qSz l i : ℝ)) ^ 2 := (div_le_iff₀ hMh).2 hsq
        calc ((bank hl i hi).Rb : ℝ) ^ 2 / ((Mgrp l i : ℝ) * (hEv l i : ℝ)) *
              (1 + 2 / (qSz l i : ℝ))
            ≤ (1 + 2 / (qSz l i : ℝ)) ^ 2 * (1 + 2 / (qSz l i : ℝ)) :=
              mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ = 1 * (1 + 2 / (qSz l i : ℝ)) ^ 3 := by ring
          _ ≤ F ^ 2 * (1 + 2 / (qSz l i : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_right hF2 (by positivity)
      · have hrb := hfall hl i hi (lt_of_not_ge hu)
        have hsq : ((bank hl i hi).Rb : ℝ) ^ 2 ≤
            F ^ 2 * ((Mgrp l i : ℝ) * (hEv l i : ℝ)) := by
          have := pow_le_pow_left₀ (by positivity) hrb 2
          rw [mul_pow, Real.sq_sqrt hMh.le] at this
          exact this
        have hdiv : ((bank hl i hi).Rb : ℝ) ^ 2 / ((Mgrp l i : ℝ) * (hEv l i : ℝ)) ≤ F ^ 2 :=
          (div_le_iff₀ hMh).2 hsq
        have hcube : 1 + 2 / (qSz l i : ℝ) ≤ (1 + 2 / (qSz l i : ℝ)) ^ 3 := by
          have hsq1 : (1 : ℝ) ≤ (1 + 2 / (qSz l i : ℝ)) ^ 2 := one_le_pow₀ h1q
          calc 1 + 2 / (qSz l i : ℝ) = (1 + 2 / (qSz l i : ℝ)) * 1 := (mul_one _).symm
            _ ≤ (1 + 2 / (qSz l i : ℝ)) * (1 + 2 / (qSz l i : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq1 (by positivity)
            _ = (1 + 2 / (qSz l i : ℝ)) ^ 3 := by ring
        calc ((bank hl i hi).Rb : ℝ) ^ 2 / ((Mgrp l i : ℝ) * (hEv l i : ℝ)) *
              (1 + 2 / (qSz l i : ℝ))
            ≤ F ^ 2 * (1 + 2 / (qSz l i : ℝ)) :=
              mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ ≤ F ^ 2 * (1 + 2 / (qSz l i : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_left hcube (by positivity)
    · rw [if_neg hUi, one_mul]
      have hu : U ≤ Depth.uu l i := uu_ge_of_ge hl hi.le (le_of_not_gt hUi)
      have hrb := hrouted hl i hi hu
      have hsq : ((bank hl i hi).Rb : ℝ) ^ 2 ≤
          (1 + 2 / (qSz l i : ℝ)) ^ 2 * ((Mgrp l i : ℝ) * (hEv l i : ℝ)) := by
        have := pow_le_pow_left₀ (by positivity) hrb 2
        rw [mul_pow, Real.sq_sqrt hMh.le] at this
        exact this
      have hdiv : ((bank hl i hi).Rb : ℝ) ^ 2 / ((Mgrp l i : ℝ) * (hEv l i : ℝ)) ≤
          (1 + 2 / (qSz l i : ℝ)) ^ 2 := (div_le_iff₀ hMh).2 hsq
      calc ((bank hl i hi).Rb : ℝ) ^ 2 / ((Mgrp l i : ℝ) * (hEv l i : ℝ)) *
            (1 + 2 / (qSz l i : ℝ))
          ≤ (1 + 2 / (qSz l i : ℝ)) ^ 2 * (1 + 2 / (qSz l i : ℝ)) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (1 + 2 / (qSz l i : ℝ)) ^ 3 := by ring
  have hprod_pref :
      ∏ i ∈ Finset.Ico j (Depth.kk l), (if i < U then F ^ 2 else 1) ≤ (F ^ 2) ^ U := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    have hsub : (Finset.Ico j (Depth.kk l)).filter (· < U) ⊆ Finset.range U := by
      intro x hx
      exact Finset.mem_range.2 (Finset.mem_filter.1 hx).2
    calc ∏ _i ∈ (Finset.Ico j (Depth.kk l)).filter (· < U), F ^ 2
        ≤ ∏ _i ∈ Finset.range U, F ^ 2 := by
          rw [← Finset.prod_sdiff hsub]
          refine le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity) ?_
          calc (1 : ℝ) = ∏ _i ∈ Finset.range U \ (Finset.Ico j (Depth.kk l)).filter (· < U), (1 : ℝ) := by simp
            _ ≤ ∏ _i ∈ Finset.range U \ (Finset.Ico j (Depth.kk l)).filter (· < U), F ^ 2 :=
              Finset.prod_le_prod (fun _ _ => zero_le_one) (fun _ _ => hF2)
      _ = (F ^ 2) ^ U := by simp
  have hprod_extra :
      ∏ i ∈ Finset.Ico j (Depth.kk l), (1 + 2 / (qSz l i : ℝ)) ^ 3 ≤ 8 := by
    rw [Finset.prod_pow]
    have hsub : Finset.Ico j (Depth.kk l) ⊆ Finset.range (Depth.kk l) := by
      intro x hx
      exact Finset.mem_range.2 (Finset.mem_Ico.1 hx).2
    have hle2 : ∏ i ∈ Finset.Ico j (Depth.kk l), (1 + 2 / (qSz l i : ℝ)) ≤ 2 := by
      calc ∏ i ∈ Finset.Ico j (Depth.kk l), (1 + 2 / (qSz l i : ℝ))
          ≤ ∏ i ∈ Finset.range (Depth.kk l), (1 + 2 / (qSz l i : ℝ)) := by
            rw [← Finset.prod_sdiff hsub]
            refine le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity) ?_
            calc (1 : ℝ) = ∏ _i ∈ Finset.range (Depth.kk l) \ Finset.Ico j (Depth.kk l), (1 : ℝ) := by simp
              _ ≤ ∏ i ∈ Finset.range (Depth.kk l) \ Finset.Ico j (Depth.kk l),
                    (1 + 2 / (qSz l i : ℝ)) :=
                Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => by
                  have : (0 : ℝ) ≤ 2 / (qSz l i : ℝ) := by positivity
                  linarith)
        _ ≤ 2 := Depth.prod_extra_schedule hl
    calc (∏ i ∈ Finset.Ico j (Depth.kk l), (1 + 2 / (qSz l i : ℝ))) ^ 3
        ≤ 2 ^ 3 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) hle2 3
      _ = 8 := by norm_num
  have hprod_step :
      ∏ i ∈ Finset.Ico j (Depth.kk l), stepRatio bank hl i ≤ (F ^ 2) ^ U * 8 := by
    calc ∏ i ∈ Finset.Ico j (Depth.kk l), stepRatio bank hl i
        ≤ ∏ i ∈ Finset.Ico j (Depth.kk l),
            ((if i < U then F ^ 2 else 1) * (1 + 2 / (qSz l i : ℝ)) ^ 3) :=
          Finset.prod_le_prod (fun i _ => stepRatio_nonneg bank hl i) hstep_le
      _ = (∏ i ∈ Finset.Ico j (Depth.kk l), (if i < U then F ^ 2 else 1)) *
            (∏ i ∈ Finset.Ico j (Depth.kk l), (1 + 2 / (qSz l i : ℝ)) ^ 3) :=
          Finset.prod_mul_distrib
      _ ≤ (F ^ 2) ^ U * 8 :=
          mul_le_mul hprod_pref hprod_extra
            (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  rw [areaBits_eq_prod bank hl hj]
  have huu_nn : 0 ≤ ∏ i ∈ Finset.Ico j (Depth.kk l), ((2 : ℝ) ^ Depth.uu l i) ^ 2 :=
    Finset.prod_nonneg fun _ _ => by positivity
  calc (∏ i ∈ Finset.Ico j (Depth.kk l), stepRatio bank hl i) *
        (∏ i ∈ Finset.Ico j (Depth.kk l), ((2 : ℝ) ^ Depth.uu l i) ^ 2) *
        areaBits bank hl (Depth.kk l)
      ≤ ((F ^ 2) ^ U * 8) *
        (∏ i ∈ Finset.Ico j (Depth.kk l), ((2 : ℝ) ^ Depth.uu l i) ^ 2) *
        (252 * ((2 : ℝ) ^ Depth.zexp l (Depth.kk l)) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hprod_step huu_nn)
          (areaBits_kk_le bank hl) (areaBits_nonneg bank hl _) (by positivity)
    _ = (2016 * (F ^ 2) ^ U) *
        ((∏ i ∈ Finset.Ico j (Depth.kk l), ((2 : ℝ) ^ Depth.uu l i) ^ 2) *
          ((2 : ℝ) ^ Depth.zexp l (Depth.kk l)) ^ 2) := by ring
    _ = (2016 * (F ^ 2) ^ U) * ((2 : ℝ) ^ Depth.zexp l j) ^ 2 := by
        rw [prod_uu_mul_zexp hl hj]

/-! ### Default instantiation and corollaries -/

/-- Absolute Lemma 7.3 constant for `defaultBank`. -/
noncomputable def C_A_default : ℝ := 2016 * (F0 ^ 2) ^ U0

lemma one_le_C_A_default : 1 ≤ C_A_default := by
  unfold C_A_default
  have h1 : 1 ≤ (F0 ^ 2) ^ U0 := one_le_pow₀ (one_le_pow₀ one_le_F0)
  linarith

/-- This result holds under the hypotheses of `Graded.Prop21.area_bound`. Lemma 7.3 coefficient area bound for `defaultBank`. -/
theorem area_bound {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) (hj : j ≤ Depth.kk l) :
    areaBits defaultBank hl j ≤ C_A_default * ((2 : ℝ) ^ Depth.zexp l j) ^ 2 :=
  area_bound_of_cutoff defaultBank U0 F0 one_le_F0
    (fun hl' i hi hu => defaultBank_routed_Rb hl' i hi hu)
    (fun hl' i hi hu => defaultBank_fallback_Rb hl' i hi hu)
    hl hj

/-- Default `ScheduleBanks` instance from `Bank.exists_routed_bank (1/1000)` + `Bank.fallback_bank`. -/
noncomputable def defaultScheduleBanks : ScheduleBanks where
  bank := defaultBank
  C_anc := C_anc_default
  C_anc_pos := C_anc_default_pos
  anc_le := fun hl j hj => defaultBank_anc_le hl j hj
  C_rb := C_rb_default
  one_le_C_rb := one_le_C_rb_default
  Rb_le := fun hl j hj => defaultBank_Rb_le hl j hj
  C_A := C_A_default
  one_le_C_A := one_le_C_A_default
  area_le := fun hl j hj => area_bound hl j hj

namespace ScheduleBanks

/-- Width bound `w_j * √(3 nTr_j) ≤ √C_A * 2^{zexp l j}` for any `ScheduleBanks`. -/
theorem wDepth_mul_sqrt_nTr_le (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l)
    {j : ℕ} (hj : j ≤ Depth.kk l) :
    (wDepth SB.bank hl j : ℝ) * Real.sqrt (3 * (nTrDepth l j : ℝ)) ≤
      Real.sqrt SB.C_A * (2 : ℝ) ^ Depth.zexp l j := by
  have hC : 0 ≤ SB.C_A := le_trans zero_le_one SB.one_le_C_A
  have hsq : ((wDepth SB.bank hl j : ℝ) * Real.sqrt (3 * (nTrDepth l j : ℝ))) ^ 2 ≤
      (Real.sqrt SB.C_A * (2 : ℝ) ^ Depth.zexp l j) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hC]
    have h := SB.area_le hl j hj
    unfold areaBits at h
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

/-- Width bound `w_j ≤ √C_A * 2^{zexp l j}` at every depth `j ≤ kk l`. -/
theorem wDepth_le (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l)
    {j : ℕ} (hj : j ≤ Depth.kk l) :
    (wDepth SB.bank hl j : ℝ) ≤ Real.sqrt SB.C_A * (2 : ℝ) ^ Depth.zexp l j := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (3 * (nTrDepth l j : ℝ)) := by
    rw [Real.one_le_sqrt]
    have hn : (1 : ℝ) ≤ nTrDepth l j := by exact_mod_cast nTrDepth_pos l j
    linarith
  calc (wDepth SB.bank hl j : ℝ)
      = (wDepth SB.bank hl j : ℝ) * 1 := (mul_one _).symm
    _ ≤ (wDepth SB.bank hl j : ℝ) * Real.sqrt (3 * (nTrDepth l j : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ Real.sqrt SB.C_A * (2 : ℝ) ^ Depth.zexp l j :=
        SB.wDepth_mul_sqrt_nTr_le hl hj

/-- Root width bound `w_0 ≤ √C_A * 2^l`. -/
theorem wDepth_zero_le (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) :
    (wDepth SB.bank hl 0 : ℝ) ≤ Real.sqrt SB.C_A * (2 : ℝ) ^ l := by
  simpa [Depth.zexp_zero] using SB.wDepth_le hl (Nat.zero_le _)

/-- Height-indexed width bound for `1 ≤ H ≤ kk l + 1`. -/
theorem wLevH_le (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) {H : ℕ}
    (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l + 1) :
    (wLevH SB.bank hl H : ℝ) ≤
      Real.sqrt SB.C_A * (2 : ℝ) ^ Depth.zexp l (Depth.kk l + 1 - H) :=
  SB.wDepth_le hl (by omega)

/-- This result holds under the hypotheses of `Graded.Prop21.ScheduleBanks.route_work_le`. Routing scatter work bound `2 (k 2^k) + 3 Rb ≤ C_anc * Rb` directly from `anc_le`. -/
theorem route_work_le (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l)
    (j : ℕ) (hj : j < Depth.kk l) :
    2 * ((SB.bank hl j hj).rt.k * 2 ^ (SB.bank hl j hj).rt.k) + 3 * (SB.bank hl j hj).Rb ≤
      SB.C_anc * (SB.bank hl j hj).Rb := by
  have hanc := SB.anc_le hl j hj
  unfold Bank.BatchW.ancN at hanc
  have hle : ∀ E A R : ℕ, 2 * A + 3 * R ≤ E + 2 * (A + 3 * R) := fun _ _ _ => by omega
  exact (hle _ _ _).trans hanc

end ScheduleBanks

end Graded.Prop21
