import GradedSynthesis.Level.WLevel

/-!
# The phase widths of every level and the bit estimate (Eqs. (186), (190) and Lemma 7.3)

For `l ≥ 4095` the common phase width at depth `j ≤ k` is `ww l j = w_j`: the lookup width
`w_k` of Eq. (186) at the last internal level and `w_j = R_j w_{j+1}` for `j < k` (Eq. (190)), so
`w_j = w_k ∏_{j ≤ i < k} R_i`. The root has width `wroot l = R_root w_0`.

A program at depth `j` exposes `3 H_j` phase occurrences of width `w_j` to its parent;
`PP l j = 3 H_j w_j²` is their number of coefficients (`A_j^bits`, the count of Eq. (198)).

* `PP_kk`: `A_k^bits = 6 s_k w_k² ≤ 12 s_k M_k K = 252 z_k²` (Eq. (199)).
* `PP_rec`: **Eq. (200)** in integer form, `u_j q_j A_j ≤ (u_j + C_side)(q_j + 2) D_j² A_{j+1}` for
  `j < k`, i.e. `A_j ≤ (1 + C_side/u_j)(1 + 2/q_j) D_j² A_{j+1}`: the factor three of the calls
  cancels the factor three of the triples.
* `sum_inv_uu_le`: `Σ_{j ≤ i < k} 1/u_i ≤ 19/324`, since `u_i ≥ 36 (1.9)^i`.
* `PP_le`: **the bit estimate** `A_j^bits ≤ C_W1 z_j²` at every depth `j ≤ k` (the conclusion
  drawn from Eq. (200), as in Eq. (203)), with the explicit constant
  `C_W1 = ⌈252 exp ((C_side + 2) · 19/324)⌉`; `three_s_w_sq_le` is the form
  `3 s_j w_j² ≤ C_W1 z_j²` used in Section 7.4.
* `wroot_le`: the root width is `O(d)`: `w_root ≤ 3 · 2^{77} C_W1 d`.
-/

namespace Graded.Level.Pub

open Finset Depth

variable {l : ℕ}

/-! ### Widths -/

/-- **The common phase width at depth `j ≤ k`**: `w_j = w_k ∏_{j ≤ i < k} R_i`, i.e. `w_k` of
Eq. (186) and `w_j = R_j w_{j+1}` for `j < k`. -/
noncomputable def ww (l j : ℕ) : ℕ := wk l * ∏ i ∈ Ico j (kk l), RR l i

/-- **The root width** `w_root = R_root w_0`. -/
noncomputable def wroot (l : ℕ) : ℕ := RRroot l * ww l 0

lemma ww_kk (l : ℕ) : ww l (kk l) = wk l := by simp [ww]

lemma ww_succ {j : ℕ} (hj : j < kk l) : ww l j = RR l j * ww l (j + 1) := by
  unfold ww
  rw [prod_eq_prod_Ico_succ_bot hj]
  ring

lemma ww_pos (l j : ℕ) : 0 < ww l j := by
  unfold ww
  have := wk_pos l
  have : 0 < ∏ i ∈ Ico j (kk l), RR l i := prod_pos fun i _ => RR_pos l i
  positivity

/-- `R_j ≤ w_j` for `j < k`. -/
lemma RR_le_ww {j : ℕ} (hj : j < kk l) : RR l j ≤ ww l j := by
  rw [ww_succ hj]
  exact Nat.le_mul_of_pos_right _ (ww_pos l (j + 1))

/-! ### The bit recursion -/

/-- `A_j^bits = 3 H_j w_j²`: the coefficients of the phase occurrences exposed by one program at
depth `j` to its parent. -/
noncomputable def PP (l j : ℕ) : ℕ := 3 * HH l j * ww l j ^ 2

/-- `z_k = D_k b`. -/
lemma zexp_kk_eq (hl : 4095 ≤ l) : zexp l (kk l) = uu l (kk l) + bexp l := by
  rw [zexp_succ hl le_rfl, zexp_leaf]

/-- **The last internal level (Eq. (199))**: `A_k^bits = 6 s_k w_k² ≤ 252 z_k²`. -/
theorem PP_kk (hl : 4095 ≤ l) : PP l (kk l) ≤ 252 * (2 ^ zexp l (kk l)) ^ 2 := by
  have hw := wk_sq_le hl
  have h1 := fc_add_ae hl (le_refl (kk l))
  unfold PP
  rw [HH_kk, ww_kk, zexp_kk_eq hl]
  have e : 252 * (2 ^ (uu l (kk l) + bexp l)) ^ 2 =
      12 * (2 ^ fc l (kk l) * 2 ^ ae l (kk l)) * Round.KL l := by
    rw [← pow_add, h1, Round.KL]
    ring
  rw [e]
  calc 3 * (2 * 2 ^ fc l (kk l)) * wk l ^ 2 = 6 * 2 ^ fc l (kk l) * wk l ^ 2 := by ring
    _ ≤ 6 * 2 ^ fc l (kk l) * (2 * 2 ^ ae l (kk l) * Round.KL l) := Nat.mul_le_mul_left _ hw
    _ = 12 * (2 ^ fc l (kk l) * 2 ^ ae l (kk l)) * Round.KL l := by ring

/-- **Eq. (200)**: `u_j q_j A_j ≤ (u_j + C_side)(q_j + 2) D_j² A_{j+1}` for `j < k`. -/
theorem PP_rec (hl : 4095 ≤ l) {j : ℕ} (hj : j < kk l) :
    uu l j * qq l j * PP l j ≤
      (uu l j + Cside) * (qq l j + 2) * 2 ^ (2 * uu l j) * PP l (j + 1) := by
  have hR := RR_sq_le hl hj
  have hG := qq_G_hv hl hj.le
  unfold PP
  rw [HH_of_lt hj, ww_succ hj]
  calc uu l j * qq l j * (3 * 2 ^ fc l j * (RR l j * ww l (j + 1)) ^ 2)
      = 3 * 2 ^ fc l j * qq l j * (uu l j * RR l j ^ 2) * ww l (j + 1) ^ 2 := by ring
    _ ≤ 3 * 2 ^ fc l j * qq l j * ((uu l j + Cside) * (2 ^ ge l j * hv l j)) *
          ww l (j + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR)
    _ = 3 * (uu l j + Cside) * (qq l j * (2 ^ ge l j * hv l j) * 2 ^ fc l j) *
          ww l (j + 1) ^ 2 := by ring
    _ = (uu l j + Cside) * (qq l j + 2) * 2 ^ (2 * uu l j) *
          (3 * HH l (j + 1) * ww l (j + 1) ^ 2) := by rw [hG]; ring

/-! ### Summing the extra factors -/

/-- `1/u_i ≤ (1/36)(10/19)^i` along the schedule. -/
lemma inv_uu_le (hl : 4095 ≤ l) {i : ℕ} (hi : i ≤ kk l) :
    (1 : ℝ) / uu l i ≤ 1 / 36 * (10 / 19) ^ i := by
  have h := (ratios hl).geom i hi
  have hr : (36 : ℝ) * 19 ^ i ≤ uu l i * 10 ^ i := by exact_mod_cast h
  have hu : (0 : ℝ) < uu l i := by have := u_ge hl hi; positivity
  rw [div_le_iff₀ hu, div_pow]
  have h19 : (0 : ℝ) < 19 ^ i := by positivity
  rw [show 1 / 36 * ((10 : ℝ) ^ i / 19 ^ i) * uu l i = (uu l i * 10 ^ i) / (36 * 19 ^ i) by
    field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **`Σ_{j ≤ i < k} 1/u_i ≤ 19/324`** along the schedule. -/
lemma sum_inv_uu_le (hl : 4095 ≤ l) (j : ℕ) :
    ∑ i ∈ Ico j (kk l), (1 : ℝ) / uu l i ≤ 19 / 324 := by
  have hsub : Ico j (kk l) ⊆ range (kk l) := by
    intro i hi
    simp only [mem_Ico, mem_range] at hi ⊢
    exact hi.2
  calc ∑ i ∈ Ico j (kk l), (1 : ℝ) / uu l i ≤ ∑ i ∈ range (kk l), (1 : ℝ) / uu l i :=
        sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity
    _ ≤ ∑ i ∈ range (kk l), (1 / 36 * (10 / 19 : ℝ) ^ i) :=
        sum_le_sum fun i hi => inv_uu_le hl (mem_range.1 hi).le
    _ = 1 / 36 * ∑ i ∈ Ico 0 (kk l), (10 / 19 : ℝ) ^ i := by rw [← mul_sum, range_eq_Ico]
    _ ≤ 1 / 36 * ((10 / 19 : ℝ) ^ 0 / (1 - 10 / 19)) := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 19 / 324 := by norm_num

/-- The exponent of the extra factors below depth `j`:
`S_j = Σ_{j ≤ i < k} (C_side/u_i + 2/q_i)`. -/
noncomputable def SS (l j : ℕ) : ℝ := ∑ i ∈ Ico j (kk l), ((Cside : ℝ) / uu l i + 2 / qq l i)

lemma SS_le (hl : 4095 ≤ l) (j : ℕ) : SS l j ≤ (Cside + 2) * (19 / 324) := by
  unfold SS
  calc ∑ i ∈ Ico j (kk l), ((Cside : ℝ) / uu l i + 2 / qq l i)
      ≤ ∑ i ∈ Ico j (kk l), ((Cside + 2 : ℝ) * (1 / uu l i)) := by
        apply sum_le_sum
        intro i hi
        have hi' : i ≤ kk l := (mem_Ico.1 hi).2.le
        have hu : (0 : ℝ) < uu l i := by have := u_ge hl hi'; positivity
        have hq : (uu l i : ℝ) ≤ qq l i := by
          have h1 := sq_le_qq l i
          have h2 : uu l i ≤ uu l i ^ 2 := by nlinarith
          exact_mod_cast h2.trans h1
        have : (2 : ℝ) / qq l i ≤ 2 / uu l i := div_le_div_of_nonneg_left (by norm_num) hu hq
        have e : (Cside + 2 : ℝ) * (1 / uu l i) = Cside / uu l i + 2 / uu l i := by ring
        rw [e]
        linarith
    _ = (Cside + 2 : ℝ) * ∑ i ∈ Ico j (kk l), (1 : ℝ) / uu l i := by rw [mul_sum]
    _ ≤ (Cside + 2) * (19 / 324) := by
        gcongr
        exact sum_inv_uu_le hl j

/-- `u + C ≤ u e^{C/u}`. -/
lemma add_le_mul_exp {u C : ℝ} (hu : 0 < u) : u + C ≤ u * Real.exp (C / u) := by
  have h1 := Real.add_one_le_exp (C / u)
  calc u + C = u * (C / u + 1) := by field_simp; ring
    _ ≤ u * Real.exp (C / u) := mul_le_mul_of_nonneg_left h1 hu.le

/-- The bit estimate with the extra factors kept: `A_j^bits ≤ 252 e^{S_j} z_j²` for `j ≤ k`. -/
theorem PP_le_exp (hl : 4095 ≤ l) :
    ∀ t ≤ kk l, (PP l (kk l - t) : ℝ) ≤ 252 * Real.exp (SS l (kk l - t)) * 4 ^ zexp l (kk l - t) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.sub_zero, SS, Ico_self, sum_empty, Real.exp_zero, mul_one]
    have h := PP_kk hl
    have h' : (PP l (kk l) : ℝ) ≤ 252 * ((2 : ℝ) ^ zexp l (kk l)) ^ 2 := by exact_mod_cast h
    rw [← pow_mul, mul_comm (zexp l (kk l)), pow_mul] at h'
    norm_num at h'
    exact h'
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    set j := kk l - (t + 1) with hjdef
    have hj : j < kk l := by omega
    have hj1 : kk l - t = j + 1 := by omega
    rw [hj1] at ih'
    have hu : (0 : ℝ) < uu l j := by have := u_ge hl hj.le; positivity
    have hq : (0 : ℝ) < qq l j := by have := qq_pos l j; positivity
    have hrec : (uu l j : ℝ) * qq l j * PP l j ≤
        (uu l j + Cside) * (qq l j + 2) * 2 ^ (2 * uu l j) * PP l (j + 1) := by
      exact_mod_cast PP_rec hl hj
    have hS : SS l j = ((Cside : ℝ) / uu l j + 2 / qq l j) + SS l (j + 1) := by
      unfold SS
      rw [sum_eq_sum_Ico_succ_bot hj]
    have hz : (4 : ℝ) ^ zexp l j = 2 ^ (2 * uu l j) * 4 ^ zexp l (j + 1) := by
      rw [zexp_succ hl hj.le, pow_add, pow_mul]
      norm_num
    have h1 := add_le_mul_exp (C := (Cside : ℝ)) hu
    have h2 := add_le_mul_exp (C := (2 : ℝ)) hq
    have key : ((uu l j : ℝ) * qq l j) * PP l j ≤
        ((uu l j : ℝ) * qq l j) * (252 * Real.exp (SS l j) * 4 ^ zexp l j) := by
      calc ((uu l j : ℝ) * qq l j) * PP l j
          ≤ (uu l j + Cside) * (qq l j + 2) * 2 ^ (2 * uu l j) * PP l (j + 1) := hrec
        _ ≤ (uu l j * Real.exp (Cside / uu l j)) * (qq l j * Real.exp (2 / qq l j)) *
              2 ^ (2 * uu l j) * (252 * Real.exp (SS l (j + 1)) * 4 ^ zexp l (j + 1)) := by
            gcongr
        _ = ((uu l j : ℝ) * qq l j) * (252 * Real.exp (SS l j) * 4 ^ zexp l j) := by
            rw [hS, hz, Real.exp_add, Real.exp_add]
            ring
    exact le_of_mul_le_mul_left key (by positivity)

/-- The constant of the bit estimate: `C_W1 = ⌈252 exp ((C_side + 2) · 19/324)⌉`. -/
noncomputable def CW1 : ℕ := ⌈252 * Real.exp ((Cside + 2) * (19 / 324))⌉₊

lemma one_le_CW1 : 1 ≤ CW1 := by
  unfold CW1
  have h1 : (1 : ℝ) ≤ Real.exp ((Cside + 2) * (19 / 324)) := Real.one_le_exp (by positivity)
  have h2 : (1 : ℝ) ≤ 252 * Real.exp ((Cside + 2) * (19 / 324)) := by linarith
  exact Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    rw [Nat.ceil_eq_zero] at h0
    linarith)

/-- **The bit estimate (Lemma 7.3)**: at every depth `j ≤ k`, the coefficients exposed by one
program satisfy `A_j^bits = 3 H_j w_j² ≤ C_W1 z_j²`; the extra factors of Eq. (201) have a
bounded product. -/
theorem PP_le (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) : PP l j ≤ CW1 * (2 ^ zexp l j) ^ 2 := by
  have h := PP_le_exp hl (kk l - j) (by omega)
  rw [show kk l - (kk l - j) = j by omega] at h
  have hS := SS_le hl j
  have h4 : (4 : ℝ) ^ zexp l j = ((2 : ℝ) ^ zexp l j) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hc : 252 * Real.exp (SS l j) ≤ (CW1 : ℝ) := by
    unfold CW1
    calc 252 * Real.exp (SS l j) ≤ 252 * Real.exp ((Cside + 2) * (19 / 324)) := by
          gcongr
      _ ≤ _ := Nat.le_ceil _
  have : (PP l j : ℝ) ≤ CW1 * ((2 : ℝ) ^ zexp l j) ^ 2 := by
    rw [h4] at h
    calc (PP l j : ℝ) ≤ 252 * Real.exp (SS l j) * ((2 : ℝ) ^ zexp l j) ^ 2 := h
      _ ≤ CW1 * ((2 : ℝ) ^ zexp l j) ^ 2 := by gcongr
  exact_mod_cast this

/-- **The bit estimate in the form used in Section 7.4**: `3 s_j w_j² ≤ C_W1 z_j²` at every depth
`j ≤ k`. -/
theorem three_s_w_sq_le (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) :
    3 * 2 ^ fc l j * ww l j ^ 2 ≤ CW1 * (2 ^ zexp l j) ^ 2 := by
  have h := PP_le hl hj
  have h2 := le_HH l j
  unfold PP at h
  calc 3 * 2 ^ fc l j * ww l j ^ 2 ≤ 3 * HH l j * ww l j ^ 2 := by gcongr
    _ ≤ _ := h

/-- `x² ≤ A y²` gives `x ≤ A y`. -/
lemma le_mul_of_sq_le {x y A : ℕ} (h : x ^ 2 ≤ A * y ^ 2) : x ≤ A * y := by
  by_contra hc
  push Not at hc
  have h1 : (A * y) ^ 2 < x ^ 2 := Nat.pow_lt_pow_left hc (by norm_num)
  have h2 : A * y ^ 2 ≤ (A * y) ^ 2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) A)
  omega

/-- The constant of the root width. -/
noncomputable def CWroot : ℕ := 3 * 2 ^ 77 * CW1

/-- **The root width is `O(d)`**: `w_root = 3 s_0 w_0 ≤ 3 · 2^{77} C_W1 d`. -/
theorem wroot_le (hl : 4095 ≤ l) : wroot l ≤ CWroot * 2 ^ l := by
  have h := three_s_w_sq_le hl (j := 0) (Nat.zero_le _)
  rw [zexp_zero] at h
  have hs := Nat.pow_le_pow_right (by norm_num : 0 < 2) (fc_zero_le hl)
  have hsq : wroot l ^ 2 ≤ CWroot * (2 ^ l) ^ 2 := by
    unfold wroot
    rw [RRroot_eq, hroot_eq hl]
    calc (3 * 2 ^ fc l 0 * ww l 0) ^ 2 = 3 * 2 ^ fc l 0 * (3 * 2 ^ fc l 0 * ww l 0 ^ 2) := by
          ring
      _ ≤ 3 * 2 ^ 77 * (CW1 * (2 ^ l) ^ 2) := Nat.mul_le_mul (by omega) h
      _ = CWroot * (2 ^ l) ^ 2 := by unfold CWroot; ring
  exact le_mul_of_sq_le hsq

end Graded.Level.Pub
