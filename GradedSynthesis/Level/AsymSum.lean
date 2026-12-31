import GradedSynthesis.Level.AsymPoly

/-!
# The sums over the invocations of the plans of the schedule (Eqs. (207)–(209))

For `l ≥ 4095`, the plan `Pub.plan l` and `k = kk l`, an invocation at depth `j ≤ k` has height
`k - j + 1`, width `w'_j = wid (k - j + 1)` (the root width `w_root` at `j = 0`, `w_{j-1}` below)
and its supply has the decoders and the router of the caller depth `j - 1`. This file collects the
sums over the `E_j` invocations at every depth:

* `sum_EE_II_le`: `Σ_{j ≤ k} E_j 2^{I_j} ≤ 2d` (Eq. (209));
* `sum_EE_wid_le`: `Σ_{j ≤ k} E_j w'_j ≤ (C_W2 + C_root) d` (Eq. (207)), `EE_leaf_wid_le`: the
  leaf-level calls, `E_{k+1} w_0 ≤ C_W2 d`; `sum_wid_le`, `sum_wid_child_le`: without
  multiplicities, `Σ_{j ≤ k} w'_j ≤ (C_W2 + C_root) d` and `Σ_{j ≤ k} wid (k - j) ≤ C_W2 d`;
* `sum_EE_dec_le`: the decoders of the supplies, `Σ_{j ≤ k} E_j (M + q²) ≤ C_W5 d + 2`;
* `rt_le_plan`: the routers, `k_r 2^{k_r} ≤ C_rt' R_b` at every height `h ≤ k`;
* `M_le_II`, `two_pow_II_le_d`: the groups of an invocation at depth `j` are at most `2^{I_j}`,
  and `n 2^{I_j} ≤ d`;
* `wroot_ge`: the root width is at least `2^{⌊l/5⌋}` (the leaf width alone is).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

open Prog Round Depth Pub

/-- The constant of the routers at every height: `C_rt + 360 · 2^{77}`. -/
@[irreducible] noncomputable def Crt' : ℕ := Crt + 360 * 2 ^ 77

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- **The routers of the plan**: `k 2^k ≤ C_rt' R_b` at every height `h ≤ k`. -/
lemma rt_le_plan {h : ℕ} (hh : h ≤ kk l) :
    ((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k ≤ Crt' * ((plan l).sp h).Rb := by
  rcases Nat.lt_or_ge h (kk l) with h1 | h1
  · exact (plan_rt_le hl h1).trans (Nat.mul_le_mul_right _ (by unfold Crt'; omega))
  · have e : h = kk l := by omega
    subst e
    exact (plan_rt_top_le hl).trans (Nat.mul_le_mul_right _ (by unfold Crt'; omega))

/-- `w k_r 2^{k_r} ≤ C_rt' w'`. -/
lemma wid_rt_le {h : ℕ} (hh : h ≤ kk l) :
    (plan l).wid h * (((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k) ≤
      Crt' * (plan l).wid (h + 1) := by
  have := rt_le_plan hl hh
  calc (plan l).wid h * (((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k) ≤
      (plan l).wid h * (Crt' * ((plan l).sp h).Rb) := Nat.mul_le_mul_left _ this
    _ = Crt' * (((plan l).sp h).Rb * (plan l).wid h) := by ring
    _ = Crt' * (plan l).wid (h + 1) := rfl

/-- **The indicators of all invocations** (Eq. (209)): `Σ_{j ≤ k} E_j 2^{I_j} ≤ 2d`. -/
theorem sum_EE_II_le : ∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j ≤ 2 * 2 ^ l := by
  have h := sum_le_card_nsmul (range (kk l + 1)) (fun j => EE l j * 2 ^ II l j)
    ((l + 1) ^ 3 * 4 ^ LL l) fun j hj => EE_two_pow_II_le hl (by have := mem_range.1 hj; omega)
  rw [card_range, smul_eq_mul] at h
  have hk := kk_le l
  have h4 := pow_four_mul_le hl
  calc _ ≤ (kk l + 1) * ((l + 1) ^ 3 * 4 ^ LL l) := h
    _ ≤ (2 * (l + 1)) * ((l + 1) ^ 3 * 4 ^ LL l) := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * ((l + 1) ^ 4 * 4 ^ LL l) := by ring
    _ ≤ 2 * 2 ^ l := Nat.mul_le_mul_left _ h4

/-- **The largest indicator set, with a factor `n`**: `n 2^{I_j} ≤ d` for `j ≤ k`. -/
lemma two_pow_II_le_d {j : ℕ} (hj : j ≤ kk l) : (l + 1) * 2 ^ II l j ≤ 2 ^ l := by
  have h1 := EE_two_pow_II_le hl hj
  have h2 : 2 ^ II l j ≤ EE l j * 2 ^ II l j := Nat.le_mul_of_pos_left _ (EE_pos l j)
  have h4 := pow_four_mul_le hl
  calc (l + 1) * 2 ^ II l j ≤ (l + 1) * ((l + 1) ^ 3 * 4 ^ LL l) :=
        Nat.mul_le_mul_left _ (h2.trans h1)
    _ = (l + 1) ^ 4 * 4 ^ LL l := by ring
    _ ≤ 2 ^ l := h4

/-- The width of the invocation at depth `j + 1 ≤ k` is `w_j`. -/
lemma wid_depth {i : ℕ} (hi : i < kk l) : (plan l).wid (kk l - (i + 1) + 1) = ww l i := by
  rw [plan_wid' hl (j := i) (by omega)]

/-- **The widths of all invocations** (Eq. (207)): `Σ_{j ≤ k} E_j w'_j ≤ (C_W2 + C_root) d`. -/
theorem sum_EE_wid_le :
    ∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1) ≤ (CW2 + CWroot) * 2 ^ l := by
  rw [sum_range_succ']
  have h0 : EE l 0 * (plan l).wid (kk l - 0 + 1) ≤ CWroot * 2 ^ l := by
    rw [EE_zero, one_mul, Nat.sub_zero]; exact plan_wid_top_le hl
  have h1 : ∑ i ∈ range (kk l), EE l (i + 1) * (plan l).wid (kk l - (i + 1) + 1) ≤ CW2 * 2 ^ l := by
    calc ∑ i ∈ range (kk l), EE l (i + 1) * (plan l).wid (kk l - (i + 1) + 1) =
        ∑ i ∈ range (kk l), EE l (i + 1) * ww l i := by
          refine sum_congr rfl fun i hi => ?_
          rw [wid_depth hl (mem_range.1 hi)]
      _ ≤ ∑ i ∈ range (kk l + 1), EE l (i + 1) * ww l i :=
          sum_le_sum_of_subset (range_subset_range.2 (Nat.le_succ _))
      _ ≤ CW2 * 2 ^ l := sum_EE_ww_le hl
  calc _ ≤ CW2 * 2 ^ l + CWroot * 2 ^ l := Nat.add_le_add h1 h0
    _ = (CW2 + CWroot) * 2 ^ l := by ring

/-- **The leaf-level calls**: `E_{k+1} w_0 ≤ C_W2 d`. -/
theorem EE_leaf_wid_le : EE l (kk l + 1) * (plan l).wid 0 ≤ CW2 * 2 ^ l := by
  have h := sum_EE_ww_le hl
  rw [sum_range_succ] at h
  have e : (plan l).wid 0 = ww l (kk l) := plan_wid' hl (by omega)
  rw [e]
  omega

/-- The widths of the invocations without multiplicities. -/
theorem sum_wid_le :
    ∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j + 1) ≤ (CW2 + CWroot) * 2 ^ l :=
  (sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (EE_pos l j)).trans (sum_EE_wid_le hl)

/-- The widths of the child calls without multiplicities: `Σ_{j ≤ k} wid (k - j) ≤ C_W2 d`. -/
theorem sum_wid_child_le :
    ∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j) ≤ CW2 * 2 ^ l := by
  calc ∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j) = ∑ j ∈ range (kk l + 1), ww l j := by
        refine sum_congr rfl fun j hj => ?_
        exact plan_wid' hl (by have := mem_range.1 hj; omega)
    _ ≤ CW2 * 2 ^ l := sum_ww_le hl

/-- The groups and entries of the root supply. -/
lemma dec_top : ((plan l).sp (kk l)).M + ((plan l).sp (kk l)).q * ((plan l).sp (kk l)).q = 2 := by
  rw [plan_M_top hl, plan_q_top hl]

/-- **The decoders of all supplies**: `Σ_{j ≤ k} E_j (M + q²) ≤ C_W5 d + 2`. -/
theorem sum_EE_dec_le :
    ∑ j ∈ range (kk l + 1), EE l j * (((plan l).sp (kk l - j)).M +
      ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q) ≤ CW5 * 2 ^ l + 2 := by
  rw [sum_range_succ']
  have h0 : EE l 0 * (((plan l).sp (kk l - 0)).M +
      ((plan l).sp (kk l - 0)).q * ((plan l).sp (kk l - 0)).q) = 2 := by
    rw [EE_zero, one_mul, Nat.sub_zero, dec_top hl]
  rw [h0]
  have hD := plan_sum_decoders_le hl
  rw [← sum_range_reflect] at hD
  have h1 : ∑ i ∈ range (kk l), EE l (i + 1) * (((plan l).sp (kk l - (i + 1))).M +
      ((plan l).sp (kk l - (i + 1))).q * ((plan l).sp (kk l - (i + 1))).q) ≤
      ∑ j ∈ range (kk l), EE l (kk l - (kk l - 1 - j)) * (((plan l).sp (kk l - 1 - j)).M +
        ((plan l).sp (kk l - 1 - j)).q ^ 2 +
        ((plan l).sp (kk l - 1 - j)).rt.k * 2 ^ ((plan l).sp (kk l - 1 - j)).rt.k) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [show kk l - (kk l - 1 - i) = i + 1 by omega, show kk l - 1 - i = kk l - (i + 1) by omega,
      sq]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  omega

/-- **The groups of an invocation at depth `j`** are at most `2^{I_j}`. -/
lemma M_le_II {j : ℕ} (hj : j ≤ kk l) : ((plan l).sp (kk l - j)).M ≤ 2 ^ II l j := by
  rcases j with _ | j
  · rw [Nat.sub_zero, plan_M_top hl]; exact Nat.one_le_two_pow
  · rw [plan_M' hl (j := j) (by omega), II_succ]
    have h1 := ee_le_ae hl (j := j) (by omega)
    have h2 : ge l j ≤ ae l j := by unfold ge; omega
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The leaf width is large**: `2^{⌊l/5⌋} ≤ w_k`, since `w_k² ≥ M_k ≥ 2^{u_k}` and
`u_k = l - L - bexp ≥ 2 ⌊l/5⌋`. -/
lemma wk_ge : 2 ^ (l / 5) ≤ wk l := by
  have h1 := alo_add_ahi hl
  have h2 := uu_le_ae hl (j := kk l) le_rfl
  have h3 := uu_kk l
  have h4 := LL_le l
  have h5 := bexp_small hl
  have hA : 2 ^ ahi l ≤ wk l := le_max_left _ _
  have hB : 2 ^ alo l ≤ wk l :=
    (Nat.le_mul_of_pos_right _ (KL_pos l)).trans (le_max_right _ _)
  rcases le_total (l / 5) (ahi l) with h | h
  · exact (Nat.pow_le_pow_right (by norm_num) h).trans hA
  · exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hB

/-- **The root width is large**: `2^{⌊l/5⌋} ≤ w_root`. -/
lemma wroot_ge : 2 ^ (l / 5) ≤ (plan l).wid (kk l + 1) := by
  have h1 := wk_ge hl
  have h2 : (plan l).wid 0 ≤ (plan l).wid (kk l + 1) := plan_wid_mono _ (Nat.zero_le _)
  rw [plan_wid_zero hl] at h2
  exact h1.trans h2

end Level

end Graded
