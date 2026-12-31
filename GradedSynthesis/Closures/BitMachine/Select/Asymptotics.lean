import GradedSynthesis.Closures.BitMachine.Select.WorkBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Log monotonicity, unconditional ratio bound, and uniform 3-bound discharge

Clean analytic bounds for all `l ≥ 4095` and all `L : ℕ` (with `Lr := (L + 1) / 2`, `Lc := L / 2`,
`Mr = 2 ^ Lr`, `Mc = 2 ^ Lc`), with NO `M_c < d` vs `M_c ≥ d` case split and NO lower bound on `w0`:

* `div_logb_mono`: `MonotoneOn (fun x : ℝ => x / Real.logb 2 (2 + x)) (Set.Ici 0)` (elementary
  two-line proof via `Real.log_le_sub_one_of_pos`, no calculus);
* `logb_root_grid_bound` (and rectangular `logb_root_grid_bound_rect`): uniform bound for all
  `L ≥ 0` (including `L = 0, 1`) and all `0 ≤ w0 ≤ C0 * 2^l`;
* `logb_ratio_le`: unconditional `Real.logb 2 (2 + 2^l * 2^L) / Real.logb 2 (2 + 2^Lc) ≤ l + 3`;
* `extRead_op_bound` (and `extRead_single_le`): corollary of `logb_ratio_le` + `indVol_times_log_le`;
* `sqrt_term_le_op_budget`: `2^l * √(2^L) ≤ 4 * ((2^l)^2 * 2^L / log₂(2 + 2^l * 2^L))`;
* `discharge_three_bounds`: master lemma producing ONE constant `Csel ≥ 1` (depending only on the
  component constants, independent of `l, L`) satisfying all three inequalities of `Round.SelectWith`.
-/

namespace Graded

namespace Prop21

open Depth

/-! ### 1. Monotonicity of `x ↦ x / log₂(2 + x)` on `[0, ∞)` -/

/-- `x ↦ x / log₂(2 + x)` is monotone on `[0, ∞)`. -/
theorem div_logb_mono : MonotoneOn (fun x : ℝ => x / Real.logb 2 (2 + x)) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have h2x : 0 < 2 + x := by linarith
  have h2y : 0 < 2 + y := by linarith
  have hlx : 0 < Real.log (2 + x) := Real.log_pos (by linarith)
  have hly : 0 < Real.log (2 + y) := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (2 + y) - Real.log (2 + x) ≤ (y - x) / (2 + x) := by
    rw [← Real.log_div h2y.ne' h2x.ne']
    calc Real.log ((2 + y) / (2 + x)) ≤ (2 + y) / (2 + x) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos h2y h2x)
      _ = (y - x) / (2 + x) := by field_simp; ring
  have h2 : x / (2 + x) ≤ Real.log (2 + x) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.2 h2x)
    rw [Real.log_inv] at hinv
    have h3 : x / (2 + x) ≤ 1 - (2 + x)⁻¹ := by
      rw [← one_div, le_sub_iff_add_le, ← add_div, div_le_one h2x]
      linarith
    linarith
  have hdiff : x * (Real.log (2 + y) - Real.log (2 + x)) ≤ (y - x) * Real.log (2 + x) := by
    calc x * (Real.log (2 + y) - Real.log (2 + x))
        ≤ x * ((y - x) / (2 + x)) := mul_le_mul_of_nonneg_left h1 hx
      _ = (y - x) * (x / (2 + x)) := by ring
      _ ≤ (y - x) * Real.log (2 + x) := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hxy)
  have hmul : x * Real.log (2 + y) ≤ y * Real.log (2 + x) := by linarith
  have hdiv : x / Real.log (2 + x) ≤ y / Real.log (2 + y) := by
    rw [div_le_div_iff₀ hlx hly]
    exact hmul
  simp only [Real.logb, div_div_eq_mul_div]
  calc x * Real.log 2 / Real.log (2 + x) = (x / Real.log (2 + x)) * Real.log 2 := by ring
    _ ≤ (y / Real.log (2 + y)) * Real.log 2 := mul_le_mul_of_nonneg_right hdiv hl2.le
    _ = y * Real.log 2 / Real.log (2 + y) := by ring

/-! ### 2. Grid exponent helpers & `logb_root_grid_bound` -/

lemma two_pow_Lr_mul_Lc (L : ℕ) :
    (2 : ℝ) ^ ((L + 1) / 2) * (2 : ℝ) ^ (L / 2) = (2 : ℝ) ^ L := by
  rw [← pow_add, show (L + 1) / 2 + L / 2 = L by omega]

lemma two_pow_L_le_two_mul_sq_Lc (L : ℕ) :
    (2 : ℝ) ^ L ≤ 2 * ((2 : ℝ) ^ (L / 2)) ^ 2 := by
  rw [← pow_mul, mul_comm (L / 2) 2, ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma two_pow_Lc_le_sqrt (L : ℕ) : (2 : ℝ) ^ (L / 2) ≤ Real.sqrt ((2 : ℝ) ^ L) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← pow_mul, mul_comm (L / 2) 2]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma two_pow_Lr_le_two_sqrt (L : ℕ) : (2 : ℝ) ^ ((L + 1) / 2) ≤ 2 * Real.sqrt ((2 : ℝ) ^ L) := by
  have hsq : ((2 : ℝ) ^ ((L + 1) / 2)) ^ 2 ≤ (2 * Real.sqrt ((2 : ℝ) ^ L)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm ((L + 1) / 2) 2]
    calc (2 : ℝ) ^ (2 * ((L + 1) / 2)) ≤ (2 : ℝ) ^ (L + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 2 ^ 2 * (2 : ℝ) ^ L := by rw [pow_add]; ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

lemma nat_le_two_sqrt_two_pow (L : ℕ) : (L : ℝ) ≤ 2 * Real.sqrt ((2 : ℝ) ^ L) := by
  suffices hnat : L ^ 2 ≤ 4 * 2 ^ L by
    have hR : ((L : ℝ) ^ 2) ≤ (2 * Real.sqrt ((2 : ℝ) ^ L)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact_mod_cast hnat
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg L) (by positivity) two_ne_zero).1 hR
  induction L with
  | zero => norm_num
  | succ L ih =>
    rcases Nat.lt_or_ge L 4 with h | h
    · match L with
      | 0 | 1 | 2 | 3 => norm_num
    · have h1 : (L + 1) ^ 2 ≤ 2 * L ^ 2 := by nlinarith
      calc (L + 1) ^ 2 ≤ 2 * L ^ 2 := h1
        _ ≤ 2 * (4 * 2 ^ L) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (L + 1) := by rw [pow_succ]; ring

lemma logb_two_add_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Real.logb 2 (2 + x) :=
  Real.logb_pos (by norm_num) (by linarith)

lemma logb_two_self : Real.logb 2 2 = 1 := by
  rw [Real.logb, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

lemma logb_two_pow (x : ℝ) (n : ℕ) : Real.logb 2 (x ^ n) = (n : ℝ) * Real.logb 2 x := by
  rw [Real.logb, Real.logb, Real.log_pow, mul_div_assoc]

lemma logb_two_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x * y) = Real.logb 2 x + Real.logb 2 y := by
  rw [Real.logb, Real.logb, Real.logb, Real.log_mul hx hy, add_div]

lemma one_le_logb_two_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.logb 2 (2 + x) := by
  rw [← logb_two_self]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)

/-- Rectangular root-grid linear-map bound, uniform for all `1 ≤ l` and all `L : ℕ` (including
`L = 0, 1`), with no lower bound on `wa, wb`. -/
theorem logb_root_grid_bound_rect {l L : ℕ} (hl : 1 ≤ l) {C0 wa wb : ℝ}
    (hC0 : 1 ≤ C0) (hwa0 : 0 ≤ wa) (hwa : wa ≤ C0 * (2 : ℝ) ^ l)
    (hwb0 : 0 ≤ wb) (hwb : wb ≤ C0 * (2 : ℝ) ^ l) :
    ((2 : ℝ) ^ ((L + 1) / 2) * wa) * ((2 : ℝ) ^ (L / 2) * wb) /
        Real.logb 2 (2 + (2 : ℝ) ^ (L / 2) * wb) ≤
      2 * C0 ^ 2 * (((2 : ℝ) ^ l) ^ 2 * (2 : ℝ) ^ L /
        Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L)) := by
  set Lr := (L + 1) / 2
  set Lc := L / 2
  set d : ℝ := (2 : ℝ) ^ l with hd
  have hd2 : (2 : ℝ) ≤ d := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hl
  have h1 : (2 : ℝ) ^ Lc * wb / Real.logb 2 (2 + (2 : ℝ) ^ Lc * wb) ≤
      C0 * ((2 : ℝ) ^ Lc * d / Real.logb 2 (2 + (2 : ℝ) ^ Lc * d)) := by
    have hmono := div_logb_mono (show (0 : ℝ) ≤ (2 : ℝ) ^ Lc * wb by positivity)
      (show (0 : ℝ) ≤ (2 : ℝ) ^ Lc * (C0 * d) by positivity)
      (mul_le_mul_of_nonneg_left hwb (by positivity))
    have hlog_le : Real.logb 2 (2 + (2 : ℝ) ^ Lc * d) ≤
        Real.logb 2 (2 + (2 : ℝ) ^ Lc * (C0 * d)) := by
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      have hcd : d ≤ C0 * d := le_mul_of_one_le_left (by positivity) hC0
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ Lc by positivity]
    have hlog_pos := logb_two_add_pos (show (0 : ℝ) ≤ (2 : ℝ) ^ Lc * d by positivity)
    calc (2 : ℝ) ^ Lc * wb / Real.logb 2 (2 + (2 : ℝ) ^ Lc * wb)
        ≤ (2 : ℝ) ^ Lc * (C0 * d) / Real.logb 2 (2 + (2 : ℝ) ^ Lc * (C0 * d)) := hmono
      _ ≤ (2 : ℝ) ^ Lc * (C0 * d) / Real.logb 2 (2 + (2 : ℝ) ^ Lc * d) :=
          div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
      _ = C0 * ((2 : ℝ) ^ Lc * d / Real.logb 2 (2 + (2 : ℝ) ^ Lc * d)) := by ring
  have hsq : 2 + d * (2 : ℝ) ^ L ≤ (2 + (2 : ℝ) ^ Lc * d) ^ 2 := by
    have hL := two_pow_L_le_two_mul_sq_Lc L
    have hprod : d * (2 : ℝ) ^ L ≤ ((2 : ℝ) ^ Lc * d) ^ 2 := by
      calc d * (2 : ℝ) ^ L ≤ d * (2 * ((2 : ℝ) ^ Lc) ^ 2) :=
            mul_le_mul_of_nonneg_left hL (by positivity)
        _ ≤ d * (d * ((2 : ℝ) ^ Lc) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd2 (by positivity)) (by positivity)
        _ = ((2 : ℝ) ^ Lc * d) ^ 2 := by ring
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ Lc * d := by positivity
    nlinarith
  have hlog2 : Real.logb 2 (2 + d * (2 : ℝ) ^ L) ≤ 2 * Real.logb 2 (2 + (2 : ℝ) ^ Lc * d) := by
    calc Real.logb 2 (2 + d * (2 : ℝ) ^ L)
        ≤ Real.logb 2 ((2 + (2 : ℝ) ^ Lc * d) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hsq
      _ = 2 * Real.logb 2 (2 + (2 : ℝ) ^ Lc * d) := by
          rw [logb_two_pow]; push_cast; ring
  have hlogD_pos := logb_two_add_pos (show (0 : ℝ) ≤ d * (2 : ℝ) ^ L by positivity)
  have hlogC_pos := logb_two_add_pos (show (0 : ℝ) ≤ (2 : ℝ) ^ Lc * d by positivity)
  have hinv : 1 / Real.logb 2 (2 + (2 : ℝ) ^ Lc * d) ≤
      2 / Real.logb 2 (2 + d * (2 : ℝ) ^ L) := by
    rw [div_le_div_iff₀ hlogC_pos hlogD_pos]
    linarith
  have ha : (2 : ℝ) ^ Lr * wa ≤ C0 * ((2 : ℝ) ^ Lr * d) := by
    calc (2 : ℝ) ^ Lr * wa ≤ (2 : ℝ) ^ Lr * (C0 * d) :=
          mul_le_mul_of_nonneg_left hwa (by positivity)
      _ = C0 * ((2 : ℝ) ^ Lr * d) := by ring
  calc ((2 : ℝ) ^ Lr * wa) * ((2 : ℝ) ^ Lc * wb) / Real.logb 2 (2 + (2 : ℝ) ^ Lc * wb)
      = ((2 : ℝ) ^ Lr * wa) * ((2 : ℝ) ^ Lc * wb / Real.logb 2 (2 + (2 : ℝ) ^ Lc * wb)) := by
        ring
    _ ≤ (C0 * ((2 : ℝ) ^ Lr * d)) *
          (C0 * ((2 : ℝ) ^ Lc * d / Real.logb 2 (2 + (2 : ℝ) ^ Lc * d))) :=
        mul_le_mul ha h1 (div_nonneg (by positivity)
          (logb_two_add_pos (by positivity)).le) (by positivity)
    _ = C0 ^ 2 * (d ^ 2 * ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc)) *
          (1 / Real.logb 2 (2 + (2 : ℝ) ^ Lc * d)) := by ring
    _ = C0 ^ 2 * (d ^ 2 * (2 : ℝ) ^ L) * (1 / Real.logb 2 (2 + (2 : ℝ) ^ Lc * d)) := by
        rw [two_pow_Lr_mul_Lc]
    _ ≤ C0 ^ 2 * (d ^ 2 * (2 : ℝ) ^ L) * (2 / Real.logb 2 (2 + d * (2 : ℝ) ^ L)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * C0 ^ 2 * (d ^ 2 * (2 : ℝ) ^ L / Real.logb 2 (2 + d * (2 : ℝ) ^ L)) := by ring

/-- **Root-grid linear-map bound** for `l ≥ 4095`, `L : ℕ`, `1 ≤ C0`, `0 ≤ w0 ≤ C0 * 2^l`. -/
theorem logb_root_grid_bound {l L : ℕ} (hl : 4095 ≤ l) {C0 w0 : ℝ}
    (hC0 : 1 ≤ C0) (hw0 : 0 ≤ w0) (hw : w0 ≤ C0 * (2 : ℝ) ^ l) :
    (((2 : ℝ) ^ ((L + 1) / 2) * w0) * ((2 : ℝ) ^ (L / 2) * w0)) /
        Real.logb 2 (2 + (2 : ℝ) ^ (L / 2) * w0) ≤
      2 * C0 ^ 2 * (((2 : ℝ) ^ l) ^ 2 * (2 : ℝ) ^ L /
        Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L)) :=
  logb_root_grid_bound_rect (by omega) hC0 hw0 hw hw0 hw

/-! ### 3. Unconditional log ratio (`logb_ratio_le`) -/

/-- **Unconditional log-ratio bound** (no `M_c < d` vs `M_c ≥ d` case split):
`log₂(2 + 2^l * 2^L) / log₂(2 + 2^(L/2)) ≤ l + 3` for all `l, L : ℕ`. -/
theorem logb_ratio_le (l L : ℕ) :
    Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L) /
        Real.logb 2 (2 + (2 : ℝ) ^ (L / 2)) ≤ (l : ℝ) + 3 := by
  set Lc := L / 2
  have h1 : 2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L ≤
      (2 : ℝ) ^ (l + 1) * (2 + (2 : ℝ) ^ Lc) ^ 2 := by
    have hL := two_pow_L_le_two_mul_sq_Lc L
    have hd1 : (1 : ℝ) ≤ (2 : ℝ) ^ (l + 1) := one_le_pow₀ (by norm_num)
    have hprod : (2 : ℝ) ^ l * (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (l + 1) * ((2 : ℝ) ^ Lc) ^ 2 := by
      calc (2 : ℝ) ^ l * (2 : ℝ) ^ L
          ≤ (2 : ℝ) ^ l * (2 * ((2 : ℝ) ^ Lc) ^ 2) :=
            mul_le_mul_of_nonneg_left hL (by positivity)
        _ = (2 : ℝ) ^ (l + 1) * ((2 : ℝ) ^ Lc) ^ 2 := by rw [pow_succ]; ring
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (l + 1) * (2 : ℝ) ^ Lc := by positivity
    nlinarith
  have hlog : Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L) ≤
      ((l : ℝ) + 1) + 2 * Real.logb 2 (2 + (2 : ℝ) ^ Lc) := by
    calc Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L)
        ≤ Real.logb 2 ((2 : ℝ) ^ (l + 1) * (2 + (2 : ℝ) ^ Lc) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      _ = Real.logb 2 ((2 : ℝ) ^ (l + 1)) + Real.logb 2 ((2 + (2 : ℝ) ^ Lc) ^ 2) :=
          logb_two_mul (by positivity) (by positivity)
      _ = ((l : ℝ) + 1) + 2 * Real.logb 2 (2 + (2 : ℝ) ^ Lc) := by
          rw [logb_two_pow, logb_two_pow, logb_two_self]
          push_cast; ring
  have hge1 : 1 ≤ Real.logb 2 (2 + (2 : ℝ) ^ Lc) := one_le_logb_two_add (by positivity)
  have hpos : 0 < Real.logb 2 (2 + (2 : ℝ) ^ Lc) := lt_of_lt_of_le one_pos hge1
  rw [div_le_iff₀ hpos]
  nlinarith

/-! ### 4. External-read operation bound (`extRead_op_bound`) -/

/-- Helper for one external read with `K ≥ 1` bits: `log₂(2 + M_c K) ≥ log₂(2 + M_c)`. -/
lemma extRead_single_le {L : ℕ} {a K : ℝ} (ha : 0 ≤ a) (hK : 1 ≤ K) :
    a * ((2 : ℝ) ^ (L / 2) * K) / Real.logb 2 (2 + (2 : ℝ) ^ (L / 2) * K) ≤
      ((2 : ℝ) ^ (L / 2) / Real.logb 2 (2 + (2 : ℝ) ^ (L / 2))) * (a * K) := by
  have hlog : Real.logb 2 (2 + (2 : ℝ) ^ (L / 2)) ≤
      Real.logb 2 (2 + (2 : ℝ) ^ (L / 2) * K) := by
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    have : (2 : ℝ) ^ (L / 2) ≤ (2 : ℝ) ^ (L / 2) * K := le_mul_of_one_le_right (by positivity) hK
    linarith
  have hpos := logb_two_add_pos (show (0 : ℝ) ≤ (2 : ℝ) ^ (L / 2) by positivity)
  calc a * ((2 : ℝ) ^ (L / 2) * K) / Real.logb 2 (2 + (2 : ℝ) ^ (L / 2) * K)
      ≤ a * ((2 : ℝ) ^ (L / 2) * K) / Real.logb 2 (2 + (2 : ℝ) ^ (L / 2)) :=
        div_le_div_of_nonneg_left (by positivity) hpos hlog
    _ = ((2 : ℝ) ^ (L / 2) / Real.logb 2 (2 + (2 : ℝ) ^ (L / 2))) * (a * K) := by ring

/-- **External-read operation bound:** immediate corollary of `logb_ratio_le` and
`indVol_times_log_le_one` (with `C_I = 1`). -/
theorem extRead_op_bound {l L : ℕ} (hl : 4095 ≤ l) {C1 C2 A_max R_tot : ℝ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hA0 : 0 ≤ A_max) (hA : A_max ≤ C1 * ((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * LL l))
    (hR0 : 0 ≤ R_tot) (hR : R_tot ≤ C2 * (2 : ℝ) ^ l) :
    ((2 : ℝ) ^ ((L + 1) / 2) * (2 : ℝ) ^ (L / 2) / Real.logb 2 (2 + (2 : ℝ) ^ (L / 2))) *
        (A_max * R_tot) ≤
      (C1 * C2) * (((2 : ℝ) ^ l) ^ 2 * (2 : ℝ) ^ L /
        Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L)) := by
  have hrat := logb_ratio_le l L
  have hlgC := logb_two_add_pos (show (0 : ℝ) ≤ (2 : ℝ) ^ (L / 2) by positivity)
  have hlgD := logb_two_add_pos (show (0 : ℝ) ≤ (2 : ℝ) ^ l * (2 : ℝ) ^ L by positivity)
  have hinv : 1 / Real.logb 2 (2 + (2 : ℝ) ^ (L / 2)) ≤
      ((l : ℝ) + 3) / Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L) := by
    rw [div_le_div_iff₀ hlgC hlgD, one_mul]
    exact (div_le_iff₀ hlgC).1 hrat
  have hind := indVol_times_log_le_one hl
  have hAR : A_max * R_tot ≤
      (C1 * C2) * (((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * LL l)) * (2 : ℝ) ^ l := by
    calc A_max * R_tot
        ≤ (C1 * ((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * LL l)) * (C2 * (2 : ℝ) ^ l) :=
          mul_le_mul hA hR hR0 (by positivity)
      _ = (C1 * C2) * (((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * LL l)) * (2 : ℝ) ^ l := by ring
  calc ((2 : ℝ) ^ ((L + 1) / 2) * (2 : ℝ) ^ (L / 2) / Real.logb 2 (2 + (2 : ℝ) ^ (L / 2))) *
          (A_max * R_tot)
      = (2 : ℝ) ^ L * (1 / Real.logb 2 (2 + (2 : ℝ) ^ (L / 2))) * (A_max * R_tot) := by
        rw [two_pow_Lr_mul_Lc]; ring
    _ ≤ (2 : ℝ) ^ L * (((l : ℝ) + 3) / Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L)) *
          ((C1 * C2) * (((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * LL l)) * (2 : ℝ) ^ l) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv (by positivity)) hAR (by positivity)
          (by positivity)
    _ = (C1 * C2) * (((l : ℝ) + 1) ^ 4 * ((l : ℝ) + 3) * (2 : ℝ) ^ (2 * LL l)) *
          ((2 : ℝ) ^ l * (2 : ℝ) ^ L / Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L)) := by ring
    _ ≤ (C1 * C2) * (2 : ℝ) ^ l *
          ((2 : ℝ) ^ l * (2 : ℝ) ^ L / Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L)) := by
        gcongr
    _ = (C1 * C2) * (((2 : ℝ) ^ l) ^ 2 * (2 : ℝ) ^ L /
          Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L)) := by ring

/-! ### 5. Square-root budget absorbed into operation budget (`sqrt_term_le_op_budget`) -/

/-- Tight elementary bound `log₂(2 + x) ≤ 4 √x` for all `x ≥ 1`. -/
lemma logb_two_add_le_four_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 (2 + x) ≤ 4 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hls : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos hspos
  have hlog : Real.log (2 + x) ≤ 2 * Real.sqrt x := by
    calc Real.log (2 + x) ≤ Real.log (3 * x) :=
          Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 3 + Real.log (Real.sqrt x * Real.sqrt x) := by
          rw [Real.log_mul (by norm_num) hx0.ne', Real.mul_self_sqrt hx0.le]
      _ = Real.log 3 + 2 * Real.log (Real.sqrt x) := by
          rw [Real.log_mul hspos.ne' hspos.ne']; ring
      _ ≤ 2 + 2 * (Real.sqrt x - 1) := by linarith
      _ = 2 * Real.sqrt x := by ring
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

/-- **Linear-to-operation budget conversion:**
`2^l * √(2^L) ≤ 4 * ((2^l)^2 * 2^L / log₂(2 + 2^l * 2^L))` for all `l, L : ℕ`. -/
theorem sqrt_term_le_op_budget (l L : ℕ) :
    (2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L) ≤
      4 * (((2 : ℝ) ^ l) ^ 2 * (2 : ℝ) ^ L / Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L)) := by
  have hd1 : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
  have hL1 : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
  have hx1 : 1 ≤ (2 : ℝ) ^ l * (2 : ℝ) ^ L := one_le_mul_of_one_le_of_one_le hd1 hL1
  have hL := logb_two_add_le_four_sqrt hx1
  have hlgpos := logb_two_add_pos (show (0 : ℝ) ≤ (2 : ℝ) ^ l * (2 : ℝ) ^ L by positivity)
  have hs : Real.sqrt ((2 : ℝ) ^ l * (2 : ℝ) ^ L) ≤ (2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L) := by
    rw [Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)
      (Real.sqrt_nonneg _)
  rw [mul_div_assoc', le_div_iff₀ hlgpos]
  calc (2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L) * Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L)
      ≤ (2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L) * (4 * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L))) :=
        mul_le_mul_of_nonneg_left (hL.trans (by linarith)) (by positivity)
    _ = 4 * (((2 : ℝ) ^ l) ^ 2 * Real.sqrt ((2 : ℝ) ^ L) ^ 2) := by ring
    _ = 4 * (((2 : ℝ) ^ l) ^ 2 * (2 : ℝ) ^ L) := by rw [Real.sq_sqrt (by positivity)]

/-! ### 6. Master Uniform 3-Bound Discharge (`discharge_three_bounds`) -/

/-- Explicit universal selection constant built from component constants
`(C0, C1, C2, Kt, Kw, Ko1, Ko2, Ko3)` (independent of `l, L`). -/
noncomputable def cselConst (C0 C1 C2 Kt Kw Ko1 Ko2 Ko3 : ℝ) : ℝ :=
  max 1 (max
    (max (Kt * (2 * (1 + C0 + C1) + (1 + C0 + C2) + 4))
         (Kw * (2 * (1 + C0 + C1) + (1 + C0 + C2) + 4)))
    (4 * Ko1 * (2 * (1 + C0 + C1) + (1 + C0 + C2) + 4) +
      2 * Ko2 * C0 ^ 2 + Ko3 * (C1 * C2)))

lemma one_le_cselConst (C0 C1 C2 Kt Kw Ko1 Ko2 Ko3 : ℝ) :
    1 ≤ cselConst C0 C1 C2 Kt Kw Ko1 Ko2 Ko3 :=
  le_max_left _ _

/-- **Uniform 3-Bound Discharge Theorem:** given component constants independent of `(l, L)` and
the abstract root `tof`, `wid`, `ops` upper bounds in `(Mr, Mc, d, w0, A_max, R_tot)`, the single
constant `Csel := cselConst C0 C1 C2 Kt Kw Ko1 Ko2 Ko3 ≥ 1` simultaneously satisfies all three
inequalities of `Round.SelectWith` uniformly for every `l ≥ 4095` and `L : ℕ`. -/
theorem discharge_three_bounds {C0 C1 C2 Kt Kw Ko1 Ko2 Ko3 : ℝ}
    (hC0 : 1 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hKt : 0 ≤ Kt) (hKw : 0 ≤ Kw) (hKo1 : 0 ≤ Ko1) (hKo2 : 0 ≤ Ko2) (hKo3 : 0 ≤ Ko3)
    {l L : ℕ} (hl : 4095 ≤ l)
    {w0 A_max R_tot tof wid ops : ℝ}
    (hw0 : 0 ≤ w0) (hw : w0 ≤ C0 * (2 : ℝ) ^ l)
    (hA0 : 0 ≤ A_max) (hA : A_max ≤ C1 * ((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * LL l))
    (hR0 : 0 ≤ R_tot) (hR : R_tot ≤ C2 * (2 : ℝ) ^ l)
    (htof : tof ≤ Kt * ((2 : ℝ) ^ ((L + 1) / 2) * ((2 : ℝ) ^ l + w0 + A_max) +
        (2 : ℝ) ^ (L / 2) * ((2 : ℝ) ^ l + w0 + R_tot) + (2 : ℝ) ^ l + (l : ℝ) + (L : ℝ)))
    (hwid : wid ≤ Kw * ((2 : ℝ) ^ ((L + 1) / 2) * ((2 : ℝ) ^ l + w0 + A_max) +
        (2 : ℝ) ^ (L / 2) * ((2 : ℝ) ^ l + w0 + R_tot) + (2 : ℝ) ^ l + (l : ℝ) + (L : ℝ)))
    (hops : ops ≤
        Ko1 * ((2 : ℝ) ^ ((L + 1) / 2) * ((2 : ℝ) ^ l + w0 + A_max) +
          (2 : ℝ) ^ (L / 2) * ((2 : ℝ) ^ l + w0 + R_tot) + (2 : ℝ) ^ l + (l : ℝ) + (L : ℝ)) +
        Ko2 * (((2 : ℝ) ^ ((L + 1) / 2) * w0) * ((2 : ℝ) ^ (L / 2) * w0) /
          Real.logb 2 (2 + (2 : ℝ) ^ (L / 2) * w0)) +
        Ko3 * (((2 : ℝ) ^ ((L + 1) / 2) * (2 : ℝ) ^ (L / 2) /
          Real.logb 2 (2 + (2 : ℝ) ^ (L / 2))) * (A_max * R_tot))) :
    let Csel := cselConst C0 C1 C2 Kt Kw Ko1 Ko2 Ko3
    1 ≤ Csel ∧
      tof ≤ Csel * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L)) ∧
      wid ≤ Csel * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L)) ∧
      ops ≤ Csel * (((2 : ℝ) ^ l) ^ 2 * (2 : ℝ) ^ L /
        Real.logb 2 (2 + (2 : ℝ) ^ l * (2 : ℝ) ^ L)) := by
  intro Csel
  set d : ℝ := (2 : ℝ) ^ l with hd
  set sL : ℝ := Real.sqrt ((2 : ℝ) ^ L)
  set Mr : ℝ := (2 : ℝ) ^ ((L + 1) / 2)
  set Mc : ℝ := (2 : ℝ) ^ (L / 2)
  set opBud : ℝ := d ^ 2 * (2 : ℝ) ^ L / Real.logb 2 (2 + d * (2 : ℝ) ^ L)
  set Kl : ℝ := 2 * (1 + C0 + C1) + (1 + C0 + C2) + 4
  have hd1 : 1 ≤ d := one_le_pow₀ (by norm_num)
  have hsL1 : 1 ≤ sL := Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num))
  have hMr : Mr ≤ 2 * sL := two_pow_Lr_le_two_sqrt L
  have hMc : Mc ≤ sL := two_pow_Lc_le_sqrt L
  have hA_d : A_max ≤ C1 * d := by
    have hind := indVol_times_log_le_one hl
    have hl3 : (1 : ℝ) ≤ (l : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) l]
    have h1 : ((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * LL l) ≤ d := by
      calc ((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * LL l)
          = ((l : ℝ) + 1) ^ 4 * 1 * (2 : ℝ) ^ (2 * LL l) := by ring
        _ ≤ ((l : ℝ) + 1) ^ 4 * ((l : ℝ) + 3) * (2 : ℝ) ^ (2 * LL l) := by gcongr
        _ ≤ d := hind
    calc A_max ≤ C1 * (((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * LL l)) := by linarith
      _ ≤ C1 * d := mul_le_mul_of_nonneg_left h1 hC1
  have hl_d : (l : ℝ) ≤ d := by rw [hd]; exact_mod_cast (Nat.lt_two_pow_self (n := l)).le
  have hL_ds : (L : ℝ) ≤ 2 * (d * sL) := by
    have hL := nat_le_two_sqrt_two_pow L
    nlinarith
  have hlin : Mr * (d + w0 + A_max) + Mc * (d + w0 + R_tot) + d + (l : ℝ) + (L : ℝ) ≤
      Kl * (d * sL) := by
    have t1 : Mr * (d + w0 + A_max) ≤ (2 * sL) * ((1 + C0 + C1) * d) :=
      mul_le_mul hMr (by linarith) (by positivity) (by positivity)
    have t2 : Mc * (d + w0 + R_tot) ≤ sL * ((1 + C0 + C2) * d) :=
      mul_le_mul hMc (by linarith) (by positivity) (by positivity)
    have t3 : d ≤ d * sL := le_mul_of_one_le_right (by positivity) hsL1
    have t4 : (l : ℝ) ≤ d * sL := hl_d.trans t3
    nlinarith
  have hopBud_nn : 0 ≤ opBud :=
    div_nonneg (by positivity) (logb_two_add_pos (show (0 : ℝ) ≤ d * (2 : ℝ) ^ L by positivity)).le
  have hKt_le : Kt * Kl ≤ Csel :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hKw_le : Kw * Kl ≤ Csel :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hKo_le : 4 * Ko1 * Kl + 2 * Ko2 * C0 ^ 2 + Ko3 * (C1 * C2) ≤ Csel :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨one_le_cselConst _ _ _ _ _ _ _ _, ?_, ?_, ?_⟩
  · calc tof ≤ Kt * (Kl * (d * sL)) := htof.trans (mul_le_mul_of_nonneg_left hlin hKt)
      _ = (Kt * Kl) * (d * sL) := by ring
      _ ≤ Csel * (d * sL) := mul_le_mul_of_nonneg_right hKt_le (by positivity)
  · calc wid ≤ Kw * (Kl * (d * sL)) := hwid.trans (mul_le_mul_of_nonneg_left hlin hKw)
      _ = (Kw * Kl) * (d * sL) := by ring
      _ ≤ Csel * (d * sL) := mul_le_mul_of_nonneg_right hKw_le (by positivity)
  · have hterm1 : Ko1 * (Mr * (d + w0 + A_max) + Mc * (d + w0 + R_tot) + d + (l : ℝ) + (L : ℝ)) ≤
        (4 * Ko1 * Kl) * opBud := by
      have hsq := sqrt_term_le_op_budget l L
      have hKl : 0 ≤ Kl := by linarith
      calc Ko1 * (Mr * (d + w0 + A_max) + Mc * (d + w0 + R_tot) + d + (l : ℝ) + (L : ℝ))
          ≤ Ko1 * (Kl * (d * sL)) := mul_le_mul_of_nonneg_left hlin hKo1
        _ ≤ Ko1 * (Kl * (4 * opBud)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hKl) hKo1
        _ = (4 * Ko1 * Kl) * opBud := by ring
    have hterm2 : Ko2 * ((Mr * w0) * (Mc * w0) / Real.logb 2 (2 + Mc * w0)) ≤
        (2 * Ko2 * C0 ^ 2) * opBud := by
      have hrg := logb_root_grid_bound (L := L) hl hC0 hw0 hw
      calc Ko2 * ((Mr * w0) * (Mc * w0) / Real.logb 2 (2 + Mc * w0))
          ≤ Ko2 * (2 * C0 ^ 2 * opBud) := mul_le_mul_of_nonneg_left hrg hKo2
        _ = (2 * Ko2 * C0 ^ 2) * opBud := by ring
    have hterm3 : Ko3 * ((Mr * Mc / Real.logb 2 (2 + Mc)) * (A_max * R_tot)) ≤
        (Ko3 * (C1 * C2)) * opBud := by
      have hex := extRead_op_bound (L := L) hl hC1 hC2 hA0 hA hR0 hR
      calc Ko3 * ((Mr * Mc / Real.logb 2 (2 + Mc)) * (A_max * R_tot))
          ≤ Ko3 * ((C1 * C2) * opBud) := mul_le_mul_of_nonneg_left hex hKo3
        _ = (Ko3 * (C1 * C2)) * opBud := by ring
    calc ops
        ≤ (4 * Ko1 * Kl) * opBud + (2 * Ko2 * C0 ^ 2) * opBud + (Ko3 * (C1 * C2)) * opBud :=
          hops.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
      _ = (4 * Ko1 * Kl + 2 * Ko2 * C0 ^ 2 + Ko3 * (C1 * C2)) * opBud := by ring
      _ ≤ Csel * opBud := mul_le_mul_of_nonneg_right hKo_le hopBud_nn

end Prop21

end Graded
