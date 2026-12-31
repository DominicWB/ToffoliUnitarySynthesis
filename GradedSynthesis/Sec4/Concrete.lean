import GradedSynthesis.Sec4.Sched
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The explicit schedule

This is the schedule of the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.

* **Prefix**: `e_0 = e₀` (the lattice point `u₀ = e₀ ln 2`) and
  `e_{j+1} = ⌊3e_j/2⌋`. This runs until the first `J` with `2^{e_J} ≥ n²` (`u_J ≥ 2 ln n`),
  and also for the step leaving `J`.
* **Extension** (the dimension fit, `Sec4/Fit.lean`): `k` levels `extL x t i` with
  `x = e_{J+1}`. They end at `z_{L−1} = 2^{⌈(5/8)(n−1)⌉}`. The count `k` and the ratio `t` are the
  canonical ones (`kt`: `kFit`, `tFit`), determined by comparisons of rational numbers; the levels
  are integer parts of rational numbers. The schedule is therefore an explicit function of `n`.
* **Final split** to the leaf `b = 2^{⌈log₂ n⁵⌉}`.
* **Colours**: `f_j = pσ + ⌈(77/100) e_j⌉` for `j ≤ J`, and `pσ + ⌈e_j/2⌉` thereafter.

`sched_OK`: for `e₀ ≥ 179` the schedule satisfies `Sched.OK` for all large `n`. `sched_fit`
records the conclusions of the dimension fit for it.
-/

open Finset Filter

namespace Graded.Sec4

/-! ### The prefix -/

/-- The prefix exponents: `e₀`, then `⌊3e/2⌋`. -/
def pre (e₀ : ℕ) : ℕ → ℕ
  | 0 => e₀
  | j + 1 => 3 * pre e₀ j / 2

lemma pre_zero (e₀ : ℕ) : pre e₀ 0 = e₀ := rfl
lemma pre_succ (e₀ j : ℕ) : pre e₀ (j + 1) = 3 * pre e₀ j / 2 := rfl

lemma pre_ge (e₀ : ℕ) : ∀ j, e₀ ≤ pre e₀ j
  | 0 => le_rfl
  | j + 1 => by rw [pre_succ]; have := pre_ge e₀ j; omega

lemma pre_lin (e₀ : ℕ) (he : 2 ≤ e₀) : ∀ j, j + e₀ ≤ pre e₀ j
  | 0 => by simp [pre]
  | j + 1 => by rw [pre_succ]; have := pre_lin e₀ he j; omega

lemma pre_up (e₀ j : ℕ) : 2 * pre e₀ (j + 1) ≤ 3 * pre e₀ j := by rw [pre_succ]; omega

lemma pre_low (e₀ j : ℕ) (he : 3 ≤ e₀) : 4 * pre e₀ j ≤ 3 * pre e₀ (j + 1) := by
  rw [pre_succ]; have := pre_ge e₀ j; omega

lemma pre_sum_le (e₀ : ℕ) (he : 3 ≤ e₀) :
    ∀ m, ∑ j ∈ range (m + 1), pre e₀ j ≤ 4 * pre e₀ m
  | 0 => by simp [pre]; omega
  | m + 1 => by
    rw [sum_range_succ]
    have := pre_sum_le e₀ he m
    have := pre_low e₀ m he
    omega

lemma pre_sum_ge (e₀ : ℕ) : ∀ m, 3 * pre e₀ m ≤ ∑ j ∈ range (m + 1), pre e₀ j + 2 * e₀
  | 0 => by simp [pre]; omega
  | m + 1 => by
    rw [sum_range_succ]
    have := pre_sum_ge e₀ m
    have := pre_up e₀ m
    omega

lemma pre_exists (e₀ n : ℕ) (he : 2 ≤ e₀) : ∃ j, n ^ 2 ≤ 2 ^ pre e₀ j :=
  ⟨n ^ 2, (Nat.lt_two_pow_self (n := n ^ 2)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (by have := pre_lin e₀ he (n ^ 2); omega))⟩

/-- The end `J` of the prefix: the first `J` with `n² ≤ 2^{e_J}`. -/
noncomputable def Jn (e₀ n : ℕ) : ℕ := by
  classical
  exact if h : ∃ j, n ^ 2 ≤ 2 ^ pre e₀ j then Nat.find h else 0

lemma Jn_spec (e₀ n : ℕ) (he : 2 ≤ e₀) : n ^ 2 ≤ 2 ^ pre e₀ (Jn e₀ n) := by
  classical
  have h := pre_exists e₀ n he
  unfold Jn
  rw [dif_pos h]
  exact Nat.find_spec h

lemma Jn_min (e₀ n : ℕ) (he : 2 ≤ e₀) (h1 : 1 ≤ Jn e₀ n) :
    2 ^ pre e₀ (Jn e₀ n - 1) < n ^ 2 := by
  classical
  have h := pre_exists e₀ n he
  have hJ : Jn e₀ n = Nat.find h := by unfold Jn; rw [dif_pos h]
  have := Nat.find_min h (show Jn e₀ n - 1 < Nat.find h by omega)
  exact not_le.1 this

/-- The last prefix level `x = e_{J+1}`. -/
noncomputable def xn (e₀ n : ℕ) : ℕ := pre e₀ (Jn e₀ n + 1)

/-- The prefix sum `P = ∑_{j ≤ J+1} e_j`. -/
noncomputable def Pn (e₀ n : ℕ) : ℕ := ∑ j ∈ range (Jn e₀ n + 2), pre e₀ j

/-- The leaf exponent `⌈log₂ n⁵⌉`. -/
def bexpn (n : ℕ) : ℕ := Nat.clog 2 (n ^ 5)

/-! ### Logarithmic sizes -/

lemma log_le_of_pow_le {m : ℕ} {y : ℝ} (hy : 0 < y) (h : y ≤ 2 ^ m) :
    Real.log y ≤ m * Real.log 2 := by
  have := Real.log_le_log hy h
  rwa [Real.log_pow] at this

lemma lt_log_of_lt_pow {m : ℕ} {y : ℝ} (h : (2 : ℝ) ^ m < y) :
    m * Real.log 2 < Real.log y := by
  have := Real.log_lt_log (by positivity) h
  rwa [Real.log_pow] at this

lemma log_two_bounds : 0.69 < Real.log 2 ∧ Real.log 2 < 0.7 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

lemma bexpn_bounds (n : ℕ) (hn : 2 ≤ n) : n ^ 5 ≤ 2 ^ bexpn n ∧ 2 ^ bexpn n ≤ 2 * n ^ 5 := by
  unfold bexpn
  have h1 : 1 < n ^ 5 := by
    have := Nat.pow_le_pow_left hn 5
    norm_num at this; omega
  refine ⟨Nat.le_pow_clog (by norm_num) _, ?_⟩
  have h2 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h1
  have h3 := Nat.clog_pos (by norm_num : 1 < 2) h1
  calc 2 ^ Nat.clog 2 (n ^ 5) = 2 * 2 ^ (Nat.clog 2 (n ^ 5)).pred := by
        rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h3).symm
    _ ≤ 2 * n ^ 5 := by omega

lemma bexpn_log (n : ℕ) (hn : 2 ≤ n) (hl : 2 ≤ Real.log n) : (bexpn n : ℝ) ≤ 8 * Real.log n := by
  have h1 : 1 < n ^ 5 := by
    have := Nat.pow_le_pow_left hn 5
    norm_num at this; omega
  have h2 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h1
  have h3 := Nat.clog_pos (by norm_num : 1 < 2) h1
  have h4 : (2 : ℝ) ^ (Nat.clog 2 (n ^ 5)).pred < (n : ℝ) ^ 5 := by exact_mod_cast h2
  have h5 := lt_log_of_lt_pow h4
  rw [Real.log_pow] at h5
  have hp : ((Nat.clog 2 (n ^ 5)).pred : ℝ) = bexpn n - 1 := by
    unfold bexpn
    rw [Nat.pred_eq_sub_one, Nat.cast_sub h3]; simp
  rw [hp] at h5
  obtain ⟨hl1, -⟩ := log_two_bounds
  have hb0 : (0 : ℝ) ≤ bexpn n - 1 := by
    have : (1 : ℝ) ≤ bexpn n := by unfold bexpn; exact_mod_cast h3
    linarith
  have : (bexpn n - 1) * 0.69 ≤ (bexpn n - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl1.le hb0
  push_cast at h5
  nlinarith

/-- The prefix sizes: `P ≤ 28 ln n` and `4 ln n ≤ x ≤ 7 ln n` for large `n`. -/
lemma prefix_bounds (e₀ : ℕ) (he : 3 ≤ e₀) :
    ∀ᶠ n : ℕ in atTop, (Pn e₀ n : ℝ) ≤ 28 * Real.log n ∧ 4 * Real.log n ≤ xn e₀ n ∧
      (xn e₀ n : ℝ) ≤ 7 * Real.log n := by
  filter_upwards [ev_log_ge (max 2 (3 * e₀ / 4)), eventually_ge_atTop 2] with n hl hn2
  have hl2 : (2 : ℝ) ≤ Real.log n := le_trans (le_max_left _ _) hl
  have hle : 3 * (e₀ : ℝ) / 4 ≤ Real.log n := le_trans (le_max_right _ _) hl
  obtain ⟨hl1, hl3⟩ := log_two_bounds
  have hl0 : 0 < Real.log 2 := by linarith
  set J := Jn e₀ n with hJ
  have hspec := Jn_spec e₀ n (by omega)
  -- `e_J ln 2 ≥ 2 ln n`
  have hlo : 2 * Real.log n ≤ pre e₀ J * Real.log 2 := by
    have h := log_le_of_pow_le (y := (n : ℝ) ^ 2) (by positivity) (by exact_mod_cast hspec)
    rw [Real.log_pow] at h; push_cast at h; linarith
  -- `x ≤ (3/2) e_J`, `2x ≥ 3e_J − 1`
  have hx1 : 2 * (xn e₀ n : ℝ) ≤ 3 * pre e₀ J := by
    have := pre_up e₀ J; unfold xn; exact_mod_cast this
  have hx2 : 3 * (pre e₀ J : ℝ) ≤ 2 * xn e₀ n + 1 := by
    unfold xn; rw [pre_succ]; exact_mod_cast (by omega : 3 * pre e₀ J ≤ 2 * (3 * pre e₀ J / 2) + 1)
  -- `e_J ln 2 ≤ 3 ln n`
  have hhi : (pre e₀ J : ℝ) * Real.log 2 ≤ 3 * Real.log n := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · rw [h0, pre_zero]
      have : (e₀ : ℝ) * Real.log 2 ≤ e₀ * 0.7 := mul_le_mul_of_nonneg_left hl3.le (by positivity)
      linarith
    · have hm := Jn_min e₀ n (by omega) h0
      have hlt := lt_log_of_lt_pow (y := (n : ℝ) ^ 2) (by exact_mod_cast hm)
      rw [Real.log_pow] at hlt; push_cast at hlt
      have hup := pre_up e₀ (J - 1)
      rw [show J - 1 + 1 = J by omega] at hup
      have hup' : 2 * (pre e₀ J : ℝ) ≤ 3 * pre e₀ (J - 1) := by exact_mod_cast hup
      nlinarith
  have hxr : (xn e₀ n : ℝ) * Real.log 2 ≤ 4.5 * Real.log n := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- `P ≤ 4x ≤ 28 ln n`
    have h := pre_sum_le e₀ he (J + 1)
    have h' : (Pn e₀ n : ℝ) ≤ 4 * xn e₀ n := by unfold Pn xn; exact_mod_cast h
    have : (xn e₀ n : ℝ) * 0.69 ≤ (xn e₀ n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl1.le (by positivity)
    nlinarith
  · have : (pre e₀ J : ℝ) * Real.log 2 ≤ (pre e₀ J : ℝ) * 0.7 :=
      mul_le_mul_of_nonneg_left hl3.le (by positivity)
    nlinarith
  · have : (xn e₀ n : ℝ) * 0.69 ≤ (xn e₀ n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl1.le (by positivity)
    nlinarith

/-! ### The schedule -/

/-- **The choice `k, t` of the dimension fit for the prefix**: the canonical count `kFit` (the least
`k ≥ 33` with `Tint n − P ≤ x S_k(11/4)`) and the canonical ratio `tFit` (the least point of the
grid `8/3 + m/(12·2^N)`, `N = ⌈5 log₂ n⌉`, with `Tint n − P ≤ x S_k(t)`). Both are determined by
comparisons of rational numbers (`Sec4/Fit.lean`); nothing is chosen by an existence
statement. -/
noncomputable def kt (e₀ n : ℕ) : ℕ × ℝ :=
  (kFit (Tint n - Pn e₀ n) (xn e₀ n),
    tFit (Nat.clog 2 (n ^ 5)) (Tint n - Pn e₀ n) (xn e₀ n))

/-- The dimension exponents `e_j` by depth. -/
noncomputable def eC (e₀ n : ℕ) (j : ℕ) : ℕ :=
  if j ≤ Jn e₀ n + 1 then pre e₀ j
  else if j < Jn e₀ n + 2 + (kt e₀ n).1 then extL (xn e₀ n) (kt e₀ n).2 (j - (Jn e₀ n + 2))
  else zexp n - bexpn n

/-- **The schedule** for `d = 2^{n−1}` and the prefix start `e₀`. -/
noncomputable def sched (e₀ n : ℕ) : Sched where
  n := n
  L := Jn e₀ n + 3 + (kt e₀ n).1
  J := Jn e₀ n
  bexp := bexpn n
  e := eC e₀ n
  f := fun j => if j ≤ Jn e₀ n then pσ + (77 * eC e₀ n j + 99) / 100
    else pσ + (eC e₀ n j + 1) / 2

lemma eC_pre {e₀ n j : ℕ} (hj : j ≤ Jn e₀ n + 1) : eC e₀ n j = pre e₀ j := by
  unfold eC; rw [if_pos hj]

lemma eC_ext {e₀ n i : ℕ} (hi : i < (kt e₀ n).1) :
    eC e₀ n (Jn e₀ n + 2 + i) = extL (xn e₀ n) (kt e₀ n).2 i := by
  unfold eC
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1; omega

lemma eC_last {e₀ n : ℕ} : eC e₀ n (Jn e₀ n + 2 + (kt e₀ n).1) = zexp n - bexpn n := by
  unfold eC
  rw [if_neg (by omega), if_neg (by omega)]

/-- **The schedule satisfies `Sched.OK`** for all large `n`, together with the dimension fit. -/
theorem sched_OK (e₀ : ℕ) (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in atTop, (sched e₀ n).OK ∧
      FitSpec n (Pn e₀ n) (xn e₀ n) (kt e₀ n).1 (kt e₀ n).2 8 := by
  have hsq := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by norm_num : (0 : ℝ) < 1 / 14))
  filter_upwards [dimension_fit_canon 28 4 7 8 (by norm_num), prefix_bounds e₀ (by omega),
    eventually_ge_atTop 2, ev_log_ge 2, hsq,
    ev_log_le (140 / 3) (25 / 12) (by norm_num : (0 : ℝ) < 1 / 8)] with
    n hfit hpre hn2 hl2 hsqn E1
  obtain ⟨hP, hx1, hx2⟩ := hpre
  have hFS : FitSpec n (Pn e₀ n) (xn e₀ n) (kt e₀ n).1 (kt e₀ n).2 8 := hfit _ _ hP hx1 hx2
  refine ⟨?_, hFS⟩
  set J := Jn e₀ n with hJdef
  set k := (kt e₀ n).1 with hkdef
  set t := (kt e₀ n).2 with htdef
  set x := xn e₀ n with hxdef
  have hk33 := hFS.hk
  have hlog0 : 0 ≤ Real.log n := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  -- the extension levels are at least `x` and grow by at most `14/5`
  have hext_ge : ∀ i, (x : ℝ) ≤ extL x t i := by
    intro i
    induction i with
    | zero => linarith [hFS.first.1]
    | succ i ih => linarith [(hFS.adj i).1]
  have hxe : e₀ ≤ x := pre_ge e₀ _
  have hbex := bexpn_log n hn2 hl2
  obtain ⟨hbz, hlast1, hlast2⟩ := hFS.last (bexpn n) hbex
  have hb := bexpn_bounds n hn2
  have hPT := hFS.hP
  have hsumext := hFS.sum_eq
  have hzT := zexp_add_Tint n (by omega)
  -- the sum of the prefix
  have hPsum : ∑ j ∈ range (J + 2), eC e₀ n j = Pn e₀ n := by
    unfold Pn
    exact sum_congr rfl fun j hj => eC_pre (by rw [mem_range] at hj; omega)
  have hExt : ∑ i ∈ range k, eC e₀ n (J + 2 + i) = Tint n - Pn e₀ n := by
    rw [← hsumext]
    exact sum_congr rfl fun i hi => eC_ext (mem_range.1 hi)
  have hint : ∑ j ∈ range (J + 2 + k), eC e₀ n j = Tint n := by
    rw [sum_range_add, hPsum, hExt]; omega
  -- lower bounds on all exponents
  have he_all : ∀ j < J + 3 + k, e₀ ≤ eC e₀ n j := by
    intro j hj
    rcases Nat.lt_or_ge j (J + 2) with h1 | h1
    · rw [eC_pre (by omega)]; exact pre_ge e₀ j
    · rcases Nat.lt_or_ge j (J + 2 + k) with h2 | h2
      · obtain ⟨i, rfl⟩ : ∃ i, j = J + 2 + i := ⟨j - (J + 2), by omega⟩
        rw [eC_ext (by omega)]
        have := hext_ge i
        have : (e₀ : ℝ) ≤ x := by exact_mod_cast hxe
        exact_mod_cast (by linarith : (e₀ : ℝ) ≤ extL x t i)
      · obtain rfl : j = J + 2 + k := by omega
        rw [eC_last]
        have h1 := hext_ge (k - 1)
        have : (e₀ : ℝ) ≤ x := by exact_mod_cast hxe
        have : (e₀ : ℝ) ≤ ((zexp n - bexpn n : ℕ) : ℝ) := by linarith
        exact_mod_cast this
  -- the late ratios
  have hlate_ratio : ∀ j, J + 1 ≤ j → j + 1 < J + 3 + k →
      (eC e₀ n (j + 1) : ℝ) ≤ 14 / 5 * eC e₀ n j := by
    intro j hj1 hj2
    rcases Nat.eq_or_lt_of_le hj1 with h | h
    · subst h
      rw [eC_pre le_rfl, show J + 1 + 1 = J + 2 + 0 by ring, eC_ext (by omega)]
      exact hFS.first.2
    · rcases Nat.lt_or_ge (j + 1) (J + 2 + k) with h2 | h2
      · obtain ⟨i, rfl⟩ : ∃ i, j = J + 2 + i := ⟨j - (J + 2), by omega⟩
        rw [show J + 2 + i + 1 = J + 2 + (i + 1) by ring, eC_ext (by omega), eC_ext (by omega)]
        exact (hFS.adj i).2
      · obtain rfl : j = J + 2 + (k - 1) := by omega
        rw [show J + 2 + (k - 1) + 1 = J + 2 + k by omega, eC_last, eC_ext (by omega)]
        exact hlast2
  constructor
  · exact hn2
  · show J + 1 < J + 3 + k; omega
  · -- `∑ e + bexp = n − 1`
    show ∑ j ∈ range (J + 3 + k), eC e₀ n j + bexpn n = n - 1
    rw [show J + 3 + k = J + 2 + k + 1 by ring, sum_range_succ, hint, eC_last]
    omega
  · show ∑ j ∈ range (J + 3 + k - 1), eC e₀ n j ≤ Tint n
    rw [show J + 3 + k - 1 = J + 2 + k by omega, hint]
  · exact hb.1
  · exact hb.2
  · intro j hj
    change j ≤ J at hj
    show (if j ≤ J then pσ + (77 * eC e₀ n j + 99) / 100 else pσ + (eC e₀ n j + 1) / 2) = _
    rw [if_pos hj]; rfl
  · intro j hj
    change J < j at hj
    show (if j ≤ J then pσ + (77 * eC e₀ n j + 99) / 100 else pσ + (eC e₀ n j + 1) / 2) = _
    rw [if_neg (by omega)]; rfl
  · intro j hj
    change j ≤ J at hj
    show 100 * (pσ + 1) ≤ 23 * eC e₀ n j
    have := he_all j (by omega)
    unfold pσ; omega
  · intro j hj
    change j < J + 3 + k at hj
    show 2 * pσ + 2 ≤ eC e₀ n j
    have := he_all j hj
    unfold pσ; omega
  · -- `r_{j+1} ≤ 4 r_j`
    intro j hj
    change j + 1 < J + 3 + k at hj
    show (if j + 1 ≤ J then pσ + (77 * eC e₀ n (j + 1) + 99) / 100
        else pσ + (eC e₀ n (j + 1) + 1) / 2) + 1 ≤
      4 * ((if j ≤ J then pσ + (77 * eC e₀ n j + 99) / 100 else pσ + (eC e₀ n j + 1) / 2) + 1)
    rcases Nat.lt_or_ge j J with h1 | h1
    · rw [if_pos (by omega), if_pos h1.le, eC_pre (by omega), eC_pre (by omega)]
      have := pre_up e₀ j
      omega
    · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · subst h2
        rw [if_neg (by omega), if_pos le_rfl, eC_pre (by omega), eC_pre (by omega)]
        have := pre_up e₀ J
        omega
      · rw [if_neg (by omega), if_neg (by omega)]
        have hr := hlate_ratio j (by omega) hj
        have hr' : 5 * eC e₀ n (j + 1) ≤ 14 * eC e₀ n j := by
          have : (5 : ℝ) * eC e₀ n (j + 1) ≤ 14 * eC e₀ n j := by linarith
          exact_mod_cast this
        omega
  · show n ^ 2 ≤ 2 ^ eC e₀ n J
    rw [eC_pre (by omega)]; exact Jn_spec e₀ n (by omega)
  · show 3 * eC e₀ n J ≤ ∑ i ∈ range (J + 1), eC e₀ n i + 2 * eC e₀ n 0
    rw [eC_pre (by omega), eC_pre (by omega), pre_zero]
    rw [show ∑ i ∈ range (J + 1), eC e₀ n i = ∑ i ∈ range (J + 1), pre e₀ i from
      sum_congr rfl fun i hi => eC_pre (by rw [mem_range] at hi; omega)]
    exact pre_sum_ge e₀ J
  · -- `n ≤ 16^L`
    show n ≤ 16 ^ (J + 3 + k)
    have hc := hFS.count_lo
    have hTP : (Pn e₀ n : ℝ) ≤ Tint n := by exact_mod_cast hPT
    rw [Nat.cast_sub hPT] at hc
    have hTlo : (3 : ℝ) * n ≤ 8 * Tint n + 10 := by exact_mod_cast Tint_lo n (by omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    -- `x (11/4)^{k+1} ≥ n/2`
    have h1 : (n : ℝ) / 2 ≤ x * (11 / 4) ^ (k + 1) := by linarith
    -- `x² n ≤ n²/4`
    have hsq' : Real.log n ≤ 1 / 14 * Real.sqrt n := by
      have := hsqn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0,
        abs_of_nonneg (by positivity)] at this
      rwa [Real.sqrt_eq_rpow]
    have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    have h2 : (x : ℝ) ^ 2 * n ≤ ((n : ℝ) / 2) ^ 2 := by
      have hxs : (x : ℝ) ≤ 1 / 2 * Real.sqrt n := by nlinarith
      have hxs2 : (x : ℝ) ^ 2 ≤ (1 / 2 * Real.sqrt n) ^ 2 := pow_le_pow_left₀ hx0.le hxs 2
      nlinarith
    have h3 : ((n : ℝ) / 2) ^ 2 ≤ (x * (11 / 4) ^ (k + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h4 : (n : ℝ) ≤ ((11 / 4) ^ (k + 1)) ^ 2 := by
      have : (x : ℝ) ^ 2 * n ≤ (x : ℝ) ^ 2 * ((11 / 4) ^ (k + 1)) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    have h5 : ((11 / 4 : ℝ) ^ (k + 1)) ^ 2 ≤ 16 ^ (J + 3 + k) := by
      rw [← pow_mul]
      calc (11 / 4 : ℝ) ^ ((k + 1) * 2) = ((11 / 4) ^ 2) ^ (k + 1) := by
            rw [← pow_mul, mul_comm]
        _ ≤ 16 ^ (k + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 16 ^ (J + 3 + k) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast h4.trans h5

end Graded.Sec4
