import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# The dimensions of the recursion (Section 5.3)

All dimensions are powers of two, so the schedule is a list of integer exponents. For data
dimension `d = 2^l` with `l ≥ 4095`, put `n = l + 1`. The depth increases from the root, at depth
`0`, to the last internal level, at depth `k`; the leaves have depth `k + 1`.

* `Depth.bexp l`: the leaf dimension is `b = 2^{⌈5 log₂ n⌉} = 2^{bexp l}`.
* `Depth.LL l = ⌊49 l / 100⌋`, `Depth.kk l = ⌊log₂ (1 + L / 36)⌋` (Eqs. (122) and (123)).
* `Depth.pre l j = ⌊L (2^j - 1) / (2^k - 1)⌋`: the bits split off above depth `j ≤ k`.
* `Depth.uu l j = log₂ D_j`: `pre (j + 1) - pre j` for `j < k`, and `l - L - bexp` at depth `k`.
* `Depth.ff u = 8 + ⌈9 u / 14⌉`: the colour exponent for a split of `u` bits (Eq. (127)).

`Depth.Ratios k u` collects the numerical properties used by the error and resource estimates:
`36 ≤ u₀ < 108` and `1.9 ≤ u_{j+1} / u_j ≤ 2.09` for `j < k` (Lemma 5.3, Eq. (131)).
`Depth.ratios` proves them for `uu l`, including the final split. `Depth.sum_uu`: the exponents
telescope exactly to `l - bexp l`. `Depth.gap`: the integer form
`1400 (f_j + f_{j+1}) ≤ 2781 u_j + 25200` of the gap used by the packing and work estimates.
-/

namespace Graded

namespace Depth

open Finset

/-- The leaf exponent: `2^{bexp l} = 2^{⌈5 log₂ n⌉}` with `n = l + 1`. -/
def bexp (l : ℕ) : ℕ := Nat.clog 2 ((l + 1) ^ 5)

/-- `L = ⌊(49/100) log₂ d⌋`. -/
def LL (l : ℕ) : ℕ := 49 * l / 100

/-- `k = ⌊log₂ (1 + L / 36)⌋`, the depth of the last internal level. -/
def kk (l : ℕ) : ℕ := Nat.log 2 (1 + LL l / 36)

/-- The number of bits split off above depth `j ≤ k`. -/
def pre (l j : ℕ) : ℕ := LL l * (2 ^ j - 1) / (2 ^ kk l - 1)

/-- `u_j = log₂ D_j`, the exponent of the split at depth `j ≤ k`. -/
def uu (l j : ℕ) : ℕ :=
  if j < kk l then pre l (j + 1) - pre l j else l - LL l - bexp l

/-- The colour exponent `log₂ s = 8 + ⌈9 u / 14⌉` of a split of `u` bits. -/
def ff (u : ℕ) : ℕ := 8 + (9 * u + 13) / 14

/-- The numerical properties of the exponents used by the estimates: `36 ≤ u₀ < 108` and
`1.9 ≤ u_{j+1} / u_j ≤ 2.09` for `j < k`. -/
structure Ratios (k : ℕ) (u : ℕ → ℕ) : Prop where
  lo_zero : 36 ≤ u 0
  hi_zero : u 0 < 108
  lo : ∀ j < k, 19 * u j ≤ 10 * u (j + 1)
  hi : ∀ j < k, 100 * u (j + 1) ≤ 209 * u j

namespace Ratios

variable {k : ℕ} {u : ℕ → ℕ} (h : Ratios k u)

include h

lemma le (j : ℕ) (hj : j ≤ k) : 36 ≤ u j := by
  induction j with
  | zero => exact h.lo_zero
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := h.lo j (by omega)
    omega

/-- `u_j ≥ 36 (1.9)^j`. -/
lemma geom (j : ℕ) (hj : j ≤ k) : 36 * 19 ^ j ≤ u j * 10 ^ j := by
  induction j with
  | zero => simpa using h.lo_zero
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := h.lo j (by omega)
    calc 36 * 19 ^ (j + 1) = 19 * (36 * 19 ^ j) := by ring
      _ ≤ 19 * (u j * 10 ^ j) := Nat.mul_le_mul_left _ h1
      _ = (19 * u j) * 10 ^ j := by ring
      _ ≤ (10 * u (j + 1)) * 10 ^ j := Nat.mul_le_mul_right _ h2
      _ = u (j + 1) * 10 ^ (j + 1) := by ring

end Ratios

/-! ### Colour exponents -/

/-- The number of colours divides the dimension of the split. -/
lemma ff_le {u : ℕ} (hu : 36 ≤ u) : ff u ≤ u := by unfold ff; omega

/-- `14 log₂ s ≥ 9 u + 112`. -/
lemma le_ff (u : ℕ) : 9 * u + 112 ≤ 14 * ff u := by unfold ff; omega

/-- `14 log₂ s ≤ 9 u + 125`. -/
lemma ff_lt (u : ℕ) : 14 * ff u ≤ 9 * u + 125 := by unfold ff; omega

lemma ff_mono {u v : ℕ} (h : u ≤ v) : ff u ≤ ff v := by unfold ff; omega

/-- **The gap between two consecutive colour exponents and the split**, used in Eqs. (C16) and
(214): `1400 (f_j + f_{j+1}) ≤ 2781 u_j + 25200`. -/
theorem gap {u v : ℕ} (h : 100 * v ≤ 209 * u) :
    1400 * (ff u + ff v) ≤ 2781 * u + 25200 := by
  have h1 := ff_lt u
  have h2 := ff_lt v
  omega

/-- The numbers `r = 1 + log₂ s` grow by a factor of at most `2.09` per level. -/
lemma rr_ratio {u v : ℕ} (h : 100 * v ≤ 209 * u) :
    100 * (1 + ff v) ≤ 209 * (1 + ff u) := by
  have h1 := le_ff u
  have h2 := ff_lt v
  omega

/-- `r₀ ≤ 79`. -/
lemma rr_zero {u : ℕ} (h : u < 108) : 1 + ff u ≤ 79 := by unfold ff; omega

/-! ### The concrete schedule -/

variable {l : ℕ}

lemma LL_le (l : ℕ) : 100 * LL l ≤ 49 * l := by unfold LL; omega

lemma le_LL (l : ℕ) : 49 * l ≤ 100 * LL l + 99 := by unfold LL; omega

/-- `36 (2^k - 1) ≤ L`. -/
lemma kk_lower (l : ℕ) : 36 * (2 ^ kk l - 1) ≤ LL l := by
  have h := Nat.pow_log_le_self 2 (show 1 + LL l / 36 ≠ 0 by omega)
  unfold kk
  omega

/-- `L < 36 (2^{k+1} - 1)`. -/
lemma kk_upper (l : ℕ) : LL l < 36 * (2 * 2 ^ kk l - 1) := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (1 + LL l / 36)
  unfold kk
  rw [pow_succ] at h
  omega

lemma five_le_kk (hl : 4095 ≤ l) : 5 ≤ kk l := by
  unfold kk
  have h1 : 2006 ≤ LL l := by unfold LL; omega
  have h2 : 2 ^ 5 ≤ 1 + LL l / 36 := by omega
  exact Nat.le_log_of_pow_le (by norm_num) h2

lemma one_le_kk (hl : 4095 ≤ l) : 1 ≤ kk l := by have := five_le_kk hl; omega

/-- `2^k ≤ n`. -/
lemma two_pow_kk_le (l : ℕ) : 2 ^ kk l ≤ l + 1 := by
  have h := Nat.pow_log_le_self 2 (show 1 + LL l / 36 ≠ 0 by omega)
  have h1 := LL_le l
  unfold kk
  omega

lemma pre_zero (l : ℕ) : pre l 0 = 0 := by simp [pre]

lemma pre_kk (hl : 4095 ≤ l) : pre l (kk l) = LL l := by
  have hk := one_le_kk hl
  have h2 : 2 ≤ 2 ^ kk l := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ kk l := Nat.pow_le_pow_right (by norm_num) hk
  exact Nat.mul_div_cancel _ (by omega)

/-- The defining inequalities of `pre`, with `Q = 2^k - 1`. -/
lemma pre_spec (hl : 4095 ≤ l) (j : ℕ) :
    (2 ^ kk l - 1) * pre l j ≤ LL l * (2 ^ j - 1) ∧
      LL l * (2 ^ j - 1) < (2 ^ kk l - 1) * pre l j + (2 ^ kk l - 1) := by
  have hk := one_le_kk hl
  have h2 : 2 ≤ 2 ^ kk l := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ kk l := Nat.pow_le_pow_right (by norm_num) hk
  constructor
  · exact Nat.mul_div_le _ _
  · have := Nat.lt_mul_div_succ (LL l * (2 ^ j - 1)) (show 0 < 2 ^ kk l - 1 by omega)
    calc LL l * (2 ^ j - 1) < (2 ^ kk l - 1) * (pre l j + 1) := this
      _ = (2 ^ kk l - 1) * pre l j + (2 ^ kk l - 1) := by ring

lemma pre_mono (l : ℕ) {i j : ℕ} (h : i ≤ j) : pre l i ≤ pre l j := by
  unfold pre
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  omega

/-- The leaf exponent is at most `5 (m + 1)` when `n < 2^{m+1}`. -/
lemma bexp_le_of_lt {m : ℕ} (h : l + 1 < 2 ^ (m + 1)) : bexp l ≤ 5 * (m + 1) := by
  unfold bexp
  apply Nat.clog_le_of_le_pow
  calc (l + 1) ^ 5 ≤ (2 ^ (m + 1)) ^ 5 := Nat.pow_le_pow_left h.le 5
    _ = 2 ^ (5 * (m + 1)) := by rw [← pow_mul, mul_comm]

/-- `b ≥ n^5`. -/
lemma pow_five_le (l : ℕ) : (l + 1) ^ 5 ≤ 2 ^ bexp l := Nat.le_pow_clog (by norm_num) _

/-- `b ≤ 2 n^5`. -/
lemma pow_bexp_le (l : ℕ) : 2 ^ bexp l ≤ 2 * (l + 1) ^ 5 := by
  unfold bexp
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h; norm_num
  · have h1 : 1 < (l + 1) ^ 5 := Nat.one_lt_pow (by norm_num) (by omega)
    have h2 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
    have h3 : 0 < Nat.clog 2 ((l + 1) ^ 5) := Nat.clog_pos (by norm_num) h1
    obtain ⟨m, hm⟩ : ∃ m, Nat.clog 2 ((l + 1) ^ 5) = m + 1 :=
      ⟨Nat.clog 2 ((l + 1) ^ 5) - 1, by omega⟩
    rw [hm, Nat.pred_succ] at h2
    rw [hm, pow_succ']
    exact Nat.mul_le_mul_left _ h2.le

/-- **The leaf exponent is small compared with `l`**, for `l ≥ 4095`:
`20 bexp + 2090 ≤ 89 l / 100`. -/
lemma bexp_small (hl : 4095 ≤ l) : 2000 * bexp l + 209000 ≤ 89 * l := by
  obtain ⟨m, hm1, hm2⟩ : ∃ m, 2 ^ m ≤ l + 1 ∧ l + 1 < 2 ^ (m + 1) :=
    ⟨Nat.log 2 (l + 1), Nat.pow_log_le_self 2 (by omega),
      Nat.lt_pow_succ_log_self (by norm_num) _⟩
  have hb := bexp_le_of_lt hm2
  have hm : 12 ≤ m := by
    by_contra h
    have : 2 ^ (m + 1) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- `2^m` dominates a linear function of `m`
  have key : ∀ i : ℕ, 4096 * (i + 1) ≤ 2 ^ (12 + i) := by
    intro i
    induction i with
    | zero => norm_num
    | succ i ih =>
      calc 4096 * (i + 1 + 1) ≤ 2 * (4096 * (i + 1)) := by omega
        _ ≤ 2 * 2 ^ (12 + i) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (12 + (i + 1)) := by rw [← Nat.add_assoc, pow_succ]; ring
  have h3 := key (m - 12)
  rw [show 12 + (m - 12) = m by omega] at h3
  omega

/-- The bounds `L + 36 ≤ 2 u_{k-1} < L + 110` on the split above the last internal level. -/
lemma uu_pred_kk (hl : 4095 ≤ l) :
    LL l + 36 ≤ 2 * uu l (kk l - 1) ∧ 2 * uu l (kk l - 1) < LL l + 110 := by
  have hk := one_le_kk hl
  obtain ⟨j, hj⟩ : ∃ j, kk l = j + 1 := ⟨kk l - 1, by omega⟩
  have h1 := pre_spec hl j
  have hlow := kk_lower l
  have hup := kk_upper l
  have hpk := pre_kk hl
  have hle : pre l j ≤ LL l := by rw [← hpk]; exact pre_mono l (by omega)
  have hu : uu l (kk l - 1) = LL l - pre l j := by
    unfold uu
    rw [if_pos (by omega), show kk l - 1 + 1 = kk l by omega, hpk,
      show kk l - 1 = j by omega]
  rw [hu]
  have hq : 2 ^ kk l = 2 * 2 ^ j := by rw [hj, pow_succ]; ring
  have hj1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [hq] at h1 hlow hup
  generalize 2 ^ j = A at *
  generalize LL l = L at *
  generalize pre l j = p at *
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  have e1 : 2 * (A' + 1) - 1 = 2 * A' + 1 := by omega
  have e2 : A' + 1 - 1 = A' := by omega
  have e3 : 2 * (2 * (A' + 1)) - 1 = 4 * A' + 3 := by omega
  rw [e1, e2] at h1
  rw [e1] at hlow
  rw [e3] at hup
  obtain ⟨h1a, h1b⟩ := h1
  have hpL : 2 * p + 36 ≤ L := by
    by_contra hc
    push Not at hc
    nlinarith
  have hpU : L < 2 * p + 110 := by
    by_contra hc
    push Not at hc
    have : (2 * A' + 1) * (2 * p + 110) ≤ (2 * A' + 1) * L := Nat.mul_le_mul_left _ hc
    nlinarith
  omega

/-- Consecutive splits before the last one: `|u_{j+1} - 2 u_j| ≤ 2`. -/
lemma uu_succ (hl : 4095 ≤ l) {j : ℕ} (hj : j + 1 < kk l) :
    uu l (j + 1) ≤ 2 * uu l j + 2 ∧ 2 * uu l j ≤ uu l (j + 1) + 2 := by
  have h0 := pre_spec hl j
  have h1 := pre_spec hl (j + 1)
  have h2 := pre_spec hl (j + 2)
  have m1 := pre_mono l (Nat.le_succ j)
  have m2 := pre_mono l (Nat.le_succ (j + 1))
  have hu0 : uu l j = pre l (j + 1) - pre l j := by unfold uu; rw [if_pos (by omega)]
  have hu1 : uu l (j + 1) = pre l (j + 2) - pre l (j + 1) := by unfold uu; rw [if_pos hj]
  rw [hu0, hu1]
  have hk := one_le_kk hl
  have hQ : 2 ≤ 2 ^ kk l := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ kk l := Nat.pow_le_pow_right (by norm_num) hk
  obtain ⟨Q, hQe⟩ : ∃ Q, 2 ^ kk l = Q + 2 := ⟨2 ^ kk l - 2, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, 2 ^ j = A + 1 := ⟨2 ^ j - 1, by have := Nat.one_le_two_pow (n := j); omega⟩
  have hA1 : 2 ^ (j + 1) = 2 * A + 2 := by rw [pow_succ, hA]; ring
  have hA2 : 2 ^ (j + 2) = 4 * A + 4 := by rw [pow_succ, hA1]; ring
  rw [hQe, hA] at h0
  rw [hQe, hA1] at h1
  rw [hQe, hA2] at h2
  rw [show Q + 2 - 1 = Q + 1 by omega] at h0 h1 h2
  rw [show A + 1 - 1 = A by omega] at h0
  rw [show 2 * A + 2 - 1 = 2 * A + 1 by omega] at h1
  rw [show 4 * A + 4 - 1 = 4 * A + 3 by omega] at h2
  simp only [Nat.succ_eq_add_one] at m1 m2
  set L := LL l
  set p0 := pre l j
  set p1 := pre l (j + 1)
  set p2 := pre l (j + 2)
  obtain ⟨x, hx⟩ : ∃ x, p1 = p0 + x := ⟨p1 - p0, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, p2 = p1 + y := ⟨p2 - p1, by omega⟩
  rw [show p1 - p0 = x by omega, show p2 - p1 = y by omega]
  rw [hy, hx] at h2
  rw [hx] at h1
  constructor
  · by_contra hc
    push Not at hc
    obtain ⟨y', rfl⟩ : ∃ y', y = 2 * x + 3 + y' := ⟨y - (2 * x + 3), by omega⟩
    nlinarith [Nat.zero_le (Q * y')]
  · by_contra hc
    push Not at hc
    obtain ⟨x', hx'⟩ : ∃ x', 2 * x = y + 3 + x' := ⟨2 * x - (y + 3), by omega⟩
    nlinarith [Nat.zero_le (Q * x')]

/-- The first split has between `36` and `107` bits. -/
lemma uu_zero (hl : 4095 ≤ l) : 36 ≤ uu l 0 ∧ uu l 0 < 108 := by
  have hk := five_le_kk hl
  have hlow := kk_lower l
  have hup := kk_upper l
  have h1 := pre_spec hl 1
  have hu : uu l 0 = pre l 1 := by
    unfold uu
    rw [if_pos (by omega), pre_zero, Nat.sub_zero]
  rw [hu]
  have hQ : 2 ≤ 2 ^ kk l := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ kk l := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨Q, hQe⟩ : ∃ Q, 2 ^ kk l = Q + 2 := ⟨2 ^ kk l - 2, by omega⟩
  rw [hQe] at hlow hup h1
  rw [show Q + 2 - 1 = Q + 1 by omega] at hlow h1
  rw [show 2 * (Q + 2) - 1 = 2 * Q + 3 by omega] at hup
  norm_num at h1
  constructor
  · by_contra hc
    push Not at hc
    nlinarith
  · by_contra hc
    push Not at hc
    nlinarith

/-- **The ratio bounds of Eq. (131)**, including the final split, for every `l ≥ 4095`. -/
theorem ratios (hl : 4095 ≤ l) : Ratios (kk l) (uu l) := by
  obtain ⟨h0, h1⟩ := uu_zero hl
  have hk := five_le_kk hl
  -- the ratios up to a given depth, and the lower bound `36`
  have key : ∀ j, j + 1 < kk l → 36 ≤ uu l j ∧ 36 ≤ uu l (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have := uu_succ hl hj
      omega
    | succ j ih =>
      intro hj
      have h2 := ih (by omega)
      have := uu_succ hl hj
      omega
  have last := uu_pred_kk hl
  have hL1 := LL_le l
  have hL2 := le_LL l
  have hb := bexp_small hl
  have hk' : uu l (kk l) = l - LL l - bexp l := by unfold uu; rw [if_neg (by omega)]
  refine ⟨h0, h1, fun j hj => ?_, fun j hj => ?_⟩
  · rcases Nat.lt_or_ge (j + 1) (kk l) with h | h
    · have h3 := key j h
      have h4 := uu_succ hl h
      omega
    · have hj' : j = kk l - 1 := by omega
      rw [show j + 1 = kk l by omega, hk', hj']
      omega
  · rcases Nat.lt_or_ge (j + 1) (kk l) with h | h
    · have h3 := key j h
      have h4 := uu_succ hl h
      omega
    · have hj' : j = kk l - 1 := by omega
      rw [show j + 1 = kk l by omega, hk', hj']
      omega

/-- `log₂ z_j`, the dimension exponent at depth `j ≤ k + 1`. -/
def zexp (l j : ℕ) : ℕ := if j ≤ kk l then l - pre l j else bexp l

lemma zexp_zero (l : ℕ) : zexp l 0 = l := by simp [zexp, pre_zero]

lemma zexp_leaf (l : ℕ) : zexp l (kk l + 1) = bexp l := by simp [zexp]

lemma zexp_kk (hl : 4095 ≤ l) : zexp l (kk l) = l - LL l := by simp [zexp, pre_kk hl]

lemma bexp_lt (hl : 4095 ≤ l) : bexp l + LL l ≤ l := by
  have h1 := bexp_small hl
  have h2 := LL_le l
  omega

/-- The dimensions split exactly: `z_j = D_j z_{j+1}`. -/
theorem zexp_succ (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) :
    zexp l j = uu l j + zexp l (j + 1) := by
  have hb := bexp_lt hl
  rcases Nat.lt_or_ge j (kk l) with h | h
  · have h1 := pre_mono l (Nat.le_succ j)
    have h2 : pre l (j + 1) ≤ LL l := by rw [← pre_kk hl]; exact pre_mono l h
    unfold zexp uu
    rw [if_pos hj, if_pos h, if_pos (show j + 1 ≤ kk l from h)]
    simp only [Nat.succ_eq_add_one] at h1
    omega
  · have hj' : j = kk l := by omega
    subst hj'
    unfold uu
    rw [if_neg (lt_irrefl _), zexp_leaf, zexp_kk hl]
    omega

/-- The exponents of the splits above depth `j` add up to `l - zexp l j`. -/
lemma sum_uu_range (hl : 4095 ≤ l) (j : ℕ) (hj : j ≤ kk l + 1) :
    (∑ i ∈ range j, uu l i) + zexp l j = l := by
  induction j with
  | zero => simp [zexp_zero]
  | succ j ih =>
    rw [sum_range_succ, Nat.add_assoc, ← zexp_succ hl (by omega)]
    exact ih (by omega)

/-- The product of all `D_j` is `d / b`. -/
theorem sum_uu (hl : 4095 ≤ l) :
    (∑ i ∈ range (kk l + 1), uu l i) + bexp l = l := by
  rw [← zexp_leaf l]
  exact sum_uu_range hl _ le_rfl

/-- Every internal level has dimension at least `√d`, with room to spare: `100 log₂ z_j ≥ 51 l`
for `j ≤ k`. -/
lemma zexp_lower (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l) : 51 * l ≤ 100 * zexp l j := by
  have h2 : pre l j ≤ LL l := by rw [← pre_kk hl]; exact pre_mono l hj
  have h3 := LL_le l
  unfold zexp
  rw [if_pos hj]
  omega

lemma zexp_le (l j : ℕ) (hl : 4095 ≤ l) : zexp l j ≤ l := by
  have := bexp_lt hl
  unfold zexp
  split_ifs <;> omega

end Depth

end Graded
