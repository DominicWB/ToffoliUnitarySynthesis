import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# The dimension fit (fitting the internal levels and the final split)

Let `d = 2^{n−1}`. A dyadic prefix with logarithmic ratios `u_0, …, u_{J+1}` (here in units of
`ln 2`) has sum `P = O(ln n)` and last level `x = u_{J+1} = Θ(ln n)`. The lemma extends it by
`k = Θ(ln n)` internal levels. The extension ends at `z = 2^{⌈(5/8) log₂ d⌉}`, so the internal
total is `Tint n = (n − 1) − ⌈5(n−1)/8⌉`.

**Construction** (that of the description). Put `S_k(t) = ∑_{i=1}^k t^i`. For `k ≥ 33`,
`S_k(11/4) ≥ S_{k+1}(8/3)` (`S_overlap`). The intervals `[S_k(8/3), S_k(11/4)]` therefore cover
`[S_33(8/3), ∞)`. The new levels are the differences of the floors of the partial sums
`x S_i(t)` (`extL`), for a count `k ≥ 33` and a ratio `t ∈ [8/3, 11/4]` in the window
`Tint n − P ≤ x S_k(t) < Tint n − P + 1`. Their sum is then exactly
`Tint n − P`, and level `i` is within `1` of `x t^{i+1}`.

An exact root of `x S_k(t) = Tint n − P` is not used. The schedule takes the **canonical
choice**: `kFit`, the least `k ≥ 33` with `Tint n − P ≤ x S_k(11/4)`, and `tFit`, the least point
`t` of the grid `8/3 + m/(12·2^N)` (`N = ⌈5 log₂ n⌉`) with `Tint n − P ≤ x S_k(t)`. Both are
determined by comparisons of rational numbers; the floors are integer parts of rationals; and no
rounding depends on deciding an equality between irrational numbers (`tFit_spec`: the grid point
lies in the window, by a Lipschitz bound for `S_k`).

**Conclusions** (`dimension_fit_window` for every `k, t` as above, `dimension_fit_canon` for the
canonical choice, eventually in `n`, uniformly in `P, x` satisfying the `O(ln n)` bounds). These
are recorded in `FitSpec`. All successive ratios of the late levels lie
in `[51/20, 14/5]`, a fixed compact subinterval of `(5/2, 29/10)`. This includes the step from
`x` and the final split `log₂(z/b_f)` for any leaf exponent `log₂ b_f = O(ln n)`. The count `k`
satisfies `(8/3)^k ≤ n` and `(5/3)(Tint n − P) ≤ x (11/4)^{k+1}`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Finset Filter

namespace Graded.Sec4

/-! ### The sums `S_k(t)` -/

/-- `S_k(t) = ∑_{i=1}^k t^i`. -/
noncomputable def S (k : ℕ) (t : ℝ) : ℝ := ∑ i ∈ range k, t ^ (i + 1)

lemma S_zero (t : ℝ) : S 0 t = 0 := by simp [S]

lemma S_succ (k : ℕ) (t : ℝ) : S (k + 1) t = S k t + t ^ (k + 1) := by
  simp only [S, Finset.sum_range_succ]

lemma S_eq (k : ℕ) {t : ℝ} (ht : t ≠ 1) : S k t = t * (t ^ k - 1) / (t - 1) := by
  have h : S k t = t * ∑ i ∈ range k, t ^ i := by
    rw [S, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, geom_sum_eq ht]
  ring

lemma S_mul_sub_one (k : ℕ) {t : ℝ} (ht : t ≠ 1) : (t - 1) * S k t = t ^ (k + 1) - t := by
  rw [S_eq k ht]
  have : t - 1 ≠ 0 := sub_ne_zero.2 ht
  field_simp
  ring

lemma S_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S k t :=
  Finset.sum_nonneg fun i _ => pow_nonneg ht _

lemma pow_le_S {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) : t ^ k ≤ S k t := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [S_succ]
  linarith [S_nonneg m ht]

/-- The intervals overlap from `k = 33` on: `S_{k+1}(8/3) ≤ S_k(11/4)`. -/
lemma S_overlap {k : ℕ} (hk : 33 ≤ k) : S (k + 1) (8 / 3) ≤ S k (11 / 4) := by
  rw [S_eq _ (by norm_num), S_eq _ (by norm_num)]
  have h1 : (448 / 165 : ℝ) ≤ (33 / 32) ^ k :=
    calc (448 / 165 : ℝ) ≤ (33 / 32) ^ 33 := by norm_num
      _ ≤ (33 / 32) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h2 : (11 / 4 : ℝ) ^ k = (33 / 32) ^ k * (8 / 3) ^ k := by
    rw [← mul_pow]; norm_num
  have h3 : (0 : ℝ) < (8 / 3) ^ k := by positivity
  rw [pow_succ, h2]
  set u := (8 / 3 : ℝ) ^ k
  set v := (33 / 32 : ℝ) ^ k
  have key : (64 / 15 : ℝ) * u ≤ 11 / 7 * (v * u) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 h3.le]
  have eL : 8 / 3 * (u * (8 / 3) - 1) / (8 / 3 - 1) = 64 / 15 * u - 8 / 5 := by ring
  have eR : 11 / 4 * (v * u - 1) / (11 / 4 - 1) = 11 / 7 * (v * u) - 11 / 7 := by ring
  rw [eL, eR]
  linarith

/-! ### The canonical choice of `k` and `t`

`k` is the least `k ≥ 33` with `T ≤ x S_k(11/4)`; then `x S_k(8/3) ≤ T` by the overlap. `t` is the
least point of the grid `8/3 + m / (12 · 2^N)`, `0 ≤ m ≤ 2^N`, with `T ≤ x S_k(t)`. If the grid
is fine enough (`x k² (11/4)^k ≤ 12 · 2^N`), then `x S_k(t) < T + 1` by a Lipschitz bound. All
quantities are rational, so both choices are made by comparisons of rational numbers (bisection
on `m`, since `S_k` is increasing); no equality between irrational numbers is decided. -/

/-- `t^{j+1} − s^{j+1} ≤ (j+1)(t − s) t^j` for `0 ≤ s ≤ t`. -/
lemma pow_succ_sub_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ j : ℕ, t ^ (j + 1) - s ^ (j + 1) ≤ (j + 1) * (t - s) * t ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := pow_succ_sub_le hs hst j
    have ht : 0 ≤ t := hs.trans hst
    have h1 : s ^ (j + 1) ≤ t ^ (j + 1) := pow_le_pow_left₀ hs hst _
    have h2 : t ^ (j + 1 + 1) - s ^ (j + 1 + 1) =
        t * (t ^ (j + 1) - s ^ (j + 1)) + s ^ (j + 1) * (t - s) := by ring
    have h3 : t * (t ^ (j + 1) - s ^ (j + 1)) ≤ t * ((j + 1) * (t - s) * t ^ j) :=
      mul_le_mul_of_nonneg_left ih ht
    have h4 : s ^ (j + 1) * (t - s) ≤ t ^ (j + 1) * (t - s) :=
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hst)
    rw [h2]
    push_cast
    calc t * (t ^ (j + 1) - s ^ (j + 1)) + s ^ (j + 1) * (t - s)
        ≤ t * ((j + 1) * (t - s) * t ^ j) + t ^ (j + 1) * (t - s) := add_le_add h3 h4
      _ = ((j : ℝ) + 1 + 1) * (t - s) * t ^ (j + 1) := by ring

/-- A Lipschitz bound for `S_k` on `[0, 11/4]`. -/
lemma S_sub_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 11 / 4) (k : ℕ) :
    S k t - S k s ≤ (t - s) * ((k : ℝ) ^ 2 * (11 / 4) ^ k) := by
  have h : S k t - S k s = ∑ i ∈ range k, (t ^ (i + 1) - s ^ (i + 1)) := by
    simp only [S, Finset.sum_sub_distrib]
  rw [h]
  have ht0 : 0 ≤ t := hs.trans hst
  calc ∑ i ∈ range k, (t ^ (i + 1) - s ^ (i + 1))
      ≤ ∑ _i ∈ range k, (t - s) * ((k : ℝ) * (11 / 4) ^ k) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hik : i + 1 ≤ k := Finset.mem_range.1 hi
        have h1 := pow_succ_sub_le hs hst i
        have h2 : t ^ i ≤ (11 / 4 : ℝ) ^ k :=
          (pow_le_pow_left₀ ht0 ht i).trans (pow_le_pow_right₀ (by norm_num) (by omega))
        have h3 : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
        calc t ^ (i + 1) - s ^ (i + 1) ≤ (i + 1) * (t - s) * t ^ i := h1
          _ = (t - s) * (((i : ℝ) + 1) * t ^ i) := by ring
          _ ≤ (t - s) * ((k : ℝ) * (11 / 4) ^ k) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul h3 h2 (pow_nonneg ht0 _) (Nat.cast_nonneg _)) (sub_nonneg.2 hst)
    _ = (t - s) * ((k : ℝ) ^ 2 * (11 / 4) ^ k) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **The canonical number of extension levels**: the least `k ≥ 33` with `T ≤ x S_k(11/4)`. -/
noncomputable def kFit (T x : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, 33 ≤ k ∧ (T : ℝ) ≤ x * S k (11 / 4) then Nat.find h else 33

lemma kFit_spec {T x : ℕ} (hx : 1 ≤ x) (hY : (x : ℝ) * S 33 (8 / 3) ≤ T) :
    33 ≤ kFit T x ∧ (x : ℝ) * S (kFit T x) (8 / 3) ≤ T ∧
      (T : ℝ) ≤ x * S (kFit T x) (11 / 4) := by
  classical
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hex : ∃ k, 33 ≤ k ∧ (T : ℝ) ≤ x * S k (11 / 4) := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (T : ℝ) (by norm_num : (1 : ℝ) < 11 / 4)
    refine ⟨m + 33, by omega, ?_⟩
    have h1 : (11 / 4 : ℝ) ^ m ≤ S (m + 33) (11 / 4) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans (pow_le_S (by omega) (by norm_num))
    have h2 : S (m + 33) (11 / 4) ≤ x * S (m + 33) (11 / 4) :=
      le_mul_of_one_le_left (S_nonneg _ (by norm_num)) hx1
    linarith
  have hk : kFit T x = Nat.find hex := by unfold kFit; rw [dif_pos hex]
  rw [hk]
  obtain ⟨h33, hhi⟩ := Nat.find_spec hex
  refine ⟨h33, ?_, hhi⟩
  rcases Nat.lt_or_ge 33 (Nat.find hex) with h | h
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have hlt : ¬ (T : ℝ) ≤ x * S (Nat.find hex - 1) (11 / 4) :=
      fun hY' => hmin ⟨by omega, hY'⟩
    have hov := S_overlap (k := Nat.find hex - 1) (by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hov
    have := mul_le_mul_of_nonneg_left hov hx0
    linarith [not_le.1 hlt]
  · have : Nat.find hex = 33 := le_antisymm h h33
    rw [this]; exact hY

/-- The grid of ratios between `8/3` and `11/4`: `8/3 + m / (12 · 2^N)`, `0 ≤ m ≤ 2^N`. -/
noncomputable def tGrid (N m : ℕ) : ℝ := 8 / 3 + (m : ℝ) / (12 * 2 ^ N)

lemma tGrid_zero (N : ℕ) : tGrid N 0 = 8 / 3 := by simp [tGrid]

lemma tGrid_top (N : ℕ) : tGrid N (2 ^ N) = 11 / 4 := by
  unfold tGrid
  push_cast
  have h : (0 : ℝ) < 2 ^ N := by positivity
  field_simp
  ring

lemma tGrid_mono (N : ℕ) : Monotone (tGrid N) := fun a b h => by
  unfold tGrid
  have h1 : (a : ℝ) ≤ b := by exact_mod_cast h
  have h2 : (0 : ℝ) < 12 * 2 ^ N := by positivity
  have := div_le_div_of_nonneg_right h1 h2.le
  linarith

lemma tGrid_succ (N m : ℕ) : tGrid N (m + 1) - tGrid N m = 1 / (12 * 2 ^ N) := by
  unfold tGrid; push_cast; ring

/-- **The canonical ratio**: the least grid point `t` with `T ≤ x S_k(t)`, for `k = kFit T x`. -/
noncomputable def tFit (N T x : ℕ) : ℝ := by
  classical
  exact if h : ∃ m, (T : ℝ) ≤ x * S (kFit T x) (tGrid N m) then tGrid N (Nat.find h)
    else 11 / 4

/-- The canonical ratio lies in `[8/3, 11/4]` and in the window `T ≤ x S_k(t) < T + 1`, if the
grid is fine enough. -/
lemma tFit_spec {N T x : ℕ} (hlo : (x : ℝ) * S (kFit T x) (8 / 3) ≤ T)
    (hhi : (T : ℝ) ≤ x * S (kFit T x) (11 / 4))
    (hN : (x : ℝ) * ((kFit T x : ℝ) ^ 2 * (11 / 4) ^ kFit T x) ≤ 12 * 2 ^ N) :
    8 / 3 ≤ tFit N T x ∧ tFit N T x ≤ 11 / 4 ∧ (T : ℝ) ≤ x * S (kFit T x) (tFit N T x) ∧
      (x : ℝ) * S (kFit T x) (tFit N T x) < T + 1 := by
  classical
  have htop : (T : ℝ) ≤ x * S (kFit T x) (tGrid N (2 ^ N)) := by rw [tGrid_top]; exact hhi
  have hex : ∃ m, (T : ℝ) ≤ x * S (kFit T x) (tGrid N m) := ⟨2 ^ N, htop⟩
  have ht : tFit N T x = tGrid N (Nat.find hex) := by unfold tFit; rw [dif_pos hex]
  rw [ht]
  have hm : Nat.find hex ≤ 2 ^ N := Nat.find_min' hex htop
  have h1 : 8 / 3 ≤ tGrid N (Nat.find hex) := by
    rw [← tGrid_zero N]; exact tGrid_mono N (Nat.zero_le _)
  have h2 : tGrid N (Nat.find hex) ≤ 11 / 4 := by
    rw [← tGrid_top N]; exact tGrid_mono N hm
  refine ⟨h1, h2, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, tGrid_zero]; linarith
  · obtain ⟨m', hm'⟩ : ∃ m', Nat.find hex = m' + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin := Nat.find_min hex (show m' < Nat.find hex by omega)
    rw [hm'] at h2 ⊢
    have hs0 : (0 : ℝ) ≤ tGrid N m' := by
      have := tGrid_mono N (Nat.zero_le m')
      rw [tGrid_zero] at this
      linarith
    have hL := S_sub_le hs0 (tGrid_mono N (Nat.le_succ m')) h2 (kFit T x)
    rw [tGrid_succ] at hL
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left hL hx0
    have hpos : (0 : ℝ) < 12 * 2 ^ N := by positivity
    have h4 : (x : ℝ) * (1 / (12 * 2 ^ N) * ((kFit T x : ℝ) ^ 2 * (11 / 4) ^ kFit T x)) ≤ 1 := by
      rw [mul_left_comm, one_div, inv_mul_le_iff₀ hpos, mul_one]
      exact hN
    have h5 := not_le.1 hmin
    linarith

/-! ### The rounded levels -/

/-- The rounded extension levels: differences of the floors of the partial sums `x S_i(t)`. -/
noncomputable def extL (x : ℕ) (t : ℝ) (i : ℕ) : ℕ :=
  ⌊(x : ℝ) * S (i + 1) t⌋₊ - ⌊(x : ℝ) * S i t⌋₊

lemma floorS_mono (x : ℕ) {t : ℝ} (ht : 0 ≤ t) : Monotone fun i => ⌊(x : ℝ) * S i t⌋₊ := by
  apply monotone_nat_of_le_succ
  intro i
  apply Nat.floor_le_floor
  rw [S_succ, mul_add]
  have : 0 ≤ (x : ℝ) * t ^ (i + 1) := by positivity
  linarith

lemma sum_extL (x : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ∑ i ∈ range k, extL x t i = ⌊(x : ℝ) * S k t⌋₊ := by
  unfold extL
  rw [Finset.sum_range_tsub (floorS_mono x ht)]
  simp [S_zero]

lemma extL_close (x : ℕ) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    |(extL x t i : ℝ) - x * t ^ (i + 1)| < 1 := by
  have hm := floorS_mono x ht (Nat.le_succ i)
  simp only at hm
  unfold extL
  rw [Nat.cast_sub hm]
  have h0 : 0 ≤ (x : ℝ) * S i t := mul_nonneg (Nat.cast_nonneg _) (S_nonneg _ ht)
  have h1 : 0 ≤ (x : ℝ) * S (i + 1) t := mul_nonneg (Nat.cast_nonneg _) (S_nonneg _ ht)
  have a1 := Nat.floor_le h1
  have a2 := Nat.lt_floor_add_one ((x : ℝ) * S (i + 1) t)
  have b1 := Nat.floor_le h0
  have b2 := Nat.lt_floor_add_one ((x : ℝ) * S i t)
  have e : (x : ℝ) * S (i + 1) t = x * S i t + x * t ^ (i + 1) := by rw [S_succ, mul_add]
  rw [abs_lt]
  constructor <;> linarith

/-! ### Asymptotic helpers -/

lemma ev_log_le (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * Real.log n + B ≤ ε * n := by
  have hc : 0 < ε / (2 * (|A| + 1)) := by positivity
  have h1 := tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.bound hc)
  filter_upwards [h1, eventually_ge_atTop (⌈2 * |B| / ε⌉₊), eventually_ge_atTop 1] with
    n hn hN h1n
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast h1n
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn0
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hlog,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ n)] at hn
  have hB : B ≤ ε * n / 2 := by
    have h2 : 2 * |B| / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    rw [div_le_iff₀ hε] at h2
    linarith [le_abs_self B]
  have hA1 : |A| + 1 ≠ 0 := by positivity
  have hA : A * Real.log n ≤ ε * n / 2 :=
    calc A * Real.log n ≤ |A| * Real.log n := mul_le_mul_of_nonneg_right (le_abs_self A) hlog
      _ ≤ (|A| + 1) * (ε / (2 * (|A| + 1)) * n) :=
          mul_le_mul (by linarith) hn hlog (by positivity)
      _ = ε * n / 2 := by field_simp
  linarith

lemma ev_log_ge (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

/-! ### The target -/

/-- `⌈5(n−1)/8⌉`: the exponent of the last internal dimension `z = 2^{⌈(5/8) log₂ d⌉}`. -/
def zexp (n : ℕ) : ℕ := (5 * (n - 1) + 7) / 8

/-- The internal total `log₂(d/z) = (n − 1) − ⌈5(n−1)/8⌉`. -/
def Tint (n : ℕ) : ℕ := n - 1 - zexp n

lemma zexp_lo (n : ℕ) (hn : 1 ≤ n) : 5 * n ≤ 8 * zexp n + 5 := by unfold zexp; omega
lemma zexp_hi (n : ℕ) (hn : 1 ≤ n) : 8 * zexp n ≤ 5 * n + 2 := by unfold zexp; omega
lemma Tint_lo (n : ℕ) (hn : 1 ≤ n) : 3 * n ≤ 8 * Tint n + 10 := by unfold Tint zexp; omega
lemma Tint_hi (n : ℕ) (hn : 1 ≤ n) : 8 * Tint n + 3 ≤ 3 * n := by unfold Tint zexp; omega
lemma zexp_add_Tint (n : ℕ) (hn : 1 ≤ n) : zexp n + Tint n = n - 1 := by unfold Tint zexp; omega

/-! ### The dimension fit -/

/-- The conclusions of the dimension fit for prefix sum `P`, last prefix level `x`, and the choice
`k, t`. -/
structure FitSpec (n P x k : ℕ) (t Cb : ℝ) : Prop where
  ht1 : 8 / 3 ≤ t
  ht2 : t ≤ 11 / 4
  hk : 33 ≤ k
  hP : P ≤ Tint n
  sum_eq : ∑ i ∈ range k, extL x t i = Tint n - P
  close : ∀ i, |(extL x t i : ℝ) - x * t ^ (i + 1)| < 1
  first : 51 / 20 * (x : ℝ) ≤ extL x t 0 ∧ (extL x t 0 : ℝ) ≤ 14 / 5 * x
  adj : ∀ i, 51 / 20 * (extL x t i : ℝ) ≤ extL x t (i + 1) ∧
    (extL x t (i + 1) : ℝ) ≤ 14 / 5 * extL x t i
  last : ∀ bexp : ℕ, (bexp : ℝ) ≤ Cb * Real.log n → bexp ≤ zexp n ∧
    51 / 20 * (extL x t (k - 1) : ℝ) ≤ ((zexp n - bexp : ℕ) : ℝ) ∧
    ((zexp n - bexp : ℕ) : ℝ) ≤ 14 / 5 * extL x t (k - 1)
  count_hi : (8 / 3 : ℝ) ^ k ≤ n
  count_lo : 5 / 3 * ((Tint n - P : ℕ) : ℝ) ≤ x * (11 / 4) ^ (k + 1)

/-- **The dimension fit**, in the form used by a compiler: the conclusions hold
for **every** `k ≥ 33` and **every** `t ∈ [8/3, 11/4]` in the window
`Tint n − P ≤ x S_k(t) < Tint n − P + 1` (in units of `ln 2`). An exact root
of `x S_k(t) = Tint n − P` is not needed. For a rational `t` every floor in `extL` is the
integer part of a rational number. The first three conclusions are the inputs of the canonical
choice (`kFit_spec`). -/
theorem dimension_fit_window (Cp cx Cx Cb : ℝ) (hcx : 0 < cx) :
    ∀ᶠ n : ℕ in atTop, ∀ P x : ℕ, (P : ℝ) ≤ Cp * Real.log n → cx * Real.log n ≤ x →
      (x : ℝ) ≤ Cx * Real.log n →
      1 ≤ x ∧ (x : ℝ) * S 33 (8 / 3) ≤ ((Tint n - P : ℕ) : ℝ) ∧
        ((Tint n - P : ℕ) : ℝ) + 1 ≤ n ∧
        ∀ (k : ℕ) (t : ℝ), 33 ≤ k → 8 / 3 ≤ t → t ≤ 11 / 4 →
          ((Tint n - P : ℕ) : ℝ) ≤ x * S k t →
          (x : ℝ) * S k t < ((Tint n - P : ℕ) : ℝ) + 1 → FitSpec n P x k t Cb := by
  set S33 := S 33 (8 / 3) with hS33
  have hS33 : 1 ≤ S33 := by
    rw [hS33]
    calc (1 : ℝ) ≤ (8 / 3) ^ 33 := one_le_pow₀ (by norm_num)
      _ ≤ S 33 (8 / 3) := pow_le_S (by norm_num) (by norm_num)
  filter_upwards [ev_log_ge (80 / cx), eventually_ge_atTop 1,
    ev_log_le (Cp + S33 * Cx) (9 / 4) (by norm_num : (0 : ℝ) < 3 / 8),
    ev_log_le (7 / 4 * Cp) 6 (by norm_num : (0 : ℝ) < 1 / 32),
    ev_log_le (51 / 20 * Cx + Cb) 5 (by norm_num : (0 : ℝ) < 29 / 1760)] with
    n hl hn1 E1 E3 E4
  intro P x hP hx1 hx2
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hx80 : (80 : ℝ) ≤ x := by
    have := (div_le_iff₀' hcx).1 hl
    linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hCx : 0 ≤ Cx * Real.log n := by linarith
  -- the target and the remaining total
  have hTlo : (3 : ℝ) * n ≤ 8 * Tint n + 10 := by exact_mod_cast Tint_lo n hn1
  have hThi : (8 : ℝ) * Tint n + 3 ≤ 3 * n := by exact_mod_cast Tint_hi n hn1
  have hzlo : (5 : ℝ) * n ≤ 8 * zexp n + 5 := by exact_mod_cast zexp_lo n hn1
  have hzhi : (8 : ℝ) * zexp n ≤ 5 * n + 2 := by exact_mod_cast zexp_hi n hn1
  have hS33Cx : 0 ≤ S33 * (Cx * Real.log n) := mul_nonneg (by linarith) hCx
  have hPT : (P : ℝ) ≤ Tint n := by linarith
  have hPT' : P ≤ Tint n := by exact_mod_cast hPT
  set T' : ℕ := Tint n - P with hT'
  have hT'r : (T' : ℝ) = Tint n - P := by rw [hT', Nat.cast_sub hPT']
  have hT'lo : S33 * x ≤ (T' : ℝ) := by
    rw [hT'r]
    have : S33 * (x : ℝ) ≤ S33 * (Cx * Real.log n) := mul_le_mul_of_nonneg_left hx2 (by linarith)
    linarith
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hT'n : (T' : ℝ) + 1 ≤ n := by
    rw [hT'r]; linarith [Nat.cast_nonneg (α := ℝ) P]
  refine ⟨by exact_mod_cast (by linarith : (1 : ℝ) ≤ x), by rw [mul_comm]; exact hT'lo,
    hT'n, ?_⟩
  -- every `k ≥ 33` and every `t` in the window
  intro k t hk ht1 ht2 hlo hhi
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hcl := extL_close x ht0
  -- `(t − 1) x S_k = x t^{k+1} − x t`
  have hid : (t - 1) * ((x : ℝ) * S k t) = x * t ^ (k + 1) - x * t := by
    rw [mul_left_comm, S_mul_sub_one k (by linarith)]; ring
  set X := (x : ℝ) * t ^ k with hX
  have hXk : (x : ℝ) * t ^ (k + 1) = t * X := by rw [hX, pow_succ]; ring
  rw [hXk] at hid
  have hT'0 : (0 : ℝ) ≤ T' := Nat.cast_nonneg _
  have ht10 : (0 : ℝ) ≤ t - 1 := by linarith
  have hXlo : (5 / 8 : ℝ) * T' ≤ X - x := by
    have h1 : t * (5 / 8 * T') ≤ t * (X - x) := by
      linarith [mul_nonneg (sub_nonneg.2 ht1) hT'0, mul_nonneg ht10 (sub_nonneg.2 hlo)]
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hXhi : X - x ≤ (7 / 11 : ℝ) * (T' + 1) := by
    have h1 : t * (X - x) ≤ t * (7 / 11 * (T' + 1)) := by
      linarith [mul_nonneg (sub_nonneg.2 ht2) (by linarith : (0 : ℝ) ≤ (T' : ℝ) + 1),
        mul_nonneg ht10 (by linarith : (0 : ℝ) ≤ (T' : ℝ) + 1 - x * S k t)]
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hlast := hcl (k - 1)
  rw [show k - 1 + 1 = k by omega, ← hX, abs_lt] at hlast
  refine ⟨ht1, ht2, hk, hPT', ?_, hcl, ?_, ?_, ?_, ?_, ?_⟩
  · -- the sum
    rw [sum_extL x ht0]
    exact (Nat.floor_eq_iff (hT'0.trans hlo)).2 ⟨hlo, hhi⟩
  · -- the first late ratio
    have h := hcl 0
    rw [zero_add, pow_one, abs_lt] at h
    have h1 : (x : ℝ) * (8 / 3) ≤ x * t := mul_le_mul_of_nonneg_left ht1 hx0.le
    have h2 : (x : ℝ) * t ≤ x * (11 / 4) := mul_le_mul_of_nonneg_left ht2 hx0.le
    constructor <;> linarith
  · -- adjacent late ratios
    intro i
    have hi := hcl i
    have hi1 := hcl (i + 1)
    set y := (x : ℝ) * t ^ (i + 1) with hy
    have hy1 : (x : ℝ) ≤ y := by
      have : (1 : ℝ) ≤ t ^ (i + 1) := one_le_pow₀ (by linarith)
      rw [hy]; exact le_mul_of_one_le_right hx0.le this
    have hyt : (x : ℝ) * t ^ (i + 1 + 1) = t * y := by rw [hy, pow_succ]; ring
    rw [hyt] at hi1
    rw [abs_lt] at hi hi1
    have h1 : (8 / 3 : ℝ) * y ≤ t * y := mul_le_mul_of_nonneg_right ht1 (by linarith)
    have h2 : t * y ≤ 11 / 4 * y := mul_le_mul_of_nonneg_right ht2 (by linarith)
    constructor <;> linarith
  · -- the final split
    intro bexp hb
    have hbz : (bexp : ℝ) ≤ zexp n := by linarith
    have hbz' : bexp ≤ zexp n := by exact_mod_cast hbz
    refine ⟨hbz', ?_, ?_⟩
    · rw [Nat.cast_sub hbz']
      have hT'le : (T' : ℝ) ≤ Tint n := by rw [hT'r]; linarith [Nat.cast_nonneg (α := ℝ) P]
      linarith
    · rw [Nat.cast_sub hbz']
      have hb0 : (0 : ℝ) ≤ bexp := Nat.cast_nonneg _
      linarith
  · -- `(8/3)^k ≤ n`
    have h1 : (8 / 3 : ℝ) ^ k ≤ t ^ k := pow_le_pow_left₀ (by norm_num) ht1 k
    have h2 : t ^ k ≤ S k t := pow_le_S (by omega) ht0
    have h3 : S k t ≤ (x : ℝ) * S k t :=
      le_mul_of_one_le_left (S_nonneg _ ht0) (by linarith)
    linarith
  · -- `(5/3) T' ≤ x (11/4)^{k+1}`
    have h1 : (t - 1) * S k t = t ^ (k + 1) - t := S_mul_sub_one k (by linarith)
    have h2 : t ^ (k + 1) ≤ (11 / 4) ^ (k + 1) := pow_le_pow_left₀ ht0 ht2 _
    have h3 : 0 ≤ S k t := S_nonneg _ ht0
    have h5 : 5 / 3 * S k t ≤ (t - 1) * S k t :=
      mul_le_mul_of_nonneg_right (by linarith) h3
    have h4 : 5 / 3 * S k t ≤ (11 / 4) ^ (k + 1) := by linarith
    have := mul_le_mul_of_nonneg_left h4 hx0.le
    linarith

/-- **The dimension fit for the canonical choice**: the count `kFit` and the
ratio `tFit` on the grid of step `2^{-N}/12`, `N = ⌈5 log₂ n⌉`, satisfy all conclusions. -/
theorem dimension_fit_canon (Cp cx Cx Cb : ℝ) (hcx : 0 < cx) :
    ∀ᶠ n : ℕ in atTop, ∀ P x : ℕ, (P : ℝ) ≤ Cp * Real.log n → cx * Real.log n ≤ x →
      (x : ℝ) ≤ Cx * Real.log n →
      FitSpec n P x (kFit (Tint n - P) x) (tFit (Nat.clog 2 (n ^ 5)) (Tint n - P) x) Cb := by
  filter_upwards [dimension_fit_window Cp cx Cx Cb hcx,
    ev_log_le Cx 0 (by norm_num : (0 : ℝ) < 1)] with n hn hxn
  intro P x hP hx1 hx2
  obtain ⟨hx, hlo33, hTn, h⟩ := hn P x hP hx1 hx2
  obtain ⟨hk33, hlo, hhi⟩ := kFit_spec hx hlo33
  have hx0 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- `(8/3)^k ≤ n`, hence `k ≤ n` and `(11/4)^k ≤ n²`
  have h83 : (8 / 3 : ℝ) ^ kFit (Tint n - P) x ≤ n := by
    have h1 : (8 / 3 : ℝ) ^ kFit (Tint n - P) x ≤ S (kFit (Tint n - P) x) (8 / 3) :=
      pow_le_S (by omega) (by norm_num)
    have h2 : S (kFit (Tint n - P) x) (8 / 3) ≤ x * S (kFit (Tint n - P) x) (8 / 3) :=
      le_mul_of_one_le_left (S_nonneg _ (by norm_num)) hx0
    linarith
  have hkn : (kFit (Tint n - P) x : ℝ) ≤ n := by
    have h1 : (kFit (Tint n - P) x : ℝ) ≤ 2 ^ kFit (Tint n - P) x := by
      exact_mod_cast (Nat.lt_two_pow_self (n := kFit (Tint n - P) x)).le
    have h2 : (2 : ℝ) ^ kFit (Tint n - P) x ≤ (8 / 3) ^ kFit (Tint n - P) x :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    linarith
  have h114 : (11 / 4 : ℝ) ^ kFit (Tint n - P) x ≤ (n : ℝ) ^ 2 := by
    calc (11 / 4 : ℝ) ^ kFit (Tint n - P) x ≤ ((8 / 3) ^ 2) ^ kFit (Tint n - P) x :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((8 / 3) ^ kFit (Tint n - P) x) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h83 2
  have hxn' : (x : ℝ) ≤ n := by linarith
  have hN : (x : ℝ) * ((kFit (Tint n - P) x : ℝ) ^ 2 * (11 / 4) ^ kFit (Tint n - P) x) ≤
      12 * 2 ^ Nat.clog 2 (n ^ 5) := by
    have h1 : ((n ^ 5 : ℕ) : ℝ) ≤ 2 ^ Nat.clog 2 (n ^ 5) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) (n ^ 5)
    have hk0 : (0 : ℝ) ≤ kFit (Tint n - P) x := Nat.cast_nonneg _
    have h2 : (kFit (Tint n - P) x : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hk0 hkn 2
    have h3 : (kFit (Tint n - P) x : ℝ) ^ 2 * (11 / 4) ^ kFit (Tint n - P) x ≤
        (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul h2 h114 (by positivity) (by positivity)
    have h4 : (x : ℝ) * ((kFit (Tint n - P) x : ℝ) ^ 2 * (11 / 4) ^ kFit (Tint n - P) x) ≤
        n * ((n : ℝ) ^ 2 * (n : ℝ) ^ 2) := mul_le_mul hxn' h3 (by positivity) hn0
    have h5 : (n : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ 2) = ((n ^ 5 : ℕ) : ℝ) := by push_cast; ring
    have h6 : (0 : ℝ) ≤ 2 ^ Nat.clog 2 (n ^ 5) := by positivity
    linarith
  obtain ⟨ht1, ht2, hw1, hw2⟩ := tFit_spec hlo hhi hN
  exact h _ _ hk33 ht1 ht2 hw1 hw2

/-- **The dimension fit**: existence of a choice `k, t`. -/
theorem dimension_fit (Cp cx Cx Cb : ℝ) (hcx : 0 < cx) :
    ∀ᶠ n : ℕ in atTop, ∀ P x : ℕ, (P : ℝ) ≤ Cp * Real.log n → cx * Real.log n ≤ x →
      (x : ℝ) ≤ Cx * Real.log n → ∃ k t, FitSpec n P x k t Cb := by
  filter_upwards [dimension_fit_canon Cp cx Cx Cb hcx] with n hn
  exact fun P x hP hx1 hx2 => ⟨_, _, hn P x hP hx1 hx2⟩

end Graded.Sec4
