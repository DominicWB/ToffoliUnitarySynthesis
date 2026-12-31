import GradedSynthesis.Sec4.Fit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The public schedule

A schedule `S` has `L` internal levels (depths `0, …, L−1`) and leaves at depth `L`. Level `j`
splits with ratio `D_j = 2^{e_j}` into `s_j = 2^{f_j}` colours. `J` is the end of the prefix,
`b = 2^{bexp}` is the leaf dimension, and `d = 2^{n−1}` is the root dimension. `Sched.OK`
collects the properties of the schedule of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md) used in its envelope and fixed-error analyses. The schedule is built
in `Sec4/Concrete.lean`.

* Colours: `s_j = 2^{pσ + ⌈(77/100) e_j⌉}` in the prefix (`j ≤ J`). This is
  `2^{⌈log₂(√D_j σ_base e^{κu_j})⌉}` with `σ_base = 2^{pσ}` and `κ = 27/100`. Thereafter
  `s_j = 2^{pσ + ⌈e_j/2⌉}`.
* Amplitudes (the amplitude and scale steps): `σ_j = s_j/√D_j`, `a_{j+1} = (K_a/σ_j) a_j`,
  `λ_{j+1} = (2/σ_j) λ_j`, `a_0 = λ_0 = c`, `δ_j = K₁ r_j² a_j³`, `t_j = δ_j/λ_j`, `r_j = 1 + f_j`,
  `ς_j = s_j/(2D_j)`, and `μ_{j+1} = (1 + 1/n)(μ_j + 4t_j)`, `μ_0 = 1` (the envelope recursion).

The constants: `K_a = 8·10⁶ = 4 C_op` (the balancing lemma), `K₁ = 108` (the cubic remainder bound
for `𝓕` in node form), `σ_base = 2^{40}`, `β = 1/256`.
-/

open Finset

namespace Graded.Sec4

/-! ### Absolute constants -/

/-- `σ_base = 2^{pσ}`. -/
def pσ : ℕ := 40

/-- `K_a = 4 C_op = 8·10⁶`. -/
noncomputable def Ka : ℝ := 8 * 10 ^ 6

/-- `K₁ = 108`. -/
noncomputable def K₁ : ℝ := 108

/-- The rounding constant `β`. -/
noncomputable def β : ℝ := 1 / 256

lemma Ka_pos : 0 < Ka := by unfold Ka; norm_num
lemma Ka_le : Ka ≤ 2 ^ 23 := by unfold Ka; norm_num
lemma Ka_ge : 2 ≤ Ka := by unfold Ka; norm_num
lemma K₁_pos : 0 < K₁ := by unfold K₁; norm_num
lemma β_pos : 0 < β := by unfold β; norm_num

/-! ### Schedules -/

/-- Schedule data. -/
structure Sched where
  n : ℕ
  L : ℕ
  J : ℕ
  bexp : ℕ
  e : ℕ → ℕ
  f : ℕ → ℕ

/-- The properties of the schedule. -/
structure Sched.OK (S : Sched) : Prop where
  n_ge : 2 ≤ S.n
  JL : S.J + 1 < S.L
  sum_e : ∑ j ∈ range S.L, S.e j + S.bexp = S.n - 1
  int_le : ∑ j ∈ range (S.L - 1), S.e j ≤ Tint S.n
  b_lo : S.n ^ 5 ≤ 2 ^ S.bexp
  b_hi : 2 ^ S.bexp ≤ 2 * S.n ^ 5
  f_pre : ∀ j ≤ S.J, S.f j = pσ + (77 * S.e j + 99) / 100
  f_late : ∀ j, S.J < j → S.f j = pσ + (S.e j + 1) / 2
  e_pre : ∀ j ≤ S.J, 100 * (pσ + 1) ≤ 23 * S.e j
  e_ge : ∀ j < S.L, 2 * pσ + 2 ≤ S.e j
  r_ratio : ∀ j, j + 1 < S.L → S.f (j + 1) + 1 ≤ 4 * (S.f j + 1)
  pre_n : S.n ^ 2 ≤ 2 ^ S.e S.J
  pre_sum : 3 * S.e S.J ≤ ∑ i ∈ range (S.J + 1), S.e i + 2 * S.e 0
  count : S.n ≤ 16 ^ S.L

namespace Sched

variable (S : Sched)

/-! ### Colour exponents -/

lemma f_ge_half (hS : S.OK) (j : ℕ) (hj : j < S.L) : 2 * pσ + S.e j ≤ 2 * S.f j := by
  rcases Nat.lt_or_ge S.J j with h | h
  · rw [hS.f_late j h]; omega
  · rw [hS.f_pre j h]; omega

lemma f_le_e (hS : S.OK) (j : ℕ) (hj : j < S.L) : S.f j ≤ S.e j := by
  rcases Nat.lt_or_ge S.J j with h | h
  · rw [hS.f_late j h]; have := hS.e_ge j hj; omega
  · rw [hS.f_pre j h]; have := hS.e_pre j h; omega

lemma f_pre_ge (hS : S.OK) (j : ℕ) (hj : j ≤ S.J) : 4 * pσ + 3 * S.e j ≤ 4 * S.f j := by
  rw [hS.f_pre j hj]; omega

lemma f_pre_ge' (hS : S.OK) (j : ℕ) (hj : j ≤ S.J) : 100 * pσ + 77 * S.e j ≤ 100 * S.f j := by
  rw [hS.f_pre j hj]; omega

/-! ### The multipliers `σ_j = s_j/√D_j` -/

/-- `σ_j = 2^{f_j}/√(2^{e_j})`. -/
noncomputable def σ (j : ℕ) : ℝ := 2 ^ S.f j / Real.sqrt (2 ^ S.e j)

lemma sqrtD_pos (j : ℕ) : 0 < Real.sqrt ((2 : ℝ) ^ S.e j) := Real.sqrt_pos.2 (by positivity)

lemma σ_pos (j : ℕ) : 0 < S.σ j := div_pos (by positivity) (S.sqrtD_pos j)

lemma σ_sq (j : ℕ) : S.σ j ^ 2 = (2 : ℝ) ^ (2 * S.f j) / 2 ^ S.e j := by
  rw [σ, div_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm]

/-- `σ_j ≥ σ_base`. -/
lemma σ_ge (hS : S.OK) (j : ℕ) (hj : j < S.L) : (2 : ℝ) ^ pσ ≤ S.σ j := by
  have h := S.f_ge_half hS j hj
  have h2 : ((2 : ℝ) ^ pσ) ^ 2 ≤ S.σ j ^ 2 := by
    rw [σ_sq, le_div_iff₀ (by positivity), ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (pow_le_pow_iff_left₀ (by positivity) (S.σ_pos j).le two_ne_zero).1 h2

/-- In the prefix, `√D_j / σ_j² ≤ σ_base^{−2}`. -/
lemma sqrtD_div_σsq_pre (hS : S.OK) (j : ℕ) (hj : j ≤ S.J) :
    Real.sqrt ((2 : ℝ) ^ S.e j) / S.σ j ^ 2 ≤ 1 / 4 ^ pσ := by
  have h := S.f_pre_ge hS j hj
  have hs := S.sqrtD_pos j
  have hσ : 0 < S.σ j ^ 2 := by have := S.σ_pos j; positivity
  rw [div_le_div_iff₀ hσ (by positivity), one_mul]
  -- square both sides
  have key : (Real.sqrt ((2 : ℝ) ^ S.e j) * 4 ^ pσ) ^ 2 ≤ (S.σ j ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), σ_sq, div_pow, le_div_iff₀ (by positivity)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
      ← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (pow_le_pow_iff_left₀ (by positivity) hσ.le two_ne_zero).1 key

/-- After the prefix, `1/σ_j² ≤ σ_base^{−2}`. -/
lemma inv_σsq_le (hS : S.OK) (j : ℕ) (hj : j < S.L) : 1 / S.σ j ^ 2 ≤ 1 / 4 ^ pσ := by
  have h := S.σ_ge hS j hj
  have : (4 : ℝ) ^ pσ ≤ S.σ j ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h 2
  exact one_div_le_one_div_of_le (by positivity) this

/-! ### Amplitudes -/

/-- `r_j = 1 + log₂ s_j`. -/
noncomputable def rr (j : ℕ) : ℝ := S.f j + 1

/-- `a_j = c ∏_{i<j} K_a/σ_i`. -/
noncomputable def amp (c : ℝ) (j : ℕ) : ℝ := c * ∏ i ∈ range j, (Ka / S.σ i)

/-- `λ_j = c ∏_{i<j} 2/σ_i`. -/
noncomputable def lam (c : ℝ) (j : ℕ) : ℝ := c * ∏ i ∈ range j, (2 / S.σ i)

/-- `δ_j = K₁ r_j² a_j³`. -/
noncomputable def del (c : ℝ) (j : ℕ) : ℝ := K₁ * S.rr j ^ 2 * S.amp c j ^ 3

/-- `t_j = δ_j/λ_j`. -/
noncomputable def tt (c : ℝ) (j : ℕ) : ℝ := S.del c j / S.lam c j

/-- `μ_0 = 1`, `μ_{j+1} = (1 + 1/n)(μ_j + 4t_j)`. -/
noncomputable def μ (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (1 + 1 / (S.n : ℝ)) * (μ c j + 4 * S.tt c j)

/-- `ς_j = s_j/(2D_j)`. -/
noncomputable def ςd (j : ℕ) : ℝ := 2 ^ S.f j / 2 ^ (S.e j + 1)

/-- The per-level factor `ρ_j = K_a³/(2σ_j²)` of `t_{j+1}/t_j`. -/
noncomputable def ρ (j : ℕ) : ℝ := Ka ^ 3 / (2 * S.σ j ^ 2)

variable {S}

lemma rr_pos (j : ℕ) : 0 < S.rr j := by unfold rr; positivity

lemma amp_succ (c : ℝ) (j : ℕ) : S.amp c (j + 1) = S.amp c j * (Ka / S.σ j) := by
  rw [amp, amp, prod_range_succ, mul_assoc]

lemma lam_succ (c : ℝ) (j : ℕ) : S.lam c (j + 1) = S.lam c j * (2 / S.σ j) := by
  rw [lam, lam, prod_range_succ, mul_assoc]

lemma amp_pos {c : ℝ} (hc : 0 < c) (j : ℕ) : 0 < S.amp c j := by
  unfold amp
  exact mul_pos hc (prod_pos fun i _ => div_pos Ka_pos (S.σ_pos i))

lemma lam_pos {c : ℝ} (hc : 0 < c) (j : ℕ) : 0 < S.lam c j := by
  unfold lam
  exact mul_pos hc (prod_pos fun i _ => div_pos two_pos (S.σ_pos i))

lemma del_pos {c : ℝ} (hc : 0 < c) (j : ℕ) : 0 < S.del c j := by
  unfold del
  have := S.rr_pos j
  have := amp_pos (S := S) hc j
  have := K₁_pos
  positivity

lemma tt_pos {c : ℝ} (hc : 0 < c) (j : ℕ) : 0 < S.tt c j :=
  div_pos (del_pos hc j) (lam_pos hc j)

lemma amp_zero (c : ℝ) : S.amp c 0 = c := by simp [amp]
lemma lam_zero (c : ℝ) : S.lam c 0 = c := by simp [lam]

lemma tt_zero {c : ℝ} (hc : 0 < c) : S.tt c 0 = K₁ * S.rr 0 ^ 2 * c ^ 2 := by
  rw [tt, del, amp_zero, lam_zero]; field_simp

/-- `t_{j+1} = t_j (r_{j+1}/r_j)² ρ_j`. -/
lemma tt_succ {c : ℝ} (hc : 0 < c) (j : ℕ) :
    S.tt c (j + 1) = S.tt c j * (S.rr (j + 1) / S.rr j) ^ 2 * S.ρ j := by
  have hσ := S.σ_pos j
  have hr := S.rr_pos j
  have ha := amp_pos (S := S) hc j
  have hl := lam_pos (S := S) hc j
  rw [tt, tt, del, del, amp_succ, lam_succ, ρ]
  field_simp

/-- `ς_j √D_j λ_{j+1} = λ_j` (the scale identity). -/
lemma ςd_lam (c : ℝ) (j : ℕ) :
    S.ςd j * Real.sqrt ((2 : ℝ) ^ S.e j) * S.lam c (j + 1) = S.lam c j := by
  have hs := S.sqrtD_pos j
  have hss : Real.sqrt ((2 : ℝ) ^ S.e j) * Real.sqrt ((2 : ℝ) ^ S.e j) = 2 ^ S.e j :=
    Real.mul_self_sqrt (by positivity)
  rw [lam_succ, ςd, σ]
  have h2 : (2 : ℝ) ^ (S.e j + 1) = 2 ^ S.e j * 2 := pow_succ _ _
  rw [h2]
  generalize Real.sqrt ((2 : ℝ) ^ S.e j) = s at hs hss ⊢
  rw [← hss]
  field_simp

lemma ςd_pos (j : ℕ) : 0 < S.ςd j := by unfold ςd; positivity

/-- `ς_j D_j = s_j/2`, and `ς_j (D_j/s_j) = 1/2`. -/
lemma ςd_mul (j : ℕ) : S.ςd j * 2 ^ S.e j = 2 ^ S.f j / 2 := by
  unfold ςd; rw [pow_succ]; field_simp

lemma ςd_le_one (hS : S.OK) (j : ℕ) (hj : j < S.L) : S.ςd j ≤ 1 := by
  unfold ςd
  rw [div_le_one (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (by have := S.f_le_e hS j hj; omega)

/-! ### Decay of `t_j` -/

lemma ρ_le (hS : S.OK) (j : ℕ) (hj : j < S.L) : S.ρ j ≤ 1 / 2 ^ 12 := by
  have h1 := S.inv_σsq_le hS j hj
  have hσ : 0 < S.σ j ^ 2 := by have := S.σ_pos j; positivity
  have hK : Ka ^ 3 ≤ 2 ^ 69 := by
    calc Ka ^ 3 ≤ (2 ^ 23) ^ 3 := pow_le_pow_left₀ Ka_pos.le Ka_le 3
      _ = 2 ^ 69 := by norm_num
  unfold ρ
  calc Ka ^ 3 / (2 * S.σ j ^ 2) = Ka ^ 3 / 2 * (1 / S.σ j ^ 2) := by field_simp
    _ ≤ 2 ^ 69 / 2 * (1 / 4 ^ pσ) :=
        mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    _ = 1 / 2 ^ 12 := by unfold pσ; norm_num

lemma ρ_pre_le (hS : S.OK) (j : ℕ) (hj : j ≤ S.J) :
    Real.sqrt ((2 : ℝ) ^ S.e j) * S.ρ j ≤ 1 / 2 ^ 12 := by
  have h1 := S.sqrtD_div_σsq_pre hS j hj
  have hσ : 0 < S.σ j ^ 2 := by have := S.σ_pos j; positivity
  have hK : Ka ^ 3 ≤ 2 ^ 69 := by
    calc Ka ^ 3 ≤ (2 ^ 23) ^ 3 := pow_le_pow_left₀ Ka_pos.le Ka_le 3
      _ = 2 ^ 69 := by norm_num
  unfold ρ
  calc Real.sqrt ((2 : ℝ) ^ S.e j) * (Ka ^ 3 / (2 * S.σ j ^ 2))
      = Ka ^ 3 / 2 * (Real.sqrt ((2 : ℝ) ^ S.e j) / S.σ j ^ 2) := by field_simp
    _ ≤ 2 ^ 69 / 2 * (1 / 4 ^ pσ) :=
        mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    _ = 1 / 2 ^ 12 := by unfold pσ; norm_num

lemma rr_ratio_sq (hS : S.OK) (j : ℕ) (hj : j + 1 < S.L) : (S.rr (j + 1) / S.rr j) ^ 2 ≤ 16 := by
  have h := hS.r_ratio j hj
  have hr := S.rr_pos j
  have h' : S.rr (j + 1) ≤ 4 * S.rr j := by
    unfold rr; exact_mod_cast (by omega : S.f (j + 1) + 1 ≤ 4 * (S.f j + 1))
  have h0 : 0 ≤ S.rr (j + 1) / S.rr j := div_nonneg (S.rr_pos _).le hr.le
  have h1 : S.rr (j + 1) / S.rr j ≤ 4 := by rw [div_le_iff₀ hr]; linarith
  nlinarith

/-- **Prefix decay**: `√D_j t_{j+1} ≤ t_j/2` for `j < J`. -/
lemma decay_pre (hS : S.OK) {c : ℝ} (hc : 0 < c) (j : ℕ) (hj : j < S.J) :
    Real.sqrt ((2 : ℝ) ^ S.e j) * S.tt c (j + 1) ≤ S.tt c j / 2 := by
  have hjL : j + 1 < S.L := by have := hS.JL; omega
  rw [tt_succ hc]
  have h1 := rr_ratio_sq hS j hjL
  have h2 := ρ_pre_le hS j hj.le
  have ht := tt_pos (S := S) hc j
  have hρ : 0 ≤ S.ρ j := by unfold ρ; have := S.σ_pos j; have := Ka_pos; positivity
  have hs := S.sqrtD_pos j
  calc Real.sqrt ((2 : ℝ) ^ S.e j) * (S.tt c j * (S.rr (j + 1) / S.rr j) ^ 2 * S.ρ j)
      = S.tt c j * (S.rr (j + 1) / S.rr j) ^ 2 * (Real.sqrt ((2 : ℝ) ^ S.e j) * S.ρ j) := by
        ring
    _ ≤ S.tt c j * 16 * (1 / 2 ^ 12) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 ht.le) h2 (by positivity) (by positivity)
    _ ≤ S.tt c j / 2 := by nlinarith

/-- **Late decay**: `t_{j+1} ≤ t_j/2` for `J ≤ j` (and in fact for every level). -/
lemma decay (hS : S.OK) {c : ℝ} (hc : 0 < c) (j : ℕ) (hj : j + 1 < S.L) :
    S.tt c (j + 1) ≤ S.tt c j / 2 := by
  rw [tt_succ hc]
  have h1 := rr_ratio_sq hS j hj
  have h2 := ρ_le hS j (by omega)
  have ht := tt_pos (S := S) hc j
  calc S.tt c j * (S.rr (j + 1) / S.rr j) ^ 2 * S.ρ j ≤ S.tt c j * 16 * (1 / 2 ^ 12) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 ht.le) h2
          (by unfold ρ; have := S.σ_pos j; have := Ka_pos; positivity) (by positivity)
    _ ≤ S.tt c j / 2 := by nlinarith

lemma tt_le_zero (hS : S.OK) {c : ℝ} (hc : 0 < c) : ∀ j, j < S.L → S.tt c j ≤ S.tt c 0
  | 0, _ => le_rfl
  | j + 1, hj => by
    have h1 := decay hS hc j hj
    have h2 := tt_le_zero hS hc j (by omega)
    have := tt_pos (S := S) hc j
    linarith

lemma sum_tt_le (hS : S.OK) {c : ℝ} (hc : 0 < c) :
    ∀ m, m < S.L → ∑ j ∈ range m, S.tt c j + 2 * S.tt c m ≤ 2 * S.tt c 0
  | 0, _ => by simp
  | m + 1, hm => by
    rw [sum_range_succ]
    have ih := sum_tt_le hS hc m (by omega)
    have hd := decay hS hc m hm
    linarith

/-- `∑_{j<m} t_j ≤ 2 t_0` for `m ≤ L`. -/
lemma sum_tt_le_two (hS : S.OK) {c : ℝ} (hc : 0 < c) (m : ℕ) (hm : m ≤ S.L) :
    ∑ j ∈ range m, S.tt c j ≤ 2 * S.tt c 0 := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp; exact (tt_pos hc 0).le
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h := sum_tt_le hS hc m' (by omega)
    rw [sum_range_succ]
    have := tt_pos (S := S) hc m'
    linarith

/-! ### Operator scales -/

lemma lam_le_amp {c : ℝ} (hc : 0 < c) : ∀ j, S.lam c j ≤ S.amp c j
  | 0 => by rw [lam_zero, amp_zero]
  | j + 1 => by
    rw [lam_succ, amp_succ]
    have := lam_le_amp hc j
    have hσ := S.σ_pos j
    have hl := lam_pos (S := S) hc j
    have h2 : 2 / S.σ j ≤ Ka / S.σ j := div_le_div_of_nonneg_right Ka_ge hσ.le
    exact mul_le_mul this h2 (by positivity) (amp_pos hc j).le

lemma Ka_div_σ_le (hS : S.OK) (j : ℕ) (hj : j < S.L) : Ka / S.σ j ≤ 1 / 2 ^ 17 := by
  have h := S.σ_ge hS j hj
  rw [div_le_div_iff₀ (S.σ_pos j) (by positivity), one_mul]
  calc Ka * 2 ^ 17 ≤ 2 ^ 23 * 2 ^ 17 := mul_le_mul_of_nonneg_right Ka_le (by positivity)
    _ = 2 ^ pσ := by unfold pσ; norm_num
    _ ≤ S.σ j := h

lemma amp_le_c (hS : S.OK) {c : ℝ} (hc : 0 < c) : ∀ j, j ≤ S.L → S.amp c j ≤ c
  | 0, _ => by rw [amp_zero]
  | j + 1, hj => by
    rw [amp_succ]
    have h1 := amp_le_c hS hc j (by omega)
    have h2 := Ka_div_σ_le hS j (by omega)
    have := amp_pos (S := S) hc j
    have h3 : 0 ≤ Ka / S.σ j := div_nonneg Ka_pos.le (S.σ_pos j).le
    nlinarith

/-- `a_j r_j` decreases. -/
lemma amp_rr_le (hS : S.OK) {c : ℝ} (hc : 0 < c) : ∀ j, j < S.L →
    S.amp c j * S.rr j ≤ c * S.rr 0
  | 0, _ => by rw [amp_zero]
  | j + 1, hj => by
    rw [amp_succ]
    have h1 := amp_rr_le hS hc j (by omega)
    have h2 := Ka_div_σ_le hS j (by omega)
    have h4 : S.rr (j + 1) ≤ 4 * S.rr j := by
      have := hS.r_ratio j hj
      unfold rr; exact_mod_cast (by omega : S.f (j + 1) + 1 ≤ 4 * (S.f j + 1))
    have ha := amp_pos (S := S) hc j
    have hr := S.rr_pos j
    have hr1 := S.rr_pos (j + 1)
    have h3 : 0 ≤ Ka / S.σ j := div_nonneg Ka_pos.le (S.σ_pos j).le
    calc S.amp c j * (Ka / S.σ j) * S.rr (j + 1) ≤ S.amp c j * (1 / 2 ^ 17) * (4 * S.rr j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 ha.le) h4 hr1.le (by positivity)
      _ ≤ S.amp c j * S.rr j := by nlinarith
      _ ≤ c * S.rr 0 := h1

/-- `λ_L ≤ c 2^{−39 L}`. -/
lemma lam_le_pow (hS : S.OK) {c : ℝ} (hc : 0 < c) :
    ∀ j, j ≤ S.L → S.lam c j ≤ c * (1 / 2 ^ 39) ^ j
  | 0, _ => by rw [lam_zero]; simp
  | j + 1, hj => by
    rw [lam_succ, pow_succ, ← mul_assoc]
    have h1 := lam_le_pow hS hc j (by omega)
    have h := S.σ_ge hS j (by omega)
    have h2 : 2 / S.σ j ≤ 1 / 2 ^ 39 := by
      rw [div_le_div_iff₀ (S.σ_pos j) (by positivity), one_mul]
      calc (2 : ℝ) * 2 ^ 39 = 2 ^ pσ := by unfold pσ; norm_num
        _ ≤ S.σ j := h
    exact mul_le_mul h1 h2 (div_nonneg two_pos.le (S.σ_pos j).le) (by positivity)

/-! ### The prefix bound on `t_{J+1}` -/

lemma ρ_eq (j : ℕ) : S.ρ j = Ka ^ 3 / (2 * 4 ^ pσ) * (2 ^ (2 * pσ + S.e j) / 2 ^ (2 * S.f j)) := by
  unfold ρ
  rw [σ_sq]
  rw [show (4 : ℝ) ^ pσ = 2 ^ (2 * pσ) by rw [pow_mul]; norm_num, pow_add]
  field_simp

lemma ρ_pre_pow (hS : S.OK) (j : ℕ) (hj : j ≤ S.J) :
    ((2 : ℝ) ^ (2 * pσ + S.e j) / 2 ^ (2 * S.f j)) ^ 50 ≤ 1 / 2 ^ (27 * S.e j) := by
  have h := f_pre_ge' S hS j hj
  rw [div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma Ka_cube_le : Ka ^ 3 / (2 * 4 ^ pσ) ≤ 1 := by
  rw [div_le_one (by positivity)]
  calc Ka ^ 3 ≤ (2 ^ 23) ^ 3 := pow_le_pow_left₀ Ka_pos.le Ka_le 3
    _ ≤ 2 * 4 ^ pσ := by unfold pσ; norm_num

/-- `t_{J+1}^{50} ≤ (K₁ r_{J+1}² c²)^{50} 2^{54 e₀} / n^{162}` (`n^{−6κ}` per amplitude). -/
lemma tt_J_pow (hS : S.OK) {c : ℝ} (hc : 0 < c) :
    S.tt c (S.J + 1) ^ 50 * (S.n : ℝ) ^ 162 ≤
      (K₁ * S.rr (S.J + 1) ^ 2 * c ^ 2) ^ 50 * 2 ^ (54 * S.e 0) := by
  -- `t_{J+1} = K₁ r² c² ∏_{i ≤ J} ρ_i`
  have hprod : ∀ m, S.tt c m = K₁ * S.rr m ^ 2 * c ^ 2 * ∏ i ∈ range m, S.ρ i := by
    intro m
    have hr := S.rr_pos m
    have : ∀ m, S.amp c m ^ 3 / S.lam c m = c ^ 2 * ∏ i ∈ range m, S.ρ i := by
      intro m
      induction m with
      | zero => rw [amp_zero, lam_zero]; simp; field_simp
      | succ m ih =>
        rw [amp_succ, lam_succ, prod_range_succ, ← mul_assoc, ← ih]
        have hσ := S.σ_pos m
        have hl := lam_pos (S := S) hc m
        unfold ρ
        field_simp
    rw [tt, del, mul_div_assoc, this]
    ring
  rw [hprod]
  set Q := ∏ i ∈ range (S.J + 1), (2 : ℝ) ^ (2 * pσ + S.e i) / 2 ^ (2 * S.f i) with hQ
  have hρQ : ∏ i ∈ range (S.J + 1), S.ρ i ≤ Q := by
    rw [hQ]
    apply prod_le_prod (fun i _ => by unfold ρ; have := S.σ_pos i; have := Ka_pos; positivity)
    intro i _
    rw [ρ_eq]
    have h0 : (0 : ℝ) ≤ 2 ^ (2 * pσ + S.e i) / 2 ^ (2 * S.f i) := by positivity
    calc Ka ^ 3 / (2 * 4 ^ pσ) * (2 ^ (2 * pσ + S.e i) / 2 ^ (2 * S.f i))
        ≤ 1 * (2 ^ (2 * pσ + S.e i) / 2 ^ (2 * S.f i)) :=
          mul_le_mul_of_nonneg_right Ka_cube_le h0
      _ = _ := one_mul _
  have hQ50 : Q ^ 50 ≤ 1 / 2 ^ (27 * ∑ i ∈ range (S.J + 1), S.e i) := by
    rw [hQ, ← prod_pow]
    calc ∏ i ∈ range (S.J + 1), ((2 : ℝ) ^ (2 * pσ + S.e i) / 2 ^ (2 * S.f i)) ^ 50
        ≤ ∏ i ∈ range (S.J + 1), (1 / (2 : ℝ) ^ (27 * S.e i)) :=
          prod_le_prod (fun i _ => by positivity)
            (fun i hi => ρ_pre_pow hS i (by rw [mem_range] at hi; omega))
      _ = 1 / 2 ^ (27 * ∑ i ∈ range (S.J + 1), S.e i) := by
          rw [prod_div_distrib, prod_const_one, prod_pow_eq_pow_sum, mul_sum]
  -- `2^{27 Σ e} 2^{54 e₀} ≥ 2^{81 e_J} ≥ n^{162}`
  have hsum := hS.pre_sum
  have hn : (S.n : ℝ) ^ 162 ≤ 2 ^ (27 * ∑ i ∈ range (S.J + 1), S.e i) * 2 ^ (54 * S.e 0) := by
    have h1 : ((S.n : ℝ) ^ 2) ^ 81 ≤ ((2 : ℝ) ^ S.e S.J) ^ 81 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hS.pre_n) 81
    rw [← pow_mul, ← pow_mul] at h1
    rw [← pow_add]
    calc (S.n : ℝ) ^ 162 = (S.n : ℝ) ^ (2 * 81) := by norm_num
      _ ≤ 2 ^ (S.e S.J * 81) := h1
      _ ≤ 2 ^ (27 * ∑ i ∈ range (S.J + 1), S.e i + 54 * S.e 0) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
  have hQ0 : 0 ≤ ∏ i ∈ range (S.J + 1), S.ρ i :=
    prod_nonneg fun i _ => by unfold ρ; have := S.σ_pos i; have := Ka_pos; positivity
  have hK : 0 ≤ K₁ * S.rr (S.J + 1) ^ 2 * c ^ 2 := by have := K₁_pos; positivity
  have hρ50 : (∏ i ∈ range (S.J + 1), S.ρ i) ^ 50 ≤ Q ^ 50 := pow_le_pow_left₀ hQ0 hρQ 50
  have h2pos : (0 : ℝ) < 2 ^ (27 * ∑ i ∈ range (S.J + 1), S.e i) := by positivity
  calc (K₁ * S.rr (S.J + 1) ^ 2 * c ^ 2 * ∏ i ∈ range (S.J + 1), S.ρ i) ^ 50 * (S.n : ℝ) ^ 162
      = (K₁ * S.rr (S.J + 1) ^ 2 * c ^ 2) ^ 50 * ((∏ i ∈ range (S.J + 1), S.ρ i) ^ 50 *
          (S.n : ℝ) ^ 162) := by ring
    _ ≤ (K₁ * S.rr (S.J + 1) ^ 2 * c ^ 2) ^ 50 * ((1 / 2 ^ (27 * ∑ i ∈ range (S.J + 1), S.e i)) *
          (2 ^ (27 * ∑ i ∈ range (S.J + 1), S.e i) * 2 ^ (54 * S.e 0))) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hK 50)
        exact mul_le_mul (hρ50.trans hQ50) hn (pow_nonneg (Nat.cast_nonneg _) _)
          (by positivity)
    _ = (K₁ * S.rr (S.J + 1) ^ 2 * c ^ 2) ^ 50 * 2 ^ (54 * S.e 0) := by
        field_simp

/-! ### The Frobenius envelope `μ` -/

lemma μ_pos {c : ℝ} (hc : 0 < c) : ∀ j, 0 < S.μ c j
  | 0 => one_pos
  | j + 1 => by
    have := μ_pos hc j
    have := tt_pos (S := S) hc j
    have : (0 : ℝ) < 1 + 1 / (S.n : ℝ) := by positivity
    simp only [μ]; positivity

lemma μ_le (hS : S.OK) {c : ℝ} (hc : 0 < c) : ∀ j, j ≤ S.L →
    S.μ c j ≤ (1 + 1 / (S.n : ℝ)) ^ j * (1 + 4 * ∑ i ∈ range j, S.tt c i)
  | 0, _ => by simp [μ]
  | j + 1, hj => by
    have ih := μ_le hS hc j (by omega)
    have hn1 : (1 : ℝ) ≤ 1 + 1 / (S.n : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (S.n : ℝ) := by positivity
      linarith
    have hp : (1 : ℝ) ≤ (1 + 1 / (S.n : ℝ)) ^ j := one_le_pow₀ hn1
    have ht := tt_pos (S := S) hc j
    have hs : 0 ≤ ∑ i ∈ range j, S.tt c i := sum_nonneg fun i _ => (tt_pos hc i).le
    simp only [μ]
    rw [sum_range_succ, pow_succ]
    have : S.μ c j + 4 * S.tt c j ≤
        (1 + 1 / (S.n : ℝ)) ^ j * (1 + 4 * (∑ i ∈ range j, S.tt c i + S.tt c j)) := by
      nlinarith
    calc (1 + 1 / (S.n : ℝ)) * (S.μ c j + 4 * S.tt c j)
        ≤ (1 + 1 / (S.n : ℝ)) * ((1 + 1 / (S.n : ℝ)) ^ j *
            (1 + 4 * (∑ i ∈ range j, S.tt c i + S.tt c j))) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by ring

/-- Bernoulli: `(1 + 1/n)^L (1 − L/n) ≤ 1`. -/
lemma one_add_inv_pow_le (n L : ℕ) (hn : 1 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ L * (1 - L / (n : ℝ)) ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := one_add_mul_le_pow (a := -(1 / (n : ℝ))) (by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hn
    linarith) L
  have h1 : 1 - (L : ℝ) / n ≤ (1 - 1 / (n : ℝ)) ^ L := by
    have : (1 : ℝ) + L * -(1 / (n : ℝ)) = 1 - L / n := by ring
    rw [← this]; simpa [sub_eq_add_neg] using hb
  have h2 : (1 + 1 / (n : ℝ)) ^ L * (1 - 1 / (n : ℝ)) ^ L ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀
    · have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hn
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      nlinarith
    · have : 0 ≤ 1 / (n : ℝ) := by positivity
      nlinarith
  have hp : 0 ≤ (1 + 1 / (n : ℝ)) ^ L := by positivity
  calc (1 + 1 / (n : ℝ)) ^ L * (1 - L / (n : ℝ)) ≤ (1 + 1 / (n : ℝ)) ^ L * (1 - 1 / (n : ℝ)) ^ L :=
        mul_le_mul_of_nonneg_left h1 hp
    _ ≤ 1 := h2

/-- The number of levels: `82 L ≤ n`. -/
lemma L_le_n (hS : S.OK) : 82 * S.L ≤ S.n := by
  have h := hS.sum_e
  have hge : ∑ j ∈ range S.L, (2 * pσ + 2) ≤ ∑ j ∈ range S.L, S.e j :=
    sum_le_sum fun j hj => hS.e_ge j (mem_range.1 hj)
  simp only [sum_const, card_range, smul_eq_mul] at hge
  unfold pσ at hge
  have := hS.n_ge
  omega

/-- `μ_j ≤ 2` once `t_0 ≤ 1/16`. -/
lemma μ_le_two (hS : S.OK) {c : ℝ} (hc : 0 < c) (ht : S.tt c 0 ≤ 1 / 16) (j : ℕ)
    (hj : j ≤ S.L) : S.μ c j ≤ 2 := by
  have h1 := μ_le hS hc j hj
  have h2 := sum_tt_le_two hS hc j hj
  have hn1 : 1 ≤ S.n := by have := hS.n_ge; omega
  have hb := one_add_inv_pow_le S.n j hn1
  have hjn : (j : ℝ) / S.n ≤ 1 / 82 := by
    have : 82 * j ≤ S.n := (Nat.mul_le_mul_left 82 hj).trans (L_le_n hS)
    have hn0 : (0 : ℝ) < S.n := by exact_mod_cast hn1
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    exact_mod_cast (by omega : j * 82 ≤ 1 * S.n)
  have hp : 0 ≤ (1 + 1 / (S.n : ℝ)) ^ j := by positivity
  have hp2 : (1 + 1 / (S.n : ℝ)) ^ j ≤ 82 / 81 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (81 / 82 : ℝ) ≤ 1 - j / S.n) hp
    linarith
  have hs : 0 ≤ ∑ i ∈ range j, S.tt c i := sum_nonneg fun i _ => (tt_pos hc i).le
  have := tt_pos (S := S) hc 0
  calc S.μ c j ≤ (1 + 1 / (S.n : ℝ)) ^ j * (1 + 4 * ∑ i ∈ range j, S.tt c i) := h1
    _ ≤ 82 / 81 * (1 + 4 * (2 * (1 / 16))) := by
        exact mul_le_mul hp2 (by linarith) (by linarith) (by norm_num)
    _ ≤ 2 := by norm_num

end Sched

end Graded.Sec4
