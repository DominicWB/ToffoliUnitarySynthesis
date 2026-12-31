import GradedSynthesis.Exact.Sched

/-!
# The scales of the explicit schedule

For the explicit schedule (`sched e₀ n`, `e₀ ≥ 179`) and all large `n`:

* `amp_sched_le11`: `a_L ≤ c n^{−11}` for every `c > 0`: each level divides `a` by at least
  `σ_base/K_a ≥ 2^{17}` (`Sched.amp_le_pow`, for `Sched.OK`, `0 < c` and `j ≤ L`; here
  `Sec4.sched_OK` gives `Sched.OK`), and the `k + 1 ≥ log_{11/4}(n/(14 ln n))` late
  levels give `2^{34L} ≥ n^{22}`. Hence `a_L ≤ c n^{−10}` for every `c > 0` (`amp_sched_le`) and
  the description's `a_L ≤ n^{−10}` for each fixed `c > 0` (`amp_sched_le_fixed`).
* `b3_lam2_sched_le`: `b³ λ_L² ≤ 8 c² n^{−5}` for every `c > 0`, that is
  `C_4 b^{3/2} λ_L = O(n^{−5/2})` in the description's leaf mass bound (`b ≤ 2n⁵`, `λ_L ≤ a_L`).
* `lam_sched_ge`: `λ_j ≥ c n^{−211}` for every `c > 0` and all `j ≤ L`:
  `λ_L ∏_j σ_j = c 2^L ≥ c` and `∏_j σ_j² ≤ 2^{82L + e_0 + ⋯ + e_J} ≤ n^{422}`. Hence the
  description's `min_j λ_j ≥ n^{−C_3}` with `C_3 = 212` for each fixed `c > 0`
  (`lam_sched_ge_fixed`).

The proof of Theorem 1.1 of the cubic notes does not use these: it uses
`λ_L ≥ c 2^{−(n−1)}` (`Prog.lam_ge`), which
gives `m ≤ 2n + 8 + M` for `2^{−M} ≤ c` (`Prog.gexp_le`), and `λ_L ≤ c 2^{−39L}`
(`Sec4.Sched.lam_le_pow`), which with `n ≤ 16^L` gives `b³ λ_L² ≤ 1/16` for `0 < c ≤ 10^{−5}`
(`Prog.b3_lam2_le`); these hold for every schedule with `Sched.OK` and `0 < c`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Finset Filter

namespace Graded.Sec4.Sched

variable (S : Sched)

/-- `a_j ≤ c 2^{−17 j}` for `S.OK`, `0 < c` and `j ≤ L` (`K_a/σ_j ≤ 2^{−17}`, `Ka_div_σ_le`). -/
lemma amp_le_pow (hS : S.OK) {c : ℝ} (hc : 0 < c) :
    ∀ j, j ≤ S.L → S.amp c j ≤ c * (1 / 2 ^ 17) ^ j
  | 0, _ => by rw [amp_zero]; simp
  | j + 1, hj => by
    rw [amp_succ, pow_succ, ← mul_assoc]
    exact mul_le_mul (amp_le_pow hS hc j (by omega)) (S.Ka_div_σ_le hS j (by omega))
      (div_nonneg Ka_pos.le (S.σ_pos j).le) (by positivity)

end Graded.Sec4.Sched

namespace Graded.Exact

open Sec4

/-- **`a_L ≤ c n^{−11}`** for the explicit schedule: for `e₀ ≥ 179`, all large `n` and every
`c > 0`. -/
theorem amp_sched_le11 {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, 0 < c →
      (sched e₀ n).amp c (sched e₀ n).L * (n : ℝ) ^ 11 ≤ c := by
  have hlog := tendsto_natCast_atTop_atTop.eventually
    ((Real.isLittleO_pow_log_id_atTop (n := 23)).bound
      (by norm_num : (0 : ℝ) < 1 / 14 ^ 23))
  filter_upwards [sched_OK e₀ he, prefix_bounds e₀ (by omega), eventually_ge_atTop 2, ev_log_ge 1,
    hlog, ev_log_le (140 / 3) (25 / 12) (by norm_num : (0 : ℝ) < 1 / 8)] with
    n hOK hpre hn2 hl1 hl E1
  intro c hc
  obtain ⟨hS, hFS⟩ := hOK
  obtain ⟨hP, -, hx2⟩ := hpre
  set k := (kt e₀ n).1 with hkdef
  set x := xn e₀ n with hxdef
  set T : ℝ := (11 / 4) ^ (k + 1) with hTdef
  have hL : (sched e₀ n).L = Jn e₀ n + 3 + k := rfl
  have hlog0 : 0 ≤ Real.log n := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT0 : 0 < T := by positivity
  -- `n/2 ≤ x (11/4)^{k+1}` (as in the proof of the count field of `sched_OK`)
  have h1 : (n : ℝ) / 2 ≤ x * T := by
    have hc' := hFS.count_lo
    have hPT := hFS.hP
    rw [Nat.cast_sub hPT] at hc'
    have hTlo : (3 : ℝ) * n ≤ 8 * Tint n + 10 := by exact_mod_cast Tint_lo n (by omega)
    linarith
  -- `n ≤ 14 ln n · T`
  have h2 : (n : ℝ) ≤ 14 * Real.log n * T := by
    have : (x : ℝ) * T ≤ 7 * Real.log n * T := mul_le_mul_of_nonneg_right hx2 hT0.le
    linarith
  -- `(14 ln n)^{23} ≤ n`
  have h3 : (14 * Real.log n) ^ 23 ≤ n := by
    simp only [id, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog0 23),
      abs_of_nonneg hn0.le] at hl
    rw [mul_pow]
    have : (14 : ℝ) ^ 23 * (1 / 14 ^ 23 * n) = n := by field_simp
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 14 by norm_num) 23]
  -- `n^{22} ≤ T^{23}`
  have h4 : (n : ℝ) ^ 22 ≤ T ^ 23 := by
    have h5 : (n : ℝ) ^ 23 ≤ (14 * Real.log n) ^ 23 * T ^ 23 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hn0.le h2 23
    have h6 : (n : ℝ) ^ 23 ≤ n * T ^ 23 :=
      h5.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    rw [pow_succ] at h6
    have h7 : (n : ℝ) ^ 22 * n ≤ T ^ 23 * n := by linarith
    exact le_of_mul_le_mul_right h7 hn0
  -- `T^{23} ≤ 2^{34 L}`, since `(11/4)^{23} ≤ 2^{34}`
  have h8 : T ^ 23 ≤ (((2 : ℝ) ^ 17) ^ (sched e₀ n).L) ^ 2 := by
    have e1 : T ^ 23 = ((11 / 4 : ℝ) ^ 23) ^ (k + 1) := by
      rw [hTdef, ← pow_mul, mul_comm, pow_mul]
    have e2 : (((2 : ℝ) ^ 17) ^ (sched e₀ n).L) ^ 2 = (((2 : ℝ) ^ 17) ^ 2) ^ (sched e₀ n).L := by
      rw [← pow_mul, mul_comm, pow_mul]
    rw [e1, e2]
    calc ((11 / 4 : ℝ) ^ 23) ^ (k + 1) ≤ (((2 : ℝ) ^ 17) ^ 2) ^ (k + 1) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ (((2 : ℝ) ^ 17) ^ 2) ^ (sched e₀ n).L :=
          pow_le_pow_right₀ (by norm_num) (by rw [hL]; omega)
  have h9 : (n : ℝ) ^ 11 ≤ ((2 : ℝ) ^ 17) ^ (sched e₀ n).L := by
    have : ((n : ℝ) ^ 11) ^ 2 ≤ (((2 : ℝ) ^ 17) ^ (sched e₀ n).L) ^ 2 := by
      rw [← pow_mul]; exact h4.trans h8
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
  have ha := (sched e₀ n).amp_le_pow hS hc (sched e₀ n).L le_rfl
  have ha0 := (sched e₀ n).amp_pos hc (sched e₀ n).L
  calc (sched e₀ n).amp c (sched e₀ n).L * (n : ℝ) ^ 11
      ≤ c * (1 / 2 ^ 17) ^ (sched e₀ n).L * ((2 : ℝ) ^ 17) ^ (sched e₀ n).L :=
        mul_le_mul ha h9 (by positivity) (by positivity)
    _ = c := by rw [mul_assoc, ← mul_pow]; norm_num

/-- **`a_L ≤ c n^{−10}`** for the explicit schedule: for `e₀ ≥ 179`, all large `n` and every
`c > 0` (from `amp_sched_le11`). -/
theorem amp_sched_le {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, 0 < c →
      (sched e₀ n).amp c (sched e₀ n).L * (n : ℝ) ^ 10 ≤ c := by
  filter_upwards [amp_sched_le11 he, eventually_ge_atTop 1] with n h hn
  intro c hc
  have ha0 := (sched e₀ n).amp_pos hc (sched e₀ n).L
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (n : ℝ) ^ 10 ≤ (n : ℝ) ^ 11 := pow_le_pow_right₀ hn1 (by norm_num)
  exact (mul_le_mul_of_nonneg_left this ha0.le).trans (h c hc)

/-- **`a_L ≤ n^{−10}`** for the explicit schedule with `e₀ ≥ 179` and each
fixed `c > 0`, for all large `n` (from `amp_sched_le11`, once `n ≥ c`). -/
theorem amp_sched_le_fixed {e₀ : ℕ} (he : 179 ≤ e₀) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (sched e₀ n).amp c (sched e₀ n).L * (n : ℝ) ^ 10 ≤ 1 := by
  have hbig : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)
  filter_upwards [amp_sched_le11 he, hbig, eventually_gt_atTop 0] with n h hb hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (sched e₀ n).amp c (sched e₀ n).L * (n : ℝ) ^ 10 * n ≤ 1 * n := by
    calc (sched e₀ n).amp c (sched e₀ n).L * (n : ℝ) ^ 10 * n
        = (sched e₀ n).amp c (sched e₀ n).L * (n : ℝ) ^ 11 := by ring
      _ ≤ c := h c hc
      _ ≤ 1 * n := by linarith
  exact le_of_mul_le_mul_right h2 hn0

/-- **`b³ λ_L² ≤ 8 c² n^{−5}`** for the explicit schedule, that is
`C_4 b^{3/2} λ_L = O(n^{−5/2})` in the description's leaf mass bound: for `e₀ ≥ 179`, all large
`n` and every `c > 0`. -/
theorem b3_lam2_sched_le {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, 0 < c →
      ((2 : ℝ) ^ (sched e₀ n).bexp) ^ 3 * (sched e₀ n).lam c (sched e₀ n).L ^ 2 * (n : ℝ) ^ 5 ≤
        8 * c ^ 2 := by
  filter_upwards [sched_OK e₀ he, amp_sched_le he] with n hOK ha
  intro c hc
  set S := sched e₀ n with hSdef
  have hb : (2 : ℝ) ^ S.bexp ≤ 2 * (n : ℝ) ^ 5 := by exact_mod_cast hOK.1.b_hi
  have hl0 := S.lam_pos hc S.L
  have hl : S.lam c S.L * (n : ℝ) ^ 10 ≤ c :=
    le_trans (mul_le_mul_of_nonneg_right (S.lam_le_amp hc S.L) (by positivity)) (ha c hc)
  have hl2 : (S.lam c S.L * (n : ℝ) ^ 10) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
  calc ((2 : ℝ) ^ S.bexp) ^ 3 * S.lam c S.L ^ 2 * (n : ℝ) ^ 5
      ≤ (2 * (n : ℝ) ^ 5) ^ 3 * S.lam c S.L ^ 2 * (n : ℝ) ^ 5 := by gcongr
    _ = 8 * (S.lam c S.L * (n : ℝ) ^ 10) ^ 2 := by ring
    _ ≤ 8 * c ^ 2 := by linarith

/-- **`λ_j ≥ c n^{−211}`** for the explicit schedule: for `e₀ ≥ 179`, all large `n`, every
`c > 0` and every `j ≤ L` (hence the description's `min_j λ_j ≥ n^{−C_3}` with `C_3 = 212` once
`n ≥ 1/c`, `lam_sched_ge_fixed`). -/
theorem lam_sched_ge {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, 0 < c → ∀ j ≤ (sched e₀ n).L,
      c ≤ (sched e₀ n).lam c j * (n : ℝ) ^ 211 := by
  filter_upwards [sched_OK e₀ he, pow_prefix_sched_le he, pow_L_sched_le he] with n hOK hP hL
  intro c hc j hj
  set S := sched e₀ n with hSdef
  have hS := hOK.1
  set Q := ∏ i ∈ range S.L, S.σ i with hQdef
  have hQ0 : 0 < Q := prod_pos fun i _ => S.σ_pos i
  -- `λ_L ∏_j σ_j = c 2^L ≥ c`
  have hlam : c ≤ S.lam c S.L * Q := by
    have e1 : S.lam c S.L * Q = c * 2 ^ S.L := by
      unfold Sched.lam
      rw [hQdef, mul_assoc, ← prod_mul_distrib,
        prod_congr rfl fun i _ => div_mul_cancel₀ (2 : ℝ) (S.σ_pos i).ne', prod_const, card_range]
    rw [e1]
    have : (1 : ℝ) ≤ 2 ^ S.L := one_le_pow₀ (by norm_num)
    nlinarith
  -- `∏_j σ_j ≤ n^{211}`
  have hQ : Q ≤ (n : ℝ) ^ 211 := by
    have h1 : Q ^ 2 ≤ (2 : ℝ) ^ (82 * S.L + ∑ i ∈ range (S.J + 1), S.e i) := by
      rw [hQdef, ← prod_pow]; exact prod_σ_sq_le hS
    have h2 : (2 : ℕ) ^ (82 * S.L + ∑ i ∈ range (S.J + 1), S.e i) ≤ n ^ 422 := by
      rw [pow_add, mul_comm 82, pow_mul, show 422 = 5 * 82 + 12 by norm_num, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hL _) hP
    have h3 : Q ^ 2 ≤ ((n : ℝ) ^ 211) ^ 2 := by
      have h2' := (Nat.cast_le (α := ℝ)).2 h2
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h2'
      rw [← pow_mul]
      exact h1.trans h2'
    exact (pow_le_pow_iff_left₀ hQ0.le (by positivity) two_ne_zero).1 h3
  -- `λ_L ≤ λ_j` (`2/σ_i ≤ 1`)
  have hmono : ∀ m, j + m ≤ S.L → S.lam c (j + m) ≤ S.lam c j := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm
      rw [← add_assoc, Sched.lam_succ]
      have h2 : 2 / S.σ (j + m) ≤ 1 := by
        rw [div_le_one (S.σ_pos _)]
        have := S.σ_ge hS (j + m) (by omega)
        have : (2 : ℝ) ≤ 2 ^ pσ := by unfold pσ; norm_num
        linarith
      have hl := S.lam_pos hc (j + m)
      calc S.lam c (j + m) * (2 / S.σ (j + m)) ≤ S.lam c (j + m) * 1 :=
            mul_le_mul_of_nonneg_left h2 hl.le
        _ = S.lam c (j + m) := mul_one _
        _ ≤ S.lam c j := ih (by omega)
  have hLj : S.lam c S.L ≤ S.lam c j := by
    have := hmono (S.L - j) (by omega)
    rwa [Nat.add_sub_cancel' hj] at this
  have hl0 := S.lam_pos hc S.L
  calc c ≤ S.lam c S.L * Q := hlam
    _ ≤ S.lam c j * (n : ℝ) ^ 211 := mul_le_mul hLj hQ hQ0.le (S.lam_pos hc j).le

/-- **`min_j λ_j ≥ n^{−C_3}`** with `C_3 = 212` for the explicit schedule
with `e₀ ≥ 179` and each fixed `c > 0`, for all large `n` and every `j ≤ L` (from `lam_sched_ge`,
once `n ≥ 1/c`). -/
theorem lam_sched_ge_fixed {e₀ : ℕ} (he : 179 ≤ e₀) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ (sched e₀ n).L, 1 ≤ (sched e₀ n).lam c j * (n : ℝ) ^ 212 := by
  have hbig : ∀ᶠ n : ℕ in atTop, 1 / c ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / c))
  filter_upwards [lam_sched_ge he, hbig] with n h hb
  intro j hj
  have h1 := h c hc j hj
  have hcn : 1 ≤ c * n := by
    have := mul_le_mul_of_nonneg_left hb hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (1 : ℝ) ≤ c * n := hcn
    _ ≤ (sched e₀ n).lam c j * (n : ℝ) ^ 211 * n := mul_le_mul_of_nonneg_right h1 hn0
    _ = (sched e₀ n).lam c j * (n : ℝ) ^ 212 := by ring

end Graded.Exact
