import GradedSynthesis.Sec4.Concrete

/-!
# The early-sum and late-sum bounds of the schedule

These are the two sum bounds of the schedule of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md). For every schedule with the schedule properties (`S.OK`), every
`c > 0` and every `w ≤ J`:

* `Sched.sum_early_le`: `∑_{j=w}^{J} √(z_w/z_j) t_j ≤ 2 t_w`, the early-sum bound
  (`z_w/z_j = ∏_{w≤i<j} D_i`, `D_i = 2^{e_i}`).

For the explicit schedule (`sched e₀ n`, `e₀ ≥ 179`) and every fixed `c > 0`:

* `rr_J_sched_le`: `r_{J+1} ≤ 4 ln n` for all large `n` (`r_{J+1} = O(ln n)`);
* `tt_J_sched_pow`: `t_{J+1}^{50} n^{162} ≤ (K₁ c²)^{50} (4 ln n)^{100} 2^{54 e₀}` for all large
  `n`, that is `t_{J+1} = O(n^{−12κ} ln² n)` with `12κ = 162/50 = 3.24`;
* `late_sum_sq_tendsto`: `n² ∑_{J<j<L} t_j → 0` as `n → ∞`, the late-sum bound
  `n² ∑_{j>J}^{L−1} t_j = o(1)`.

The fixed-error analysis does not use these. Its two sum hypotheses (`Sec5.Hyp.early_sum`,
`Sec5.Hyp.late_sum`) are discharged directly: the early one from the termwise prefix bound
(`Sched.tt_mult_height`, `Sched.hyp_early_sum`), the late one from the weaker
`t_{J+1} ≤ β/(480 n)` (`tt_J_small`, `Sched.hyp_late_sum`).
-/

open Finset Filter Topology

namespace Graded.Sec4

namespace Sched

/-- The late levels decay geometrically: `∑_{J<j<L} t_j ≤ 2 t_{J+1}`, for `S.OK` and `0 < c`. -/
lemma sum_late_le (S : Sched) (hS : S.OK) {c : ℝ} (hc : 0 < c) :
    ∑ j ∈ Ioo S.J S.L, S.tt c j ≤ 2 * S.tt c (S.J + 1) := by
  have key : ∀ m, S.J + 1 + m < S.L →
      ∑ j ∈ Ico (S.J + 1) (S.J + 1 + m), S.tt c j + 2 * S.tt c (S.J + 1 + m) ≤
        2 * S.tt c (S.J + 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [show S.J + 1 + (m + 1) = S.J + 1 + m + 1 by omega,
        sum_Ico_succ_top (by omega)]
      have h1 := ih (by omega)
      have hd := decay hS hc (S.J + 1 + m) hm
      linarith
  have hJL := hS.JL
  have hI : Ioo S.J S.L = Ico (S.J + 1) (S.J + 1 + (S.L - S.J - 2) + 1) := by
    ext j; simp only [mem_Ioo, mem_Ico]; omega
  rw [hI, sum_Ico_succ_top (by omega)]
  have h := key (S.L - S.J - 2) (by omega)
  have := tt_pos (S := S) hc (S.J + 1 + (S.L - S.J - 2))
  linarith

/-- **The early-sum bound**: for `S.OK`, `0 < c` and `w ≤ J`,
`∑_{j=w}^{J} √(z_w/z_j) t_j ≤ 2 t_w`, with `z_w/z_j = ∏_{w≤i<j} D_i` and `D_i = 2^{e_i}`
(from the prefix decay `√D_j t_{j+1} ≤ t_j/2` for `j < J`, `decay_pre`). -/
lemma sum_early_le (S : Sched) (hS : S.OK) {c : ℝ} (hc : 0 < c) {w : ℕ} (hw : w ≤ S.J) :
    ∑ j ∈ Icc w S.J, Real.sqrt (∏ i ∈ Ico w j, (2 : ℝ) ^ S.e i) * S.tt c j ≤
      2 * S.tt c w := by
  -- `√(z_w/z_{w+m}) t_{w+m} ≤ 2^{−m} t_w` along the prefix
  have key : ∀ m, w + m ≤ S.J →
      Real.sqrt (∏ i ∈ Ico w (w + m), (2 : ℝ) ^ S.e i) * S.tt c (w + m) ≤
        (1 / 2) ^ m * S.tt c w := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hd := decay_pre hS hc (w + m) (by omega)
      rw [show w + (m + 1) = w + m + 1 by omega, prod_Ico_succ_top (by omega),
        Real.sqrt_mul (prod_nonneg fun i _ => by positivity), pow_succ]
      have hs : 0 ≤ Real.sqrt (∏ i ∈ Ico w (w + m), (2 : ℝ) ^ S.e i) := Real.sqrt_nonneg _
      have := tt_pos (S := S) hc w
      nlinarith [mul_le_mul_of_nonneg_left hd hs]
  have geom : ∀ m, ∑ j ∈ Ico w (w + m), ((1 : ℝ) / 2) ^ (j - w) = 2 - 2 * (1 / 2) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show w + (m + 1) = w + m + 1 by omega, sum_Ico_succ_top (by omega), ih,
        show w + m - w = m by omega]
      ring
  have ht := tt_pos (S := S) hc w
  have hI : Icc w S.J = Ico w (w + (S.J - w + 1)) := by
    ext j; simp only [mem_Icc, mem_Ico]; omega
  calc ∑ j ∈ Icc w S.J, Real.sqrt (∏ i ∈ Ico w j, (2 : ℝ) ^ S.e i) * S.tt c j
      ≤ ∑ j ∈ Icc w S.J, ((1 : ℝ) / 2) ^ (j - w) * S.tt c w := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_Icc] at hj
        have := key (j - w) (by omega)
        rwa [show w + (j - w) = j by omega] at this
    _ = (2 - 2 * (1 / 2) ^ (S.J - w + 1)) * S.tt c w := by
        rw [← sum_mul, hI, geom]
    _ ≤ 2 * S.tt c w := by
        have : (0 : ℝ) < (1 / 2) ^ (S.J - w + 1) := by positivity
        nlinarith

end Sched

/-- `r_{J+1} = O(ln n)` for the schedule: `r_{J+1} ≤ 4 ln n` for all large `n`. -/
lemma rr_J_sched_le {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in atTop, (sched e₀ n).rr ((sched e₀ n).J + 1) ≤ 4 * Real.log n := by
  filter_upwards [prefix_bounds e₀ (by omega), ev_log_ge 84] with n hpre hl
  obtain ⟨-, -, hx⟩ := hpre
  unfold Sched.rr
  show ((if Jn e₀ n + 1 ≤ Jn e₀ n then pσ + (77 * eC e₀ n (Jn e₀ n + 1) + 99) / 100
    else pσ + (eC e₀ n (Jn e₀ n + 1) + 1) / 2 : ℕ) : ℝ) + 1 ≤ 4 * Real.log n
  rw [if_neg (by omega), eC_pre le_rfl]
  have h1 : 2 * (pσ + (pre e₀ (Jn e₀ n + 1) + 1) / 2) ≤ 2 * pσ + xn e₀ n + 1 := by
    unfold xn; omega
  have h2 : (2 : ℝ) * ((pσ + (pre e₀ (Jn e₀ n + 1) + 1) / 2 : ℕ) : ℝ) ≤
      2 * pσ + xn e₀ n + 1 := by
    exact_mod_cast h1
  have h3 : (pσ : ℝ) = 40 := by norm_num [pσ]
  linarith

/-- `t_{J+1}^{50} n^{162} ≤ (K₁ c²)^{50} (4 ln n)^{100} 2^{54 e₀}` for all large `n`
(`t_{J+1} = O(n^{−12κ} ln² n)`, `12κ = 3.24`), for each fixed `c > 0`. -/
lemma tt_J_sched_pow {e₀ : ℕ} (he : 179 ≤ e₀) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (sched e₀ n).tt c ((sched e₀ n).J + 1) ^ 50 * (n : ℝ) ^ 162 ≤
      (K₁ * c ^ 2) ^ 50 * (4 * Real.log n) ^ 100 * 2 ^ (54 * e₀) := by
  filter_upwards [sched_OK e₀ he, rr_J_sched_le he] with n hOK hr
  have h := Sched.tt_J_pow hOK.1 hc
  have hn : ((sched e₀ n).n : ℝ) = n := rfl
  have he0 : (sched e₀ n).e 0 = e₀ := by
    show eC e₀ n 0 = e₀
    rw [eC_pre (Nat.zero_le _), pre_zero]
  rw [hn, he0] at h
  have hr0 := Sched.rr_pos (S := sched e₀ n) ((sched e₀ n).J + 1)
  have h2 : (K₁ * (sched e₀ n).rr ((sched e₀ n).J + 1) ^ 2 * c ^ 2) ^ 50 ≤
      (K₁ * c ^ 2) ^ 50 * (4 * Real.log n) ^ 100 := by
    rw [show (K₁ * c ^ 2) ^ 50 * (4 * Real.log n) ^ 100 =
      (K₁ * (4 * Real.log n) ^ 2 * c ^ 2) ^ 50 by ring]
    have hK := K₁_pos
    gcongr
  exact h.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

/-- **The late-sum bound**: for the schedule and each fixed `c > 0`,
`n² ∑_{J<j<L} t_j → 0` as `n → ∞`. -/
theorem late_sum_sq_tendsto {e₀ : ℕ} (he : 179 ≤ e₀) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 *
      ∑ j ∈ Ioo (sched e₀ n).J (sched e₀ n).L, (sched e₀ n).tt c j) atTop (𝓝 0) := by
  set C : ℝ := (K₁ * c ^ 2) ^ 50 * 4 ^ 100 * 2 ^ (54 * e₀) with hC
  set a : ℕ → ℝ := fun n => (n : ℝ) ^ 2 * (sched e₀ n).tt c ((sched e₀ n).J + 1) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by
    have := Sched.tt_pos (S := sched e₀ n) hc ((sched e₀ n).J + 1)
    positivity
  -- `a_n^{50} ≤ C (ln n)^{100} / n`
  have hlog : Tendsto (fun n : ℕ => C * (Real.log n ^ 100 / (1 * (n : ℝ) + 0))) atTop (𝓝 0) := by
    have := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 100 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).const_mul C
    simpa using this
  have hpow : Tendsto (fun n => a n ^ 50) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => pow_nonneg (ha0 n) 50) ?_ hlog
    filter_upwards [tt_J_sched_pow he hc, eventually_ge_atTop 1, ev_log_ge 0] with n h hn1 hl
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < n := by linarith
    have ht := Sched.tt_pos (S := sched e₀ n) hc ((sched e₀ n).J + 1)
    rw [one_mul, add_zero, ← mul_div_assoc, le_div_iff₀ hn0]
    have h162 : (n : ℝ) ^ 100 * n ≤ (n : ℝ) ^ 162 := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hn (by norm_num)
    calc a n ^ 50 * n
        = (sched e₀ n).tt c ((sched e₀ n).J + 1) ^ 50 * ((n : ℝ) ^ 100 * n) := by
          rw [ha]; ring
      _ ≤ (sched e₀ n).tt c ((sched e₀ n).J + 1) ^ 50 * (n : ℝ) ^ 162 :=
          mul_le_mul_of_nonneg_left h162 (by positivity)
      _ ≤ (K₁ * c ^ 2) ^ 50 * (4 * Real.log n) ^ 100 * 2 ^ (54 * e₀) := h
      _ = C * Real.log n ^ 100 := by rw [hC]; ring
  -- `a_n → 0`
  have hlim : Tendsto a atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hpow (ε ^ 50) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (ha0 n) 50)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 n)]
    exact lt_of_pow_lt_pow_left₀ 50 hε.le h1
  -- `0 ≤ n² ∑_{J<j<L} t_j ≤ 2 a_n`
  have h2 : Tendsto (fun n => 2 * a n) atTop (𝓝 0) := by simpa using hlim.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ h2
  · have : 0 ≤ ∑ j ∈ Ioo (sched e₀ n).J (sched e₀ n).L, (sched e₀ n).tt c j :=
      sum_nonneg fun j _ => (Sched.tt_pos (S := sched e₀ n) hc j).le
    positivity
  · filter_upwards [sched_OK e₀ he] with n hOK
    have h := Sched.sum_late_le (sched e₀ n) hOK.1 hc
    have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    calc (n : ℝ) ^ 2 * ∑ j ∈ Ioo (sched e₀ n).J (sched e₀ n).L, (sched e₀ n).tt c j
        ≤ (n : ℝ) ^ 2 * (2 * (sched e₀ n).tt c ((sched e₀ n).J + 1)) :=
          mul_le_mul_of_nonneg_left h this
      _ = 2 * a n := by rw [ha]; ring

end Graded.Sec4
