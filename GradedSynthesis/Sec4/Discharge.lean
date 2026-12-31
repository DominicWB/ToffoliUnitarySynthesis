import GradedSynthesis.Sec4.Node

/-!
# Discharging the hypotheses of the fixed-error proposition

`Sched.hypW` proves every field of `Sec5.Hyp (S.dataW σf θ c) (S.par c)` for a schedule satisfying
`Sched.OK` and an **admissible word choice** `θ` (`WordsOK`: the words of every candidate within
`2δ` of an admissible target give admissible child targets). `Sched.hyp` is the case of the
canonical words, which are admissible by the balancing lemma (`wordsOK_wc0`). It assumes:

* conditions on the root amplitude `c` (`0 < c`, `t₀ = K₁ r₀² c² ≤ β/10`, `3 r₀ c ≤ 1/2`, `c ≤ 1`);
* one numerical condition on `n`: `t_{J+1} ≤ β/(480 n)`, which holds for large `n`
  (`Sec4/Final.lean`);
* the conclusion of the balancing lemma at this `n` (`h31`).

Field by field:
* `F_contr`, `F_rem`: the bounds for the graded map `𝓕` of Section 4.2 in node form
  (`Sec2.nodeF_contr`, `Sec2.nodeF_rem`), with the balanced colouring `grp` and `ς (D/s) = 1/2`.
* `adm_child`: from `WordsOK` (`hyp_adm_childW`), since every correction has norm at most `2δ`.
  For words satisfying the balancing bounds at a candidate within `2δ` (`child_bounds_of_flat`):
  `‖T‖ ≤ 3 C_op a/σ = (3/4) a'` and `τ(T) ≤ (1 + 1/n)(μ + 2t) λ'`, below the envelopes `a'` and
  `(1 + 1/n)(μ + 4t) λ' = μ' λ'` of the envelope recursion (`pairOK_of_flat`). With `5δ ≤ a`
  the operator bound sharpens to `‖T‖ ≤ (14/5) C_op a/σ = (7/10) a'`, the radius of the word
  tests in the description (`child_bounds_of_flat_sharp`, used by `accepts_of_flat` in
  `Sec4/Words.lean` for tests of every operator radius `ρ ≥ 7/10`, the compiler's `3/4` included;
  `child_bounds_of_flat` is its relaxation to the radius `(3/4) a'`).
  On the range `4δ` of the description, with `4δ ≤ a`, the envelopes `‖T‖ ≤ a'` and
  `τ(T) ≤ μ' λ'` hold as stated (`child_bounds_of_flat_wide`, `pairOK_of_flat_wide`; the
  canonical words: `pairOK_wc0_wide`), in `Sec4/DischargeWide.lean`, imported only by the root
  module.
* `leaf_contr`: the rounded leaf target is a contraction. Here `τ_b(A) ≤ 2λ_L` and
  `g ≤ βλ_L/√b` give `‖C‖ ≤ ‖A‖_F + 2bg ≤ 3√b λ_L ≤ 1`, directly. The description obtains it
  from its leaf mass bound (the intervals fit, as in Eq. (136), so `C` is the clean block of a
  unitary); Lean proves that fit separately, for `c ≤ 10^{−5}` and `μ_L ≤ 2`
  (`Prog.tot_le_of_mass`, `Prog.leaf_mass`).
* `g_le`, `early_sum`, `late_sum`: the identity `λ_H = (∏ς)√(z_H/z_h) λ_h` (from the steps of the
  scales) and the decay of `t` (the early-sum and late-sum bounds of the schedule). `early_sum`
  bounds the prefix terms one by one (`tt_mult_height`); `late_sum` uses only
  `t_{J+1} ≤ β/(480 n)` (`tt_J_small`), weaker than the late-sum bound. The two bounds themselves
  are `Sched.sum_early_le` and `late_sum_sq_tendsto` (`Sec4/LateSum.lean`).
* `pil_small`: the pilot allowance `H = 3n²` of the late depths gives `2^{-H} ≤ e^{-2n²}`.
* `clip_le`, `clip_eq`: the trace-power clipping rule of the data (`Sec4/Node.lean`,
  `norm_data_clp_le`, `data_clp_eq`), for every choice of thresholds.
* `root_budget`: `5δ₀ + 41βc ≤ 83c/512 ≤ 7c/40`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec4

open Graded.Sec5

namespace Sched

variable {S : Sched} {σf : S.SigmaF} {θ : S.WC}

/-! ### Height bookkeeping -/

lemma mult_succ (H h : ℕ) (hh : h ≤ H) :
    mult S.shape (H + 1) h = mult S.shape H h * S.shape.R H := by
  unfold mult; rw [prod_Ico_succ_top hh]

lemma mult_bot (H h : ℕ) (hh : h < H) :
    mult S.shape H h = S.shape.R h * mult S.shape H (h + 1) := by
  unfold mult; rw [prod_eq_prod_Ico_succ_bot hh]

lemma mult_self (h : ℕ) : mult S.shape h h = 1 := by simp [mult]

lemma scal_self (c : ℝ) (h : ℕ) : scal (S.dataW σf θ c) h h = 1 := by simp [scal]

lemma scal_nonneg (c : ℝ) (H h : ℕ) : 0 ≤ scal (S.dataW σf θ c) H h := by
  unfold scal
  exact prod_nonneg fun i _ => (S.ςh_pos i).le

lemma dim_mult : ∀ H, S.shape.dim H = mult S.shape H 0 * S.shape.b
  | 0 => by simp [Shape.dim, mult]
  | H + 1 => by
    show S.shape.R H * S.shape.dim H = _
    rw [dim_mult H, mult_succ H 0 (Nat.zero_le _)]; ring

/-- **The scale identity**: `λ_H = scal(H, h) √mult(H, h) λ_h` for `h ≤ H ≤ L`. -/
lemma lam_scal (c : ℝ) (h : ℕ) : ∀ m, h + m ≤ S.L →
    S.lam c (S.L - (h + m)) =
      scal (S.dataW σf θ c) (h + m) h * Real.sqrt (mult S.shape (h + m) h) * S.lam c (S.L - h)
  | 0, _ => by simp [scal_self, mult_self]
  | m + 1, hm => by
    have ih := lam_scal c h m (by omega)
    rw [show h + (m + 1) = h + m + 1 by ring]
    have hk : h + m < S.L := by omega
    have e1 : scal (S.dataW σf θ c) (h + m + 1) h = scal (S.dataW σf θ c) (h + m) h * S.ςd (S.L - 1 - (h + m)) := by
      unfold scal; rw [prod_Ioc_succ_top (by omega), S.data_ς hk]
    rw [e1, mult_succ _ _ (by omega), Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), S.R_eq hk]
    have hl := S.ςd_lam c (S.L - 1 - (h + m))
    rw [show S.L - 1 - (h + m) + 1 = S.L - (h + m) by omega, ih] at hl
    rw [show S.L - (h + m + 1) = S.L - 1 - (h + m) by omega, ← hl]
    push_cast
    ring

/-- `t` grows (by a factor at least `2`) with the height: for `S.OK`, `0 < c`, `1 ≤ h` and
`h + d ≤ L`, `t_h ≤ 2^{−d} t_{h+d}`. -/
lemma tt_height (hS : S.OK) {c : ℝ} (hc : 0 < c) :
    ∀ d h, 1 ≤ h → h + d ≤ S.L → S.tt c (S.L - h) ≤ (1 / 2) ^ d * S.tt c (S.L - (h + d))
  | 0, h, _, _ => by simp
  | d + 1, h, h1, hd => by
    have ih := tt_height hS hc d (h + 1) (by omega) (by omega)
    have hdec := decay hS hc (S.L - (h + 1)) (by omega)
    rw [show S.L - (h + 1) + 1 = S.L - h by omega] at hdec
    rw [show h + (d + 1) = h + 1 + d by ring, pow_succ]
    have := tt_pos (S := S) hc (S.L - (h + 1))
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) d]

/-- In the prefix region, for `S.OK`, `0 < c` and `h + m ≤ L`,
`√mult(h + m, h) t_h ≤ 2^{−m} t_{h+m}`. -/
lemma tt_mult_height (hS : S.OK) {c : ℝ} (hc : 0 < c) :
    ∀ m h, S.L - S.J ≤ h → h + m ≤ S.L →
      Real.sqrt (mult S.shape (h + m) h) * S.tt c (S.L - h) ≤ (1 / 2) ^ m * S.tt c (S.L - (h + m))
  | 0, h, _, _ => by simp [mult_self]
  | m + 1, h, hh, hm => by
    have ih := tt_mult_height hS hc m (h + 1) (by omega) (by omega)
    have hdec := decay_pre hS hc (S.L - 1 - h) (by have := hS.JL; omega)
    rw [show S.L - 1 - h + 1 = S.L - h by omega, show S.L - 1 - h = S.L - (h + 1) by omega] at hdec
    rw [show h + (m + 1) = h + 1 + m by ring, mult_bot _ _ (by omega), Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), S.R_eq (by omega), pow_succ]
    rw [show S.L - 1 - h = S.L - (h + 1) by omega]
    push_cast
    have hsq : 0 ≤ Real.sqrt (mult S.shape (h + 1 + m) (h + 1)) := Real.sqrt_nonneg _
    have := tt_pos (S := S) hc (S.L - (h + 1))
    calc Real.sqrt (2 ^ S.e (S.L - (h + 1))) * Real.sqrt (mult S.shape (h + 1 + m) (h + 1)) *
          S.tt c (S.L - h)
        = Real.sqrt (mult S.shape (h + 1 + m) (h + 1)) *
            (Real.sqrt (2 ^ S.e (S.L - (h + 1))) * S.tt c (S.L - h)) := by ring
      _ ≤ Real.sqrt (mult S.shape (h + 1 + m) (h + 1)) * (S.tt c (S.L - (h + 1)) / 2) :=
          mul_le_mul_of_nonneg_left hdec hsq
      _ = (Real.sqrt (mult S.shape (h + 1 + m) (h + 1)) * S.tt c (S.L - (h + 1))) / 2 := by ring
      _ ≤ (1 / 2) ^ m * S.tt c (S.L - (h + 1 + m)) / 2 := by linarith
      _ = (1 / 2) ^ m * (1 / 2) * S.tt c (S.L - (h + 1 + m)) := by ring

/-- `∑_{h ∈ [a, H)} 2^{−(H−h)} ≤ 1`. -/
lemma geom_sum_le (a : ℕ) : ∀ H, ∑ h ∈ Ico a H, (1 / 2 : ℝ) ^ (H - h) ≤ 1
  | 0 => by simp
  | H + 1 => by
    rcases Nat.lt_or_ge H a with h | h
    · rw [Ico_eq_empty (by omega)]; simp
    · rw [sum_Ico_succ_top h]
      have ih := geom_sum_le a H
      have e : ∑ k ∈ Ico a H, (1 / 2 : ℝ) ^ (H + 1 - k) =
          1 / 2 * ∑ k ∈ Ico a H, (1 / 2 : ℝ) ^ (H - k) := by
        rw [mul_sum]
        exact sum_congr rfl fun k hk => by
          rw [mem_Ico] at hk
          rw [show H + 1 - k = H - k + 1 by omega, pow_succ]; ring
      rw [e, show H + 1 - H = 1 by omega]
      linarith

/-- `∑_{h ∈ [1, m)} 2^{−(m−1−h)} ≤ 2`. -/
lemma geom_sum_le' : ∀ m, ∑ h ∈ Ico 1 m, (1 / 2 : ℝ) ^ (m - 1 - h) ≤ 2
  | 0 => by simp
  | m + 1 => by
    have h := geom_sum_le 1 m
    calc ∑ h ∈ Ico 1 (m + 1), (1 / 2 : ℝ) ^ (m + 1 - 1 - h)
        ≤ ∑ h ∈ Ico 1 (m + 1), (1 / 2 : ℝ) ^ (m + 1 - h) * 2 :=
          sum_le_sum fun k hk => by
            rw [mem_Ico] at hk
            rw [show m + 1 - k = m + 1 - 1 - k + 1 by omega, pow_succ]
            have : (0 : ℝ) ≤ (1 / 2) ^ (m + 1 - 1 - k) := by positivity
            linarith
      _ = 2 * ∑ h ∈ Ico 1 (m + 1), (1 / 2 : ℝ) ^ (m + 1 - h) := by rw [mul_sum]; ring_nf
      _ ≤ 2 * 1 := by gcongr; exact geom_sum_le 1 (m + 1)
      _ = 2 := by ring

/-! ### Lower bounds on the scales -/

lemma σ_le (hS : S.OK) {j : ℕ} (hj : j < S.L) : S.σ j ≤ 2 ^ S.e j := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (2 ^ S.e j) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))
  unfold σ
  calc (2 : ℝ) ^ S.f j / Real.sqrt (2 ^ S.e j) ≤ 2 ^ S.f j / 1 :=
        div_le_div_of_nonneg_left (by positivity) one_pos h1
    _ = 2 ^ S.f j := div_one _
    _ ≤ 2 ^ S.e j := pow_le_pow_right₀ (by norm_num) (S.f_le_e hS j hj)

lemma lam_ge (hS : S.OK) {c : ℝ} (hc : 0 < c) :
    ∀ j, j ≤ S.L → c / 2 ^ (∑ i ∈ range j, S.e i) ≤ S.lam c j
  | 0, _ => by simp [lam]
  | j + 1, hj => by
    rw [lam_succ, sum_range_succ, pow_add]
    have ih := lam_ge hS hc j (by omega)
    have hσ := σ_le hS (j := j) (by omega)
    have hσp := S.σ_pos j
    have h2 : 1 / (2 : ℝ) ^ S.e j ≤ 2 / S.σ j := by
      rw [div_le_div_iff₀ (by positivity) hσp]; linarith
    calc c / (2 ^ (∑ i ∈ range j, S.e i) * 2 ^ S.e j)
        = c / 2 ^ (∑ i ∈ range j, S.e i) * (1 / 2 ^ S.e j) := by field_simp
      _ ≤ S.lam c j * (2 / S.σ j) :=
          mul_le_mul ih h2 (by positivity) (lam_pos hc j).le

lemma lam_ge_n (hS : S.OK) {c : ℝ} (hc : 0 < c) {j : ℕ} (hj : j ≤ S.L) :
    c / 2 ^ S.n ≤ S.lam c j := by
  refine le_trans ?_ (lam_ge hS hc j hj)
  apply div_le_div_of_nonneg_left hc.le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  have h1 : ∑ i ∈ range j, S.e i ≤ ∑ i ∈ range S.L, S.e i :=
    sum_le_sum_of_subset (range_subset_range.2 hj)
  have := hS.sum_e
  omega

/-! ### Frobenius norms -/

lemma fnorm_le_sqrt_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    fnorm M ≤ Real.sqrt (Fintype.card ι) * ‖M‖ := by
  have h := fnorm_mul_le_left M 1
  rw [Matrix.mul_one] at h
  have h1 : fnorm (1 : Matrix ι ι ℂ) = Real.sqrt (Fintype.card ι) := by
    unfold fnorm
    congr 1
    rw [show (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) by simp]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · simp
    · intro j _ hj; simp [Matrix.one_apply, Ne.symm hj]
    · simp
  rw [h1] at h
  linarith


lemma ςd_inv_div (j : ℕ) : (S.ςd j)⁻¹ / Real.sqrt (2 ^ S.e j) = 2 / S.σ j := by
  have hs := S.sqrtD_pos j
  have hss : Real.sqrt ((2 : ℝ) ^ S.e j) * Real.sqrt ((2 : ℝ) ^ S.e j) = 2 ^ S.e j :=
    Real.mul_self_sqrt (by positivity)
  unfold ςd σ
  rw [pow_succ]
  generalize Real.sqrt ((2 : ℝ) ^ S.e j) = s at hs hss ⊢
  rw [← hss]
  field_simp

lemma fnorm_le_of_entries {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i j, ‖M i j‖ ≤ ε) : fnorm M ≤ Fintype.card ι * ε := by
  unfold fnorm
  rw [Real.sqrt_le_left (by positivity)]
  calc ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ ∑ _i : ι, ∑ _j : ι, ε ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    _ = (Fintype.card ι * ε) ^ 2 := by simp [sum_const, card_univ]; ring

lemma two_pow_le_exp (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp m := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc (2 : ℝ) ^ m ≤ Real.exp 1 ^ m := pow_le_pow_left₀ (by norm_num) h m
    _ = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]

/-! ### The hypotheses of the fixed-error proposition -/

/-! ### Admissible word choices -/

/-- A pair of words is **admissible at the candidate `A'`** (of height `k + 1`) if all its child
targets are admissible. -/
def PairOK (σf : S.SigmaF) (c : ℝ) (k : ℕ) (A' : Mat S.shape (k + 1)) (p : S.BW k × S.BW k) :
    Prop :=
  ∀ cc, (S.par c).Adm k (S.ctgtP σf k A' p cc)

/-- **Admissible word choices** (the envelopes for every candidate within `2δ`, the norm of
every correction, `norm_shift_le`): for every admissible
target `A` at height `k + 1` and every candidate `A'` with `‖A' − A‖ ≤ 2δ`, the words of `θ` at
`A'` are admissible. The canonical words are admissible by the balancing lemma (`wordsOK_wc0`); so
is a word choice built from proposals accepted by the compiler's tests (`Sec4/Words.lean`). On
the range `4δ` of the description the canonical words are admissible too, for `S.OK`, `0 < c`,
`K₁ r₀² c² ≤ 1/4` and the conclusion of the balancing lemma at `n` (`pairOK_wc0_wide_of_le`; the
case `K₁ r₀² c² ≤ β/10` is `pairOK_wc0_wide`; both in `Sec4/DischargeWide.lean`). -/
def WordsOK (σf : S.SigmaF) (θ : S.WC) (c : ℝ) : Prop :=
  ∀ k < S.L, ∀ A : Mat S.shape (k + 1), (S.par c).Adm (k + 1) A →
    ∀ A' : Mat S.shape (k + 1), ‖A' - A‖ ≤ 2 * S.del c (S.L - (k + 1)) →
      S.PairOK σf c k A' (θ k A')

/-- **With an admissible word choice the child targets are admissible** (`Hyp.adm_child`), for
`0 < c`: every candidate of an admissible target is within `2δ` of it (`norm_shift_le`). -/
lemma hyp_adm_childW {c : ℝ} (hc : 0 < c) (hW : S.WordsOK σf θ c) :
    ∀ k < (S.par c).L, ∀ A, (S.par c).Adm (k + 1) A → ∀ κ cc,
      (S.par c).Adm k (tgt (S.dataW σf θ c) k A κ cc) := by
  intro k hk A hA κ cc
  change k < S.L at hk
  have hsh := norm_shift_le (S.dataW σf θ c) (k := k) (S.data_δ_pos hc _).le
    (S.norm_data_clp_le hc k) A κ
  rw [S.data_δ (by omega) (by omega)] at hsh
  have hA' : ‖cand (S.dataW σf θ c) k A κ - A‖ ≤ 2 * S.del c (S.L - (k + 1)) := by
    rw [cand_sub]; exact hsh
  exact hW k hk A hA _ hA' cc

/-- **Child targets of flat words, with the radius of the word tests** (the basis-word tests of
the compiler in the description). For `S.OK`,
`0 < c`, `K₁ r₀² c² ≤ β/10` and `k < L`, let `A` be admissible at height `k + 1`,
`‖A' − A‖ ≤ 2δ`, and let the words `p` satisfy
the balancing bounds at `A'`. Then every child target `T` has
`‖T‖ ≤ (7/10) a_{j+1}` and `τ(T) ≤ (1 + 1/n)(μ_j + 2t_j) λ_{j+1}` (`j = L − 1 − k` the depth of
the parent). Here `(7/10) a_{j+1} = 14 C_op a_j/(5σ_j)` is the radius of the description
`r'_{j+1} = 14 C a_j/(5σ_j)` at Lean's constants `C_op = 2·10⁶` and `K_a = 4 C_op`: from
`5δ_j ≤ a_j` (which follows from `K₁ r₀² c² ≤ β/10`), `‖A'‖ ≤ (7/5) a_j`. These bounds give the
completeness of the word tests `WordTestsAt ρ` for every operator radius `ρ ≥ 7/10`
(`accepts_of_flat`; the tests of the description, `WordTestsSharp`, have `ρ = 7/10`, the
compiler's `WordTests` have `ρ = 3/4`) at the lower end of their Frobenius gap. -/
lemma child_bounds_of_flat_sharp (hS : S.OK) {c : ℝ} (hc : 0 < c)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) {k : ℕ} (hk : k < S.L)
    {A A' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA' : ‖A' - A‖ ≤ 2 * S.del c (S.L - (k + 1)))
    (hcard : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k))
    {p : S.BW k × S.BW k} (hp : GoodW S.n (σf.σ k hcard) A' p.1.1 p.2.1) (cc : Cell S.shape k) :
    ‖S.ctgtP σf k A' p cc‖ ≤ 7 / 10 * S.amp c (S.L - k) ∧
      fnorm (S.ctgtP σf k A' p cc) / Real.sqrt (S.shape.dim k) ≤
        (1 + 1 / (S.n : ℝ)) * (S.μ c (S.L - 1 - k) + 2 * S.tt c (S.L - 1 - k)) *
          S.lam c (S.L - k) := by
  have ht00 : S.tt c 0 = K₁ * S.rr 0 ^ 2 * c ^ 2 := tt_zero hc
  have htle : ∀ j, j < S.L → S.tt c j ≤ β / 10 := fun j hj =>
    (tt_le_zero hS hc j hj).trans (ht00 ▸ ht0)
  have hβ : β = 1 / 256 := rfl
  have hdel : ∀ j, S.del c j = S.tt c j * S.lam c j := fun j => by
    rw [tt, div_mul_cancel₀ _ (lam_pos hc j).ne']
  obtain ⟨hAn, hAf⟩ := hA
  change ‖A‖ ≤ S.amp c (S.L - (k + 1)) at hAn
  change fnorm A / Real.sqrt (S.shape.dim (k + 1)) ≤
    S.μ c (S.L - (k + 1)) * S.lam c (S.L - (k + 1)) at hAf
  set j := S.L - 1 - k with hj
  have hj1 : S.L - (k + 1) = j := by omega
  have hj2 : S.L - k = j + 1 := by omega
  rw [hj1] at hAn hAf hA'
  have hdl : 5 * S.del c j ≤ S.amp c j := by
    rw [hdel]
    have h1 := htle j (by omega)
    have h2 := lam_le_amp (S := S) hc j
    have h3 := lam_pos (S := S) hc j
    have h4 := tt_pos (S := S) hc j
    rw [hβ] at h1
    nlinarith
  have hdp := del_pos (S := S) hc j
  have hA'n : ‖A'‖ ≤ 7 / 5 * S.amp c j := by
    calc ‖A'‖ = ‖A + (A' - A)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A‖ + ‖A' - A‖ := norm_add_le _ _
      _ ≤ 7 / 5 * S.amp c j := by linarith
  have hz : 0 < Real.sqrt (S.shape.dim (k + 1)) :=
    Real.sqrt_pos.2 (by exact_mod_cast dim_pos _ _)
  have hA'f : fnorm A' / Real.sqrt (S.shape.dim (k + 1)) ≤
      (S.μ c j + 2 * S.tt c j) * S.lam c j := by
    have h1 : fnorm A' ≤ fnorm A + fnorm (A' - A) := by
      have := fnorm_add_le A (A' - A)
      rwa [add_sub_cancel] at this
    have h2 := fnorm_le_sqrt_mul (A' - A)
    rw [card_Ix] at h2
    have h3 : fnorm (A' - A) ≤ Real.sqrt (S.shape.dim (k + 1)) * (2 * S.del c j) :=
      h2.trans (mul_le_mul_of_nonneg_left hA' (Real.sqrt_nonneg _))
    rw [div_le_iff₀ hz] at hAf ⊢
    rw [hdel] at h3
    nlinarith
  -- the words
  set σ := σf.σ k hcard with hσ
  have hvw : S.vwP σf k p = (Matrix.reindex σ σ (Circ.listOp p.1.1),
      Matrix.reindex σ σ (Circ.listOp p.2.1)) := by
    unfold vwP
    rw [dif_pos hcard]
  obtain ⟨hg1, hg2⟩ := hp cc.1 cc.2
  have hT : S.ctgtP σf k A' p cc = (((S.ςd j)⁻¹ : ℝ) : ℂ) •
      Sec3.cell (Matrix.reindex σ σ (Circ.listOp p.1.1) * A' *
        (Matrix.reindex σ σ (Circ.listOp p.2.1))ᴴ) cc.1 cc.2 := by
    unfold ctgtP
    rw [S.ςh_succ hk, hvw]
    rfl
  set M := Sec3.cell (Matrix.reindex σ σ (Circ.listOp p.1.1) * A' *
        (Matrix.reindex σ σ (Circ.listOp p.2.1))ᴴ) cc.1 cc.2 with hM
  have hςp := S.ςd_pos j
  have hinv : (S.ςd j)⁻¹ / Real.sqrt (2 ^ S.e j) = 2 / S.σ j := S.ςd_inv_div j
  have hRk : (S.shape.R k : ℝ) = 2 ^ S.e j := by rw [S.R_eq hk]; push_cast; rfl
  rw [hRk] at hg1 hg2
  have hσp := S.σ_pos j
  rw [hj2, hT, norm_smul, fnorm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.2 hςp).le]
  constructor
  · -- the operator bound
    rw [amp_succ]
    have hC : 2 * Real.sqrt Net.Cnet = 2 * 10 ^ 6 := Sec3.two_sqrt_Cnet
    rw [hC] at hg1
    have hK : Ka = 8 * 10 ^ 6 := rfl
    calc (S.ςd j)⁻¹ * ‖M‖ ≤ (S.ςd j)⁻¹ * (2 * 10 ^ 6 * ‖A'‖ / Real.sqrt (2 ^ S.e j)) :=
          mul_le_mul_of_nonneg_left hg1 (inv_pos.2 hςp).le
      _ = 2 * 10 ^ 6 * ‖A'‖ * ((S.ςd j)⁻¹ / Real.sqrt (2 ^ S.e j)) := by ring
      _ = 2 * 10 ^ 6 * ‖A'‖ * (2 / S.σ j) := by rw [hinv]
      _ ≤ 2 * 10 ^ 6 * (7 / 5 * S.amp c j) * (2 / S.σ j) := by gcongr
      _ = 7 / 10 * (S.amp c j * (Ka / S.σ j)) := by rw [hK]; ring
  · -- the Frobenius bound
    rw [lam_succ]
    have hdk : (Fintype.card (Ix S.shape k) : ℝ) = S.shape.dim k := by rw [card_Ix]
    have hdk1 : (2 : ℝ) ^ S.e j * (Fintype.card (Ix S.shape k) : ℝ) = S.shape.dim (k + 1) := by
      rw [hdk, ← hRk, show S.shape.dim (k + 1) = S.shape.R k * S.shape.dim k from rfl,
        Nat.cast_mul]
    rw [hdk1, hdk] at hg2
    have hn0 : (0 : ℝ) ≤ 1 + 1 / (S.n : ℝ) := by positivity
    calc (S.ςd j)⁻¹ * fnorm M / Real.sqrt (S.shape.dim k)
        = (S.ςd j)⁻¹ * (fnorm M / Real.sqrt (S.shape.dim k)) := by ring
      _ ≤ (S.ςd j)⁻¹ * ((1 + 1 / (S.n : ℝ)) * (fnorm A' / Real.sqrt (S.shape.dim (k + 1))) /
            Real.sqrt (2 ^ S.e j)) := mul_le_mul_of_nonneg_left hg2 (inv_pos.2 hςp).le
      _ = (1 + 1 / (S.n : ℝ)) * (fnorm A' / Real.sqrt (S.shape.dim (k + 1))) *
            ((S.ςd j)⁻¹ / Real.sqrt (2 ^ S.e j)) := by ring
      _ = (1 + 1 / (S.n : ℝ)) * (fnorm A' / Real.sqrt (S.shape.dim (k + 1))) * (2 / S.σ j) := by
          rw [hinv]
      _ ≤ (1 + 1 / (S.n : ℝ)) * ((S.μ c j + 2 * S.tt c j) * S.lam c j) * (2 / S.σ j) := by
          gcongr
      _ = (1 + 1 / (S.n : ℝ)) * (S.μ c j + 2 * S.tt c j) * (S.lam c j * (2 / S.σ j)) := by ring

/-- **Child targets of flat words** (the bounds behind the envelope recursion, with the
corrections' `2δ`). For `S.OK`, `0 < c`, `K₁ r₀² c² ≤ β/10` and `k < L`, let `A` be admissible at
height `k + 1`, `‖A' − A‖ ≤ 2δ`, and let the words `p` satisfy the balancing bounds at `A'`.
Then every child target `T` has `‖T‖ ≤ (3/4) a_{j+1}` and
`τ(T) ≤ (1 + 1/n)(μ_j + 2t_j) λ_{j+1}` (`j = L − 1 − k` the depth of the parent): the bounds of
`child_bounds_of_flat_sharp`, with the operator radius `(7/10) a_{j+1}` relaxed to
`(3/4) a_{j+1}`. These bounds have room below the envelopes `a_{j+1}` and `μ_{j+1} λ_{j+1}`, as
the envelope recursion needs. For every candidate within the range `4δ` of the description and
`4δ ≤ a`, the
envelopes `‖T‖ ≤ a_{j+1}` and `τ(T) ≤ μ_{j+1} λ_{j+1}` themselves are `child_bounds_of_flat_wide`
(`Sec4/DischargeWide.lean`). -/
lemma child_bounds_of_flat (hS : S.OK) {c : ℝ} (hc : 0 < c)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) {k : ℕ} (hk : k < S.L)
    {A A' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA' : ‖A' - A‖ ≤ 2 * S.del c (S.L - (k + 1)))
    (hcard : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k))
    {p : S.BW k × S.BW k} (hp : GoodW S.n (σf.σ k hcard) A' p.1.1 p.2.1) (cc : Cell S.shape k) :
    ‖S.ctgtP σf k A' p cc‖ ≤ 3 / 4 * S.amp c (S.L - k) ∧
      fnorm (S.ctgtP σf k A' p cc) / Real.sqrt (S.shape.dim k) ≤
        (1 + 1 / (S.n : ℝ)) * (S.μ c (S.L - 1 - k) + 2 * S.tt c (S.L - 1 - k)) *
          S.lam c (S.L - k) := by
  obtain ⟨h1, h2⟩ := S.child_bounds_of_flat_sharp hS hc ht0 hk hA hA' hcard hp cc
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (amp_pos (S := S) hc _).le), h2⟩

/-- The bounds of `child_bounds_of_flat` give admissible child targets, for `0 < c` and
`k < L`. -/
lemma pairOK_of_bounds {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k < S.L)
    {A' : Mat S.shape (k + 1)} {p : S.BW k × S.BW k}
    (hb : ∀ cc, ‖S.ctgtP σf k A' p cc‖ ≤ 3 / 4 * S.amp c (S.L - k) ∧
      fnorm (S.ctgtP σf k A' p cc) / Real.sqrt (S.shape.dim k) ≤
        (1 + 1 / (S.n : ℝ)) * (S.μ c (S.L - 1 - k) + 2 * S.tt c (S.L - 1 - k)) *
          S.lam c (S.L - k)) :
    S.PairOK σf c k A' p := by
  intro cc
  obtain ⟨h1, h2⟩ := hb cc
  have hj2 : S.L - k = (S.L - 1 - k) + 1 := by omega
  refine ⟨?_, ?_⟩
  · change ‖_‖ ≤ S.amp c (S.L - k)
    have := amp_pos (S := S) hc (S.L - k)
    linarith
  · change fnorm _ / Real.sqrt (S.shape.dim k) ≤ S.μ c (S.L - k) * S.lam c (S.L - k)
    refine h2.trans ?_
    rw [hj2]
    have hμ : S.μ c (S.L - 1 - k + 1) =
        (1 + 1 / (S.n : ℝ)) * (S.μ c (S.L - 1 - k) + 4 * S.tt c (S.L - 1 - k)) := rfl
    rw [hμ]
    have ht := tt_pos (S := S) hc (S.L - 1 - k)
    have hl := lam_pos (S := S) hc (S.L - 1 - k + 1)
    have hn0 : (0 : ℝ) ≤ 1 + 1 / (S.n : ℝ) := by positivity
    have : (1 + 1 / (S.n : ℝ)) * (S.μ c (S.L - 1 - k) + 2 * S.tt c (S.L - 1 - k)) ≤
        (1 + 1 / (S.n : ℝ)) * (S.μ c (S.L - 1 - k) + 4 * S.tt c (S.L - 1 - k)) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0
    exact mul_le_mul_of_nonneg_right this hl.le

/-- **Flat words are admissible** at every candidate within `2δ` of an admissible target, for
`S.OK`, `0 < c`, `K₁ r₀² c² ≤ β/10` and `k < L`. -/
lemma pairOK_of_flat (hS : S.OK) {c : ℝ} (hc : 0 < c)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) {k : ℕ} (hk : k < S.L)
    {A A' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA' : ‖A' - A‖ ≤ 2 * S.del c (S.L - (k + 1)))
    (hcard : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k))
    {p : S.BW k × S.BW k} (hp : GoodW S.n (σf.σ k hcard) A' p.1.1 p.2.1) :
    S.PairOK σf c k A' p :=
  S.pairOK_of_bounds hc hk fun cc => S.child_bounds_of_flat hS hc ht0 hk hA hA' hcard hp cc

/-- The cardinality identity behind the word qubits of height `k + 1`. -/
lemma card_qk (hS : S.OK) {k : ℕ} (hk : k < S.L) :
    Fintype.card (Bits (Fin (S.qk k + 2))) = Fintype.card (Fin (S.shape.R k) × Ix S.shape k) := by
  have hq : S.qk k + 2 = S.hexp (k + 1) := by
    unfold qk; have := S.bexp_ge hS; have := S.bexp_le_hexp (k + 1); omega
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hq, ← S.dim_eq (k + 1) (by omega),
    Fintype.card_prod, Fintype.card_fin, card_Ix]
  rfl

/-- **The range of the balancing lemma** at height `k + 1`, for `S.OK` and `k < L`:
`(5/8)(n − 1) ≤ q + 2 ≤ n` and `b ≥ n⁵`. -/
lemma range_qk (hS : S.OK) {k : ℕ} (hk : k < S.L) :
    5 / 8 * ((S.n : ℝ) - 1) ≤ (S.qk k : ℝ) + 2 ∧ S.qk k + 2 ≤ S.n ∧
      (S.n : ℝ) ^ 5 ≤ Fintype.card (Ix S.shape k) := by
  have hn2 := hS.n_ge
  have hJL := hS.JL
  have hq : S.qk k + 2 = S.hexp (k + 1) := by
    unfold qk; have := S.bexp_ge hS; have := S.bexp_le_hexp (k + 1); omega
  have hq' : ((S.qk k : ℕ) : ℝ) + 2 = S.hexp (k + 1) := by rw [← hq]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hq']
    have h1 := S.zexp_le_hexp hS (H := k + 1) (by omega) (by omega)
    have h5 := zexp_lo S.n (by omega)
    have : (5 : ℝ) * S.n ≤ 8 * S.hexp (k + 1) + 5 := by exact_mod_cast (by omega)
    linarith
  · rw [hq]; have := S.hexp_le hS (H := k + 1) (by omega); omega
  · rw [card_Ix, S.dim_eq k (by omega)]
    exact_mod_cast hS.b_lo.trans (Nat.pow_le_pow_right (by norm_num) (S.bexp_le_hexp k))

/-- **The canonical words are admissible** (the balancing lemma at every candidate), for `S.OK`,
`0 < c`, `K₁ r₀² c² ≤ β/10` and the conclusion of the balancing lemma at this `n` (`h31`). -/
lemma wordsOK_wc0 (hS : S.OK) {c : ℝ} (hc : 0 < c) (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10)
    (h31 : ∀ (q' D : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y]
      (σ : Bits (Fin (q' + 2)) ≃ Fin D × Y),
      5 / 8 * ((S.n : ℝ) - 1) ≤ (q' : ℝ) + 2 → q' + 2 ≤ S.n → (S.n : ℝ) ^ 5 ≤ Fintype.card Y →
      ∀ A : Matrix (Fin D × Y) (Fin D × Y) ℂ, GoodWL S.n σ A) :
    S.WordsOK σf (S.wc0 σf) c := by
  intro k hk A hA A' hA'
  have hcard := S.card_qk hS hk
  obtain ⟨r1, r2, r3⟩ := S.range_qk hS hk
  have hex : GoodWL S.n (σf.σ k hcard) A' :=
    h31 (S.qk k) (S.shape.R k) (Ix S.shape k) (σf.σ k hcard) r1 r2 r3 A'
  have hθ : S.wc0 σf k A' = (⟨hex.choose, hex.choose_spec.choose_spec.1⟩,
      ⟨hex.choose_spec.choose, hex.choose_spec.choose_spec.2.1⟩) := by
    unfold wc0
    rw [dif_pos hcard, dif_pos hex]
  rw [hθ]
  exact S.pairOK_of_flat hS hc ht0 hk hA hA' hcard hex.choose_spec.choose_spec.2.2

lemma hyp_leaf_contr (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) (hr0 : 3 * S.rr 0 * c ≤ 1 / 2) :
    ∀ A, (S.par c).Adm 0 A → ∀ ω, ‖rnd (S.dataW σf θ c).g A ω‖ ≤ 1 := by
  have hn2 := hS.n_ge
  have hJL := hS.JL
  have hL82 := L_le_n hS
  have ht00 : S.tt c 0 = K₁ * S.rr 0 ^ 2 * c ^ 2 := tt_zero hc
  have htle : ∀ j, j < S.L → S.tt c j ≤ β / 10 := fun j hj =>
    (tt_le_zero hS hc j hj).trans (ht00 ▸ ht0)
  have hβ : β = 1 / 256 := rfl
  have hdel : ∀ j, S.del c j = S.tt c j * S.lam c j := fun j => by
    rw [tt, div_mul_cancel₀ _ (lam_pos hc j).ne']
  have hnR : (2 : ℝ) ≤ S.n := by exact_mod_cast hn2
  have hdimL : S.shape.dim S.L = 2 ^ (S.n - 1) := by rw [S.dim_eq _ le_rfl, S.hexp_L hS]
  have hdim_le : ∀ H, H ≤ S.L → S.shape.dim H ≤ 2 ^ (S.n - 1) := fun H hH => by
    rw [S.dim_eq H hH]; exact Nat.pow_le_pow_right (by norm_num) (S.hexp_le hS hH)
  have hdim_ge : ∀ H, H ≤ S.L → S.n ^ 5 ≤ S.shape.dim H := fun H hH => by
    rw [S.dim_eq H hH]
    exact hS.b_lo.trans (Nat.pow_le_pow_right (by norm_num) (S.bexp_le_hexp H))
  intro A hA ω
  obtain ⟨-, hAf⟩ := hA
  change fnorm A / Real.sqrt (S.shape.dim 0) ≤ S.μ c (S.L - 0) * S.lam c (S.L - 0) at hAf
  rw [Nat.sub_zero] at hAf
  have ht16 : S.tt c 0 ≤ 1 / 16 := by rw [ht00]; rw [hβ] at ht0; linarith
  have hμ := μ_le_two hS hc ht16 S.L le_rfl
  have hlam := lam_le_pow hS hc S.L le_rfl
  have hlp := lam_pos (S := S) hc S.L
  have hd0 : (S.shape.dim 0 : ℝ) = 2 ^ S.bexp := by simp [Shape.dim, shape]
  rw [hd0] at hAf
  have hbp : (0 : ℝ) < 2 ^ S.bexp := by positivity
  have hsb : 0 < Real.sqrt ((2 : ℝ) ^ S.bexp) := Real.sqrt_pos.2 hbp
  have hbb : Real.sqrt ((2 : ℝ) ^ S.bexp) * Real.sqrt ((2 : ℝ) ^ S.bexp) = 2 ^ S.bexp :=
    Real.mul_self_sqrt hbp.le
  have hfA : fnorm A ≤ 2 * Real.sqrt (2 ^ S.bexp) * S.lam c S.L := by
    rw [div_le_iff₀ hsb] at hAf
    have hμ0 := μ_pos (S := S) hc S.L
    nlinarith [mul_le_mul_of_nonneg_right hμ (mul_nonneg hlp.le hsb.le)]
  -- the rounding error is at most `2g` per entry
  have hgp := S.grid_pos c
  have hent : ∀ a a', ‖(rnd (S.dataW σf θ c).g A ω - A) a a'‖ ≤ 2 * S.grid c := by
    intro a a'
    have h1 := abs_rv_sub_le hgp (A a a').re (ω (a, a', false))
    have h2 := abs_rv_sub_le hgp (A a a').im (ω (a, a', true))
    calc ‖(rnd (S.dataW σf θ c).g A ω - A) a a'‖
        ≤ |((rnd (S.dataW σf θ c).g A ω - A) a a').re| + |((rnd (S.dataW σf θ c).g A ω - A) a a').im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ S.grid c + S.grid c := by
          simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im, rnd, Matrix.of_apply]
          exact add_le_add h1 h2
      _ = 2 * S.grid c := by ring
  have hfE := fnorm_le_of_entries _ (by positivity) hent
  rw [card_Ix] at hfE
  change fnorm (rnd (S.dataW σf θ c).g A ω - A) ≤ (S.shape.dim 0 : ℝ) * (2 * S.grid c) at hfE
  rw [hd0] at hfE
  have hg := S.grid_le hc
  have hgb : (2 : ℝ) ^ S.bexp * S.grid c ≤ Real.sqrt (2 ^ S.bexp) * (β * S.lam c S.L) := by
    rw [le_div_iff₀ hsb] at hg
    nlinarith
  have hnorm : ‖rnd (S.dataW σf θ c).g A ω‖ ≤ 3 * Real.sqrt (2 ^ S.bexp) * S.lam c S.L := by
    have e : rnd (S.dataW σf θ c).g A ω = A + (rnd (S.dataW σf θ c).g A ω - A) := by abel
    calc ‖rnd (S.dataW σf θ c).g A ω‖ ≤ fnorm (rnd (S.dataW σf θ c).g A ω) := Net.norm_le_fnorm _
      _ = fnorm (A + (rnd (S.dataW σf θ c).g A ω - A)) := by rw [← e]
      _ ≤ fnorm A + fnorm (rnd (S.dataW σf θ c).g A ω - A) := fnorm_add_le _ _
      _ ≤ 3 * Real.sqrt (2 ^ S.bexp) * S.lam c S.L := by
          rw [hβ] at hgb; nlinarith
  -- `9 b λ_L² ≤ 1`
  have hb2 : (2 : ℝ) ^ S.bexp ≤ 2 * (S.n : ℝ) ^ 5 := by exact_mod_cast hS.b_hi
  have hn16 : (S.n : ℝ) ≤ 16 ^ S.L := by exact_mod_cast hS.count
  have hn19 : (S.n : ℝ) ^ 19 ≤ ((2 : ℝ) ^ 78) ^ S.L := by
    calc (S.n : ℝ) ^ 19 ≤ ((16 : ℝ) ^ S.L) ^ 19 := pow_le_pow_left₀ (by positivity) hn16 19
      _ = ((16 : ℝ) ^ 19) ^ S.L := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = ((2 : ℝ) ^ 76) ^ S.L := by norm_num
      _ ≤ ((2 : ℝ) ^ 78) ^ S.L := pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hl2 : S.lam c S.L ^ 2 * ((2 : ℝ) ^ 78) ^ S.L ≤ 1 := by
    have h1 : S.lam c S.L ≤ (1 / 2 ^ 39) ^ S.L := by
      calc S.lam c S.L ≤ c * (1 / 2 ^ 39) ^ S.L := hlam
        _ ≤ 1 * (1 / 2 ^ 39) ^ S.L := by gcongr
        _ = (1 / 2 ^ 39) ^ S.L := one_mul _
    have h2 : S.lam c S.L ^ 2 ≤ ((1 / 2 ^ 39 : ℝ) ^ S.L) ^ 2 := pow_le_pow_left₀ hlp.le h1 2
    have h3 : ((1 / 2 ^ 39 : ℝ) ^ S.L) ^ 2 * ((2 : ℝ) ^ 78) ^ S.L = 1 := by
      rw [← pow_mul, mul_comm S.L 2, pow_mul, ← mul_pow]; norm_num
    have h4 : (0 : ℝ) ≤ ((2 : ℝ) ^ 78) ^ S.L := by positivity
    calc S.lam c S.L ^ 2 * ((2 : ℝ) ^ 78) ^ S.L
        ≤ ((1 / 2 ^ 39 : ℝ) ^ S.L) ^ 2 * ((2 : ℝ) ^ 78) ^ S.L := mul_le_mul_of_nonneg_right h2 h4
      _ = 1 := h3
  have hn14 : (2 : ℝ) ^ 14 ≤ (S.n : ℝ) ^ 14 := pow_le_pow_left₀ (by norm_num) hnR 14
  have hnn : (0 : ℝ) < (S.n : ℝ) ^ 5 := by positivity
  have key : 9 * (2 ^ S.bexp) * S.lam c S.L ^ 2 ≤ 1 := by
    have h5 : S.lam c S.L ^ 2 * (S.n : ℝ) ^ 19 ≤ 1 := by
      have : S.lam c S.L ^ 2 * (S.n : ℝ) ^ 19 ≤ S.lam c S.L ^ 2 * ((2 : ℝ) ^ 78) ^ S.L :=
        mul_le_mul_of_nonneg_left hn19 (by positivity)
      linarith
    have h6 : (S.n : ℝ) ^ 19 = (S.n : ℝ) ^ 5 * (S.n : ℝ) ^ 14 := by ring
    rw [h6] at h5
    have hl0 : 0 ≤ S.lam c S.L ^ 2 := sq_nonneg _
    have h7 : 9 * (2 ^ S.bexp) * S.lam c S.L ^ 2 ≤ 18 * (S.n : ℝ) ^ 5 * S.lam c S.L ^ 2 := by
      have := mul_le_mul_of_nonneg_right hb2 (by positivity : (0 : ℝ) ≤ 9 * S.lam c S.L ^ 2)
      linarith
    have h8 := mul_le_mul_of_nonneg_left (show (18 : ℝ) ≤ (S.n : ℝ) ^ 14 by linarith)
      (mul_nonneg hl0 hnn.le)
    linarith
  have hx0 : 0 ≤ 3 * Real.sqrt (2 ^ S.bexp) * S.lam c S.L :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hlp.le
  have hx : 3 * Real.sqrt (2 ^ S.bexp) * S.lam c S.L ≤ 1 := by
    have : (3 * Real.sqrt (2 ^ S.bexp) * S.lam c S.L) ^ 2 ≤ 1 := by
      have e : (3 * Real.sqrt ((2 : ℝ) ^ S.bexp) * S.lam c S.L) ^ 2 =
          9 * (Real.sqrt (2 ^ S.bexp) * Real.sqrt (2 ^ S.bexp)) * S.lam c S.L ^ 2 := by ring
      rw [e, hbb]; exact key
    nlinarith
  exact hnorm.trans hx

lemma hyp_g_le (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) (hr0 : 3 * S.rr 0 * c ≤ 1 / 2) :
    ∀ H, 1 ≤ H → H ≤ (S.par c).L →
      (S.dataW σf θ c).g * scal (S.dataW σf θ c) H 0 ≤ (S.par c).β * (S.par c).lam H / Real.sqrt (S.shape.dim H) := by
  have hn2 := hS.n_ge
  have hJL := hS.JL
  have hL82 := L_le_n hS
  have ht00 : S.tt c 0 = K₁ * S.rr 0 ^ 2 * c ^ 2 := tt_zero hc
  have htle : ∀ j, j < S.L → S.tt c j ≤ β / 10 := fun j hj =>
    (tt_le_zero hS hc j hj).trans (ht00 ▸ ht0)
  have hβ : β = 1 / 256 := rfl
  have hdel : ∀ j, S.del c j = S.tt c j * S.lam c j := fun j => by
    rw [tt, div_mul_cancel₀ _ (lam_pos hc j).ne']
  have hnR : (2 : ℝ) ≤ S.n := by exact_mod_cast hn2
  have hdimL : S.shape.dim S.L = 2 ^ (S.n - 1) := by rw [S.dim_eq _ le_rfl, S.hexp_L hS]
  have hdim_le : ∀ H, H ≤ S.L → S.shape.dim H ≤ 2 ^ (S.n - 1) := fun H hH => by
    rw [S.dim_eq H hH]; exact Nat.pow_le_pow_right (by norm_num) (S.hexp_le hS hH)
  have hdim_ge : ∀ H, H ≤ S.L → S.n ^ 5 ≤ S.shape.dim H := fun H hH => by
    rw [S.dim_eq H hH]
    exact hS.b_lo.trans (Nat.pow_le_pow_right (by norm_num) (S.bexp_le_hexp H))
  intro H h1 hH
  change H ≤ S.L at hH
  show S.grid c * scal (S.dataW σf θ c) H 0 ≤ β * S.lam c (S.L - H) / Real.sqrt (S.shape.dim H)
  have hls := lam_scal (S := S) (σf := σf) (θ := θ) c 0 H (by omega)
  simp only [zero_add, Nat.sub_zero] at hls
  rw [hls, dim_mult, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hm : 0 < Real.sqrt (mult S.shape H 0) := by
    apply Real.sqrt_pos.2
    unfold mult
    exact_mod_cast prod_pos fun i _ => S.shape.hR i
  have hb : Real.sqrt (S.shape.b : ℝ) = Real.sqrt (2 ^ S.bexp) := by
    simp [shape]
  rw [hb]
  have hg := S.grid_le hc
  have hsc := scal_nonneg (S := S) (σf := σf) (θ := θ) c H 0
  have hbp : 0 < Real.sqrt ((2 : ℝ) ^ S.bexp) := Real.sqrt_pos.2 (by positivity)
  calc S.grid c * scal (S.dataW σf θ c) H 0
      ≤ β * S.lam c S.L / Real.sqrt (2 ^ S.bexp) * scal (S.dataW σf θ c) H 0 :=
        mul_le_mul_of_nonneg_right hg hsc
    _ = β * (scal (S.dataW σf θ c) H 0 * Real.sqrt (mult S.shape H 0) * S.lam c S.L) /
          (Real.sqrt (mult S.shape H 0) * Real.sqrt (2 ^ S.bexp)) := by
        field_simp

lemma hyp_early_sum (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) (hr0 : 3 * S.rr 0 * c ≤ 1 / 2) :
    ∀ H, 1 ≤ H → H ≤ (S.par c).L →
      ∑ h ∈ Finset.Ico (max (S.par c).hE 1) H, scal (S.dataW σf θ c) H h * mult S.shape H h * (5 * (S.dataW σf θ c).δ h) ≤
        (S.par c).β * (S.par c).lam H / 2 := by
  have hn2 := hS.n_ge
  have hJL := hS.JL
  have hL82 := L_le_n hS
  have ht00 : S.tt c 0 = K₁ * S.rr 0 ^ 2 * c ^ 2 := tt_zero hc
  have htle : ∀ j, j < S.L → S.tt c j ≤ β / 10 := fun j hj =>
    (tt_le_zero hS hc j hj).trans (ht00 ▸ ht0)
  have hβ : β = 1 / 256 := rfl
  have hdel : ∀ j, S.del c j = S.tt c j * S.lam c j := fun j => by
    rw [tt, div_mul_cancel₀ _ (lam_pos hc j).ne']
  have hnR : (2 : ℝ) ≤ S.n := by exact_mod_cast hn2
  have hdimL : S.shape.dim S.L = 2 ^ (S.n - 1) := by rw [S.dim_eq _ le_rfl, S.hexp_L hS]
  have hdim_le : ∀ H, H ≤ S.L → S.shape.dim H ≤ 2 ^ (S.n - 1) := fun H hH => by
    rw [S.dim_eq H hH]; exact Nat.pow_le_pow_right (by norm_num) (S.hexp_le hS hH)
  have hdim_ge : ∀ H, H ≤ S.L → S.n ^ 5 ≤ S.shape.dim H := fun H hH => by
    rw [S.dim_eq H hH]
    exact hS.b_lo.trans (Nat.pow_le_pow_right (by norm_num) (S.bexp_le_hexp H))
  intro H h1 hH
  change H ≤ S.L at hH
  show ∑ h ∈ Ico (max (S.L - S.J) 1) H,
      scal (S.dataW σf θ c) H h * (mult S.shape H h : ℝ) * (5 * (S.dataW σf θ c).δ h) ≤
    β * S.lam c (S.L - H) / 2
  have hterm : ∀ h ∈ Ico (max (S.L - S.J) 1) H,
      scal (S.dataW σf θ c) H h * (mult S.shape H h : ℝ) * (5 * (S.dataW σf θ c).δ h) ≤
        5 * S.lam c (S.L - H) * ((1 / 2) ^ (H - h) * S.tt c (S.L - H)) := by
    intro h hh
    rw [mem_Ico] at hh
    have hh1 : 1 ≤ h := le_trans (le_max_right _ _) hh.1
    have hhE : S.L - S.J ≤ h := le_trans (le_max_left _ _) hh.1
    rw [S.data_δ hh1 (by omega), hdel]
    have hls := lam_scal (S := S) (σf := σf) (θ := θ) c h (H - h) (by omega)
    rw [show h + (H - h) = H by omega] at hls
    have htm := tt_mult_height hS hc (H - h) h hhE (by omega)
    rw [show h + (H - h) = H by omega] at htm
    have hsq : (mult S.shape H h : ℝ) = Real.sqrt (mult S.shape H h) * Real.sqrt (mult S.shape H h) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
    have hsc := scal_nonneg (S := S) (σf := σf) (θ := θ) c H h
    have hl := lam_pos (S := S) hc (S.L - h)
    have hlH := lam_pos (S := S) hc (S.L - H)
    have hs0 : 0 ≤ Real.sqrt (mult S.shape H h) := Real.sqrt_nonneg _
    calc scal (S.dataW σf θ c) H h * (mult S.shape H h : ℝ) * (5 * (S.tt c (S.L - h) * S.lam c (S.L - h)))
        = 5 * (scal (S.dataW σf θ c) H h * Real.sqrt (mult S.shape H h) * S.lam c (S.L - h)) *
            (Real.sqrt (mult S.shape H h) * S.tt c (S.L - h)) := by
          linear_combination (5 * scal (S.dataW σf θ c) H h * S.tt c (S.L - h) * S.lam c (S.L - h)) * hsq
      _ = 5 * S.lam c (S.L - H) * (Real.sqrt (mult S.shape H h) * S.tt c (S.L - h)) := by
          rw [← hls]
      _ ≤ 5 * S.lam c (S.L - H) * ((1 / 2) ^ (H - h) * S.tt c (S.L - H)) :=
          mul_le_mul_of_nonneg_left htm (by positivity)
  have htH := htle (S.L - H) (by omega)
  have htp := tt_pos (S := S) hc (S.L - H)
  have hlH := lam_pos (S := S) hc (S.L - H)
  have hg := geom_sum_le (max (S.L - S.J) 1) H
  calc ∑ h ∈ Ico (max (S.L - S.J) 1) H,
        scal (S.dataW σf θ c) H h * (mult S.shape H h : ℝ) * (5 * (S.dataW σf θ c).δ h)
      ≤ ∑ h ∈ Ico (max (S.L - S.J) 1) H,
          5 * S.lam c (S.L - H) * ((1 / 2) ^ (H - h) * S.tt c (S.L - H)) := sum_le_sum hterm
    _ = 5 * S.lam c (S.L - H) * S.tt c (S.L - H) *
          ∑ h ∈ Ico (max (S.L - S.J) 1) H, (1 / 2 : ℝ) ^ (H - h) := by
        rw [mul_sum]; exact sum_congr rfl fun h _ => by ring
    _ ≤ 5 * S.lam c (S.L - H) * S.tt c (S.L - H) * 1 :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ β * S.lam c (S.L - H) / 2 := by nlinarith

lemma hyp_late_sum (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) (hr0 : 3 * S.rr 0 * c ≤ 1 / 2)
    (hJ : S.tt c (S.J + 1) ≤ β / (480 * S.n)) :
    ∀ H, 1 ≤ H → H ≤ (S.par c).L →
      ∑ h ∈ Finset.Ico 1 (min (S.par c).hE H), 60 * (S.par c).n * (scal (S.dataW σf θ c) H h * Real.sqrt (mult S.shape H h) * (S.dataW σf θ c).δ h) ≤
        (S.par c).β * (S.par c).lam H / 4 := by
  have hn2 := hS.n_ge
  have hJL := hS.JL
  have hL82 := L_le_n hS
  have ht00 : S.tt c 0 = K₁ * S.rr 0 ^ 2 * c ^ 2 := tt_zero hc
  have htle : ∀ j, j < S.L → S.tt c j ≤ β / 10 := fun j hj =>
    (tt_le_zero hS hc j hj).trans (ht00 ▸ ht0)
  have hβ : β = 1 / 256 := rfl
  have hdel : ∀ j, S.del c j = S.tt c j * S.lam c j := fun j => by
    rw [tt, div_mul_cancel₀ _ (lam_pos hc j).ne']
  have hnR : (2 : ℝ) ≤ S.n := by exact_mod_cast hn2
  have hdimL : S.shape.dim S.L = 2 ^ (S.n - 1) := by rw [S.dim_eq _ le_rfl, S.hexp_L hS]
  have hdim_le : ∀ H, H ≤ S.L → S.shape.dim H ≤ 2 ^ (S.n - 1) := fun H hH => by
    rw [S.dim_eq H hH]; exact Nat.pow_le_pow_right (by norm_num) (S.hexp_le hS hH)
  have hdim_ge : ∀ H, H ≤ S.L → S.n ^ 5 ≤ S.shape.dim H := fun H hH => by
    rw [S.dim_eq H hH]
    exact hS.b_lo.trans (Nat.pow_le_pow_right (by norm_num) (S.bexp_le_hexp H))
  intro H h1 hH
  change H ≤ S.L at hH
  show ∑ h ∈ Ico 1 (min (S.L - S.J) H),
      60 * (S.n : ℝ) * (scal (S.dataW σf θ c) H h * Real.sqrt (mult S.shape H h) * (S.dataW σf θ c).δ h) ≤
    β * S.lam c (S.L - H) / 4
  set hE := S.L - S.J with hhE
  have hE2 : 2 ≤ hE := by omega
  have hterm : ∀ h ∈ Ico 1 (min hE H),
      60 * (S.n : ℝ) * (scal (S.dataW σf θ c) H h * Real.sqrt (mult S.shape H h) * (S.dataW σf θ c).δ h) ≤
        60 * S.n * S.lam c (S.L - H) * ((1 / 2) ^ (hE - 1 - h) * S.tt c (S.J + 1)) := by
    intro h hh
    rw [mem_Ico] at hh
    have hhH : h < H := lt_of_lt_of_le hh.2 (min_le_right _ _)
    have hhE' : h < hE := lt_of_lt_of_le hh.2 (min_le_left _ _)
    rw [S.data_δ hh.1 (by omega), hdel]
    have hls := lam_scal (S := S) (σf := σf) (θ := θ) c h (H - h) (by omega)
    rw [show h + (H - h) = H by omega] at hls
    have htt := tt_height hS hc (hE - 1 - h) h hh.1 (by omega)
    rw [show S.L - (h + (hE - 1 - h)) = S.J + 1 by omega] at htt
    have hn0 : (0 : ℝ) ≤ 60 * S.n := by positivity
    have hlH := lam_pos (S := S) hc (S.L - H)
    calc 60 * (S.n : ℝ) * (scal (S.dataW σf θ c) H h * Real.sqrt (mult S.shape H h) *
          (S.tt c (S.L - h) * S.lam c (S.L - h)))
        = 60 * S.n * (scal (S.dataW σf θ c) H h * Real.sqrt (mult S.shape H h) * S.lam c (S.L - h)) *
            S.tt c (S.L - h) := by ring
      _ = 60 * S.n * S.lam c (S.L - H) * S.tt c (S.L - h) := by rw [← hls]
      _ ≤ 60 * S.n * S.lam c (S.L - H) * ((1 / 2) ^ (hE - 1 - h) * S.tt c (S.J + 1)) :=
          mul_le_mul_of_nonneg_left htt (by positivity)
  have hsub : ∑ h ∈ Ico 1 (min hE H), (1 / 2 : ℝ) ^ (hE - 1 - h) ≤
      ∑ h ∈ Ico 1 hE, (1 / 2 : ℝ) ^ (hE - 1 - h) :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (min_le_left _ _))
      (fun _ _ _ => by positivity)
  have hg := geom_sum_le' hE
  have htJ := tt_pos (S := S) hc (S.J + 1)
  have hlH := lam_pos (S := S) hc (S.L - H)
  have hn0 : (0 : ℝ) < S.n := by positivity
  have hJ' : 480 * (S.n : ℝ) * S.tt c (S.J + 1) ≤ β := by
    rw [le_div_iff₀ (by positivity)] at hJ; linarith
  calc ∑ h ∈ Ico 1 (min hE H),
        60 * (S.n : ℝ) * (scal (S.dataW σf θ c) H h * Real.sqrt (mult S.shape H h) * (S.dataW σf θ c).δ h)
      ≤ ∑ h ∈ Ico 1 (min hE H),
          60 * S.n * S.lam c (S.L - H) * ((1 / 2) ^ (hE - 1 - h) * S.tt c (S.J + 1)) :=
        sum_le_sum hterm
    _ = 60 * S.n * S.lam c (S.L - H) * S.tt c (S.J + 1) *
          ∑ h ∈ Ico 1 (min hE H), (1 / 2 : ℝ) ^ (hE - 1 - h) := by
        rw [mul_sum]; exact sum_congr rfl fun h _ => by ring
    _ ≤ 60 * S.n * S.lam c (S.L - H) * S.tt c (S.J + 1) * 2 :=
        mul_le_mul_of_nonneg_left (hsub.trans hg) (by positivity)
    _ ≤ β * S.lam c (S.L - H) / 4 := by nlinarith

/-- `2^{-3m} ≤ e^{-2m}`. -/
lemma half_pow_le_exp (m : ℕ) : (1 / 2 : ℝ) ^ (3 * m) ≤ Real.exp (-2 * (m : ℝ)) := by
  have he : Real.exp 2 ≤ 8 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have h8 : (1 / 8 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 2) he
  calc (1 / 2 : ℝ) ^ (3 * m) = (1 / 8 : ℝ) ^ m := by rw [pow_mul]; norm_num
    _ ≤ Real.exp (-2) ^ m := pow_le_pow_left₀ (by norm_num) h8 m
    _ = Real.exp (-2 * (m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- At the late depths the pilot allowance `H = 3n²` makes the last allowed trial negligible:
`2^{-H} ≤ e^{-2n²}`. -/
lemma hyp_pil_small (c : ℝ) : ∀ k, k + 1 < (S.par c).hE →
    (1 / 2 : ℝ) ^ S.shape.H k ≤ Real.exp (-2 * ((S.par c).n : ℝ) ^ 2) := by
  intro k hk
  change k + 1 < S.L - S.J at hk
  rw [S.H_late hk]
  have := half_pow_le_exp (S.n ^ 2)
  push_cast at this
  exact this

lemma hyp_pf_small (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) (hr0 : 3 * S.rr 0 * c ≤ 1 / 2) :
    (2 * (S.par c).L * (S.shape.dim (S.par c).L : ℝ) ^ 2 + 2) ^ (S.par c).L * Real.exp (-2 * ((S.par c).n : ℝ) ^ 2) ≤
      Real.exp (-((S.par c).n : ℝ) ^ 2) := by
  have hn2 := hS.n_ge
  have hJL := hS.JL
  have hL82 := L_le_n hS
  have ht00 : S.tt c 0 = K₁ * S.rr 0 ^ 2 * c ^ 2 := tt_zero hc
  have htle : ∀ j, j < S.L → S.tt c j ≤ β / 10 := fun j hj =>
    (tt_le_zero hS hc j hj).trans (ht00 ▸ ht0)
  have hβ : β = 1 / 256 := rfl
  have hdel : ∀ j, S.del c j = S.tt c j * S.lam c j := fun j => by
    rw [tt, div_mul_cancel₀ _ (lam_pos hc j).ne']
  have hnR : (2 : ℝ) ≤ S.n := by exact_mod_cast hn2
  have hdimL : S.shape.dim S.L = 2 ^ (S.n - 1) := by rw [S.dim_eq _ le_rfl, S.hexp_L hS]
  have hdim_le : ∀ H, H ≤ S.L → S.shape.dim H ≤ 2 ^ (S.n - 1) := fun H hH => by
    rw [S.dim_eq H hH]; exact Nat.pow_le_pow_right (by norm_num) (S.hexp_le hS hH)
  have hdim_ge : ∀ H, H ≤ S.L → S.n ^ 5 ≤ S.shape.dim H := fun H hH => by
    rw [S.dim_eq H hH]
    exact hS.b_lo.trans (Nat.pow_le_pow_right (by norm_num) (S.bexp_le_hexp H))
  show (2 * (S.L : ℝ) * (S.shape.dim S.L : ℝ) ^ 2 + 2) ^ S.L * Real.exp (-2 * (S.n : ℝ) ^ 2) ≤
    Real.exp (-(S.n : ℝ) ^ 2)
  rw [hdimL]
  have hn1 : S.n = S.n - 1 + 1 := by omega
  have hb : 2 * S.L * (2 ^ (S.n - 1)) ^ 2 + 2 ≤ 8 ^ S.n := by
    have h1 : S.n ≤ 2 ^ S.n := (Nat.lt_two_pow_self (n := S.n)).le
    have h2 : 8 ^ S.n = 2 ^ S.n * 4 * 4 ^ (S.n - 1) := by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, mul_pow, hn1, pow_succ (4 : ℕ)]
      rw [← hn1]; ring
    have h3 : (2 ^ (S.n - 1)) ^ 2 = 4 ^ (S.n - 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h4 : 1 ≤ 4 ^ (S.n - 1) := Nat.one_le_pow _ _ (by norm_num)
    have h5 : S.L ≤ S.n := by omega
    rw [h2, h3]
    nlinarith
  have hb' : 2 * (S.L : ℝ) * (((2 ^ (S.n - 1) : ℕ) : ℝ)) ^ 2 + 2 ≤ 8 ^ S.n := by
    exact_mod_cast hb
  have hp : (2 * (S.L : ℝ) * (((2 ^ (S.n - 1) : ℕ) : ℝ)) ^ 2 + 2) ^ S.L ≤ ((8 : ℝ) ^ S.n) ^ S.L :=
    pow_le_pow_left₀ (by positivity) hb' _
  have h8 : ((8 : ℝ) ^ S.n) ^ S.L ≤ Real.exp ((S.n : ℝ) ^ 2) := by
    calc ((8 : ℝ) ^ S.n) ^ S.L = 2 ^ (3 * S.n * S.L) := by
          rw [← pow_mul, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]; ring_nf
      _ ≤ 2 ^ (S.n ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ ≤ Real.exp ((S.n ^ 2 : ℕ) : ℝ) := two_pow_le_exp _
      _ = Real.exp ((S.n : ℝ) ^ 2) := by push_cast; ring_nf
  calc (2 * (S.L : ℝ) * (((2 ^ (S.n - 1) : ℕ) : ℝ)) ^ 2 + 2) ^ S.L * Real.exp (-2 * (S.n : ℝ) ^ 2)
      ≤ Real.exp ((S.n : ℝ) ^ 2) * Real.exp (-2 * (S.n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (hp.trans h8) (Real.exp_pos _).le
    _ = Real.exp (-(S.n : ℝ) ^ 2) := by rw [← Real.exp_add]; ring_nf

lemma hyp_root_adm (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) (hr0 : 3 * S.rr 0 * c ≤ 1 / 2) :
    ∀ X : Mat S.shape (S.par c).L, ‖X‖ ≤ 1 → (S.par c).Adm (S.par c).L ((((S.par c).c : ℝ) : ℂ) • X) := by
  have hn2 := hS.n_ge
  have hJL := hS.JL
  have hL82 := L_le_n hS
  have ht00 : S.tt c 0 = K₁ * S.rr 0 ^ 2 * c ^ 2 := tt_zero hc
  have htle : ∀ j, j < S.L → S.tt c j ≤ β / 10 := fun j hj =>
    (tt_le_zero hS hc j hj).trans (ht00 ▸ ht0)
  have hβ : β = 1 / 256 := rfl
  have hdel : ∀ j, S.del c j = S.tt c j * S.lam c j := fun j => by
    rw [tt, div_mul_cancel₀ _ (lam_pos hc j).ne']
  have hnR : (2 : ℝ) ≤ S.n := by exact_mod_cast hn2
  have hdimL : S.shape.dim S.L = 2 ^ (S.n - 1) := by rw [S.dim_eq _ le_rfl, S.hexp_L hS]
  have hdim_le : ∀ H, H ≤ S.L → S.shape.dim H ≤ 2 ^ (S.n - 1) := fun H hH => by
    rw [S.dim_eq H hH]; exact Nat.pow_le_pow_right (by norm_num) (S.hexp_le hS hH)
  have hdim_ge : ∀ H, H ≤ S.L → S.n ^ 5 ≤ S.shape.dim H := fun H hH => by
    rw [S.dim_eq H hH]
    exact hS.b_lo.trans (Nat.pow_le_pow_right (by norm_num) (S.bexp_le_hexp H))
  intro X hX
  show ‖((c : ℝ) : ℂ) • X‖ ≤ S.amp c (S.L - S.L) ∧
    fnorm (((c : ℝ) : ℂ) • X) / Real.sqrt (S.shape.dim S.L) ≤
      S.μ c (S.L - S.L) * S.lam c (S.L - S.L)
  rw [Nat.sub_self, amp_zero, lam_zero]
  simp only [μ]
  rw [norm_smul, fnorm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hXn := norm_nonneg X
  constructor
  · nlinarith
  · have h := fnorm_le_sqrt_mul X
    rw [card_Ix] at h
    change fnorm X ≤ Real.sqrt (S.shape.dim S.L) * ‖X‖ at h
    have hd : 0 < Real.sqrt (S.shape.dim S.L) :=
      Real.sqrt_pos.2 (by exact_mod_cast dim_pos _ _)
    rw [div_le_iff₀ hd]
    have := fnorm_nonneg X
    nlinarith [mul_le_mul_of_nonneg_left h hc.le,
      mul_le_mul_of_nonneg_left hX (mul_nonneg hc.le hd.le)]

lemma hyp_root_budget (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) (hr0 : 3 * S.rr 0 * c ≤ 1 / 2) :
    5 * (S.dataW σf θ c).δ (S.par c).L + 41 * (S.par c).β * (S.par c).lam (S.par c).L ≤
      7 * (S.par c).c / 40 := by
  have hn2 := hS.n_ge
  have hJL := hS.JL
  have hL82 := L_le_n hS
  have ht00 : S.tt c 0 = K₁ * S.rr 0 ^ 2 * c ^ 2 := tt_zero hc
  have htle : ∀ j, j < S.L → S.tt c j ≤ β / 10 := fun j hj =>
    (tt_le_zero hS hc j hj).trans (ht00 ▸ ht0)
  have hβ : β = 1 / 256 := rfl
  have hdel : ∀ j, S.del c j = S.tt c j * S.lam c j := fun j => by
    rw [tt, div_mul_cancel₀ _ (lam_pos hc j).ne']
  have hnR : (2 : ℝ) ≤ S.n := by exact_mod_cast hn2
  have hdimL : S.shape.dim S.L = 2 ^ (S.n - 1) := by rw [S.dim_eq _ le_rfl, S.hexp_L hS]
  have hdim_le : ∀ H, H ≤ S.L → S.shape.dim H ≤ 2 ^ (S.n - 1) := fun H hH => by
    rw [S.dim_eq H hH]; exact Nat.pow_le_pow_right (by norm_num) (S.hexp_le hS hH)
  have hdim_ge : ∀ H, H ≤ S.L → S.n ^ 5 ≤ S.shape.dim H := fun H hH => by
    rw [S.dim_eq H hH]
    exact hS.b_lo.trans (Nat.pow_le_pow_right (by norm_num) (S.bexp_le_hexp H))
  show 5 * (S.dataW σf θ c).δ S.L + 41 * β * S.lam c (S.L - S.L) ≤ 7 * c / 40
  rw [S.data_δ (by omega) le_rfl, Nat.sub_self, hdel, lam_zero]
  have h1 := htle 0 (by omega)
  have := tt_pos (S := S) hc 0
  rw [hβ] at h1 ⊢
  nlinarith

/-- **The hypotheses of the fixed-error proposition are discharged** (by the graded map, the
balancing lemma and the schedule) for `S.OK`, `0 < c ≤ 1`, `K₁ r₀² c² ≤ β/10`, `3 r₀ c ≤ 1/2`,
`t_{J+1} ≤ β/(480 n)` and admissible words (`WordsOK`). -/
theorem hypW (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) (hr0 : 3 * S.rr 0 * c ≤ 1 / 2)
    (hJ : S.tt c (S.J + 1) ≤ β / (480 * S.n)) (hW : S.WordsOK σf θ c) :
    Hyp (S.dataW σf θ c) (S.par c) := by
  have hn2 := hS.n_ge
  have hJL := hS.JL
  have hL82 := L_le_n hS
  have ht00 : S.tt c 0 = K₁ * S.rr 0 ^ 2 * c ^ 2 := tt_zero hc
  have htle : ∀ j, j < S.L → S.tt c j ≤ β / 10 := fun j hj =>
    (tt_le_zero hS hc j hj).trans (ht00 ▸ ht0)
  have hβ : β = 1 / 256 := rfl
  have hdel : ∀ j, S.del c j = S.tt c j * S.lam c j := fun j => by
    rw [tt, div_mul_cancel₀ _ (lam_pos hc j).ne']
  have hnR : (2 : ℝ) ≤ S.n := by exact_mod_cast hn2
  -- dimensions
  have hdimL : S.shape.dim S.L = 2 ^ (S.n - 1) := by rw [S.dim_eq _ le_rfl, S.hexp_L hS]
  have hdim_le : ∀ H, H ≤ S.L → S.shape.dim H ≤ 2 ^ (S.n - 1) := fun H hH => by
    rw [S.dim_eq H hH]; exact Nat.pow_le_pow_right (by norm_num) (S.hexp_le hS hH)
  have hdim_ge : ∀ H, H ≤ S.L → S.n ^ 5 ≤ S.shape.dim H := fun H hH => by
    rw [S.dim_eq H hH]
    exact hS.b_lo.trans (Nat.pow_le_pow_right (by norm_num) (S.bexp_le_hexp H))
  refine
    { L_pos := by show 1 ≤ S.L; omega
      unit := fun k A => S.vwW_unitary σf θ k A
      ς_pos := fun k => S.ςh_pos (k + 1)
      ς_le_one := fun k hk => by
        change k < S.L at hk
        rw [S.data_ς hk]; exact S.ςd_le_one hS _ (by omega)
      ςR_le := fun k hk => by
        change k < S.L at hk
        show (S.dataW σf θ c).ς (k + 1) * (S.shape.R k : ℝ) ≤ S.shape.dim S.L
        rw [S.data_ς hk, S.R_eq hk, hdimL]
        push_cast
        rw [S.ςd_mul]
        have h1 := S.f_le_e hS (S.L - 1 - k) (by omega)
        have h2 := S.e_le_n hS (j := S.L - 1 - k) (by omega)
        calc (2 : ℝ) ^ S.f (S.L - 1 - k) / 2 ≤ 2 ^ S.f (S.L - 1 - k) := by
              have : (0 : ℝ) ≤ 2 ^ S.f (S.L - 1 - k) := by positivity
              linarith
          _ ≤ 2 ^ (S.n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      F_contr := fun k hk C hC => by
        change k < S.L at hk
        have hm := S.grp_card hS hk
        apply Sec2.nodeF_contr (S.grp k) hm (by rw [S.data_ς hk]; exact (S.ςd_pos _).le) _ C hC
        rw [S.data_ς hk, S.mc_eq hS hk]
        have hfe := S.f_le_e hS (S.L - 1 - k) (by omega)
        have : S.ςd (S.L - 1 - k) * ((2 ^ (S.e (S.L - 1 - k) - S.f (S.L - 1 - k)) : ℕ) : ℝ) =
            1 / 2 := by
          unfold ςd
          push_cast
          rw [pow_sub₀ _ (by norm_num) hfe, pow_succ]
          field_simp
        rw [this]; norm_num
      F_rem := fun k hk B hB => by
        change k < S.L at hk
        show ‖Sec2.Fmap (Sec2.nodeCol (S.grp k)) B - B‖ ≤ (S.dataW σf θ c).δ (k + 1) / 2
        rw [S.data_δ (by omega) (by omega)]
        have ha := amp_pos (S := S) hc (S.L - (k + 1))
        have hra := amp_rr_le hS hc (S.L - (k + 1)) (by omega)
        have hhc : S.hc k = S.f (S.L - (k + 1)) := by
          rw [Sched.hc, if_pos hk]; congr 1; omega
        have hB' : ‖B‖ ≤ 3 * S.amp c (S.L - (k + 1)) := hB
        have h := Sec2.nodeF_rem (S.grp k) B ha.le hB' (by
          rw [hhc]
          have : ((S.f (S.L - (k + 1)) : ℕ) : ℝ) + 1 = S.rr (S.L - (k + 1)) := by
            unfold rr; push_cast; ring
          rw [this]
          nlinarith)
        have : (108 * (((S.hc k : ℕ) : ℝ) + 1) ^ 2 * S.amp c (S.L - (k + 1)) ^ 3) =
            S.del c (S.L - (k + 1)) := by
          rw [hhc]; unfold del rr K₁; push_cast; ring
        rw [this] at h
        exact h
      δ_pos := fun k hk => by
        change k < S.L at hk
        rw [S.data_δ (by omega) (by omega)]; exact del_pos hc _
      clip_le := fun k _ R => S.norm_data_clp_le hc k R
      clip_eq := fun k hk R hR => by
        change k < S.L at hk
        exact S.data_clp_eq hS hc hk hR
      δ_le := fun k hk => by
        change k < S.L at hk
        show 4 * (S.dataW σf θ c).δ (k + 1) ≤ S.amp c (S.L - (k + 1))
        rw [S.data_δ (by omega) (by omega), hdel]
        have h1 := htle (S.L - (k + 1)) (by omega)
        have h2 := lam_le_amp (S := S) hc (S.L - (k + 1))
        have h3 := lam_pos (S := S) hc (S.L - (k + 1))
        have h4 := tt_pos (S := S) hc (S.L - (k + 1))
        rw [hβ] at h1
        nlinarith
      a_le_one := fun k hk => by
        change k < S.L at hk
        show S.amp c (S.L - (k + 1)) ≤ 1
        exact (amp_le_c hS hc _ (by omega)).trans hc1
      lam_le := fun k hk => by
        show 41 * β * S.lam c (S.L - (k + 1)) ≤ S.amp c (S.L - (k + 1))
        have h2 := lam_le_amp (S := S) hc (S.L - (k + 1))
        have h3 := lam_pos (S := S) hc (S.L - (k + 1))
        rw [hβ]; nlinarith
      β_pos := β_pos
      lam_pos := fun k hk => lam_pos hc _
      adm_norm := fun k hk A hA => hA.1
      adm_child := hyp_adm_childW hc hW
      leaf_contr := hyp_leaf_contr hS hc hc1 ht0 hr0
      g_pos := S.grid_pos c
      g_le := hyp_g_le hS hc hc1 ht0 hr0
      n_ge := hn2
      dim_le := by
        show S.shape.dim S.L ≤ 2 ^ S.n
        rw [hdimL]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      dim_ge := fun H h1 hH => by
        change H ≤ S.L at hH
        show S.n ^ 2 ≤ S.shape.dim H
        exact (Nat.pow_le_pow_right (by omega) (by norm_num)).trans (hdim_ge H hH)
      L_le := by
        show S.L ≤ S.shape.dim S.L
        rw [hdimL]
        have := Nat.lt_two_pow_self (n := S.n - 1)
        omega
      early_sum := hyp_early_sum hS hc hc1 ht0 hr0
      late_sum := hyp_late_sum hS hc hc1 ht0 hr0 hJ
      pil_small := hyp_pil_small c
      pf_small := hyp_pf_small hS hc hc1 ht0 hr0
      root_adm := hyp_root_adm hS hc hc1 ht0 hr0
      root_budget := hyp_root_budget hS hc hc1 ht0 hr0 }

/-- **The hypotheses of the fixed-error proposition are discharged** for the canonical words of
the balancing lemma (`h31` is the conclusion of the balancing lemma at this `n`). -/
theorem hyp (hS : S.OK) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) (hr0 : 3 * S.rr 0 * c ≤ 1 / 2)
    (hJ : S.tt c (S.J + 1) ≤ β / (480 * S.n))
    (h31 : ∀ (q' D : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y]
      (σ : Bits (Fin (q' + 2)) ≃ Fin D × Y),
      5 / 8 * ((S.n : ℝ) - 1) ≤ (q' : ℝ) + 2 → q' + 2 ≤ S.n → (S.n : ℝ) ^ 5 ≤ Fintype.card Y →
      ∀ A : Matrix (Fin D × Y) (Fin D × Y) ℂ, GoodWL S.n σ A) :
    Hyp (S.data σf c) (S.par c) :=
  S.hypW hS hc hc1 ht0 hr0 hJ (S.wordsOK_wc0 hS hc ht0 h31)

end Sched

end Graded.Sec4
