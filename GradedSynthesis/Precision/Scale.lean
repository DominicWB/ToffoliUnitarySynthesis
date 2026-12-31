import GradedSynthesis.Analysis.OddAmp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# From fixed accuracy to arbitrary precision: the analytic chain (Section 9)

* `sAmp = sin(π/(2r))` with `r = 3217`, and `amp_choice`: `c/2 < 2s ≤ c` for `c = 2^{−10}`
  (Eqs. (259)–(260)).
* `init_target`: for `s > 0`, unitary `U` and `0 ≤ ρ ≤ 1`, the initial target `A₀ = c̃ (1 − ρ) M` for a dyadic `c̃ ∈ [(1−ρ)2s, 2s]` and a
  matrix `M` with `‖M − U‖ ≤ ρ` has norm at most `2s`, and `‖A₀ − 2sU‖ ≤ 2s · 4ρ`
  (Eqs. (261)–(262), the latter with `4ρ` for `3ρ`).
* `resid A₀ B`: the residuals `A_{j+1} = 2 (A_j − B_j)` of the actual blocks (Eq. (30)).
  `resid_sum`: `∑_{j<P} 2^{−j−1} B_j = (A₀ − 2^{−P} A_P)/2` (Eq. (257)); `resid_norm_le`: if
  `‖B_j − A_j‖ ≤ c/4` for `j < P`, each target at `1 ≤ j ≤ P` has norm at most `c/2`;
  `telescope_close`: under the hypotheses of `telescope_close`, `‖F − sU‖ ≤ s (4ρ + 2^{−P})` (Eq. (263) with `4ρ` for `3ρ`).
* `budget`: `4 (4ρ + 2^{−P}) ≤ (3/4) 2^{−p}` for `ρ = 2^{−p−6}` and `P ≥ p + 3`.
* `DiamondLE.mul_right`: composing both channels with a contraction on the input keeps the
  diamond bound (restriction to the first `N` data coordinates).
* **`precision_diamond`**: under the hypotheses of `precision_diamond`, if a unitary `W` with clean block `F` satisfies Eq. (257) for blocks
  meeting Eq. (41), the amplified word of Lemma 9.2 with `r = 3217` has full-output diamond error
  at most `(3/4) 2^{−p}`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace Graded

namespace Precision

/-- The fixed-accuracy radius `c = 2^{−10}` of Proposition 3.1. -/
noncomputable def cRad : ℝ := 2⁻¹ ^ 10

/-- `s = sin(π/(2r))` with `r = 3217 = 2 · 1608 + 1`. -/
noncomputable def sAmp : ℝ := Real.sin (Real.pi / (2 * (2 * (1608 : ℕ) + 1)))

/-- **Eq. (260)**: `c/2 < 2s ≤ c`. -/
theorem amp_choice : cRad / 2 < 2 * sAmp ∧ 2 * sAmp ≤ cRad := by
  set x := Real.pi / (2 * (2 * ((1608 : ℕ) : ℝ) + 1)) with hx
  have hpi1 := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d4
  have hx' : x = Real.pi / 6434 := by rw [hx]; norm_num
  have hx0 : 0 < x := by rw [hx']; positivity
  have hxl : 3 / 6434 < x := by rw [hx']; linarith
  have hxu : x < 1 / 1000 := by rw [hx']; norm_num at hpi2 ⊢; linarith
  constructor
  · have h1 := Real.sin_gt_sub_cube hx0
    have h2 : x ^ 3 / 6 ≤ x / 6000000 := by
      have : x ^ 2 ≤ 1 / 1000000 := by nlinarith
      nlinarith
    unfold sAmp cRad
    rw [← hx]
    norm_num
    nlinarith
  · have h1 := Real.sin_le hx0.le
    unfold sAmp cRad
    rw [← hx]
    have : 2 * x ≤ 1 / 1024 := by rw [hx']; norm_num at hpi2 ⊢; linarith
    norm_num at this ⊢
    linarith

lemma sAmp_pos : 0 < sAmp := by have := amp_choice.1; unfold cRad at this; linarith

lemma cRad_pos : 0 < cRad := by unfold cRad; positivity

lemma sAmp_le : sAmp ≤ 2⁻¹ ^ 11 := by
  have := amp_choice.2
  unfold cRad at this
  norm_num at this ⊢
  linarith

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The initial target -/

/-- **The initial target** (Eqs. (261)–(262)). For `s > 0`, `0 ≤ ρ ≤ 1`, a scale `c̃ ∈ [(1 − ρ) 2s, 2s]`
and `‖M − U‖ ≤ ρ` with `U` unitary, `A₀ = c̃ (1 − ρ) M` satisfies `‖A₀‖ ≤ 2s` and
`‖A₀ − 2sU‖ ≤ 2s · 4ρ` (Eq. (262) gives `3ρ`). -/
theorem init_target {M U : Matrix n n ℂ} (hU : Uᴴ * U = 1) {ρ s ct : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hs : 0 < s) (hct1 : (1 - ρ) * (2 * s) ≤ ct) (hct2 : ct ≤ 2 * s)
    (hM : ‖M - U‖ ≤ ρ) :
    ‖((ct * (1 - ρ) : ℝ) : ℂ) • M‖ ≤ 2 * s ∧
      ‖((ct * (1 - ρ) : ℝ) : ℂ) • M - ((2 * s : ℝ) : ℂ) • U‖ ≤ 2 * s * (4 * ρ) := by
  have hUn : ‖U‖ ≤ 1 := l2_opNorm_le_one_of_isometry hU
  have hMn : ‖M‖ ≤ 1 + ρ := by
    calc ‖M‖ = ‖(M - U) + U‖ := by rw [sub_add_cancel]
      _ ≤ ‖M - U‖ + ‖U‖ := norm_add_le _ _
      _ ≤ ρ + 1 := add_le_add hM hUn
      _ = 1 + ρ := add_comm _ _
  have hct0 : 0 ≤ ct := le_trans (by nlinarith) hct1
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  set a := ct * (1 - ρ) / (2 * s) with ha
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; nlinarith
  have ha0 : (1 - ρ) ^ 2 ≤ a := by
    rw [ha, le_div_iff₀ (by positivity)]; nlinarith
  have hsa : ct * (1 - ρ) = 2 * s * a := by rw [ha]; field_simp
  constructor
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ct * (1 - ρ) * ‖M‖ ≤ ct * (1 - ρ) * (1 + ρ) := by gcongr
      _ ≤ 2 * s * (1 - ρ) * (1 + ρ) := by gcongr
      _ ≤ 2 * s := by nlinarith
  · have e : ((ct * (1 - ρ) : ℝ) : ℂ) • M - ((2 * s : ℝ) : ℂ) • U =
        ((2 * s : ℝ) : ℂ) • (((a : ℝ) : ℂ) • (M - U) + ((a - 1 : ℝ) : ℂ) • U) := by
      rw [hsa, smul_add, smul_smul, smul_smul, smul_sub]
      push_cast
      module
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have ha00 : 0 ≤ a := le_trans (sq_nonneg _) ha0
    have hb : ‖((a : ℝ) : ℂ) • (M - U) + ((a - 1 : ℝ) : ℂ) • U‖ ≤ a * ρ + (1 - a) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha00,
        Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have := mul_le_mul_of_nonneg_left hUn (show 0 ≤ -(a - 1) by linarith)
      have := mul_le_mul_of_nonneg_left hM ha00
      linarith
    have hc : a * ρ + (1 - a) ≤ 4 * ρ := by nlinarith
    calc 2 * s * ‖((a : ℝ) : ℂ) • (M - U) + ((a - 1 : ℝ) : ℂ) • U‖ ≤ 2 * s * (4 * ρ) := by
          gcongr; exact hb.trans hc

/-! ### Residuals of the actual blocks -/

/-- The residual targets `A₀` and `A_{j+1} = 2 (A_j − B_j)` (Eq. (30)). -/
def resid (A₀ : Matrix n n ℂ) (B : ℕ → Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => A₀
  | j + 1 => (2 : ℂ) • (resid A₀ B j - B j)

omit [Fintype n] [DecidableEq n] in
/-- **Eq. (257)**: `∑_{j<P} 2^{−j−1} B_j = (A₀ − 2^{−P} A_P)/2`. -/
theorem resid_sum (A₀ : Matrix n n ℂ) (B : ℕ → Matrix n n ℂ) (P : ℕ) :
    ∑ j ∈ Finset.range P, ((2⁻¹ : ℂ) ^ (j + 1)) • B j =
      (2⁻¹ : ℂ) • (A₀ - (2⁻¹ : ℂ) ^ P • resid A₀ B P) := by
  induction P with
  | zero => simp [resid]
  | succ P ih =>
    rw [Finset.sum_range_succ, ih, resid, smul_smul, pow_succ]
    have h2 : (2⁻¹ : ℂ) ^ P * 2⁻¹ * 2 = (2⁻¹ : ℂ) ^ P := by
      rw [mul_assoc]; norm_num
    simp only [smul_sub, smul_smul, h2]
    rw [show (2⁻¹ : ℂ) * (2⁻¹ : ℂ) ^ P = (2⁻¹ : ℂ) ^ P * 2⁻¹ by ring]
    abel

/-- For `1 ≤ j ≤ P` the targets stay in the ball of radius `c/2` once the accuracy of Eq. (41) holds. -/
theorem resid_norm_le {A₀ : Matrix n n ℂ} {B : ℕ → Matrix n n ℂ} {c : ℝ} {P : ℕ}
    (hB : ∀ j < P, ‖B j - resid A₀ B j‖ ≤ c / 4) : ∀ j, 1 ≤ j → j ≤ P → ‖resid A₀ B j‖ ≤ c / 2 := by
  intro j hj1 hjP
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [resid, norm_smul, norm_sub_rev]
  have := hB i (by omega)
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith

/-- Under the hypotheses of `telescope_close`, **The weighted sum of the actual blocks is close to `sU`** (Eq. (263) with `4ρ` for `3ρ`,
using `c/2 < 2s`). -/
theorem telescope_close {A₀ U : Matrix n n ℂ} {B : ℕ → Matrix n n ℂ} {s ρ : ℝ} {P : ℕ}
    (hA₀ : ‖A₀ - ((2 * s : ℝ) : ℂ) • U‖ ≤ 2 * s * (4 * ρ))
    (hAP : ‖resid A₀ B P‖ ≤ 2 * s) :
    ‖∑ j ∈ Finset.range P, ((2⁻¹ : ℂ) ^ (j + 1)) • B j - (s : ℂ) • U‖ ≤
      s * (4 * ρ + (2⁻¹ : ℝ) ^ P) := by
  rw [resid_sum]
  have e : (2⁻¹ : ℂ) • (A₀ - (2⁻¹ : ℂ) ^ P • resid A₀ B P) - (s : ℂ) • U =
      (2⁻¹ : ℂ) • (A₀ - ((2 * s : ℝ) : ℂ) • U) - (2⁻¹ : ℂ) • ((2⁻¹ : ℂ) ^ P • resid A₀ B P) := by
    rw [smul_sub, smul_sub]; push_cast; module
  rw [e]
  have h2 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num
  have h3 : ‖(2⁻¹ : ℂ) ^ P‖ = (2⁻¹ : ℝ) ^ P := by rw [norm_pow, h2]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, h2, h3]
  have h4 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ P := by positivity
  have h5 := mul_le_mul_of_nonneg_left hAP h4
  nlinarith

/-- **The error budget**: `4 (4ρ + 2^{−P}) ≤ (3/4) 2^{−p}` for `ρ = 2^{−p−6}` and `P ≥ p + 3`. -/
theorem budget {p P : ℕ} (hP : p + 3 ≤ P) :
    4 * (4 * (2⁻¹ : ℝ) ^ (p + 6) + (2⁻¹ : ℝ) ^ P) ≤ 3 / 4 * (2⁻¹ : ℝ) ^ p := by
  have h1 : (2⁻¹ : ℝ) ^ P ≤ (2⁻¹ : ℝ) ^ (p + 3) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hP
  have h2 : (2⁻¹ : ℝ) ^ (p + 6) = (2⁻¹ : ℝ) ^ p / 64 := by rw [pow_add]; norm_num; ring
  have h3 : (2⁻¹ : ℝ) ^ (p + 3) = (2⁻¹ : ℝ) ^ p / 8 := by rw [pow_add]; norm_num; ring
  rw [h2]
  rw [h3] at h1
  linarith

/-! ### Restriction of a diamond bound -/

lemma kronecker_one_mul {m k l : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    [DecidableEq l] (A : Matrix l m ℂ) (E : Matrix m k ℂ) (r : ℕ) :
    (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) * (E ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) =
      (A * E) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Composing both channels with a contraction on the input keeps a diamond bound. -/
theorem DiamondLE.mul_right {m k l : Type*} [Fintype m] [Fintype k] [Fintype l] [DecidableEq m]
    [DecidableEq k] [DecidableEq l] {A B : Matrix l m ℂ} {ε : ℝ} (h : DiamondLE A B ε)
    {E : Matrix m k ℂ} (hE : ‖E‖ ≤ 1) : DiamondLE (A * E) (B * E) ε := by
  intro r X hX
  set E' := E ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) with hE'
  have hE'n : ‖E'‖ ≤ 1 := (l2_opNorm_kronecker_one_le E r).trans hE
  have hX' : TraceNormLE (E' * X * E'ᴴ) 1 := by
    intro Z hZ
    have e : (Z * (E' * X * E'ᴴ)).trace = ((E'ᴴ * Z * E') * X).trace := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
        Matrix.mul_assoc, Matrix.mul_assoc]
    rw [e]
    apply hX
    calc ‖E'ᴴ * Z * E'‖ ≤ ‖E'ᴴ‖ * ‖Z‖ * ‖E'‖ := by
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          gcongr
          exact Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 * 1 := by
          rw [Matrix.l2_opNorm_conjTranspose]
          gcongr
      _ = 1 := by ring
  have := h r (E' * X * E'ᴴ) hX'
  have e1 : (A * E) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) = (A ⊗ₖ 1) * E' := by
    rw [hE', kronecker_one_mul]
  have e2 : (B * E) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) = (B ⊗ₖ 1) * E' := by
    rw [hE', kronecker_one_mul]
  rw [e1, e2, conjTranspose_mul, conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using this

/-! ### The analytic chain -/

/-- **From fixed accuracy to precision `2^{−p}` (Section 9).** Assume `U` unitary and `J` isometric. Let `W` be a unitary on the full
space with clean block `JᴴWJ = ∑_{j<P} 2^{−j−1} B_j` for actual blocks `B_j` meeting the
accuracy of Eq. (41) for their residual targets, starting from a target `A₀` with
`‖A₀ − 2sU‖ ≤ 2s · 4ρ`, `ρ = 2^{−p−6}` and `P ≥ p + 3`. Then the amplified word of Lemma 9.2 with
`r = 3217` is within full-output diamond distance `(3/4) 2^{−p}` of `JU`. -/
theorem precision_diamond {m : Type*} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ}
    (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1) {J : Matrix m n ℂ} (hJ : Jᴴ * J = 1)
    {U : Matrix n n ℂ} (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) {A₀ : Matrix n n ℂ}
    {B : ℕ → Matrix n n ℂ} {p P : ℕ} (hP : p + 3 ≤ P)
    (hA₀ : ‖A₀ - ((2 * sAmp : ℝ) : ℂ) • U‖ ≤ 2 * sAmp * (4 * (2⁻¹ : ℝ) ^ (p + 6)))
    (hB : ∀ j < P, ‖B j - resid A₀ B j‖ ≤ cRad / 4)
    (hblk : Jᴴ * W * J = ∑ j ∈ Finset.range P, ((2⁻¹ : ℂ) ^ (j + 1)) • B j) :
    DiamondLE (OddAmp.oddAmp 1608 W J * J) (J * U) (3 / 4 * (2⁻¹ : ℝ) ^ p) := by
  have hs := sAmp_pos
  have hc := amp_choice
  set δ := 4 * (2⁻¹ : ℝ) ^ (p + 6) + (2⁻¹ : ℝ) ^ P with hδ
  have hAP : ‖resid A₀ B P‖ ≤ 2 * sAmp := by
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · omega
    · have := resid_norm_le hB P h0 le_rfl
      linarith [hc.1]
  have hF := telescope_close hA₀ hAP
  rw [← hblk] at hF
  have hbud := budget hP
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have : (2⁻¹ : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h := OddAmp.oddAmp_diamond hW1 hW2 hJ hU1 hU2 (q := 1608) (by norm_num) hδ0 hδ1 hF
  exact h.mono (by linarith)

end Precision

end Graded
