import GradedSynthesis.Precision.Upper
import GradedSynthesis.Endpoint.Results

/-!
# The error of the rescaled input matrix (Section 9.1)

The classical algorithm is given a matrix `M` within `ε` of a unitary `U` and starts from
`R₀ = c̃ (1 - ε) M`, where `(1 - ε) 2η ≤ c̃ ≤ 2η`. This file proves the estimates of
Section 9.1 with the constants of the paper.

* `amplitude_range`: `c/2 < 2/3217 ≤ 2η ≤ π/3217 ≤ c`, Eq. (260), with `η = sin(π/6434)`.
* `initial_norm`: `‖R₀‖ ≤ 2η (1 - ε)(1 + ε) ≤ 2η`.
* `initial_error`: the chain of Eq. (262), ending in `‖R₀ - 2ηU‖/(2η) ≤ 3ε`.
* `relative_error`: `‖F_P - ηU‖ ≤ η (3ε + 2^{-P})`, Eq. (263).
* `amplified_budget`: `4 (3ε + 2^{-P}) ≤ (3/16 + 1/2) 2^{-p} < 2^{-p}` for `ε = 2^{-p-6}` and
  `P ≥ p + 3`, Eq. (279).
* `amplified_diamond`: the full-output diamond distance after oblivious amplitude amplification is
  at most `4 (3ε + 2^{-P})`.
* `exists_circuit`, `compiler_output`: the circuit of the classical compilation theorem, for every
  dyadic or real scale `c̃` in the stated interval, obtained from these estimates. Its error is at
  most `(3/16 + 1/2) 2^{-p}` for every unitary compatible with the input.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace Graded.Paper.InitialError

open Precision

/-- **The amplitude of the block encoding**: with `r = 3217`, `c = 2^{-10}` and
`η = sin(π/(2r))`, `c/2 < 2/r ≤ 2η ≤ π/r ≤ c`. -/
theorem amplitude_range :
    cRad / 2 < 2 / (3217 : ℝ) ∧ 2 / (3217 : ℝ) ≤ 2 * sAmp ∧
      2 * sAmp ≤ Real.pi / 3217 ∧ Real.pi / 3217 ≤ cRad := by
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d4
  have hx : Real.pi / (2 * (2 * ((1608 : ℕ) : ℝ) + 1)) = Real.pi / 6434 := by norm_num
  refine ⟨by unfold cRad; norm_num, ?_, ?_, ?_⟩
  · have h := Real.mul_le_sin (x := Real.pi / 6434) (by positivity) (by linarith)
    unfold sAmp
    rw [hx]
    have e : 2 / Real.pi * (Real.pi / 6434) = 1 / 3217 := by field_simp; norm_num
    rw [e] at h
    linarith
  · have h := Real.sin_le (x := Real.pi / 6434) (by positivity)
    unfold sAmp
    rw [hx]
    linarith
  · unfold cRad
    norm_num at hpi2 ⊢
    linarith

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The norm of the initial target**: `‖c̃ (1 - ε) M‖ ≤ 2η (1 - ε)(1 + ε) ≤ 2η`. -/
theorem initial_norm {M U : Matrix n n ℂ} (hU : Uᴴ * U = 1) {ε η ct : ℝ}
    (hε1 : ε ≤ 1) (hη : 0 < η) (hct2 : ct ≤ 2 * η) (hct0 : 0 ≤ ct)
    (hM : ‖M - U‖ ≤ ε) :
    ‖((ct * (1 - ε) : ℝ) : ℂ) • M‖ ≤ 2 * η * (1 - ε) * (1 + ε) ∧
      2 * η * (1 - ε) * (1 + ε) ≤ 2 * η := by
  have hUn : ‖U‖ ≤ 1 := l2_opNorm_le_one_of_isometry hU
  have hMn : ‖M‖ ≤ 1 + ε := by
    calc ‖M‖ = ‖(M - U) + U‖ := by rw [sub_add_cancel]
      _ ≤ ‖M - U‖ + ‖U‖ := norm_add_le _ _
      _ ≤ 1 + ε := by linarith
  have h1 : 0 ≤ 1 - ε := by linarith
  refine ⟨?_, by nlinarith [mul_nonneg hη.le (sq_nonneg ε)]⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ct * (1 - ε) * ‖M‖ ≤ ct * (1 - ε) * (1 + ε) := by gcongr
    _ ≤ 2 * η * (1 - ε) * (1 + ε) := by
        have : 0 ≤ 1 + ε := (norm_nonneg M).trans hMn
        gcongr

/-- **Eq. (262).** Let `U` be unitary, `‖M - U‖ ≤ ε ≤ 1`, `(1 - ε) 2η ≤ c̃ ≤ 2η` and
`R₀ = c̃ (1 - ε) M`. With `a = c̃ (1 - ε)/(2η)`, which lies between `(1 - ε)²` and one,
`‖R₀ - 2ηU‖/(2η) = ‖a M - U‖ ≤ a ‖M - U‖ + (1 - a) ‖U‖ ≤ ε + 2ε = 3ε`. -/
theorem initial_error {M U : Matrix n n ℂ} (hU : Uᴴ * U = 1) {ε η ct : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hη : 0 < η) (hct1 : (1 - ε) * (2 * η) ≤ ct) (hct2 : ct ≤ 2 * η)
    (hM : ‖M - U‖ ≤ ε) :
    let R₀ := ((ct * (1 - ε) : ℝ) : ℂ) • M
    let a := ct * (1 - ε) / (2 * η)
    ((1 - ε) ^ 2 ≤ a ∧ a ≤ 1) ∧
      ‖R₀ - ((2 * η : ℝ) : ℂ) • U‖ / (2 * η) = ‖((a : ℝ) : ℂ) • M - U‖ ∧
      ‖((a : ℝ) : ℂ) • M - U‖ ≤ a * ‖M - U‖ + (1 - a) * ‖U‖ ∧
      a * ‖M - U‖ + (1 - a) * ‖U‖ ≤ ε + 2 * ε ∧
      ‖R₀ - ((2 * η : ℝ) : ℂ) • U‖ / (2 * η) ≤ 3 * ε := by
  intro R₀ a
  have hUn : ‖U‖ ≤ 1 := l2_opNorm_le_one_of_isometry hU
  have h1 : 0 ≤ 1 - ε := by linarith
  have hct0 : 0 ≤ ct := le_trans (by positivity) hct1
  have ha1 : a ≤ 1 := by
    show ct * (1 - ε) / (2 * η) ≤ 1
    rw [div_le_one (by positivity)]
    nlinarith
  have ha0 : (1 - ε) ^ 2 ≤ a := by
    show (1 - ε) ^ 2 ≤ ct * (1 - ε) / (2 * η)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have ha00 : 0 ≤ a := le_trans (sq_nonneg _) ha0
  have hsa : ct * (1 - ε) = 2 * η * a := by
    show ct * (1 - ε) = 2 * η * (ct * (1 - ε) / (2 * η))
    field_simp
  have e1 : ‖R₀ - ((2 * η : ℝ) : ℂ) • U‖ / (2 * η) = ‖((a : ℝ) : ℂ) • M - U‖ := by
    have e : R₀ - ((2 * η : ℝ) : ℂ) • U = ((2 * η : ℝ) : ℂ) • (((a : ℝ) : ℂ) • M - U) := by
      show ((ct * (1 - ε) : ℝ) : ℂ) • M - _ = _
      rw [hsa, smul_sub, smul_smul, Complex.ofReal_mul (2 * η) a]
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have e2 : ‖((a : ℝ) : ℂ) • M - U‖ ≤ a * ‖M - U‖ + (1 - a) * ‖U‖ := by
    have e : ((a : ℝ) : ℂ) • M - U = ((a : ℝ) : ℂ) • (M - U) - ((1 - a : ℝ) : ℂ) • U := by
      push_cast
      module
    rw [e]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha00,
      Real.norm_of_nonneg (by linarith)]
  have e3 : a * ‖M - U‖ + (1 - a) * ‖U‖ ≤ ε + 2 * ε := by
    have h2 : a * ‖M - U‖ ≤ 1 * ε := mul_le_mul ha1 hM (norm_nonneg _) zero_le_one
    have h3 : (1 - a) * ‖U‖ ≤ (1 - a) * 1 := mul_le_mul_of_nonneg_left hUn (by linarith)
    nlinarith [sq_nonneg ε]
  exact ⟨⟨ha0, ha1⟩, e1, e2, e3, by rw [e1]; linarith⟩

/-- Eq. (262) in the form used for the padded matrices: `‖R₀ - 2ηU‖ ≤ 6ηε`. -/
theorem initial_error_mul {M U : Matrix n n ℂ} (hU : Uᴴ * U = 1) {ε η ct : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hη : 0 < η) (hct1 : (1 - ε) * (2 * η) ≤ ct) (hct2 : ct ≤ 2 * η)
    (hM : ‖M - U‖ ≤ ε) :
    ‖((ct * (1 - ε) : ℝ) : ℂ) • M - ((2 * η : ℝ) : ℂ) • U‖ ≤ 6 * η * ε := by
  have h := (initial_error hU hε0 hε1 hη hct1 hct2 hM).2.2.2.2
  rw [div_le_iff₀ (by positivity)] at h
  linarith

/-- **Eq. (263).** For the residuals `R_{j+1} = 2 (R_j - B_j)` of an initial target with
`‖R₀ - 2ηU‖ ≤ 6ηε` and `‖R_P‖ ≤ 2η`, the weighted sum `F_P = ∑_{j<P} 2^{-j-1} B_j` satisfies
`‖F_P - ηU‖ ≤ η (3ε + 2^{-P})`. -/
theorem relative_error {R₀ U : Matrix n n ℂ} {B : ℕ → Matrix n n ℂ} {η ε : ℝ} {P : ℕ}
    (hR₀ : ‖R₀ - ((2 * η : ℝ) : ℂ) • U‖ ≤ 6 * η * ε) (hRP : ‖Precision.resid R₀ B P‖ ≤ 2 * η) :
    ‖∑ j ∈ Finset.range P, ((2⁻¹ : ℂ) ^ (j + 1)) • B j - (η : ℂ) • U‖ ≤
      η * (3 * ε + (2⁻¹ : ℝ) ^ P) := by
  have h := telescope_close (s := η) (ρ := 3 / 4 * ε) (P := P) (B := B) (U := U) (A₀ := R₀)
    (hR₀.trans (le_of_eq (by ring))) hRP
  exact h.trans (le_of_eq (by ring))

/-- **The error budget of Eq. (279)**: for `ε = 2^{-p-6}` and `P ≥ p + 3`,
`4 (3ε + 2^{-P}) ≤ (3/16 + 1/2) 2^{-p} < 2^{-p}`. -/
theorem amplified_budget {p P : ℕ} (hP : p + 3 ≤ P) :
    4 * (3 * (2⁻¹ : ℝ) ^ (p + 6) + (2⁻¹ : ℝ) ^ P) ≤ (3 / 16 + 1 / 2) * (2⁻¹ : ℝ) ^ p ∧
      (3 / 16 + 1 / 2) * (2⁻¹ : ℝ) ^ p < (2⁻¹ : ℝ) ^ p := by
  have h1 : (2⁻¹ : ℝ) ^ P ≤ (2⁻¹ : ℝ) ^ (p + 3) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hP
  have h2 : (2⁻¹ : ℝ) ^ (p + 6) = (2⁻¹ : ℝ) ^ p / 64 := by rw [pow_add]; norm_num; ring
  have h3 : (2⁻¹ : ℝ) ^ (p + 3) = (2⁻¹ : ℝ) ^ p / 8 := by rw [pow_add]; norm_num; ring
  have h4 : (0 : ℝ) < (2⁻¹ : ℝ) ^ p := by positivity
  rw [h2]
  rw [h3] at h1
  exact ⟨by linarith, by linarith⟩

/-- **The error after amplification (Section 9.3).** Let `V` be a unitary whose clean block is
`F_P = ∑_{j<P} 2^{-j-1} B_j`, where the blocks approximate their residual targets to `c/4` and
`‖R₀ - 2ηU‖ ≤ 6ηε` with `ε = 2^{-p-6}` and `P ≥ p + 3`. The amplified circuit with `3217` calls
is within full-output diamond distance `4 (3ε + 2^{-P}) ≤ (3/16 + 1/2) 2^{-p}` of `U`. -/
theorem amplified_diamond {m : Type*} [Fintype m] [DecidableEq m] {V : Matrix m m ℂ}
    (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1) {J : Matrix m n ℂ} (hJ : Jᴴ * J = 1)
    {U : Matrix n n ℂ} (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) {R₀ : Matrix n n ℂ}
    {B : ℕ → Matrix n n ℂ} {p P : ℕ} (hP : p + 3 ≤ P)
    (hR₀ : ‖R₀ - ((2 * sAmp : ℝ) : ℂ) • U‖ ≤ 6 * sAmp * (2⁻¹ : ℝ) ^ (p + 6))
    (hB : ∀ j < P, ‖B j - Precision.resid R₀ B j‖ ≤ cRad / 4)
    (hblk : Jᴴ * V * J = ∑ j ∈ Finset.range P, ((2⁻¹ : ℂ) ^ (j + 1)) • B j) :
    DiamondLE (OddAmp.oddAmp 1608 V J * J) (J * U)
        (4 * (3 * (2⁻¹ : ℝ) ^ (p + 6) + (2⁻¹ : ℝ) ^ P)) ∧
      DiamondLE (OddAmp.oddAmp 1608 V J * J) (J * U) ((3 / 16 + 1 / 2) * (2⁻¹ : ℝ) ^ p) := by
  have hc := amplitude_range
  have hRP : ‖Precision.resid R₀ B P‖ ≤ 2 * sAmp := by
    have := resid_norm_le hB P (by omega) le_rfl
    linarith
  have hF := relative_error hR₀ hRP
  rw [← hblk] at hF
  have hbud := amplified_budget hP
  have hδ1 : 3 * (2⁻¹ : ℝ) ^ (p + 6) + (2⁻¹ : ℝ) ^ P ≤ 1 := by
    have : (2⁻¹ : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h := OddAmp.oddAmp_diamond hV1 hV2 hJ hU1 hU2 (q := 1608) (by norm_num) (by positivity)
    hδ1 hF
  exact ⟨h, h.mono hbud.1⟩

/-! ### The circuit of the classical compilation theorem -/

section Circuit

open Upper Coins Block Amp

/-- **The circuit for one input and every compatible unitary.** Let `M` be within `ε = 2^{-p-6}` of
a unitary and let `(1 - ε) 2η ≤ c̃ ≤ 2η`. Starting from `R₀ = c̃ (1 - ε) (M ⊕ I)`, one elementary
circuit, chosen before the unitary, has full-output diamond error at most `(3/16 + 1/2) 2^{-p}`
for every unitary within `ε` of `M`. Its costs are those of the coherent selection of `P`
programs, `P` the least power of two with `P ≥ p + 3`. -/
theorem exists_circuit (S : ProgScheme) {N : ℕ} (p : ℕ) {ct : ℝ}
    (hct1 : (1 - (2⁻¹ : ℝ) ^ (p + 6)) * (2 * sAmp) ≤ ct) (hct2 : ct ≤ 2 * sAmp)
    {M U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM₀ : ‖M - U₀‖ ≤ (2⁻¹ : ℝ) ^ (p + 6)) :
    ∃ wit : GradedWitness N U₀ ((3 / 16 + 1 / 2) * (2⁻¹ : ℝ) ^ p), wit.circ.Elem ∧
      CostData S N p wit ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (2⁻¹ : ℝ) ^ (p + 6) →
        DiamondLE (wit.V * dataEmb N wit.n wit.A) (dataEmb N wit.n wit.A * U)
          ((3 / 16 + 1 / 2) * (2⁻¹ : ℝ) ^ p) := by
  have hD : 4095 ≤ Fintype.card (Fin (qOf N)) := by
    rw [Fintype.card_fin, qOf]
    exact le_max_left _ _
  have hNq : N ≤ 2 ^ qOf N := le_two_pow_qOf N
  have hP : p + 3 ≤ 2 ^ (kOf p + 1) := le_two_pow_kOf p
  have hs := sAmp_pos
  have hρ0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (p + 6) := by positivity
  have hρ1 : (2⁻¹ : ℝ) ^ (p + 6) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hct0 : 0 ≤ ct := le_trans (mul_nonneg (by linarith) (by linarith)) hct1
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : Op (Fin (qOf N)),
      R₀ = ((ct * (1 - (2⁻¹ : ℝ) ^ (p + 6)) : ℝ) : ℂ) • padUnit (qOf N) M := ⟨_, rfl⟩
  have hpad : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      (padUnit (qOf N) U)ᴴ * padUnit (qOf N) U = 1 ∧
      padUnit (qOf N) U * (padUnit (qOf N) U)ᴴ = 1 := by
    intro U hU
    have hUbu := padUnit_mem_unitaryGroup (k := qOf N) hNq hU
    have h1 := (Matrix.mem_unitaryGroup_iff').1 hUbu
    have h2 := (Matrix.mem_unitaryGroup_iff).1 hUbu
    rw [star_eq_conjTranspose] at h1 h2
    exact ⟨h1, h2⟩
  have hclose : ∀ U : Matrix (Fin N) (Fin N) ℂ, ‖M - U‖ ≤ (2⁻¹ : ℝ) ^ (p + 6) →
      ‖padUnit (qOf N) M - padUnit (qOf N) U‖ ≤ (2⁻¹ : ℝ) ^ (p + 6) :=
    fun U hMU => (norm_padUnit_sub_le hNq M U).trans hMU
  have h₀ : ‖R₀‖ ≤ cRad := by
    have h := initial_norm (hpad U₀ hU₀).1 hρ1 hs hct2 hct0 (hclose U₀ hM₀)
    rw [hR₀]
    exact h.1.trans (h.2.trans amp_choice.2)
  obtain ⟨prog, hprog⟩ : ∃ prog, prog = chainProg S hD R₀ h₀ := ⟨_, rfl⟩
  obtain ⟨t, cs, hel, himp, htof, hwid, hops⟩ :=
    S.select (Fin (qOf N)) hD (kOf p + 1) (fun y => (prog (progIdx y)).desc)
  obtain ⟨W, hW⟩ : ∃ W : Bits (Fin (kOf p + 1)) →
      Op (Fin (qOf N) ⊕ Fin (S.work (Fintype.card (Fin (qOf N))))),
      W = fun y => S.unit (prog (progIdx y)).desc := ⟨_, rfl⟩
  have himp' : Implements cs (cleanEmb (Fin 2 ⊕ (Fin (kOf p + 1) ⊕ (Fin (qOf N) ⊕
      Fin (S.work (Fintype.card (Fin (qOf N))))))) (Fin t)) (modeSelect W) := by
    rw [hW]; exact himp
  have hV := implements_cV (t := t) himp'
  have hVu : Vop W ∈ Matrix.unitaryGroup _ ℂ := hV.mem_unitaryGroup (cleanEmb_isometry _ _)
  have hV1 : (Vop W)ᴴ * Vop W = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hVu
    rwa [star_eq_conjTranspose] at this
  have hV2 : Vop W * (Vop W)ᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).1 hVu
    rwa [star_eq_conjTranspose] at this
  have hJ : (Jt (D := Fin (qOf N)) (w := S.work (Fintype.card (Fin (qOf N))))
      (tz (k := kOf p)))ᴴ * Jt (D := Fin (qOf N)) (w := S.work (Fintype.card (Fin (qOf N))))
      (tz (k := kOf p)) = 1 := conjTranspose_bemb_mul_bemb jt_tz_injective
  have hblk : (Jt (D := Fin (qOf N)) (w := S.work (Fintype.card (Fin (qOf N))))
      (tz (k := kOf p)))ᴴ * Vop W * Jt (tz (k := kOf p)) =
      ∑ j ∈ Finset.range (2 ^ (kOf p + 1)), ((2⁻¹ : ℂ) ^ (j + 1)) • S.block (prog j).desc := by
    rw [hW]
    exact clean_block (fun j => S.unit (prog j).desc)
  have hPn : ‖padIso N (qOf N)‖ ≤ 1 := norm_bemb_le_one (binEnc_inj hNq)
  have hdiam : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (2⁻¹ : ℝ) ^ (p + 6) →
      DiamondLE (OddAmp.oddAmp 1608 (Vop W) (Jt (tz (k := kOf p))) *
        dataEmb N (qOf N) (Fin (S.work (Fintype.card (Fin (qOf N)))) ⊕
          (Pers (kOf p) ⊕ (Fin 2 ⊕ Fin 1))))
        (dataEmb N (qOf N) (Fin (S.work (Fintype.card (Fin (qOf N)))) ⊕
          (Pers (kOf p) ⊕ (Fin 2 ⊕ Fin 1))) * U) ((3 / 16 + 1 / 2) * (2⁻¹ : ℝ) ^ p) := by
    intro U hU hMU
    have hinit := initial_error_mul (hpad U hU).1 hρ0 hρ1 hs hct1 hct2 (hclose U hMU)
    rw [← hR₀] at hinit
    have hdia := (amplified_diamond hV1 hV2 hJ (hpad U hU).1 (hpad U hU).2 hP hinit
      (fun j _ => by rw [hprog]; exact chain_accepted S hD R₀ h₀ j) hblk).2
    have hdia2 := Precision.DiamondLE.mul_right hdia hPn
    rw [dataEmb_eq]
    have e2 : Jt (D := Fin (qOf N)) (w := S.work (Fintype.card (Fin (qOf N))))
        (tz (k := kOf p)) * padUnit (qOf N) U * padIso N (qOf N) =
        Jt (tz (k := kOf p)) * padIso N (qOf N) * U := by
      rw [Matrix.mul_assoc, padUnit_mul_padIso hNq, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (OddAmp.oddAmp 1608 (Vop W) _), e2] at hdia2
    exact hdia2
  refine ⟨⟨qOf N, Fin (S.work (Fintype.card (Fin (qOf N)))) ⊕ (Pers (kOf p) ⊕ (Fin 2 ⊕ Fin 1)),
    TG (Fin (qOf N)) (S.work (Fintype.card (Fin (qOf N)))) (kOf p) t, Amp.cAmp cs,
    OddAmp.oddAmp 1608 (Vop W) (Jt (tz (k := kOf p))), hNq, implements_cAmp himp',
    hdiam U₀ hU₀ hM₀⟩, elem_cAmp hel,
    ⟨kOf p, t, cs, rfl, rfl, rfl, htof, hwid, hops, ?_, GradedWitness.prepCount_le_width _⟩,
    hdiam⟩
  simp only [GradedWitness.width, Fintype.card_sum, Fintype.card_fin, length_restW]

/-- **The circuit of the classical compilation theorem, with the error budget of the paper.**
There is one constant `C` such that for all `N ≥ 2`, `p ≥ 1`, every scale `c̃` with
`(1 - ε) 2η ≤ c̃ ≤ 2η` and every matrix `M` within `ε = 2^{-p-6}` of a unitary, one elementary
circuit has the three simultaneous bounds of the main theorem and full-output diamond error at
most `(3/16 + 1/2) 2^{-p} < 2^{-p}` for every unitary within `ε` of `M`. -/
theorem compiler_output :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ p : ℕ, 1 ≤ p →
      ∀ ct : ℝ, (1 - (2⁻¹ : ℝ) ^ (p + 6)) * (2 * sAmp) ≤ ct → ct ≤ 2 * sAmp →
      ∀ M : Matrix (Fin N) (Fin N) ℂ, ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ‖M - U₀‖ ≤ (2⁻¹ : ℝ) ^ (p + 6) →
      ∃ w : GradedWitness N U₀ ((3 / 16 + 1 / 2) * (2⁻¹ : ℝ) ^ p),
        w.circ.Elem ∧ SimBounds C p w ∧
        ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (2⁻¹ : ℝ) ^ (p + 6) →
          DiamondLE (w.V * dataEmb N w.n w.A) (dataEmb N w.n w.A * U)
            ((3 / 16 + 1 / 2) * (2⁻¹ : ℝ) ^ p) := by
  obtain ⟨S⟩ := scheme_of_fixedAccuracy fixedAccuracyStatement
  refine ⟨Kup S, Kup_pos S, fun N hN p hp ct h1 h2 M U₀ hU₀ hM₀ => ?_⟩
  obtain ⟨wit, hel, hc, hall⟩ := exists_circuit S p h1 h2 hU₀ hM₀
  exact ⟨wit, hel, simBounds_of_costs S hN hp wit hel hc, hall⟩

end Circuit

end Graded.Paper.InitialError
