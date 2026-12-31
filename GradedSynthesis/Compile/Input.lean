import GradedSynthesis.Compile.Assemble
import GradedSynthesis.Prog.Compiler
import GradedSynthesis.Exact.Matrix

/-!
# Theorem 2.2: the dyadic input of the compiler

Section 9.1, Eq. (262). The input is a matrix `M` with dyadic coordinates
(`MatRE eM wM M`: exponent `eM`, width `wM`). The compiler pads it by the identity (`padU`),
scales it by `1 − ρ₀` with a **dyadic** radius `ρ₀`, and takes the root target
`A₀ = c̃ (1 − ρ₀) M̄` with a **dyadic** amplitude `c̃ ∈ [(1 − ρ₀) c, c]`. So `A₀` lies in
`ℛ = ℤ[ζ, 1/2]` although `c = 2 sin(π/(2·3^k))` does not; the first target of the programs is
`X₀ = A₀ / c`.

* `rhoD ε₀ = 2^{−r} ≤ ε₀ 16^{−k}/8` (`rhoD_le`), `ctil ε₀ = ⌊c 2^e⌋ / 2^e` with
  `(1 − ρ₀) c ≤ c̃ ≤ c` (`ctil_ge`, `ctil_le`);
* `sNum / 2^sExp = c̃ (1 − ρ₀)` (`sNum_div`), with `sNum < 2^sExp`;
* `X0 ε₀ q M = (c̃ (1 − ρ₀)/c) M̄`; **`X0_facts`**: it is a contraction within `3ρ₀` of every
  padded unitary within `ρ₀` of `M`;
* **`X0_root`**, **`X0_exact`**: `c X0 = c̃ (1 − ρ₀) M̄` has exponent `sExp + eM` and width
  `sExp + wM + eM + 2⌈log₂ N⌉ + 9` (`padU_exact`: padding adds `eM + 2⌈log₂ N⌉ + 7` bits).

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Compile

open Layout Sec4 Exact Prog

/-! ### The dyadic radius and the dyadic amplitude -/

/-- The exponent of the dyadic input radius. -/
noncomputable def rhoExp (ε₀ : ℝ) : ℕ := Nat.clog 2 ⌈8 * 16 ^ kStart / ε₀⌉₊

/-- **The dyadic input radius** `ρ₀ = 2^{−r}`. -/
noncomputable def rhoD (ε₀ : ℝ) : ℝ := (1 / 2) ^ rhoExp ε₀

lemma rhoD_pos (ε₀ : ℝ) : 0 < rhoD ε₀ := by unfold rhoD; positivity

lemma rhoD_le {ε₀ : ℝ} (h : 0 < ε₀) : rhoD ε₀ ≤ ε₀ * (1 / 16) ^ kStart / 8 := by
  unfold rhoD rhoExp
  set x : ℝ := 8 * 16 ^ kStart / ε₀ with hx
  have hx0 : 0 < x := by positivity
  have h3 : x ≤ 2 ^ Nat.clog 2 ⌈x⌉₊ :=
    (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)
  have e : ε₀ * (1 / 16) ^ kStart / 8 = x⁻¹ := by
    rw [hx, inv_div, one_div, inv_pow]
    field_simp
  rw [e, one_div, inv_pow]
  exact inv_anti₀ hx0 h3

lemma rhoD_le_one_sixteenth {ε₀ : ℝ} (h0 : 0 < ε₀) (h1 : ε₀ ≤ 1 / 2) : rhoD ε₀ ≤ 1 / 16 := by
  have h := rhoD_le h0
  have : (1 / 16 : ℝ) ^ kStart ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : ε₀ * (1 / 16 : ℝ) ^ kStart ≤ 1 / 2 := by nlinarith
  linarith

/-- The exponent of the dyadic amplitude. -/
noncomputable def cExp (ε₀ : ℝ) : ℕ := Nat.clog 2 ⌈1 / (rhoD ε₀ * cC)⌉₊

/-- The numerator of the dyadic amplitude. -/
noncomputable def cNum (ε₀ : ℝ) : ℕ := ⌊cC * 2 ^ cExp ε₀⌋₊

/-- **The dyadic amplitude** `c̃ = ⌊c 2^e⌋ / 2^e`. -/
noncomputable def ctil (ε₀ : ℝ) : ℝ := (cNum ε₀ : ℝ) / 2 ^ cExp ε₀

lemma cNum_le (ε₀ : ℝ) : (cNum ε₀ : ℝ) ≤ cC * 2 ^ cExp ε₀ :=
  Nat.floor_le (mul_nonneg (cAmp_pos kStart).le (by positivity))

lemma ctil_le (ε₀ : ℝ) : ctil ε₀ ≤ cC := by
  unfold ctil
  rw [div_le_iff₀ (by positivity)]
  exact cNum_le ε₀

lemma ctil_ge (ε₀ : ℝ) : (1 - rhoD ε₀) * cC ≤ ctil ε₀ := by
  have hpos : 0 < rhoD ε₀ * cC := mul_pos (rhoD_pos _) (cAmp_pos _)
  have hx : 1 / (rhoD ε₀ * cC) ≤ 2 ^ cExp ε₀ :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)
  have h1 : 1 ≤ rhoD ε₀ * cC * 2 ^ cExp ε₀ := by
    rw [div_le_iff₀ hpos] at hx
    linarith
  have hfl : cC * 2 ^ cExp ε₀ - 1 < (cNum ε₀ : ℝ) := Nat.sub_one_lt_floor _
  unfold ctil
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma ctil_pos {ε₀ : ℝ} (h0 : 0 < ε₀) (h1 : ε₀ ≤ 1 / 2) : 0 < ctil ε₀ := by
  have := ctil_ge ε₀
  have := rhoD_le_one_sixteenth h0 h1
  have := cAmp_pos kStart
  nlinarith

/-- The exponent of the input scale `c̃ (1 − ρ₀)`. -/
noncomputable def sExp (ε₀ : ℝ) : ℕ := cExp ε₀ + rhoExp ε₀

/-- The numerator of the input scale `c̃ (1 − ρ₀)`. -/
noncomputable def sNum (ε₀ : ℝ) : ℕ := cNum ε₀ * (2 ^ rhoExp ε₀ - 1)

lemma sNum_div (ε₀ : ℝ) : (sNum ε₀ : ℝ) / 2 ^ sExp ε₀ = ctil ε₀ * (1 - rhoD ε₀) := by
  unfold sNum sExp ctil rhoD
  have h1 : 1 ≤ 2 ^ rhoExp ε₀ := Nat.one_le_two_pow
  rw [Nat.cast_mul, Nat.cast_sub h1, pow_add]
  push_cast
  field_simp
  have h2 : (2 : ℝ) ^ rhoExp ε₀ * (1 / 2) ^ rhoExp ε₀ = 1 := by rw [← mul_pow]; norm_num
  linear_combination (cNum ε₀ : ℝ) * h2

lemma sNum_lt (ε₀ : ℝ) : sNum ε₀ < 2 ^ sExp ε₀ := by
  have hc1 : cC ≤ 1 := (cAmp_small kStart_ge).trans (by norm_num)
  have h1 : (cNum ε₀ : ℝ) ≤ 2 ^ cExp ε₀ :=
    (cNum_le ε₀).trans (by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (cExp ε₀)])
  have h1' : cNum ε₀ ≤ 2 ^ cExp ε₀ := by exact_mod_cast h1
  unfold sNum sExp
  rw [pow_add]
  have h2 : 2 ^ rhoExp ε₀ - 1 < 2 ^ rhoExp ε₀ := Nat.sub_lt (Nat.one_le_two_pow) one_pos
  calc cNum ε₀ * (2 ^ rhoExp ε₀ - 1) ≤ 2 ^ cExp ε₀ * (2 ^ rhoExp ε₀ - 1) :=
        Nat.mul_le_mul_right _ h1'
    _ < 2 ^ cExp ε₀ * 2 ^ rhoExp ε₀ := Nat.mul_lt_mul_of_pos_left h2 (Nat.two_pow_pos _)

/-! ### The first target -/

/-- The scale `c̃ (1 − ρ₀) / c` of the first target. -/
noncomputable def tIn (ε₀ : ℝ) : ℝ := (sNum ε₀ : ℝ) / 2 ^ sExp ε₀ / cC

lemma tIn_le (ε₀ : ℝ) : tIn ε₀ ≤ 1 - rhoD ε₀ := by
  have hc := cAmp_pos kStart
  have hr : 0 ≤ 1 - rhoD ε₀ := by
    have : rhoD ε₀ ≤ 1 := by unfold rhoD; exact pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  unfold tIn
  rw [sNum_div, div_le_iff₀ hc]
  have := ctil_le ε₀
  nlinarith

lemma tIn_ge (ε₀ : ℝ) : (1 - rhoD ε₀) ^ 2 ≤ tIn ε₀ := by
  have hc := cAmp_pos kStart
  have hr : 0 ≤ 1 - rhoD ε₀ := by
    have : rhoD ε₀ ≤ 1 := by unfold rhoD; exact pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  unfold tIn
  rw [sNum_div, le_div_iff₀ hc]
  have := ctil_ge ε₀
  nlinarith

/-- **The first target** `X₀ = (c̃ (1 − ρ₀)/c) M̄`. -/
noncomputable def X0 (ε₀ : ℝ) {N : ℕ} (q : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Op (Fin q) :=
  ((tIn ε₀ : ℝ) : ℂ) • padU q M

/-- **The first target is a contraction, within `3ρ₀` of every padded unitary within `ρ₀` of
the input.** -/
lemma X0_facts {ε₀ : ℝ} (h0 : 0 < ε₀) (h1 : ε₀ ≤ 1 / 2) {N q : ℕ} (hN : N ≤ 2 ^ q)
    {M : Matrix (Fin N) (Fin N) ℂ} :
    (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ rhoD ε₀ → ‖X0 ε₀ q M‖ ≤ 1) ∧
    (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ rhoD ε₀ →
      ‖X0 ε₀ q M - padU q U‖ ≤ 3 * rhoD ε₀) := by
  set ρ := rhoD ε₀ with hρ
  have hρ0 : 0 < ρ := rhoD_pos ε₀
  have hρ1 : ρ ≤ 1 / 16 := rhoD_le_one_sixteenth h0 h1
  set t := tIn ε₀ with ht
  have ht1 : t ≤ 1 - ρ := tIn_le ε₀
  have ht0 : (1 - ρ) ^ 2 ≤ t := tIn_ge ε₀
  have htn : 0 ≤ t := le_trans (sq_nonneg _) ht0
  have htc : ‖((t : ℝ) : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg htn]
  have key : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ ρ →
      ‖padU q M - padU q U‖ ≤ ρ ∧ ‖padU q U‖ ≤ 1 := by
    intro U hU hMU
    exact ⟨(norm_padU_sub_le hN M U).trans hMU,
      l2_opNorm_le_one_of_unitary (padU_mem_unitaryGroup hN hU)⟩
  refine ⟨fun U hU hMU => ?_, fun U hU hMU => ?_⟩
  · obtain ⟨h1, h2⟩ := key U hU hMU
    have hM : ‖padU q M‖ ≤ 1 + ρ := by
      calc ‖padU q M‖ = ‖(padU q M - padU q U) + padU q U‖ := by rw [sub_add_cancel]
        _ ≤ ‖padU q M - padU q U‖ + ‖padU q U‖ := norm_add_le _ _
        _ ≤ ρ + 1 := add_le_add h1 h2
        _ = 1 + ρ := by ring
    unfold X0
    rw [norm_smul, ← ht, htc]
    calc t * ‖padU q M‖ ≤ (1 - ρ) * (1 + ρ) :=
          mul_le_mul ht1 hM (norm_nonneg _) (by linarith)
      _ ≤ 1 := by nlinarith
  · obtain ⟨h1, h2⟩ := key U hU hMU
    have e : X0 ε₀ q M - padU q U =
        ((t : ℝ) : ℂ) • (padU q M - padU q U) - (((1 - t : ℝ)) : ℂ) • padU q U := by
      unfold X0
      rw [← ht, smul_sub]
      have : (((1 - t : ℝ)) : ℂ) • padU q U = padU q U - ((t : ℝ) : ℂ) • padU q U := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [this]
      abel
    rw [e]
    have h1t : ‖(((1 - t : ℝ)) : ℂ)‖ = 1 - t := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc ‖((t : ℝ) : ℂ) • (padU q M - padU q U) - (((1 - t : ℝ)) : ℂ) • padU q U‖
        ≤ ‖((t : ℝ) : ℂ) • (padU q M - padU q U)‖ + ‖(((1 - t : ℝ)) : ℂ) • padU q U‖ :=
          norm_sub_le _ _
      _ = t * ‖padU q M - padU q U‖ + (1 - t) * ‖padU q U‖ := by
          rw [norm_smul, norm_smul, htc, h1t]
      _ ≤ 1 * ρ + (1 - t) * 1 := by
          gcongr
          · linarith
          · linarith
      _ ≤ 3 * ρ := by nlinarith

/-- **The root target of the first stage is the dyadic `c̃ (1 − ρ₀) M̄`.** -/
lemma X0_root (ε₀ : ℝ) {N q : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ((cC : ℝ) : ℂ) • X0 ε₀ q M = ((((sNum ε₀ : ℝ) / 2 ^ sExp ε₀ : ℝ)) : ℂ) • padU q M := by
  unfold X0 tIn
  rw [smul_smul]
  congr 1
  have hc : (cC : ℂ) ≠ 0 := by exact_mod_cast (cAmp_pos kStart).ne'
  push_cast
  field_simp

/-! ### Sizes -/

lemma Pad_exact (N q : ℕ) : MatRE 0 1 (Pad N q) := by
  refine MatRE.of_ite fun b i => ?_
  unfold Pad
  rw [bemb_apply]
  split_ifs
  · exact Or.inr InRE.one
  · exact Or.inl rfl

/-- **Padding by the identity**: `padU M` has the exponent of `M` and at most
`eM + 2⌈log₂ N⌉ + 7` more bits. -/
lemma padU_exact {N q eM wM : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : MatRE eM wM M) :
    MatRE eM (wM + eM + 2 * Nat.clog 2 N + 7) (padU q M) := by
  have hP := Pad_exact N q
  have hPh := hP.conjTranspose
  have h1 := (hP.mul hM).mul hPh
  have h2 := MatRE.one.sub (hP.mul hPh)
  simp only [Fintype.card_fin, zero_add, add_zero] at h1 h2
  have h3 := h2.lift_le (Nat.zero_le eM)
  have h4 := h1.add h3
  unfold padU
  refine h4.mono ?_
  have hc : Fintype.card (Bits (Fin q)) = 2 ^ q := by simp
  omega

/-- **The sizes of the first root target**: exponent `sExp + eM`, width
`sExp + wM + eM + 2⌈log₂ N⌉ + 9`. -/
lemma X0_exact (ε₀ : ℝ) {N q eM wM : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : MatRE eM wM M) :
    MatRE (sExp ε₀ + eM) (sExp ε₀ + wM + eM + 2 * Nat.clog 2 N + 9)
      (((cC : ℝ) : ℂ) • X0 ε₀ q M) := by
  rw [X0_root]
  have hs : InRE (sExp ε₀) (sExp ε₀) ((((sNum ε₀ : ℝ) / 2 ^ sExp ε₀ : ℝ)) : ℂ) := by
    have h1 := (InRE.intCast (sNum ε₀ : ℤ) (w := sExp ε₀) (by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast sNum_lt ε₀)).div_two_pow (sExp ε₀)
    rw [zero_add] at h1
    convert h1 using 1
    push_cast
    rfl
  have h := MatRE.smul hs (padU_exact (q := q) hM)
  refine h.mono ?_
  omega

end Compile

end Graded
