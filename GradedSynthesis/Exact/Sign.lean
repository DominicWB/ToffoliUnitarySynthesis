import GradedSynthesis.Exact.Matrix
import GradedSynthesis.Analysis.TracePower

/-!
# Exact comparisons (the compiler, "Arithmetic")

A real element of `ℤ[ζ, 1/2]` is `(u + v√2)/2^e` with integers `u, v` (`InRE.re_eq`: the
imaginary coordinates vanish by the linear independence of `1, ζ, ζ², ζ³`). Its sign is decided
by the signs of `u`, `v` and `u² − 2v²` (`NonnegSqrt2`, `nonnegSqrt2_iff`), so the comparison of a
real element with a dyadic number `p/2^q` is a decidable test on integers (`le_dyadic_iff`).

The test quantities of the compiler are such real elements: for a matrix `Y` over the ring with
exponent `e` and width `w`, the trace power `Tr ((YᴴY)^{2^j})` (`tpow_exact`) and the squared
Frobenius norm `‖Y‖_F² = Tr (YᴴY)` (`fnormSq_exact`), with explicit exponents and widths. So the
trace-power tests of the clipping rule and of the word and root tests, with dyadic thresholds,
and the Frobenius tests are exact comparisons (`tpow_le_dyadic_iff`, `fnormSq_le_dyadic_iff`).

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded.Exact

/-! ### The sign test -/

/-- **The sign test**: `u + v√2 ≥ 0` (decided on integers). -/
def NonnegSqrt2 (u v : ℤ) : Prop :=
  (0 ≤ u ∧ 0 ≤ v) ∨ (0 ≤ u ∧ v < 0 ∧ 2 * v ^ 2 ≤ u ^ 2) ∨ (u < 0 ∧ 0 < v ∧ u ^ 2 ≤ 2 * v ^ 2)

instance (u v : ℤ) : Decidable (NonnegSqrt2 u v) := by unfold NonnegSqrt2; infer_instance

theorem nonnegSqrt2_iff (u v : ℤ) : NonnegSqrt2 u v ↔ 0 ≤ (u : ℝ) + v * Real.sqrt 2 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor
  · rintro (⟨hu, hv⟩ | ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩)
    · have : (0 : ℝ) ≤ u := by exact_mod_cast hu
      have : (0 : ℝ) ≤ v := by exact_mod_cast hv
      positivity
    · -- `(-v)√2 ≤ u`
      have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
      have hv' : (v : ℝ) < 0 := by exact_mod_cast hv
      have h' : 2 * (v : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := by exact_mod_cast h
      have hsq : (-(v : ℝ) * Real.sqrt 2) ^ 2 ≤ (u : ℝ) ^ 2 := by nlinarith
      have h0 : 0 ≤ -(v : ℝ) * Real.sqrt 2 := by nlinarith
      have := (pow_le_pow_iff_left₀ h0 hu' two_ne_zero).1 hsq
      linarith
    · have hu' : (u : ℝ) < 0 := by exact_mod_cast hu
      have hv' : (0 : ℝ) < v := by exact_mod_cast hv
      have h' : (u : ℝ) ^ 2 ≤ 2 * (v : ℝ) ^ 2 := by exact_mod_cast h
      have hsq : (-(u : ℝ)) ^ 2 ≤ ((v : ℝ) * Real.sqrt 2) ^ 2 := by nlinarith
      have h0 : 0 ≤ (v : ℝ) * Real.sqrt 2 := by positivity
      have := (pow_le_pow_iff_left₀ (by linarith) h0 two_ne_zero).1 hsq
      linarith
  · intro h
    by_cases hu : 0 ≤ u
    · by_cases hv : 0 ≤ v
      · exact Or.inl ⟨hu, hv⟩
      · refine Or.inr (Or.inl ⟨hu, lt_of_not_ge hv, ?_⟩)
        have hv' : (v : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hv
        have h1 : -(v : ℝ) * Real.sqrt 2 ≤ u := by linarith
        have h0 : 0 ≤ -(v : ℝ) * Real.sqrt 2 := by nlinarith
        have h2 := pow_le_pow_left₀ h0 h1 2
        have : 2 * (v : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := by nlinarith
        exact_mod_cast this
    · have hu' : (u : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hu
      have hv' : (0 : ℝ) < v := by
        by_contra hc
        push_neg at hc
        nlinarith
      refine Or.inr (Or.inr ⟨lt_of_not_ge hu, by exact_mod_cast hv', ?_⟩)
      have h1 : -(u : ℝ) ≤ v * Real.sqrt 2 := by linarith
      have h2 := pow_le_pow_left₀ (by linarith) h1 2
      have : (u : ℝ) ^ 2 ≤ 2 * (v : ℝ) ^ 2 := by nlinarith
      exact_mod_cast this

/-- **Exact comparison of a real element with a dyadic number.** -/
theorem le_dyadic_iff (u v p : ℤ) (e q : ℕ) :
    ((u : ℝ) + v * Real.sqrt 2) / 2 ^ e ≤ (p : ℝ) / 2 ^ q ↔
      NonnegSqrt2 (p * 2 ^ e - u * 2 ^ q) (-(v * 2 ^ q)) := by
  rw [nonnegSqrt2_iff]
  have he : (0 : ℝ) < 2 ^ e := by positivity
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  rw [div_le_div_iff₀ he hq]
  push_cast
  constructor <;> intro h <;> nlinarith

/-! ### Real elements -/

/-- **A real element of the ring is `(u + v√2)/2^e`**, with the coordinate bounds. -/
theorem InRE.re_eq {e w : ℕ} {z : ℂ} (hz : InRE e w z) (hr : z.im = 0) :
    ∃ u v : ℤ, |u| < 2 ^ w ∧ |v| < 2 ^ w ∧ z.re = ((u : ℝ) + v * Real.sqrt 2) / 2 ^ e := by
  obtain ⟨x, rfl, ⟨h1, h2, h3, h4⟩, rfl⟩ := hz
  have h2e : (2 : ℂ) ^ x.e = ((2 ^ x.e : ℝ) : ℂ) := by push_cast; rfl
  have hre : (RQ.val x).re = (num x.a x.b x.c x.d).re / 2 ^ x.e := by
    unfold RQ.val; rw [h2e, Complex.div_ofReal_re]
  have him : (RQ.val x).im = (num x.a x.b x.c x.d).im / 2 ^ x.e := by
    unfold RQ.val; rw [h2e, Complex.div_ofReal_im]
  rw [him, num_im] at hr
  have hpos : (0 : ℝ) < 2 ^ x.e := by positivity
  have hr' : (x.c : ℝ) + (x.b + x.d) * (Real.sqrt 2 / 2) = 0 := by
    rcases div_eq_zero_iff.1 hr with h | h
    · exact h
    · exact absurd h hpos.ne'
  obtain ⟨hc, hbd⟩ := int_add_sqrt_eq_zero (p := x.c) (q := x.b + x.d) (by push_cast; linarith)
  refine ⟨x.a, x.b, h1, h2, ?_⟩
  rw [hre, num_re]
  have hd : (x.d : ℝ) = -x.b := by
    have : x.d = -x.b := by omega
    exact_mod_cast this
  rw [hd]
  ring

/-! ### The test quantities -/

section Tests

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal sum of a matrix over the ring. -/
lemma trace_mem {e w : ℕ} {M : Matrix ι ι ℂ} (hM : MatRE e w M) :
    InRE e (w + Nat.clog 2 (Fintype.card ι)) (Matrix.trace M) :=
  InRE.sum_univ fun i => hM i i

/-- The trace of a Hermitian matrix is real. -/
lemma trace_im_eq_zero {M : Matrix ι ι ℂ} (hM : Mᴴ = M) : (Matrix.trace M).im = 0 := by
  rw [Matrix.trace, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply]
  have h := congrFun (congrFun hM i) i
  rw [Matrix.conjTranspose_apply] at h
  have := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at this
  linarith

/-- **Repeated squaring**: `M^{2^j}` has exponent `2^j E` and width `2^j (W + 2 + ⌈log₂ z⌉) − (2 +
⌈log₂ z⌉)`. -/
lemma pow_two_pow_mem {E W : ℕ} {M : Matrix ι ι ℂ} (hM : MatRE E W M) : ∀ j : ℕ,
    MatRE (2 ^ j * E)
      (2 ^ j * (W + 2 + Nat.clog 2 (Fintype.card ι)) - (2 + Nat.clog 2 (Fintype.card ι)))
      (M ^ 2 ^ j)
  | 0 => by
    simp only [pow_zero, one_mul, pow_one]
    convert hM using 1
    omega
  | j + 1 => by
    have ih := pow_two_pow_mem hM j
    have h := ih.mul ih
    have hM2 : M ^ 2 ^ (j + 1) = M ^ 2 ^ j * M ^ 2 ^ j := by rw [pow_succ, pow_mul, sq]
    rw [hM2]
    have h1 : W + 2 + Nat.clog 2 (Fintype.card ι) ≤
        2 ^ j * (W + 2 + Nat.clog 2 (Fintype.card ι)) :=
      Nat.le_mul_of_pos_left _ (pow_pos two_pos j)
    have e1 : 2 ^ (j + 1) * E = 2 ^ j * E + 2 ^ j * E := by ring
    have e2 : 2 ^ (j + 1) * (W + 2 + Nat.clog 2 (Fintype.card ι)) =
        2 * (2 ^ j * (W + 2 + Nat.clog 2 (Fintype.card ι))) := by ring
    rw [e1]
    refine h.mono ?_
    omega

/-- **The trace power of the compiler's tests is a real element of the ring**, with exponent
`2^{j+1} e` and width `2^j (2w + 2⌈log₂ z⌉ + 4) + ⌈log₂ z⌉`. -/
theorem tpow_exact {e w : ℕ} {Y : Matrix ι ι ℂ} (hY : MatRE e w Y) (j : ℕ) :
    ∃ u v : ℤ,
      |u| < 2 ^ (2 ^ j * (2 * w + 2 * Nat.clog 2 (Fintype.card ι) + 4) +
        Nat.clog 2 (Fintype.card ι)) ∧
      |v| < 2 ^ (2 ^ j * (2 * w + 2 * Nat.clog 2 (Fintype.card ι) + 4) +
        Nat.clog 2 (Fintype.card ι)) ∧
      tpow j Y = ((u : ℝ) + v * Real.sqrt 2) / 2 ^ (2 ^ j * (e + e)) := by
  have hG := hY.conjTranspose.mul hY
  have hP := pow_two_pow_mem hG j
  have hT := trace_mem hP
  have hT' := hT.mono (w' := 2 ^ j * (2 * w + 2 * Nat.clog 2 (Fintype.card ι) + 4) +
      Nat.clog 2 (Fintype.card ι)) (by
    have : 2 ^ j * (w + w + 2 + Nat.clog 2 (Fintype.card ι) + 2 + Nat.clog 2 (Fintype.card ι)) =
        2 ^ j * (2 * w + 2 * Nat.clog 2 (Fintype.card ι) + 4) := by ring
    omega)
  exact hT'.re_eq (trace_im_eq_zero (conjTranspose_gram_pow Y _))

/-- **The squared Frobenius norm is a real element of the ring**, with exponent `2e` and width
`2w + 2 + 2⌈log₂ z⌉`. -/
theorem fnormSq_exact {e w : ℕ} {Y : Matrix ι ι ℂ} (hY : MatRE e w Y) :
    ∃ u v : ℤ, |u| < 2 ^ (2 * w + 2 + 2 * Nat.clog 2 (Fintype.card ι)) ∧
      |v| < 2 ^ (2 * w + 2 + 2 * Nat.clog 2 (Fintype.card ι)) ∧
      fnorm Y ^ 2 = ((u : ℝ) + v * Real.sqrt 2) / 2 ^ (e + e) := by
  have hG := hY.conjTranspose.mul hY
  have hT := (trace_mem hG).mono (w' := 2 * w + 2 + 2 * Nat.clog 2 (Fintype.card ι)) (by omega)
  have hH : (Yᴴ * Y)ᴴ = Yᴴ * Y := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [fnorm_sq_trace]
  exact hT.re_eq (trace_im_eq_zero hH)

/-- **The trace-power test with a dyadic threshold is an exact comparison of integers.** -/
theorem tpow_le_dyadic_iff {e w : ℕ} {Y : Matrix ι ι ℂ} (hY : MatRE e w Y) (j : ℕ) :
    ∃ u v : ℤ,
      |u| < 2 ^ (2 ^ j * (2 * w + 2 * Nat.clog 2 (Fintype.card ι) + 4) +
        Nat.clog 2 (Fintype.card ι)) ∧
      |v| < 2 ^ (2 ^ j * (2 * w + 2 * Nat.clog 2 (Fintype.card ι) + 4) +
        Nat.clog 2 (Fintype.card ι)) ∧
      ∀ (p : ℤ) (q : ℕ), tpow j Y ≤ (p : ℝ) / 2 ^ q ↔
        NonnegSqrt2 (p * 2 ^ (2 ^ j * (e + e)) - u * 2 ^ q) (-(v * 2 ^ q)) := by
  obtain ⟨u, v, hu, hv, h⟩ := tpow_exact hY j
  exact ⟨u, v, hu, hv, fun p q => by rw [h]; exact le_dyadic_iff u v p _ q⟩

/-- **The Frobenius test with a dyadic threshold is an exact comparison of integers.** -/
theorem fnormSq_le_dyadic_iff {e w : ℕ} {Y : Matrix ι ι ℂ} (hY : MatRE e w Y) :
    ∃ u v : ℤ, |u| < 2 ^ (2 * w + 2 + 2 * Nat.clog 2 (Fintype.card ι)) ∧
      |v| < 2 ^ (2 * w + 2 + 2 * Nat.clog 2 (Fintype.card ι)) ∧
      ∀ (p : ℤ) (q : ℕ), fnorm Y ^ 2 ≤ (p : ℝ) / 2 ^ q ↔
        NonnegSqrt2 (p * 2 ^ (e + e) - u * 2 ^ q) (-(v * 2 ^ q)) := by
  obtain ⟨u, v, hu, hv, h⟩ := fnormSq_exact hY
  exact ⟨u, v, hu, hv, fun p q => by rw [h]; exact le_dyadic_iff u v p _ q⟩

end Tests

end Graded.Exact
