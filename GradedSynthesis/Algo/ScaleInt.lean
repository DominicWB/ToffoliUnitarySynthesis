import GradedSynthesis.Algo.Compile
import GradedSynthesis.Exec.Cnt
import GradedSynthesis.Algo.PsdSize
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The scale `c̃` by exact integer arithmetic (Theorem 2.2, Section 9)

The compiler of Theorem 2.2 (Section 9) starts from the dyadic scale
`c̃ = ⌊2s · 2^{p+17}⌋ / 2^{p+17}` (`Algo.ctil`) with `s = sin(π/6434)` (`Precision.sAmp`,
Eq. (259)). This file computes the numerator of `c̃` exactly, with integer arithmetic only, and
charges the computation in bit operations.

**The polynomial.** Put `y* = 2s = 2 sin(π/(2·3217))`. The recurrence `r₀ = 1`, `r₁ = y`,
`r_{j+2} = y r_{j+1} − r_j` (`rSeq`, the Chebyshev polynomials of the second kind at `y/2`)
satisfies `r_j(2 sin θ) cos θ = sin((j + 1)(π/2 − θ))` (`rSeq_sin`), hence
`r_{3216}(2 sin θ) = cos(3217 θ)/cos θ` because `3217 ≡ 1 (mod 4)` (`rSeq_3216`). For
`0 ≤ y ≤ 2^{−10}` the angle `θ = arcsin(y/2)` satisfies `0 ≤ θ ≤ πy/4` (Jordan's inequality),
so `3217 θ < π` and `cos θ > 0`: the sign of `r_{3216}(y)` decides the comparison with `y*`,
`r_{3216}(y) ≥ 0 ↔ y ≤ y*` (`rSeq_nonneg_iff`). Moreover `y* < π/3217 < 2^{−10}`
(`two_sAmp_lt`).

**Integers.** For `y = a/D` the numbers `z_j = D^j r_j(a/D)` satisfy `z₀ = 1`, `z₁ = a`,
`z_{j+2} = a z_{j+1} − D² z_j` (`zSeq`, `zSeq_cast`). The form
`z_{j+1}² − a z_{j+1} z_j + D² z_j² = D^{2(j+1)}` is invariant (`zSeq_inv`); it gives the size
bound `|z_j| ≤ (j + 1) D^j` for `|a| ≤ 2D` (`zSeq_abs_le`).

**Bisection.** Over the denominator `D = 2^{p+17}`, start from the numerators `lo = 0`,
`hi = 2^{p+7}` (the interval `[0, 2^{−10}]`) and halve `p + 7` times: `mid = (lo + hi)/2`, and
`lo := mid` if `z_{3216}(mid, D) ≥ 0`, else `hi := mid` (`ctilBisect`). The invariant
`lo ≤ y* D < hi`, `hi − lo = 2^n` ends with `lo = ⌊y* · 2^{p+17}⌋`: `ctilNum_eq`, and
`c̃ = ctilNum p / 2^{p+17}` (`ctilNum_div`).

**Cost.** `ctilC` runs the same computation in the counted monad `Exec.Cnt`: every product,
sum, difference, halving and comparison with `0` of integers `x, y` is charged
`Exec.cN |x| |y|`, and every loop step one more operation; it returns `ctilNum p`
(`ctilC_val`). All operands are bounded by `3217 · D^{3216} < 2^{3217 (p + 18)}`, so that the
total is at most `12868 (p + 18) cB(3217 (p + 18))` (`ctilC_cost_le_cB`), within the charge
`ctC p` of the compiler (`ctilC_cost`).
-/

namespace Graded

namespace Algo

open Precision

/-! ### The real recurrence -/

/-- The recurrence `r₀ = 1`, `r₁ = y`, `r_{j+2} = y r_{j+1} − r_j` (the Chebyshev polynomials of
the second kind at `y/2`). -/
noncomputable def rSeq (y : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => y
  | j + 2 => y * rSeq y (j + 1) - rSeq y j

/-- The recurrence step of `rSeq`. -/
theorem rSeq_add_two (y : ℝ) (j : ℕ) : rSeq y (j + 2) = y * rSeq y (j + 1) - rSeq y j := rfl

/-- **The sine form of the recurrence**: `r_j(2 sin θ) cos θ = sin((j + 1)(π/2 − θ))`. -/
theorem rSeq_sin (θ : ℝ) : ∀ j : ℕ,
    rSeq (2 * Real.sin θ) j * Real.cos θ = Real.sin ((j + 1) * (Real.pi / 2 - θ))
  | 0 => by simp [rSeq, Real.sin_pi_div_two_sub]
  | 1 => by
    have e : (((1 : ℕ) : ℝ) + 1) * (Real.pi / 2 - θ) = Real.pi - 2 * θ := by push_cast; ring
    rw [e, Real.sin_pi_sub, Real.sin_two_mul]
    simp only [rSeq]
  | j + 2 => by
    have h1 := rSeq_sin θ (j + 1)
    have h0 := rSeq_sin θ j
    set φ := Real.pi / 2 - θ with hφ
    have hc : Real.cos φ = Real.sin θ := Real.cos_pi_div_two_sub θ
    have e2 : (((j + 2 : ℕ) : ℝ) + 1) * φ = (((j + 1 : ℕ) : ℝ) + 1) * φ + φ := by
      push_cast; ring
    have e0 : (((j : ℕ) : ℝ) + 1) * φ = (((j + 1 : ℕ) : ℝ) + 1) * φ - φ := by
      push_cast; ring
    rw [rSeq_add_two, e2, Real.sin_add, hc]
    rw [e0, Real.sin_sub, hc] at h0
    linear_combination (2 * Real.sin θ) * h1 - h0

/-- **`r_{3216}(2 sin θ) = cos(3217 θ)/cos θ`**, since
`3217 (π/2 − θ) = π/2 − 3217 θ + 804 · 2π`. -/
theorem rSeq_3216 {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    rSeq (2 * Real.sin θ) 3216 = Real.cos (3217 * θ) / Real.cos θ := by
  have h := rSeq_sin θ 3216
  have e : (((3216 : ℕ) : ℝ) + 1) * (Real.pi / 2 - θ) =
      (Real.pi / 2 - 3217 * θ) + ((804 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [e, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two_sub] at h
  rw [eq_div_iff hc]
  exact h

/-- `s = sin(π/6434)`. -/
theorem sAmp_eq_sin : sAmp = Real.sin (Real.pi / 6434) := by
  unfold sAmp; norm_num

/-- **`y* = 2s < 2^{−10}`**: `2 sin(π/6434) < π/3217 < 2^{−10}`. -/
theorem two_sAmp_lt : 2 * sAmp < (2⁻¹ : ℝ) ^ 10 := by
  have h1 := Real.sin_lt (show 0 < Real.pi / 6434 by positivity)
  have h2 := Real.pi_lt_d4
  rw [sAmp_eq_sin]
  norm_num at h2 ⊢
  linarith

/-- **The sign test** (Section 9): for `0 ≤ y ≤ 2^{−10}`, `r_{3216}(y) ≥ 0` if and only if
`y ≤ y* = 2s`. -/
theorem rSeq_nonneg_iff {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ (2⁻¹ : ℝ) ^ 10) :
    0 ≤ rSeq y 3216 ↔ y ≤ 2 * sAmp := by
  have hpi := Real.pi_pos
  have h1' : y ≤ 1 / 1024 := by norm_num at h1; linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.arcsin (y / 2) := ⟨_, rfl⟩
  have hsin : Real.sin θ = y / 2 := by
    rw [hθ]; exact Real.sin_arcsin (by linarith) (by linarith)
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact Real.arcsin_nonneg.2 (by linarith)
  have hθ1 : θ ≤ Real.pi / 2 := by rw [hθ]; exact Real.arcsin_le_pi_div_two _
  have hJ := Real.mul_le_sin hθ0 hθ1
  rw [hsin] at hJ
  have hθ2 : θ ≤ Real.pi * y / 4 := by
    calc θ = (2 / Real.pi * θ) * (Real.pi / 2) := by field_simp
      _ ≤ (y / 2) * (Real.pi / 2) := by gcongr
      _ = Real.pi * y / 4 := by ring
  have hθ3 : θ ≤ Real.pi / 4096 := by
    have : Real.pi * y ≤ Real.pi * (1 / 1024) := by gcongr
    linarith
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hy : y = 2 * Real.sin θ := by rw [hsin]; ring
  have hr : rSeq y 3216 = Real.cos (3217 * θ) / Real.cos θ := by
    rw [hy]; exact rSeq_3216 hcos.ne'
  rw [hr, le_div_iff₀ hcos, zero_mul, sAmp_eq_sin]
  constructor
  · intro hc
    have h3 : 3217 * θ ≤ Real.pi / 2 := by
      by_contra hlt
      have := Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.1 hlt) (by linarith)
      linarith
    have h4 : Real.sin θ ≤ Real.sin (Real.pi / 6434) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    linarith
  · intro hy2
    have h4 : θ ≤ Real.pi / 6434 := by
      by_contra hlt
      have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hθ1 (not_le.1 hlt)
      linarith
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

/-! ### The integer recurrence -/

/-- The integer recurrence `z₀ = 1`, `z₁ = a`, `z_{j+2} = a z_{j+1} − D² z_j`: `z_j` is the
numerator `D^j r_j(a/D)` (`zSeq_cast`). -/
def zSeq (a D : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a
  | j + 2 => a * zSeq a D (j + 1) - D ^ 2 * zSeq a D j

/-- `z₀ = 1`. -/
theorem zSeq_zero (a D : ℤ) : zSeq a D 0 = 1 := rfl

/-- `z₁ = a`. -/
theorem zSeq_one (a D : ℤ) : zSeq a D 1 = a := rfl

/-- The recurrence step of `zSeq`. -/
theorem zSeq_add_two (a D : ℤ) (j : ℕ) :
    zSeq a D (j + 2) = a * zSeq a D (j + 1) - D ^ 2 * zSeq a D j := rfl

/-- **The integer recurrence computes the scaled real one**: `z_j = D^j r_j(a/D)`. -/
theorem zSeq_cast {a D : ℤ} (hD : D ≠ 0) : ∀ j : ℕ,
    (zSeq a D j : ℝ) = (D : ℝ) ^ j * rSeq ((a : ℝ) / D) j
  | 0 => by simp [zSeq, rSeq]
  | 1 => by
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    simp only [zSeq, rSeq, pow_one]
    field_simp
  | j + 2 => by
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    rw [zSeq_add_two, rSeq_add_two]
    push_cast
    rw [zSeq_cast hD (j + 1), zSeq_cast hD j]
    field_simp
    ring

/-- **The invariant form**: `z_{j+1}² − a z_{j+1} z_j + D² z_j² = (D^{j+1})²`. -/
theorem zSeq_inv (a D : ℤ) : ∀ j : ℕ,
    zSeq a D (j + 1) ^ 2 - a * zSeq a D (j + 1) * zSeq a D j + D ^ 2 * zSeq a D j ^ 2 =
      (D ^ (j + 1)) ^ 2
  | 0 => by simp only [zSeq]; ring
  | j + 1 => by
    have ih := zSeq_inv a D j
    rw [zSeq_add_two]
    linear_combination D ^ 2 * ih

/-- **The size bound** `|z_j| ≤ (j + 1) D^j` for `|a| ≤ 2D`: by the invariant form,
`|z_{j+1} ∓ D z_j| ≤ D^{j+1}` with the sign of `z_{j+1} z_j`. -/
theorem zSeq_abs_le {a D : ℤ} (hD : 0 ≤ D) (ha : |a| ≤ 2 * D) : ∀ j : ℕ,
    |zSeq a D j| ≤ (j + 1) * D ^ j
  | 0 => by simp [zSeq]
  | j + 1 => by
    have ih := zSeq_abs_le hD ha j
    have hinv := zSeq_inv a D j
    have hDj : 0 ≤ D ^ (j + 1) := pow_nonneg hD _
    set u := zSeq a D (j + 1)
    set v := zSeq a D j
    have ha' := abs_le.1 ha
    have hDv : |D * v| ≤ D * ((j + 1) * D ^ j) := by
      rw [abs_mul, abs_of_nonneg hD]; exact mul_le_mul_of_nonneg_left ih hD
    have e : (((j + 1 : ℕ) : ℤ) + 1) * D ^ (j + 1) = D ^ (j + 1) + D * ((j + 1) * D ^ j) := by
      push_cast; ring
    rw [e]
    rcases le_total 0 (u * v) with huv | huv
    · have hsq : (u - D * v) ^ 2 ≤ (D ^ (j + 1)) ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ 2 * D - a by linarith) huv]
      have h1 := abs_le_of_sq_le_sq hsq hDj
      calc |u| = |(u - D * v) + D * v| := by ring_nf
        _ ≤ |u - D * v| + |D * v| := abs_add_le _ _
        _ ≤ D ^ (j + 1) + D * ((j + 1) * D ^ j) := add_le_add h1 hDv
    · have hsq : (u + D * v) ^ 2 ≤ (D ^ (j + 1)) ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ 2 * D + a by linarith) (show 0 ≤ -(u * v) by linarith)]
      have h1 := abs_le_of_sq_le_sq hsq hDj
      calc |u| = |(u + D * v) + -(D * v)| := by ring_nf
        _ ≤ |u + D * v| + |-(D * v)| := abs_add_le _ _
        _ ≤ D ^ (j + 1) + D * ((j + 1) * D ^ j) := by rw [abs_neg]; exact add_le_add h1 hDv

/-! ### The bisection -/

/-- One step `(z_j, z_{j+1}) ↦ (z_{j+1}, z_{j+2})` of the integer recurrence, with `D2 = D²`. -/
def zStep (a D2 : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (x.2, a * x.2 - D2 * x.1)

/-- `n` steps of the integer recurrence. -/
def zIter (a D2 : ℤ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, x => x
  | n + 1, x => zIter a D2 n (zStep a D2 x)

/-- `z_{3216}`, by `3215` steps from `(z₀, z₁) = (1, a)`. -/
def zEnd (a D2 : ℤ) : ℤ := (zIter a D2 3215 (1, a)).2

/-- **The bisection** over the denominator `D` (with `D2 = D²`): `n` halvings of `[lo, hi]`,
keeping the right half when `z_{3216}(mid, D) ≥ 0`. -/
def ctilBisect (D2 : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    if 0 ≤ zEnd ((lo + hi) / 2) D2 then ctilBisect D2 n ((lo + hi) / 2) hi
    else ctilBisect D2 n lo ((lo + hi) / 2)

/-- **The numerator of the scale `c̃`** (Section 9): `p + 7` bisection steps over the
denominator `D = 2^{p+17}`, from the numerators `0` and `2^{p+7}`. -/
def ctilNum (p : ℕ) : ℕ :=
  (ctilBisect (2 ^ (p + 17) * 2 ^ (p + 17)) (p + 7) 0 (2 ^ (p + 7))).toNat

/-- One step maps `(z_j, z_{j+1})` to `(z_{j+1}, z_{j+2})`. -/
theorem zStep_zSeq (a D : ℤ) (j : ℕ) :
    zStep a (D * D) (zSeq a D j, zSeq a D (j + 1)) = (zSeq a D (j + 1), zSeq a D (j + 2)) := by
  rw [zStep, zSeq_add_two, sq]

/-- `n` steps map `(z_j, z_{j+1})` to `(z_{j+n}, z_{j+n+1})`. -/
theorem zIter_zSeq (a D : ℤ) : ∀ n j : ℕ,
    zIter a (D * D) n (zSeq a D j, zSeq a D (j + 1)) = (zSeq a D (j + n), zSeq a D (j + n + 1))
  | 0, j => rfl
  | n + 1, j => by
    rw [zIter, zStep_zSeq, zIter_zSeq a D n (j + 1), show j + 1 + n = j + (n + 1) by omega]

/-- `zEnd` computes `z_{3216}`. -/
theorem zEnd_eq (a D : ℤ) : zEnd a (D * D) = zSeq a D 3216 := by
  have h := zIter_zSeq a D 3215 0
  rw [zSeq_zero, zSeq_one] at h
  rw [zEnd, h]

/-- **The comparison** `mid ≤ y* · 2^{p+17}` by the sign of `z_{3216}(mid, 2^{p+17})`, for
`0 ≤ mid ≤ 2^{p+7}`. -/
theorem zEnd_nonneg_iff (p : ℕ) {m : ℤ} (hm0 : 0 ≤ m) (hm1 : m ≤ 2 ^ (p + 7)) :
    0 ≤ zEnd m (2 ^ (p + 17) * 2 ^ (p + 17)) ↔ (m : ℝ) ≤ 2 * sAmp * 2 ^ (p + 17) := by
  have hD0 : (0 : ℤ) < 2 ^ (p + 17) := by positivity
  have hDr : (0 : ℝ) < ((2 ^ (p + 17) : ℤ) : ℝ) := by exact_mod_cast hD0
  rw [zEnd_eq, ← Int.cast_nonneg_iff (R := ℝ), zSeq_cast hD0.ne' 3216,
    mul_nonneg_iff_of_pos_left (pow_pos hDr _)]
  have hy0 : 0 ≤ (m : ℝ) / ((2 ^ (p + 17) : ℤ) : ℝ) :=
    div_nonneg (by exact_mod_cast hm0) hDr.le
  have hy1 : (m : ℝ) / ((2 ^ (p + 17) : ℤ) : ℝ) ≤ (2⁻¹ : ℝ) ^ 10 := by
    rw [div_le_iff₀ hDr]
    have hm : (m : ℝ) ≤ 2 ^ (p + 7) := by exact_mod_cast hm1
    have e : (2⁻¹ : ℝ) ^ 10 * ((2 ^ (p + 17) : ℤ) : ℝ) = 2 ^ (p + 7) := by
      push_cast
      rw [show p + 17 = (p + 7) + 10 by ring, pow_add]
      norm_num
      ring
    linarith
  rw [rSeq_nonneg_iff hy0 hy1, div_le_iff₀ hDr]
  push_cast
  rfl

/-- **The bisection invariant**: if `0 ≤ lo`, `hi ≤ 2^{p+7}`, `hi = lo + 2^n` and
`lo ≤ y* · 2^{p+17} < hi`, then `n` steps return `⌊y* · 2^{p+17}⌋`. -/
theorem ctilBisect_eq (p : ℕ) : ∀ (n : ℕ) (lo hi : ℤ), 0 ≤ lo → hi ≤ 2 ^ (p + 7) →
    hi = lo + 2 ^ n → (lo : ℝ) ≤ 2 * sAmp * 2 ^ (p + 17) → 2 * sAmp * 2 ^ (p + 17) < (hi : ℝ) →
    ctilBisect (2 ^ (p + 17) * 2 ^ (p + 17)) n lo hi = ⌊2 * sAmp * 2 ^ (p + 17)⌋
  | 0, lo, hi, _, _, hh, hl, hu => by
    rw [ctilBisect, eq_comm, Int.floor_eq_iff]
    refine ⟨hl, ?_⟩
    rw [hh, pow_zero] at hu
    push_cast at hu
    exact hu
  | n + 1, lo, hi, h0, h1, hh, hl, hu => by
    have hP : (0 : ℤ) < 2 ^ n := by positivity
    have hh' : hi = lo + 2 ^ n * 2 := by rw [hh, pow_succ]
    have hmid : (lo + hi) / 2 = lo + 2 ^ n := by rw [hh']; omega
    rw [ctilBisect, hmid]
    split_ifs with hz
    · have hm := (zEnd_nonneg_iff p (by omega) (by omega)).1 hz
      exact ctilBisect_eq p n (lo + 2 ^ n) hi (by omega) h1 (by rw [hh']; ring) hm hu
    · have hm : 2 * sAmp * 2 ^ (p + 17) < ((lo + 2 ^ n : ℤ) : ℝ) := by
        rw [zEnd_nonneg_iff p (by omega) (by omega)] at hz
        exact not_le.1 hz
      exact ctilBisect_eq p n lo (lo + 2 ^ n) h0 (by omega) rfl hl hm

/-- The bisection returns `⌊y* · 2^{p+17}⌋` as an integer. -/
theorem ctilBisect_floor (p : ℕ) :
    ctilBisect (2 ^ (p + 17) * 2 ^ (p + 17)) (p + 7) 0 (2 ^ (p + 7)) =
      ⌊2 * sAmp * 2 ^ (p + 17)⌋ := by
  have hs := sAmp_pos
  refine ctilBisect_eq p (p + 7) 0 _ le_rfl le_rfl (by ring) (by push_cast; positivity) ?_
  have h := two_sAmp_lt
  have e : (2⁻¹ : ℝ) ^ 10 * 2 ^ (p + 17) = 2 ^ (p + 7) := by
    rw [show p + 17 = (p + 7) + 10 by ring, pow_add]
    norm_num
    ring
  push_cast
  calc 2 * sAmp * 2 ^ (p + 17) < (2⁻¹ : ℝ) ^ 10 * 2 ^ (p + 17) := by gcongr
    _ = 2 ^ (p + 7) := e

/-- **The numerator of `c̃` is computed exactly**: `ctilNum p = ⌊2s · 2^{p+17}⌋`. -/
theorem ctilNum_eq (p : ℕ) : ctilNum p = ⌊2 * sAmp * 2 ^ (p + 17)⌋₊ := by
  rw [ctilNum, ctilBisect_floor, Int.floor_toNat]

/-- The integer form: `ctilNum p = ⌊2s · 2^{p+17}⌋` in `ℤ`. -/
theorem ctilNum_int (p : ℕ) : (ctilNum p : ℤ) = ⌊2 * sAmp * 2 ^ (p + 17)⌋ := by
  rw [ctilNum_eq, Int.natCast_floor_eq_floor]
  have := sAmp_pos
  positivity

/-- **The scale of the compiler** (Theorem 2.2, Section 9): `c̃ = ctilNum p / 2^{p+17}`. -/
theorem ctilNum_div (p : ℕ) : (ctilNum p : ℝ) / 2 ^ (p + 17) = ctil p := by
  rw [ctil, ← ctilNum_int, Int.cast_natCast]

/-! ### Counted integer operations -/

/-- A counted product of integers. -/
def mulZ (x y : ℤ) : Exec.Cnt ℤ := ⟨x * y, Exec.cN x.natAbs y.natAbs⟩

/-- A counted sum of integers. -/
def addZ (x y : ℤ) : Exec.Cnt ℤ := ⟨x + y, Exec.cN x.natAbs y.natAbs⟩

/-- A counted difference of integers. -/
def subZ (x y : ℤ) : Exec.Cnt ℤ := ⟨x - y, Exec.cN x.natAbs y.natAbs⟩

/-- A counted halving (quotient by `2`). -/
def halfZ (x : ℤ) : Exec.Cnt ℤ := ⟨x / 2, Exec.cN x.natAbs 2⟩

/-- A counted comparison with `0`. -/
def nonnegZ (x : ℤ) : Exec.Cnt Bool := ⟨decide (0 ≤ x), Exec.cN x.natAbs 0⟩

@[simp] theorem mulZ_val (x y : ℤ) : (mulZ x y).val = x * y := rfl
@[simp] theorem mulZ_cost (x y : ℤ) : (mulZ x y).cost = Exec.cN x.natAbs y.natAbs := rfl
@[simp] theorem addZ_val (x y : ℤ) : (addZ x y).val = x + y := rfl
@[simp] theorem addZ_cost (x y : ℤ) : (addZ x y).cost = Exec.cN x.natAbs y.natAbs := rfl
@[simp] theorem subZ_val (x y : ℤ) : (subZ x y).val = x - y := rfl
@[simp] theorem subZ_cost (x y : ℤ) : (subZ x y).cost = Exec.cN x.natAbs y.natAbs := rfl
@[simp] theorem halfZ_val (x : ℤ) : (halfZ x).val = x / 2 := rfl
@[simp] theorem halfZ_cost (x : ℤ) : (halfZ x).cost = Exec.cN x.natAbs 2 := rfl
theorem nonnegZ_val (x : ℤ) : (nonnegZ x).val = decide (0 ≤ x) := rfl
@[simp] theorem nonnegZ_cost (x : ℤ) : (nonnegZ x).cost = Exec.cN x.natAbs 0 := rfl

/-- The counted comparison answers `0 ≤ x`. -/
theorem nonnegZ_val_eq_true {x : ℤ} : (nonnegZ x).val = true ↔ 0 ≤ x := by
  rw [nonnegZ_val, decide_eq_true_iff]

/-! ### The counted computation -/

/-- A counted step of the recurrence: two products and a difference. -/
def zStepC (a D2 : ℤ) (x : ℤ × ℤ) : Exec.Cnt (ℤ × ℤ) := do
  let u ← mulZ a x.2
  let v ← mulZ D2 x.1
  let w ← subZ u v
  pure (x.2, w)

/-- `n` counted steps of the recurrence (one more operation per step). -/
def zIterC (a D2 : ℤ) : ℕ → ℤ × ℤ → Exec.Cnt (ℤ × ℤ)
  | 0, x => pure x
  | n + 1, x => do
    Exec.tick 1
    let y ← zStepC a D2 x
    zIterC a D2 n y

/-- Counted `z_{3216}`. -/
def zEndC (a D2 : ℤ) : Exec.Cnt ℤ := do
  let x ← zIterC a D2 3215 (1, a)
  pure x.2

/-- The counted bisection: per step a sum, a halving, the evaluation of `z_{3216}` and a
comparison with `0`, and one more operation. -/
def ctilBisectC (D2 : ℤ) : ℕ → ℤ → ℤ → Exec.Cnt ℤ
  | 0, lo, _ => pure lo
  | n + 1, lo, hi => do
    Exec.tick 1
    let s ← addZ lo hi
    let mid ← halfZ s
    let z ← zEndC mid D2
    let b ← nonnegZ z
    if b then ctilBisectC D2 n mid hi else ctilBisectC D2 n lo mid

/-- The counted power `b^n` by `n` products (one more operation per step). -/
def powZC (b : ℤ) : ℕ → Exec.Cnt ℤ
  | 0 => pure 1
  | n + 1 => do
    Exec.tick 1
    let x ← powZC b n
    mulZ x b

/-- **The counted computation of the numerator of `c̃`** (Section 9): the powers
`D = 2^{p+17}`, `D²` and `2^{p+7}`, then the counted bisection. -/
def ctilC (p : ℕ) : Exec.Cnt ℕ := do
  let D ← powZC 2 (p + 17)
  let D2 ← mulZ D D
  let hi ← powZC 2 (p + 7)
  let lo ← ctilBisectC D2 (p + 7) 0 hi
  pure lo.toNat

/-- The counted step computes `zStep`. -/
theorem zStepC_val (a D2 : ℤ) (x : ℤ × ℤ) : (zStepC a D2 x).val = zStep a D2 x := rfl

/-- The cost of a counted step: three operations. -/
theorem zStepC_cost (a D2 : ℤ) (x : ℤ × ℤ) : (zStepC a D2 x).cost =
    Exec.cN a.natAbs x.2.natAbs + (Exec.cN D2.natAbs x.1.natAbs +
      Exec.cN (a * x.2).natAbs (D2 * x.1).natAbs) := by
  simp [zStepC]

/-- The counted iteration computes `zIter`. -/
theorem zIterC_val (a D2 : ℤ) : ∀ (n : ℕ) (x : ℤ × ℤ), (zIterC a D2 n x).val = zIter a D2 n x
  | 0, _ => rfl
  | n + 1, x => by
    simp only [zIterC, zIter, Exec.val_bind, zStepC_val, zIterC_val a D2 n]

/-- The counted evaluation computes `zEnd`. -/
theorem zEndC_val (a D2 : ℤ) : (zEndC a D2).val = zEnd a D2 := by
  rw [zEndC, Exec.val_bind, Exec.val_pure, zIterC_val, zEnd]

/-- The counted bisection computes `ctilBisect`. -/
theorem ctilBisectC_val (D2 : ℤ) : ∀ (n : ℕ) (lo hi : ℤ),
    (ctilBisectC D2 n lo hi).val = ctilBisect D2 n lo hi
  | 0, _, _ => rfl
  | n + 1, lo, hi => by
    rw [ctilBisectC, ctilBisect, Exec.val_bind, Exec.val_bind, Exec.val_bind, Exec.val_bind,
      Exec.val_bind, addZ_val, halfZ_val, zEndC_val]
    by_cases h : 0 ≤ zEnd ((lo + hi) / 2) D2
    · rw [if_pos (nonnegZ_val_eq_true.2 h), if_pos h, ctilBisectC_val D2 n]
    · rw [if_neg (fun hb => h (nonnegZ_val_eq_true.1 hb)), if_neg h, ctilBisectC_val D2 n]

/-- The counted power computes `b^n`. -/
theorem powZC_val (b : ℤ) : ∀ n : ℕ, (powZC b n).val = b ^ n
  | 0 => by rw [powZC, Exec.val_pure, pow_zero]
  | n + 1 => by
    simp only [powZC, Exec.val_bind, mulZ_val, powZC_val b n, pow_succ]

/-- **The counted computation returns the numerator of `c̃`.** -/
theorem ctilC_val (p : ℕ) : (ctilC p).val = ctilNum p := by
  rw [ctilC, Exec.val_bind, Exec.val_bind, Exec.val_bind, Exec.val_bind, Exec.val_pure,
    ctilBisectC_val, mulZ_val, powZC_val, powZC_val, ctilNum]

/-! ### The cost -/

/-- `c D^k ≤ 3217 D^{3216}` for `0 ≤ c ≤ 3217`, `k ≤ 3216` and `D ≥ 1`. -/
theorem pow_le_zBound {D c : ℤ} {k : ℕ} (hD : 1 ≤ D) (hc : c ≤ 3217) (hk : k ≤ 3216) :
    c * D ^ k ≤ 3217 * D ^ 3216 := by
  have h1 : D ^ k ≤ D ^ 3216 := pow_le_pow_right₀ hD hk
  have h3 : 0 ≤ D ^ k := pow_nonneg (by linarith) _
  calc c * D ^ k ≤ 3217 * D ^ k := mul_le_mul_of_nonneg_right hc h3
    _ ≤ 3217 * D ^ 3216 := mul_le_mul_of_nonneg_left h1 (by norm_num)

/-- All `z_i`, `i ≤ 3216`, are bounded by `3217 D^{3216}` for `0 ≤ a ≤ D`. -/
theorem zSeq_le_zBound {a D : ℤ} (hD : 1 ≤ D) (ha0 : 0 ≤ a) (ha : a ≤ D) {i : ℕ} (hi : i ≤ 3216) :
    |zSeq a D i| ≤ 3217 * D ^ 3216 :=
  (zSeq_abs_le (by linarith) (by rw [abs_of_nonneg ha0]; linarith) i).trans
    (pow_le_zBound hD (by omega) hi)

/-- The products of a step of the recurrence are bounded by `3217 D^{3216}`. -/
theorem mul_zSeq_le_zBound {a D : ℤ} (hD : 1 ≤ D) (ha0 : 0 ≤ a) (ha : a ≤ D) {i : ℕ}
    (hi : i + 2 ≤ 3216) :
    |a * zSeq a D (i + 1)| ≤ 3217 * D ^ 3216 ∧ |D * D * zSeq a D i| ≤ 3217 * D ^ 3216 := by
  have hD0 : 0 ≤ D := by linarith
  have ha2 : |a| ≤ 2 * D := by rw [abs_of_nonneg ha0]; linarith
  have h1 := zSeq_abs_le hD0 ha2 (i + 1)
  have h0 := zSeq_abs_le hD0 ha2 i
  constructor
  · rw [abs_mul, abs_of_nonneg ha0]
    calc a * |zSeq a D (i + 1)| ≤ D * ((((i + 1 : ℕ) : ℤ) + 1) * D ^ (i + 1)) :=
          mul_le_mul ha h1 (abs_nonneg _) hD0
      _ = ((i : ℤ) + 2) * D ^ (i + 2) := by push_cast; ring
      _ ≤ 3217 * D ^ 3216 := pow_le_zBound hD (by omega) hi
  · rw [abs_mul, abs_of_nonneg (mul_nonneg hD0 hD0)]
    calc D * D * |zSeq a D i| ≤ D * D * (((i : ℤ) + 1) * D ^ i) :=
          mul_le_mul_of_nonneg_left h0 (mul_nonneg hD0 hD0)
      _ = ((i : ℤ) + 1) * D ^ (i + 2) := by ring
      _ ≤ 3217 * D ^ 3216 := pow_le_zBound hD (by omega) hi

/-- `2D` and `D²` are below the bound `3217 D^{3216}`. -/
theorem le_zBound {D : ℤ} (hD : 1 ≤ D) : 2 * D ≤ 3217 * D ^ 3216 ∧ D * D ≤ 3217 * D ^ 3216 := by
  have h1 := pow_le_zBound hD (c := 2) (k := 1) (by norm_num) (by norm_num)
  have h2 := pow_le_zBound hD (c := 1) (k := 2) (by norm_num) (by norm_num)
  rw [pow_one] at h1
  rw [one_mul, sq] at h2
  exact ⟨h1, h2⟩

/-- One operation on integers of absolute value below `2^Z` costs at most `cB Z`. -/
theorem cN_natAbs_le_cB {x y : ℤ} {Z : ℕ} (hx : |x| < 2 ^ Z) (hy : |y| < 2 ^ Z) :
    Exec.cN x.natAbs y.natAbs ≤ Exec.cB Z := by
  have h : ∀ w : ℤ, |w| < 2 ^ Z → w.natAbs < 2 ^ Z := fun w hw => by
    have : ((w.natAbs : ℕ) : ℤ) < ((2 ^ Z : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact hw
    exact_mod_cast this
  exact Exec.cN_le_cB (h x hx) (h y hy)

/-- The same with a natural second operand. -/
theorem cN_natAbs_le_cB' {x : ℤ} {m Z : ℕ} (hx : |x| < 2 ^ Z) (hm : m < 2 ^ Z) :
    Exec.cN x.natAbs m ≤ Exec.cB Z := by
  have h := cN_natAbs_le_cB (y := (m : ℤ)) hx (by rw [Nat.abs_cast]; exact_mod_cast hm)
  rwa [Int.natAbs_natCast] at h

/-- **The cost of the counted recurrence**: `n` steps from `(z_j, z_{j+1})`, `j + n ≤ 3215`, cost
at most `n (1 + 3 cB Z)` when `3217 D^{3216} < 2^Z` and `0 ≤ a ≤ D`. -/
theorem zIterC_cost_le {a D : ℤ} {Z : ℕ} (hD : 1 ≤ D) (ha0 : 0 ≤ a) (ha : a ≤ D)
    (hM : 3217 * D ^ 3216 < 2 ^ Z) : ∀ n j : ℕ, j + n ≤ 3215 →
    (zIterC a (D * D) n (zSeq a D j, zSeq a D (j + 1))).cost ≤ n * (1 + 3 * Exec.cB Z)
  | 0, _, _ => by simp [zIterC]
  | n + 1, j, h => by
    have hb := mul_zSeq_le_zBound hD ha0 ha (i := j) (by omega)
    have hz0 := zSeq_le_zBound hD ha0 ha (i := j) (by omega)
    have hz1 := zSeq_le_zBound hD ha0 ha (i := j + 1) (by omega)
    have hDM := le_zBound hD
    have haM : |a| ≤ 3217 * D ^ 3216 := by rw [abs_of_nonneg ha0]; linarith
    have hDDM : |D * D| ≤ 3217 * D ^ 3216 := by
      rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]; exact hDM.2
    have c1 := cN_natAbs_le_cB (haM.trans_lt hM) (hz1.trans_lt hM)
    have c2 := cN_natAbs_le_cB (hDDM.trans_lt hM) (hz0.trans_lt hM)
    have c3 := cN_natAbs_le_cB (hb.1.trans_lt hM) (hb.2.trans_lt hM)
    have ih : (zIterC a (D * D) n (zSeq a D (j + 1), zSeq a D (j + 2))).cost ≤
        n * (1 + 3 * Exec.cB Z) := zIterC_cost_le hD ha0 ha hM n (j + 1) (by omega)
    rw [zIterC]
    simp only [Exec.cost_bind, Exec.cost_tick, zStepC_val, zStep_zSeq, zStepC_cost]
    linarith

/-- The counted `z_{3216}` costs at most `3215 (1 + 3 cB Z)`. -/
theorem zEndC_cost_le {a D : ℤ} {Z : ℕ} (hD : 1 ≤ D) (ha0 : 0 ≤ a) (ha : a ≤ D)
    (hM : 3217 * D ^ 3216 < 2 ^ Z) : (zEndC a (D * D)).cost ≤ 3215 * (1 + 3 * Exec.cB Z) := by
  have h := zIterC_cost_le hD ha0 ha hM 3215 0 (by norm_num)
  rw [zSeq_zero, zSeq_one] at h
  rw [zEndC, Exec.cost_bind, Exec.cost_pure, add_zero]
  exact h

/-- **The cost of the counted bisection**: at most `3216 (1 + 3 cB Z)` per step. -/
theorem ctilBisectC_cost_le {D : ℤ} {Z : ℕ} (hD : 1 ≤ D) (hM : 3217 * D ^ 3216 < 2 ^ Z) :
    ∀ (n : ℕ) (lo hi : ℤ), 0 ≤ lo → lo ≤ hi → hi ≤ D →
      (ctilBisectC (D * D) n lo hi).cost ≤ n * (3216 * (1 + 3 * Exec.cB Z))
  | 0, _, _, _, _, _ => by simp [ctilBisectC]
  | n + 1, lo, hi, h0, h1, h2 => by
    have hDM := le_zBound hD
    have hm0 : lo ≤ (lo + hi) / 2 := by omega
    have hm1 : (lo + hi) / 2 ≤ hi := by omega
    have hlo : |lo| < 2 ^ Z := by rw [abs_of_nonneg h0]; linarith
    have hhi : |hi| < 2 ^ Z := by rw [abs_of_nonneg (by linarith)]; linarith
    have hs : |lo + hi| < 2 ^ Z := by rw [abs_of_nonneg (by linarith)]; linarith
    have h2Z : (2 : ℕ) < 2 ^ Z := by
      have : ((2 : ℕ) : ℤ) < ((2 ^ Z : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have h0Z : (0 : ℕ) < 2 ^ Z := by positivity
    have hz : |zEnd ((lo + hi) / 2) (D * D)| < 2 ^ Z := by
      rw [zEnd_eq]; exact (zSeq_le_zBound hD (by omega) (by omega) le_rfl).trans_lt hM
    have c1 := cN_natAbs_le_cB hlo hhi
    have c2 := cN_natAbs_le_cB' hs h2Z
    have c3 := cN_natAbs_le_cB' hz h0Z
    have c4 := zEndC_cost_le hD (a := (lo + hi) / 2) (by omega) (by omega) hM
    have hrec : ∀ b : Bool, (if b = true then ctilBisectC (D * D) n ((lo + hi) / 2) hi
        else ctilBisectC (D * D) n lo ((lo + hi) / 2)).cost ≤
          n * (3216 * (1 + 3 * Exec.cB Z)) := by
      intro b
      cases b
      · rw [if_neg (by decide)]
        exact ctilBisectC_cost_le hD hM n _ _ h0 hm0 (by omega)
      · rw [if_pos rfl]
        exact ctilBisectC_cost_le hD hM n _ _ (by omega) hm1 h2
    have c5 := hrec (nonnegZ (zEnd ((lo + hi) / 2) (D * D))).val
    rw [ctilBisectC, Exec.cost_bind, Exec.cost_bind, Exec.cost_bind, Exec.cost_bind,
      Exec.cost_bind, Exec.cost_tick, addZ_cost, addZ_val, halfZ_cost, halfZ_val, nonnegZ_cost,
      zEndC_val]
    linarith

/-- The counted power `b^n`, `1 ≤ b`, `b^n ≤ D`, costs at most `n (1 + cB Z)`. -/
theorem powZC_cost_le {b D : ℤ} {Z : ℕ} (hb : 1 ≤ b) (hD : 1 ≤ D) (hbD : b ≤ D)
    (hM : 3217 * D ^ 3216 < 2 ^ Z) :
    ∀ n : ℕ, b ^ n ≤ D → (powZC b n).cost ≤ n * (1 + Exec.cB Z)
  | 0, _ => by simp [powZC]
  | n + 1, h => by
    have hDM := le_zBound hD
    have hn : b ^ n ≤ D := le_trans (pow_le_pow_right₀ hb (by omega)) h
    have ih := powZC_cost_le hb hD hbD hM n hn
    have hx : |b ^ n| < 2 ^ Z := by rw [abs_of_nonneg (pow_nonneg (by linarith) n)]; linarith
    have hbZ : |b| < 2 ^ Z := by rw [abs_of_nonneg (by linarith)]; linarith
    have c1 := cN_natAbs_le_cB hx hbZ
    rw [powZC]
    simp only [Exec.cost_bind, Exec.cost_tick, mulZ_cost, powZC_val]
    linarith

/-- The bound `3217 · (2^{p+17})^{3216} < 2^{3217 (p + 18)}` on all operands. -/
theorem zBound_lt (p : ℕ) : (3217 : ℤ) * ((2 : ℤ) ^ (p + 17)) ^ 3216 < 2 ^ (3217 * (p + 18)) := by
  rw [← pow_mul]
  obtain ⟨e, he⟩ : ∃ e, e = (p + 17) * 3216 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = 3217 * (p + 18) := ⟨_, rfl⟩
  rw [← he, ← hf]
  have h1 : (2 : ℤ) ^ (12 + e) ≤ 2 ^ f := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℤ) ^ (12 + e) = 4096 * 2 ^ e := by
    rw [pow_add, show (2 : ℤ) ^ 12 = 4096 by norm_num]
  have h3 : (0 : ℤ) < 2 ^ e := by positivity
  linarith

/-- **The cost of `c̃`**: at most `12868 (p + 18)` operations on integers below
`2^{3217 (p + 18)}`. -/
theorem ctilC_cost_le_cB (p : ℕ) :
    (ctilC p).cost ≤ 12868 * (p + 18) * Exec.cB (3217 * (p + 18)) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 3217 * (p + 18) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = 2 ^ (p + 17) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD]; exact one_le_pow₀ (by norm_num)
  have hM : 3217 * D ^ 3216 < 2 ^ Z := by rw [hD, hZ]; exact zBound_lt p
  have hDM := le_zBound hD1
  have hC : 1 ≤ Exec.cB Z := by
    unfold Exec.cB
    have : 1 ≤ (2 * Z + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hpC : p * 1 ≤ p * Exec.cB Z := Nat.mul_le_mul_left p hC
  have h2D : (2 : ℤ) ≤ D := by rw [hD]; exact le_self_pow₀ (by norm_num) (by omega)
  have hH : (2 : ℤ) ^ (p + 7) ≤ D := by rw [hD]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have c1 := powZC_cost_le (by norm_num) hD1 h2D hM (p + 17) hD.symm.le
  have c2 := powZC_cost_le (by norm_num) hD1 h2D hM (p + 7) hH
  have hDZ : |D| < 2 ^ Z := by rw [abs_of_nonneg (by linarith)]; linarith
  have c3 := cN_natAbs_le_cB hDZ hDZ
  have c4 := ctilBisectC_cost_le hD1 hM (p + 7) 0 (2 ^ (p + 7)) le_rfl (by positivity) hH
  rw [ctilC, Exec.cost_bind, Exec.cost_bind, Exec.cost_bind, Exec.cost_bind, Exec.cost_pure,
    add_zero, mulZ_cost, mulZ_val, powZC_val, powZC_val, ← hD, ← hZ]
  linarith

/-- **The cost of `c̃` is within the charge of the compiler** (Theorem 2.2, Section 9):
`(ctilC p).cost ≤ ctC p = (p + 18) · 3217 · cQ(3217 (p + 20))`. -/
theorem ctilC_cost (p : ℕ) : (ctilC p).cost ≤ ctC p := by
  refine (ctilC_cost_le_cB p).trans ?_
  have hA : 6434 * (p + 18) + 1 ≤ 2 * (3217 * (p + 20) + 1) := by omega
  have h4 : (6434 * (p + 18) + 1) ^ 2 ≤ (2 * (3217 * (p + 20) + 1)) ^ 2 :=
    Nat.pow_le_pow_left hA 2
  have h5 : (2 * (3217 * (p + 20) + 1)) ^ 2 ≤ (3217 * (p + 20) + 1) ^ 3 := by
    have h6 : 4 ≤ 3217 * (p + 20) + 1 := by omega
    calc (2 * (3217 * (p + 20) + 1)) ^ 2 = 4 * (3217 * (p + 20) + 1) ^ 2 := by ring
      _ ≤ (3217 * (p + 20) + 1) * (3217 * (p + 20) + 1) ^ 2 := Nat.mul_le_mul_right _ h6
      _ = (3217 * (p + 20) + 1) ^ 3 := by ring
  unfold ctC Psd.cQ Exec.cB
  calc 12868 * (p + 18) * (4 * (2 * (3217 * (p + 18)) + 1) ^ 2)
      = (p + 18) * 3217 * (16 * (6434 * (p + 18) + 1) ^ 2) := by ring
    _ ≤ (p + 18) * 3217 * (16 * (3217 * (p + 20) + 1) ^ 3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h4.trans h5))

/-! ### Regressions -/

example (y : ℝ) : rSeq y 2 = y ^ 2 - 1 := by simp [rSeq]; ring

example (a D : ℤ) : zSeq a D 2 = a ^ 2 - D ^ 2 := by simp [zSeq]; ring

example (a D : ℤ) : zSeq a D 3 = a ^ 3 - 2 * a * D ^ 2 := by simp [zSeq]; ring

example (a D : ℤ) : zSeq a D 4 = a ^ 4 - 3 * a ^ 2 * D ^ 2 + D ^ 4 := by simp [zSeq]; ring

example (a D : ℤ) : zIter a (D * D) 2 (1, a) = (zSeq a D 2, zSeq a D 3) :=
  zIter_zSeq a D 2 0

example : zSeq 1 1 6 = 1 := by decide

example : zIter 3 (2 * 2) 3 (1, 3) = (zSeq 3 2 3, zSeq 3 2 4) := by decide

/-- At `p = 0` the scale is `c̃ = 127/2^{17}`. -/
theorem ctilNum_zero : ctilNum 0 = 127 := by
  have hs := sAmp_pos
  have hlt := two_sAmp_lt
  have hpi := Real.pi_gt_d4
  have hsin := Real.sin_gt_sub_cube (show 0 < Real.pi / 6434 by positivity)
  rw [ctilNum_eq, Nat.floor_eq_iff (by positivity)]
  rw [sAmp_eq_sin] at hs hlt ⊢
  have hx : Real.pi / 6434 ≤ 1 / 1000 := by
    have := Real.pi_lt_d4; rw [div_le_iff₀ (by norm_num)]; norm_num at this ⊢; linarith
  have hx3 : (Real.pi / 6434) ^ 3 ≤ (1 / 1000) ^ 3 := by gcongr
  norm_num at hpi hlt ⊢
  constructor <;> nlinarith

end Algo

end Graded
