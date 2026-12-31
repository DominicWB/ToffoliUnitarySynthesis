import GradedSynthesis.Haar.Net
import GradedSynthesis.Sec4.Discharge

/-!
# Rounding the input of Theorem 2.2

As explained after Theorem 2.2, rounding each real and imaginary part of `U` to within
`ρ/(2N)` suffices to meet the input condition `‖M − U‖ ≤ ρ` in Eq. (9), where `M` denotes
the dyadic input matrix.
`norm_sub_le_of_coords` proves the norm implication behind that remark: for `ρ ≥ 0`, if every real
and imaginary part of `M − U` is at most `ρ/(2N)` in absolute value, then `‖M − U‖ ≤ ρ` in operator
norm (each entry has modulus at most `ρ/N`, the Frobenius norm is at most `N · ρ/N = ρ`, and the
operator norm is at most the Frobenius norm). `exists_dyadic_input` proves the dyadic form of the
remark: for `U` with entries of modulus at most `1` (every unitary `U`) and `ρ > 0`, rounding to the
grid `2⁻ᵇ` with `b = ⌈log₂ N⌉ + ⌈log₂ ⌈1/ρ⌉⌉` gives an `M` whose real coordinates are `k/2ᵇ` with
integers `|k| ≤ 2ᵇ`, each within `ρ/(2N)` of those of `U`, and `‖M − U‖ ≤ ρ`.

This file treats only the rounding step. For the approximate input, the compiler stages and
the emitted description, see `Compile/Input.lean`, `Compile/Theorem.lean` and
`Compile/PublicRun.lean`. The proof of `Graded.Count.graded_uniform` is independent of
the input-rounding result.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Exact

/-- **The rounding remark after Theorem 2.2.** For `N`-by-`N` complex `M`, `U` and `ρ ≥ 0`: if every
real coordinate of `M − U` (real and imaginary part of every entry) is at most `ρ/(2N)` in absolute
value, then `‖M − U‖ ≤ ρ` in operator norm. -/
theorem norm_sub_le_of_coords {N : ℕ} (M U : Matrix (Fin N) (Fin N) ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hre : ∀ i j, |(M i j).re - (U i j).re| ≤ ρ / (2 * N))
    (him : ∀ i j, |(M i j).im - (U i j).im| ≤ ρ / (2 * N)) : ‖M - U‖ ≤ ρ := by
  have hent : ∀ i j, ‖(M - U) i j‖ ≤ ρ / N := fun i j => by
    have h1 := Complex.norm_le_abs_re_add_abs_im ((M - U) i j)
    rw [Matrix.sub_apply, Complex.sub_re, Complex.sub_im] at h1
    have h2 : ρ / (2 * N) + ρ / (2 * N) = ρ / N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · simp [h]
      · field_simp; ring
    rw [Matrix.sub_apply]
    linarith [hre i j, him i j]
  have hF := Sec4.Sched.fnorm_le_of_entries (M - U) (div_nonneg hρ (Nat.cast_nonneg N)) hent
  rw [Fintype.card_fin] at hF
  have hN : (N : ℝ) * (ρ / N) ≤ ρ := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h, hρ]
    · rw [mul_div_cancel₀ ρ (by positivity)]
  exact (Net.norm_le_fnorm (M - U)).trans (hF.trans hN)

/-- Rounding `x` with `|x| ≤ 1` to the nearest multiple of `2⁻ᵇ`. -/
private theorem round_dyadic (x : ℝ) (hx : |x| ≤ 1) (b : ℕ) :
    |round (x * 2 ^ b)| ≤ (2 : ℤ) ^ b ∧
      |((round (x * 2 ^ b) : ℤ) : ℝ) / 2 ^ b - x| ≤ 1 / (2 * 2 ^ b) := by
  have hb : (0 : ℝ) < 2 ^ b := by positivity
  have h := abs_sub_round (x * 2 ^ b)
  refine ⟨?_, ?_⟩
  · have h2 : |x * 2 ^ b| ≤ 2 ^ b := by
      rw [abs_mul, abs_of_pos hb]; nlinarith [abs_nonneg x]
    have h3 : |((round (x * 2 ^ b) : ℤ) : ℝ)| < (2 : ℝ) ^ b + 1 := by
      have := abs_sub_abs_le_abs_sub ((round (x * 2 ^ b) : ℤ) : ℝ) (x * 2 ^ b)
      rw [abs_sub_comm] at h
      linarith
    have h4 : |round (x * 2 ^ b)| < (2 : ℤ) ^ b + 1 := by exact_mod_cast h3
    omega
  · have he : ((round (x * 2 ^ b) : ℤ) : ℝ) / 2 ^ b - x
        = -((x * 2 ^ b - (round (x * 2 ^ b) : ℤ)) / 2 ^ b) := by
      field_simp; ring
    rw [he, abs_neg, abs_div, abs_of_pos hb, div_le_div_iff₀ hb (by positivity)]
    nlinarith

/-- For `N ≥ 1` and `ρ > 0`, the grid `2⁻ᵇ` with `b = ⌈log₂ N⌉ + ⌈log₂ ⌈1/ρ⌉⌉` is fine enough:
`1/(2 · 2ᵇ) ≤ ρ/(2N)`. -/
private theorem dyadic_grid_le {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ) :
    1 / (2 * 2 ^ (Nat.clog 2 N + Nat.clog 2 ⌈ρ⁻¹⌉₊)) ≤ ρ / (2 * N) := by
  have h1 : (N : ℝ) ≤ 2 ^ Nat.clog 2 N := by exact_mod_cast Nat.le_pow_clog one_lt_two N
  have h2 : ((⌈ρ⁻¹⌉₊ : ℕ) : ℝ) ≤ 2 ^ Nat.clog 2 ⌈ρ⁻¹⌉₊ := by
    exact_mod_cast Nat.le_pow_clog one_lt_two _
  have h3 : 1 ≤ ρ * (⌈ρ⁻¹⌉₊ : ℝ) := by
    have := Nat.le_ceil ρ⁻¹
    calc (1 : ℝ) = ρ * ρ⁻¹ := (mul_inv_cancel₀ hρ.ne').symm
      _ ≤ ρ * (⌈ρ⁻¹⌉₊ : ℝ) := mul_le_mul_of_nonneg_left this hρ.le
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (N : ℝ) ≤ ρ * 2 ^ (Nat.clog 2 N + Nat.clog 2 ⌈ρ⁻¹⌉₊) := by
    rw [pow_add]
    calc (N : ℝ) ≤ 2 ^ Nat.clog 2 N * (ρ * (⌈ρ⁻¹⌉₊ : ℝ)) := by
          nlinarith [(by positivity : (0 : ℝ) < 2 ^ Nat.clog 2 N)]
      _ ≤ 2 ^ Nat.clog 2 N * (ρ * 2 ^ Nat.clog 2 ⌈ρ⁻¹⌉₊) := by
          gcongr
      _ = ρ * (2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 ⌈ρ⁻¹⌉₊) := by ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **The dyadic input of Theorem 2.2.** For `N`-by-`N` complex `U` whose entries have modulus at
most `1` (every unitary `U`) and `ρ > 0`, put `b = ⌈log₂ N⌉ + ⌈log₂ ⌈1/ρ⌉⌉` (`Nat.clog`). Rounding
each real coordinate of `U` to the nearest multiple of `2⁻ᵇ` gives an `M` whose real and imaginary
parts are `k/2ᵇ` with integers `|k| ≤ 2ᵇ`, each within `ρ/(2N)` of that of `U`, so that
`‖M − U‖ ≤ ρ` in operator norm. -/
theorem exists_dyadic_input {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (hU : ∀ i j, ‖U i j‖ ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M : Matrix (Fin N) (Fin N) ℂ,
      (∀ i j, ∃ k l : ℤ,
        |k| ≤ 2 ^ (Nat.clog 2 N + Nat.clog 2 ⌈ρ⁻¹⌉₊) ∧
        |l| ≤ 2 ^ (Nat.clog 2 N + Nat.clog 2 ⌈ρ⁻¹⌉₊) ∧
        (M i j).re = k / 2 ^ (Nat.clog 2 N + Nat.clog 2 ⌈ρ⁻¹⌉₊) ∧
        (M i j).im = l / 2 ^ (Nat.clog 2 N + Nat.clog 2 ⌈ρ⁻¹⌉₊)) ∧
      (∀ i j, |(M i j).re - (U i j).re| ≤ ρ / (2 * N) ∧
        |(M i j).im - (U i j).im| ≤ ρ / (2 * N)) ∧
      ‖M - U‖ ≤ ρ := by
  set b := Nat.clog 2 N + Nat.clog 2 ⌈ρ⁻¹⌉₊ with hb
  let M : Matrix (Fin N) (Fin N) ℂ := fun i j =>
    ⟨((round ((U i j).re * 2 ^ b) : ℤ) : ℝ) / 2 ^ b, ((round ((U i j).im * 2 ^ b) : ℤ) : ℝ) / 2 ^ b⟩
  have hre1 : ∀ i j, |(U i j).re| ≤ 1 := fun i j => (Complex.abs_re_le_norm _).trans (hU i j)
  have him1 : ∀ i j, |(U i j).im| ≤ 1 := fun i j => (Complex.abs_im_le_norm _).trans (hU i j)
  have hcoord : ∀ i j, |(M i j).re - (U i j).re| ≤ ρ / (2 * N) ∧
      |(M i j).im - (U i j).im| ≤ ρ / (2 * N) := fun i j => by
    have hN : 0 < N := Fin.pos i
    exact ⟨(round_dyadic _ (hre1 i j) b).2.trans (dyadic_grid_le hN hρ),
      (round_dyadic _ (him1 i j) b).2.trans (dyadic_grid_le hN hρ)⟩
  refine ⟨M, fun i j => ⟨_, _, (round_dyadic _ (hre1 i j) b).1, (round_dyadic _ (him1 i j) b).1,
    rfl, rfl⟩, hcoord, ?_⟩
  exact norm_sub_le_of_coords M U hρ.le (fun i j => (hcoord i j).1) (fun i j => (hcoord i j).2)

end Graded.Exact
