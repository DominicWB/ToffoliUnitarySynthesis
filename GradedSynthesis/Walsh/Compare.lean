import GradedSynthesis.Walsh.Span
import GradedSynthesis.Walsh.Seed

/-!
# The comparison (A6) with the pairing projection

* `prodW_sub_one_le`: `η = ∏_{a<t} (1 + 2a/√z) - 1 ≤ 2 t²/√z` when `t²/√z ≤ 1/2`.
* `two_eta_le`: if `(4t²)^8 ≤ z` then `2η ≤ z^{-3/8}`, so `(2η)^{8t} ≤ z^{-3t}`.
* `EM_walshWord_split`: **for the word (A4) and `v = u + w` with `u` in the span of the pairing
  indicators and `w` orthogonal to it, `𝔼 V^{⊗2t} v = u + r` with `‖r‖ ≤ (2η)^{8t} ‖w‖`**, and
  `‖r‖ ≤ z^{-3t} ‖w‖` when `(4t²)^8 ≤ z` (`EM_walshWord_split_le`). So `𝔼 V^{⊗2t}` is within
  `z^{-3t}` of the orthogonal projection onto the pairing span in operator norm. The manuscript
  states (A6) against the Haar orthogonal average `𝔼 O^{⊗2t}`, which is this projection by
  Brauer's description of the orthogonal invariants; that identification is not formalised.

The comparison with the actual Haar moment that the proof of Lemma 5.2 needs is proved directly in
`Walsh/Haar.lean` (`Walsh.walsh_haar_A2_norm`), without the general classification of the
invariants.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

lemma sum_range_two_mul_le (t : ℕ) : ∑ a ∈ Finset.range t, 2 * (a : ℝ) ≤ (t : ℝ) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

/-- `η ≤ 2t²/√z` when `t²/√z ≤ 1/2`. -/
lemma prodW_sub_one_le {z : ℝ} (hz : 0 < z) (t : ℕ)
    (ht : (t : ℝ) ^ 2 / Real.sqrt z ≤ 1 / 2) :
    prodW z t - 1 ≤ 2 * ((t : ℝ) ^ 2 / Real.sqrt z) := by
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  set s : ℝ := ∑ a ∈ Finset.range t, 2 * (a : ℝ) / Real.sqrt z with hsdef
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun a _ => by positivity
  have hst : s ≤ (t : ℝ) ^ 2 / Real.sqrt z := by
    rw [hsdef, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (sum_range_two_mul_le t) hsz.le
  have h1 : prodW z t ≤ Real.exp s := by
    rw [prodW, hsdef, Real.exp_sum]
    refine Finset.prod_le_prod (fun a _ => by positivity) (fun a _ => ?_)
    have := Real.add_one_le_exp (2 * (a : ℝ) / Real.sqrt z)
    linarith
  have hs1 : s < 1 := by linarith
  have h2 : Real.exp s ≤ 1 / (1 - s) := Real.exp_bound_div_one_sub_of_interval hs0 hs1
  have h3 : 1 / (1 - s) ≤ 1 + 2 * s := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- If `(4t²)^8 ≤ z` then `2η ≤ z^{-3/8}`. -/
theorem two_eta_le {q t : ℕ} (h : (4 * (t : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q) :
    2 * (prodW (2 ^ q) t - 1) ≤ ((2 : ℝ) ^ q) ^ (-(3 : ℝ) / 8) := by
  set z : ℝ := (2 : ℝ) ^ q with hzdef
  have hz1 : 1 ≤ z := one_le_pow₀ (by norm_num)
  have hz : 0 < z := by linarith
  set A : ℝ := 4 * (t : ℝ) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  -- `A ≤ z^{1/8}`
  have hz8 : (z ^ ((1 : ℝ) / 8)) ^ 8 = z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    norm_num
  have hAz : A ≤ z ^ ((1 : ℝ) / 8) := by
    by_contra hc
    push Not at hc
    have : (z ^ ((1 : ℝ) / 8)) ^ 8 < A ^ 8 :=
      pow_lt_pow_left₀ hc (Real.rpow_nonneg hz.le _) (by norm_num)
    rw [hz8] at this
    linarith
  have hsq : Real.sqrt z = z ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow z
  have hz18 : z ^ ((1 : ℝ) / 8) ≤ z ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  -- `t²/√z ≤ 1/4`
  have ht : (t : ℝ) ^ 2 / Real.sqrt z ≤ 1 / 2 := by
    rw [div_le_iff₀ hsz]
    nlinarith
  have h1 := prodW_sub_one_le hz t ht
  have h2 : 2 * (2 * ((t : ℝ) ^ 2 / Real.sqrt z)) = A / Real.sqrt z := by rw [hA]; ring
  have h3 : A / Real.sqrt z ≤ z ^ ((1 : ℝ) / 8) / z ^ ((1 : ℝ) / 2) := by
    rw [hsq]
    exact div_le_div_of_nonneg_right hAz (Real.rpow_nonneg hz.le _)
  have h4 : z ^ ((1 : ℝ) / 8) / z ^ ((1 : ℝ) / 2) = z ^ (-(3 : ℝ) / 8) := by
    rw [← Real.rpow_sub hz]
    norm_num
  linarith

/-- `(2η)^{8t} ≤ z^{-3t}` if `(4t²)^8 ≤ z`. -/
theorem two_eta_pow_le {q t : ℕ} (h : (4 * (t : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q) :
    (2 * (prodW (2 ^ q) t - 1)) ^ (8 * t) ≤ (((2 : ℝ) ^ q) ^ t)⁻¹ ^ 3 := by
  have hη0 : 0 ≤ 2 * (prodW (2 ^ q) t - 1) := by
    have : 1 ≤ prodW (2 ^ q) t := Finset.one_le_prod fun a _ => by
      have : 0 ≤ 2 * (a : ℝ) / Real.sqrt (2 ^ q) := by positivity
      linarith
    linarith
  have hz : (0 : ℝ) < 2 ^ q := by positivity
  refine (pow_le_pow_left₀ hη0 (two_eta_le h) _).trans (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le, ← Real.rpow_natCast ((2 : ℝ) ^ q) t, inv_pow,
    ← Real.rpow_natCast _ 3, ← Real.rpow_neg (Real.rpow_nonneg hz.le _), ← Real.rpow_mul hz.le]
  push_cast
  ring_nf

/-- **(A6) with the pairing projection.** For the word (A4) of order `2t` and `v = u + w`, with
`u` a combination of pairing indicators and `w` orthogonal to all of them,
`𝔼 V^{⊗2t} v = u + r` with `‖r‖² ≤ (2η)^{16t} ‖w‖²`. -/
theorem EM_walshWord_split {q t : ℕ} (hq : q ≠ 0) (ht : 0 < t)
    (cf : Pairing (Fin (2 * t)) → ℂ) (w : (Fin (2 * t) → Bits (Fin q)) → ℂ)
    (hw : ∀ π : Pairing (Fin (2 * t)), ∑ j ∈ Eset π.1, w j = 0) :
    ∃ r : (Fin (2 * t) → Bits (Fin q)) → ℂ,
      (bitsLaw (seedLen (8 * t) (2 * t) q)).EM
          (fun ω => tensPow (2 * t) (walshWord q hq t ω)) *ᵥ ((∑ π, cf π • ind π) + w) =
        (∑ π, cf π • ind π) + r ∧
      nsq r ≤ ((2 * (prodW (2 ^ q) t - 1)) ^ (8 * t)) ^ 2 * nsq w := by
  obtain ⟨r, h1, -, h3⟩ := Kpow_split (q := q) (t := t) (8 * t) cf w hw
  refine ⟨r, ?_, ?_⟩
  · rw [EM_tensPow_walshWord hq ht]
    exact h1
  · rw [← pow_mul, mul_comm (8 * t) 2, pow_mul]
    exact h3

/-- **(A6) with the pairing projection, numerically**: if `(4t²)^8 ≤ z` then
`‖r‖² ≤ z^{-6t} ‖w‖²`, that is `‖r‖ ≤ z^{-3t} ‖w‖`. -/
theorem EM_walshWord_split_le {q t : ℕ} (hq : q ≠ 0) (ht : 0 < t)
    (hz : (4 * (t : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q)
    (cf : Pairing (Fin (2 * t)) → ℂ) (w : (Fin (2 * t) → Bits (Fin q)) → ℂ)
    (hw : ∀ π : Pairing (Fin (2 * t)), ∑ j ∈ Eset π.1, w j = 0) :
    ∃ r : (Fin (2 * t) → Bits (Fin q)) → ℂ,
      (bitsLaw (seedLen (8 * t) (2 * t) q)).EM
          (fun ω => tensPow (2 * t) (walshWord q hq t ω)) *ᵥ ((∑ π, cf π • ind π) + w) =
        (∑ π, cf π • ind π) + r ∧
      nsq r ≤ ((((2 : ℝ) ^ q) ^ t)⁻¹ ^ 3) ^ 2 * nsq w := by
  obtain ⟨r, h1, h2⟩ := EM_walshWord_split hq ht cf w hw
  refine ⟨r, h1, h2.trans ?_⟩
  have hη0 : 0 ≤ 2 * (prodW (2 ^ q) t - 1) := by
    have : 1 ≤ prodW (2 ^ q) t := Finset.one_le_prod fun a _ => by
      have : 0 ≤ 2 * (a : ℝ) / Real.sqrt (2 ^ q) := by positivity
      linarith
    linarith
  have hw0 : 0 ≤ nsq w := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have := two_eta_pow_le (q := q) (t := t) hz
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg hη0 _) this 2) hw0

end Walsh

end Graded
