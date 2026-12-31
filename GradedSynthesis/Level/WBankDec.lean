import GradedSynthesis.Level.WBank

/-!
# Deciding the hypotheses of Lemma 6.2 by integer tests

The public data of a packed call uses the bank of Lemma 6.2 when `SharpHyp g h` holds and the
elementary bank otherwise. The test is an integer computation with the fixed integer constant
`K₀ = ⌈max(Q₀, 0)²⌉` (`sharpK`):

* `sharpHyp_iff`: `SharpHyp g h ↔ 0 < h ∧ K₀ ≤ 2^g h ∧ 2^g h · h^{1000} ≤ 2^{1000 g}`; the second
  condition is `Q₀ ≤ √(2^g h)` and the third is `θ ln (2^g h) ≤ ln (2^g / h)` for `θ = 1/1000`,
  raised to the power `1000`.

Together with the deterministic search `BankD.searchBank` and the explicit routers
(`BankD.binRouter`, `BankD.modRouter`), the public data `levData g h` is computed from `g` and
`h` by integer arithmetic and the constants `sc.q` and `K₀`.
-/

namespace Graded.Level.Pub

/-- The integer threshold `⌈max(Q₀, 0)²⌉` of Lemma 6.2. -/
noncomputable def sharpK : ℕ := ⌈max sc.Q₀ 0 ^ 2⌉₊

/-- `Q₀ ≤ √x ↔ K₀ ≤ x` for natural `x`. -/
lemma Q₀_le_sqrt_iff (x : ℕ) : sc.Q₀ ≤ Real.sqrt x ↔ sharpK ≤ x := by
  unfold sharpK
  rcases le_or_gt sc.Q₀ 0 with h0 | h0
  · rw [max_eq_right h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.ceil_zero, zero_le,
      iff_true]
    exact h0.trans (Real.sqrt_nonneg _)
  · rw [max_eq_left h0.le, Real.le_sqrt h0.le (by positivity), Nat.ceil_le]

/-- The `θ`-condition for `θ = 1/1000` as an integer inequality. -/
lemma theta_iff (g h : ℕ) (hh : 0 < h) :
    θp * Real.log ((2 : ℝ) ^ g * h) ≤ Real.log ((2 : ℝ) ^ g / h) ↔
      2 ^ g * h * h ^ 1000 ≤ 2 ^ (1000 * g) := by
  have hG : (0 : ℝ) < 2 ^ g := by positivity
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have e1 : θp * Real.log ((2 : ℝ) ^ g * h) ≤ Real.log ((2 : ℝ) ^ g / h) ↔
      Real.log ((2 : ℝ) ^ g * h) ≤ Real.log (((2 : ℝ) ^ g / h) ^ 1000) := by
    rw [Real.log_pow]
    unfold θp
    constructor <;> intro h1 <;> push_cast at h1 ⊢ <;> linarith
  rw [e1, Real.log_le_log_iff (by positivity) (by positivity), div_pow,
    le_div_iff₀ (by positivity)]
  rw [← pow_mul, mul_comm g 1000]
  constructor
  · intro h1; exact_mod_cast (show ((2 ^ g * h * h ^ 1000 : ℕ) : ℝ) ≤ ((2 ^ (1000 * g) : ℕ) : ℝ) by
      push_cast; linarith)
  · intro h1
    have : ((2 ^ g * h * h ^ 1000 : ℕ) : ℝ) ≤ ((2 ^ (1000 * g) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith

/-- **The hypotheses of Lemma 6.2 are integer tests.** -/
theorem sharpHyp_iff (g h : ℕ) :
    SharpHyp g h ↔ 0 < h ∧ sharpK ≤ 2 ^ g * h ∧ 2 ^ g * h * h ^ 1000 ≤ 2 ^ (1000 * g) := by
  unfold SharpHyp
  constructor
  · rintro ⟨hh, hQ, hθ⟩
    refine ⟨hh, ?_, (theta_iff g h hh).1 hθ⟩
    rw [← Q₀_le_sqrt_iff]
    push_cast
    exact hQ
  · rintro ⟨hh, hK, hθ⟩
    refine ⟨hh, ?_, (theta_iff g h hh).2 hθ⟩
    have := (Q₀_le_sqrt_iff (2 ^ g * h)).2 hK
    push_cast at this
    exact this

end Graded.Level.Pub
