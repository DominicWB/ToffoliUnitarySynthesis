import GradedSynthesis.Lower.GateEll

/-!
# The gate-count lower bound of Section 10

`gateLower`: if elementary adaptive circuits approximate every unitary of dimension `N` to
diamond error `ε ≤ 1/2` with at most `G_b` elementary operations (counting preparations), then
`G_b ≥ c (N² ℓ / log₂ (2 + N ℓ) + ℓ)` with `c = 2^{−18}/44`, whenever `N² ℓ ≥ 2^{100}`. This is the
second conjunct of `LowerStatement`.

The main term is `gate_main` (counting descriptions of records). The additive term: for
`ℓ ≥ 12` some record has at least `ℓ − 6 ≥ ℓ/2` operations (`gate_ell`); for `ℓ < 12` the
dimension is huge and the main term already exceeds `ℓ` (`log₂ (2 + N ℓ) ≤ N²`).
-/

open Matrix

namespace Graded

namespace Lower

/-- The main term dominates `ℓ` when `ℓ < 12`. -/
lemma ell_le_main {N : ℕ} {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ) (hℓ12 : ℓ < 12)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ℓ) :
    ℓ ≤ (N : ℝ) ^ 2 * ℓ / Real.logb 2 (2 + N * ℓ) := by
  have hN2 : (2 : ℝ) ^ 96 ≤ (N : ℝ) ^ 2 := by nlinarith
  have hN : (2 : ℝ) ^ 48 ≤ N := by
    have : ((2 : ℝ) ^ 48) ^ 2 ≤ (N : ℝ) ^ 2 := by
      calc ((2 : ℝ) ^ 48) ^ 2 = 2 ^ 96 := by norm_num
        _ ≤ _ := hN2
    exact (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg N) two_ne_zero).1 this
  have hΛ1 : 1 ≤ Real.logb 2 (2 + N * ℓ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hΛ : Real.logb 2 (2 + N * ℓ) ≤ N ^ 2 := by
    refine (logb_two_le_three_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) N])).trans ?_
    have hs : Real.sqrt (2 + N * ℓ) ≤ N := by
      have h14 : (14 : ℝ) ≤ N := le_trans (by norm_num) hN
      have hin : 2 + N * ℓ ≤ (N : ℝ) ^ 2 := by nlinarith
      calc Real.sqrt (2 + N * ℓ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt hin
        _ = N := Real.sqrt_sq (Nat.cast_nonneg N)
    nlinarith
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **The gate-count lower bound** (the second conjunct of `LowerStatement`), with
`c = 2^{−18}/44` and `L₀ = 2^{100}`. -/
theorem gateLower {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε) (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε)
    {Gb : ℝ} (hG : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) :
    1 / 2 ^ 18 / 44 * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb := by
  have hGb0 : 0 ≤ Gb := (Nat.cast_nonneg _).trans (hG 1 (one_mem _))
  set G := ⌊Gb⌋₊ with hGdef
  have hGG : (G : ℝ) ≤ Gb := Nat.floor_le hGb0
  have hGnat : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).gateCount ≤ G :=
    fun U hU => Nat.le_floor (hG U hU)
  have hmain := gate_main hN hε0 hε1 hL F (fun U hU => (hF U hU).2) G hGnat
  set ℓ := ell ε with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_ell hε0 hε1
  set X := (N : ℝ) ^ 2 * ℓ / Real.logb 2 (2 + N * ℓ) with hX
  have hX0 : 0 ≤ X := by
    rw [hX]
    have : 0 ≤ Real.logb 2 (2 + N * ℓ) := Real.logb_nonneg (by norm_num)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
    positivity
  have hc : (0 : ℝ) < 1 / 2 ^ 18 / 22 := by positivity
  refine le_trans ?_ hGG
  by_cases h12 : 12 ≤ ℓ
  · -- the additive term from one record
    have hε64 : ε ≤ 1 / 64 := by
      rw [eps_eq_rpow hε0]
      have : (2 : ℝ) ^ (-ℓ) ≤ (2 : ℝ) ^ (-(12 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have e : (2 : ℝ) ^ (-(12 : ℝ)) = 1 / 4096 := by
        rw [Real.rpow_neg (by norm_num)]; norm_num
      rw [e] at this
      linarith
    obtain ⟨U, hU, hUℓ⟩ := gate_ell hN hε0 hε64 F hF
    have hop : ((F U).circ.opCount : ℝ) ≤ G := by
      have := hGnat U hU
      unfold AdaptiveCircuit.gateCount at this
      exact_mod_cast (show (F U).circ.opCount ≤ G by omega)
    have hℓG : ℓ / 2 ≤ G := by linarith
    nlinarith
  · -- the main term dominates
    push Not at h12
    have hℓX : ℓ ≤ X := ell_le_main hℓ1 h12 hL
    nlinarith

end Lower

end Graded
