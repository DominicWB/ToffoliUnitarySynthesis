import GradedSynthesis.Lower.TofEll
import GradedSynthesis.Lower.Width
import GradedSynthesis.Lower.GateBound

/-!
# The lower bounds of Section 10

For static five-generator `Elem` families with simultaneous `Tb, Gb, Wb` caps, `lowerStatement` proves `LowerStatement` with `c = 2^{−28}` and `L₀ = 2^{100}` from

* the Toffoli count: `T ≥ N √ℓ / 2^{15}` (`tof_main`) and, for `ε ≤ 1/64`, `ℓ ≤ 28 T + 6`
  (`tof_ell`), which together give `T ≥ 2^{−19} (N √ℓ + ℓ)` (`tofLower`);
* the number of operations: `gateLower`;
* the width: `N² ℓ / 2^{27} ≤ W² + W T` (`width_main`), applied to `⌊W⌋` and `⌊T⌋`.
-/

namespace Graded

namespace Lower

lemma width_eq_nW {N : ℕ} (a : AdaptiveCircuit N) : a.width = Circuit.nW a := by
  simp [AdaptiveCircuit.width, Circuit.nW, Fintype.card_sum]

lemma one_le_n {N : ℕ} (hN : 2 ≤ N) (a : AdaptiveCircuit N) : 1 ≤ a.n := by
  have h := a.dim_le
  by_contra h0
  have h00 : a.n = 0 := by omega
  have : (2 : ℕ) ^ a.n = 1 := by rw [h00]; rfl
  omega

/-- **The Toffoli-count lower bound** (the first conjunct of `LowerStatement`), with
`c = 2^{−19}` and `L₀ = 2^{100}`. -/
theorem tofLower {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε) (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε)
    {Tb : ℝ} (hTb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).tofCount : ℝ) ≤ Tb) :
    1 / 2 ^ 19 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb := by
  have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hTb 1 (one_mem _))
  set T := ⌊Tb⌋₊
  have hTT : (T : ℝ) ≤ Tb := Nat.floor_le hTb0
  have hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tofCount ≤ T :=
    fun U hU => Nat.le_floor (hTb U hU)
  have hmain := tof_main hN hε0 hε1 hL F hF T hT
  set ℓ := ell ε with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_ell hε0 hε1
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hs1 : 1 ≤ Real.sqrt ℓ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hℓ1
  have hNs : 2 ≤ (N : ℝ) * Real.sqrt ℓ := by nlinarith
  refine le_trans ?_ hTT
  by_cases h12 : 12 ≤ ℓ
  · have hε64 : ε ≤ 1 / 64 := by
      rw [eps_eq_rpow hε0]
      have : (2 : ℝ) ^ (-ℓ) ≤ (2 : ℝ) ^ (-(12 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have e : (2 : ℝ) ^ (-(12 : ℝ)) = 1 / 4096 := by
        rw [Real.rpow_neg (by norm_num)]; norm_num
      rw [e] at this
      linarith
    have hell := tof_ell hN hε0 hε64 F hF T hT
    have h1 : 1 / 2 ^ 19 * ((N : ℝ) * Real.sqrt ℓ) ≤ T / 2 := by
      have : (N : ℝ) * Real.sqrt ℓ ≤ 2 ^ 15 * T := by
        rw [div_le_iff₀ (by norm_num)] at hmain; linarith
      linarith
    have h2 : 1 / 2 ^ 19 * ℓ ≤ T / 2 := by linarith
    linarith
  · push Not at h12
    have : (N : ℝ) * Real.sqrt ℓ ≤ 2 ^ 15 * T := by
      rw [div_le_iff₀ (by norm_num)] at hmain; linarith
    linarith

/-- **The lower bounds for static `Elem` families with all three caps** (`LowerStatement`), with `c = 2^{−28}` and
`L₀ = 2^{100}`. -/
theorem lowerStatement : LowerStatement := by
  refine ⟨1 / 2 ^ 28, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb hB
  have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  set ℓ := ell ε with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_ell hε0 hε1
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  -- the Toffoli count
  have hTof := tofLower hN hε0 hε1 hL F hF (fun U hU => (hB U hU).1)
  -- the number of operations
  have hGate := gateLower hN hε0 hε1 hL F hF (fun U hU => (hB U hU).2.1)
  -- the width
  have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 hU1).1
  have hWb0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 hU1).2.2
  set T := ⌊Tb⌋₊
  set W := ⌊Wb⌋₊
  have hTT : (T : ℝ) ≤ Tb := Nat.floor_le hTb0
  have hWW : (W : ℝ) ≤ Wb := Nat.floor_le hWb0
  have hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tofCount ≤ T :=
    fun U hU => Nat.le_floor (hB U hU).1
  have hW : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, Circuit.nW (F U) ≤ W := by
    intro U hU
    rw [← width_eq_nW]
    exact Nat.le_floor (hB U hU).2.2
  have hW1 : 1 ≤ W := (one_le_n hN (F 1)).trans
    ((by unfold Circuit.nW; omega : (F 1).n ≤ Circuit.nW (F 1)).trans (hW 1 hU1))
  have hWidth := width_main hN hε0 hε1 (le_trans (by norm_num) hL) F hF W T hW1 hW hT
  have hL0 : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ℓ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hX : (0 : ℝ) ≤ N * Real.sqrt ℓ + ℓ := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 28 ≤ 1 / 2 ^ 19) hX).trans
      hTof
  · have hlog : 0 ≤ Real.logb 2 (2 + N * ℓ) := Real.logb_nonneg (by norm_num) (by nlinarith)
    have hX : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ℓ / Real.logb 2 (2 + N * ℓ) + ℓ := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 28 ≤ 1 / 2 ^ 18 / 44)
      hX).trans hGate
  · have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have h1 : 1 / 2 ^ 28 * ((N : ℝ) ^ 2 * ℓ) ≤ (N : ℝ) ^ 2 * ℓ / 2 ^ 27 := by
      rw [show 1 / (2 : ℝ) ^ 28 * ((N : ℝ) ^ 2 * ℓ) = (N : ℝ) ^ 2 * ℓ / 2 ^ 28 by ring]
      exact div_le_div_of_nonneg_left hL0 (by norm_num) (by norm_num)
    have h2 : (W : ℝ) ^ 2 + W * T ≤ Wb ^ 2 + Wb * Tb := by
      have e1 : (W : ℝ) ^ 2 ≤ Wb ^ 2 := pow_le_pow_left₀ hW0 hWW 2
      have e2 : (W : ℝ) * T ≤ Wb * Tb := mul_le_mul hWW hTT hT0 hWb0
      linarith
    exact h1.trans (hWidth.trans h2)

end Lower

end Graded
