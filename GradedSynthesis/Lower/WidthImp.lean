import GradedSynthesis.Lower.Statement

/-!
# The width of circuits with an optimal Toffoli count

The lower bound `W² + W T ≥ c N² ℓ` of Section 10 (Eq. (321)) bounds the width of the
circuits whose Toffoli count is of optimal order. Write `x = N √ℓ`, so that `x² = N² ℓ`, and
`u = min(x, N²)`. If `T ≤ K (x + ℓ)` with `K ≥ 0`, then

`W ≥ min(1, c / (1 + 2K)) · u`.

Indeed, if `W < u`, then `c x² ≤ W² + W T ≤ W (u + K x + K ℓ)`; multiplying by `u` and using
`u² ≤ x²`, `u x ≤ x²` and `u ℓ ≤ N² ℓ = x²` gives `c u x² ≤ (1 + 2K) W x²`. This is the statement
about real numbers `Lower.width_imp`.

`LowerWidthStatement` states the bound for static five-generator `Elem` families with simultaneous `Tb, Gb, Wb` caps, with one constant
for all `K ≥ 0`; `lowerWidth_of_lower` derives it from `LowerStatement` and `lowerWidthStatement`
proves it. `Lower.widthLower` gives the bound with the explicit constant `c = 2^{−27}` from the
width bound `width_main` alone, without a bound on the number of operations.

For `ℓ ≤ N²` the bound is `W = Ω(N √ℓ)`, the order of the width in the upper bounds of
Theorem 2.1, so among circuits with a Toffoli count `O(N √ℓ + ℓ)` that width is optimal in
worst-case order. For `ℓ > N²` it is `W = Ω(N²)`, the width of Appendix E, Eq. (E16) (`TradeStatement`) up to
its additive `log₂ (2 + ℓ)`.
-/

namespace Graded

namespace Lower

/-- **The width implication of Eq. (321)**, for real numbers: if `x > 0`, `u ≤ x`, `u ℓ ≤ x²`,
`K, W ≥ 0`, `T ≤ K (x + ℓ)` and `c x² ≤ W² + W T` with `c > 0`, then
`W ≥ min(1, c / (1 + 2K)) · u`. It is applied with `x = N √ℓ` and `u = min(N √ℓ, N²)`. -/
theorem width_imp {x u ℓ K W T c : ℝ} (hx : 0 < x) (hux : u ≤ x) (huℓ : u * ℓ ≤ x ^ 2)
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hT : T ≤ K * (x + ℓ)) (hc : 0 < c)
    (h : c * x ^ 2 ≤ W ^ 2 + W * T) : min 1 (c / (1 + 2 * K)) * u ≤ W := by
  have hK1 : 0 < 1 + 2 * K := by linarith
  have hm0 : 0 ≤ min 1 (c / (1 + 2 * K)) := le_min zero_le_one (div_pos hc hK1).le
  rcases le_or_gt u 0 with hu0 | hu0
  · have : min 1 (c / (1 + 2 * K)) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm0 hu0
    linarith
  rcases le_or_gt u W with huW | hWu
  · calc min 1 (c / (1 + 2 * K)) * u ≤ 1 * u :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hu0.le
      _ = u := one_mul u
      _ ≤ W := huW
  -- `W < u`: then `c x² ≤ W (u + K x + K ℓ)`
  have h1 : W ^ 2 ≤ W * u := by rw [sq]; exact mul_le_mul_of_nonneg_left hWu.le hW
  have h2 : W * T ≤ W * (K * (x + ℓ)) := mul_le_mul_of_nonneg_left hT hW
  have h3 : c * x ^ 2 ≤ W * (u + K * x + K * ℓ) := by nlinarith
  -- multiply by `u`, with `u² ≤ x²`, `u x ≤ x²` and `u ℓ ≤ x²`
  have e1 : u * u ≤ x ^ 2 := by rw [sq]; exact mul_le_mul hux hux hu0.le hx.le
  have e2 : u * x ≤ x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hux hx.le
  have h4 : u * (u + K * x + K * ℓ) ≤ (1 + 2 * K) * x ^ 2 := by
    have e3 : K * (u * x) ≤ K * x ^ 2 := mul_le_mul_of_nonneg_left e2 hK
    have e4 : K * (u * ℓ) ≤ K * x ^ 2 := mul_le_mul_of_nonneg_left huℓ hK
    nlinarith
  have h5 : c * u * x ^ 2 ≤ W * (1 + 2 * K) * x ^ 2 := by
    calc c * u * x ^ 2 = u * (c * x ^ 2) := by ring
      _ ≤ u * (W * (u + K * x + K * ℓ)) := mul_le_mul_of_nonneg_left h3 hu0.le
      _ = W * (u * (u + K * x + K * ℓ)) := by ring
      _ ≤ W * ((1 + 2 * K) * x ^ 2) := mul_le_mul_of_nonneg_left h4 hW
      _ = W * (1 + 2 * K) * x ^ 2 := by ring
  have h6 : c * u ≤ W * (1 + 2 * K) := le_of_mul_le_mul_right h5 (by positivity)
  have h7 : c / (1 + 2 * K) * u ≤ W := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK1]
    exact h6
  calc min 1 (c / (1 + 2 * K)) * u ≤ c / (1 + 2 * K) * u :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hu0.le
    _ ≤ W := h7

/-- `(N √ℓ)² = N² ℓ` for `ℓ ≥ 0`. -/
lemma natCast_mul_sqrt_sq (N : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ((N : ℝ) * Real.sqrt ℓ) ^ 2 = (N : ℝ) ^ 2 * ℓ := by
  rw [mul_pow, Real.sq_sqrt hℓ]

/-- The width implication with `x = N √ℓ` and `u = min(N √ℓ, N²)`. -/
theorem width_imp_sqrt {N : ℕ} (hN : 1 ≤ N) {ℓ K W T c : ℝ} (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K)
    (hW : 0 ≤ W) (hT : T ≤ K * (N * Real.sqrt ℓ + ℓ)) (hc : 0 < c)
    (h : c * ((N : ℝ) ^ 2 * ℓ) ≤ W ^ 2 + W * T) :
    min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt ℓ) ((N : ℝ) ^ 2) ≤ W := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 (by linarith)
  have hx2 := natCast_mul_sqrt_sq N (by linarith : (0 : ℝ) ≤ ℓ)
  refine width_imp (by positivity) (min_le_left _ _) ?_ hK hW hT hc (by rw [hx2]; exact h)
  rw [hx2]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)

/-- **The width bound with explicit constants**, for elementary circuits with common bounds `T, W`
on the Toffoli count and the width (no bound on the number of operations is needed): if
`T ≤ K (N √ℓ + ℓ)`, then `W ≥ min(1, 2^{−27} / (1 + 2K)) · min(N √ℓ, N²)`, for `N² ℓ ≥ 2^{21}`
(from `width_main`). -/
theorem widthLower {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε) (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε)
    {K Tb Wb : ℝ} (hK : 0 ≤ K) (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb)
    (hTb : Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε)) :
    min 1 (1 / 2 ^ 27 / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb := by
  have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 hU1).1
  have hWb0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 hU1).2
  set T := ⌊Tb⌋₊
  set W := ⌊Wb⌋₊
  have hTT : (T : ℝ) ≤ Tb := Nat.floor_le hTb0
  have hWW : (W : ℝ) ≤ Wb := Nat.floor_le hWb0
  have hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tofCount ≤ T :=
    fun U hU => Nat.le_floor (hB U hU).1
  have hW : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, Circuit.nW (F U) ≤ W := by
    intro U hU
    rw [← width_eq_nW]
    exact Nat.le_floor (hB U hU).2
  have hW1 : 1 ≤ W := (one_le_n hN (F 1)).trans
    ((by unfold Circuit.nW; omega : (F 1).n ≤ Circuit.nW (F 1)).trans (hW 1 hU1))
  have hWidth := width_main hN hε0 hε1 hL F hF W T hW1 hW hT
  have h2 : (W : ℝ) ^ 2 + W * T ≤ Wb ^ 2 + Wb * Tb := by
    have e1 : (W : ℝ) ^ 2 ≤ Wb ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hWW 2
    have e2 : (W : ℝ) * T ≤ Wb * Tb := mul_le_mul hWW hTT (Nat.cast_nonneg T) hWb0
    linarith
  refine width_imp_sqrt (by omega) (one_le_ell hε0 hε1) hK hWb0 hTb (by positivity) ?_
  have e : 1 / 2 ^ 27 * ((N : ℝ) ^ 2 * ell ε) = (N : ℝ) ^ 2 * ell ε / 2 ^ 27 := by ring
  rw [e]
  exact hWidth.trans h2

end Lower

/-- **The width of circuits with an optimal Toffoli count** (as in Theorem 2.1 and Section 10, Eqs. (321)
and (322)) in the fixed-wire five-generator model, here with an operation cap.
There are `c > 0` and `L₀` such that, for every `K ≥ 0`, `N ≥ 2` and `0 < ε ≤ 1/2`: if elementary adaptive circuits
approximate every unitary of dimension `N` to diamond error `ε ≤ 1/2`, with common bounds `T, G, W`
on the Toffoli count, the number of operations and the width, and `T ≤ K (N √ℓ + ℓ)`, then
`W ≥ min(1, c / (1 + 2K)) · min(N √ℓ, N²)`, for `N² ℓ ≥ L₀`. -/
def LowerWidthStatement : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).width : ℝ) ≤ Wb) →
      Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε) →
      min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb

/-- **The lower bounds of Section 10 give the width bound**, with the same constants `c` and `L₀`
(`Lower.width_imp`). -/
theorem lowerWidth_of_lower (h : LowerStatement) : LowerWidthStatement := by
  obtain ⟨c, L₀, hc, h⟩ := h
  refine ⟨c, L₀, hc, fun K hK N hN ε hε0 hε1 hL F hF Tb Gb Wb hB hTb => ?_⟩
  obtain ⟨-, -, hW⟩ := h N hN ε hε0 hε1 hL F hF Tb Gb Wb hB
  have hWb0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 (one_mem _)).2.2
  exact Lower.width_imp_sqrt (by omega) (one_le_ell hε0 hε1) hK hWb0 hTb hc hW

/-- **The width of circuits with static `Elem` and simultaneous count, operation and width caps** (`LowerWidthStatement`), with the
constants `c = 2^{−28}` and `L₀ = 2^{100}` of `Lower.lowerStatement`. -/
theorem lowerWidthStatement : LowerWidthStatement := lowerWidth_of_lower Lower.lowerStatement

/-! ### Regression cases -/

namespace Lower

/-- `N = 2`, `ℓ = 4`: `x = N √ℓ = 4 = N²`. With `c = 1` and `K = 1`, `16 ≤ W² + W T` and `T ≤ 8`
give `W ≥ 4/3`. -/
example (W T : ℝ) (hW : 0 ≤ W) (hT : T ≤ 8) (h : 16 ≤ W ^ 2 + W * T) : 4 / 3 ≤ W := by
  have := width_imp (x := 4) (u := 4) (ℓ := 4) (K := 1) (c := 1) (W := W) (T := T)
    (by norm_num) le_rfl (by norm_num) zero_le_one hW (by linarith) one_pos (by linarith)
  have e : min (1 : ℝ) (1 / (1 + 2 * 1)) = 1 / 3 := by norm_num
  rw [e] at this
  linarith

/-- `N = 2`, `ℓ = 16 > N²`: `x = N √ℓ = 8` and `u = min(8, 4) = 4`. With `c = 1` and `K = 1`,
`64 ≤ W² + W T` and `T ≤ 24` give `W ≥ 4/3`. -/
example (W T : ℝ) (hW : 0 ≤ W) (hT : T ≤ 24) (h : 64 ≤ W ^ 2 + W * T) : 4 / 3 ≤ W := by
  have := width_imp (x := 8) (u := 4) (ℓ := 16) (K := 1) (c := 1) (W := W) (T := T)
    (by norm_num) (by norm_num) (by norm_num) zero_le_one hW (by linarith) one_pos (by linarith)
  have e : min (1 : ℝ) (1 / (1 + 2 * 1)) = 1 / 3 := by norm_num
  rw [e] at this
  linarith

/-- The value of `u` in the two cases above. -/
example : min ((2 : ℕ) * Real.sqrt 4) (((2 : ℕ) : ℝ) ^ 2) = 4 ∧
    min ((2 : ℕ) * Real.sqrt 16) (((2 : ℕ) : ℝ) ^ 2) = 4 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, h16]
  norm_num

/-- The second case through `width_imp_sqrt`: `N = 2`, `ℓ = 16`, `c = 1` and `K = 1`. -/
example (W T : ℝ) (hW : 0 ≤ W) (hT : T ≤ (2 : ℕ) * Real.sqrt 16 + 16)
    (h : 1 * (((2 : ℕ) : ℝ) ^ 2 * 16) ≤ W ^ 2 + W * T) :
    min 1 (1 / (1 + 2 * 1)) * min ((2 : ℕ) * Real.sqrt 16) (((2 : ℕ) : ℝ) ^ 2) ≤ W :=
  width_imp_sqrt (by norm_num) (by norm_num) zero_le_one hW (by linarith) one_pos h

/-- `K = 0`: with `x = u = ℓ = 4` and `c = 1/2`, `8 ≤ W² + W T` and `T ≤ 0` give `W ≥ 2`. -/
example (W T : ℝ) (hW : 0 ≤ W) (hT : T ≤ 0) (h : 8 ≤ W ^ 2 + W * T) : 2 ≤ W := by
  have := width_imp (x := 4) (u := 4) (ℓ := 4) (K := 0) (c := 1 / 2) (W := W) (T := T)
    (by norm_num) le_rfl (by norm_num) le_rfl hW (by linarith) (by norm_num) (by linarith)
  have e : min (1 : ℝ) (1 / 2 / (1 + 2 * 0)) = 1 / 2 := by norm_num
  rw [e] at this
  linarith

end Lower

end Graded
