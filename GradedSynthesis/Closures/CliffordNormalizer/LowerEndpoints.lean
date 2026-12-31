import GradedSynthesis.Lower.Model
import GradedSynthesis.Lower.WidthImp
import GradedSynthesis.Lower.CliffordT

/-!
# Pure-product, uncoupled width, and standalone dynamic-model lower bounds

For `N ≥ 2`, `0 < ε ≤ 1/2` and `N² ℓ ≥ 2^100`, the following standalone products concern
families approximating all unitaries, subject to the legality, count and width hypotheses
of `Graded.Lower.width_product_main`, `Graded.Lower.width_product_cliffordT` and
`Graded.Lower.width_product_paper` respectively. `PaperCircuit` fixes the data outputs.

* Under the hypotheses of `Graded.Lower.product_of_width_and_noncliff` the real-number bound is
  `min (c₂ / 2) (c₁ ^ 2) * (N² * ℓ) ≤ W * T` from `c₁ * N √ℓ ≤ T` and `c₂ * N² * ℓ ≤ W² + W * T`.
* `Lower.width_product_main`, `Lower.width_product_cliffordT`, `Lower.width_product_paper`:
  standalone pure-product lower bounds `1 / 2^30 * (N² * ℓ) ≤ Wb * Tb` with no gate-count bound.
* `LowerStatementProduct`, `LowerStatementPaperModelProduct`, `LowerStatementCliffordTProduct`,
  joint count, operation and width bounds in their respective models with the direct
  `Wb * Tb` product bound.
* `LowerWidthStatementUncoupled`, `LowerWidthStatementPaperModel`,
  `LowerWidthStatementCliffordT`: width lower bounds in the five-generator models for optimal non-Clifford-count families
  with no unused `gateCount ≤ Gb` hypothesis.
* `Lower.tofLower_paper`, `Lower.gateLower_paper`, `Lower.width_main_paper`,
  `Lower.widthLower_paper`: standalone dynamic-model `PaperCircuit` lower bounds via
  `Lower.compile_spec`.
-/

open Matrix

namespace Graded

namespace Lower

/-! ### Pure-product algebra -/

/-- This result holds under the hypotheses of `Graded.Lower.product_of_width_and_noncliff`. Elementary real-number derivation of the pure product bound `W * T ≥ c' * N² * ℓ` from
`T ≥ c₁ * N √ℓ` and `W² + W * T ≥ c₂ * N² * ℓ`. If `W ≤ T` then `W² ≤ W * T` so
`c₂ * N² * ℓ ≤ 2 * W * T`; if `T < W` then `c₁² * N² * ℓ ≤ T² ≤ W * T`. -/
theorem product_of_width_and_noncliff {N : ℕ} {ℓ W T c₁ c₂ : ℝ}
    (hℓ : 1 ≤ ℓ) (hW : 0 ≤ W) (hT : 0 ≤ T) (hc₁ : 0 < c₁)
    (hTlow : c₁ * ((N : ℝ) * Real.sqrt ℓ) ≤ T)
    (hWlow : c₂ * ((N : ℝ) ^ 2 * ℓ) ≤ W ^ 2 + W * T) :
    min (c₂ / 2) (c₁ ^ 2) * ((N : ℝ) ^ 2 * ℓ) ≤ W * T := by
  have hNℓ : 0 ≤ (N : ℝ) ^ 2 * ℓ := by positivity
  rcases le_or_gt W T with hle | hgt
  · have hsq : W ^ 2 ≤ W * T := by nlinarith
    have h2 : c₂ / 2 * ((N : ℝ) ^ 2 * ℓ) ≤ W * T := by linarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hNℓ) h2
  · have hsq : (c₁ * ((N : ℝ) * Real.sqrt ℓ)) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (by positivity) hTlow 2
    have heq : (c₁ * ((N : ℝ) * Real.sqrt ℓ)) ^ 2 = c₁ ^ 2 * ((N : ℝ) ^ 2 * ℓ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    have hT2 : c₁ ^ 2 * ((N : ℝ) ^ 2 * ℓ) ≤ T ^ 2 := by linarith
    have hWT : T ^ 2 ≤ W * T := by nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hNℓ) (hT2.trans hWT)

/-! ### Standalone pure-product lower bounds (static `AdaptiveCircuit`) -/

/-- This result holds under the hypotheses of `Graded.Lower.width_product_main`. **Standalone pure-product lower bound** for elementary adaptive circuits (no `Gb` bound):
`1 / 2^30 * (N² * ℓ) ≤ Wb * Tb` for `N² * ℓ ≥ 2^100`. -/
theorem width_product_main {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε)
    {Tb Wb : ℝ} (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb) :
    1 / 2 ^ 30 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb := by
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
  have hTmain := tof_main hN hε0 hε1 hL F hF T hT
  have hWmain := width_main hN hε0 hε1 (le_trans (by norm_num) hL) F hF W T hW1 hW hT
  have hTlow : (1 / 2 ^ 15 : ℝ) * ((N : ℝ) * Real.sqrt (ell ε)) ≤ Tb := by
    have : (1 / 2 ^ 15 : ℝ) * ((N : ℝ) * Real.sqrt (ell ε)) =
        (N : ℝ) * Real.sqrt (ell ε) / 2 ^ 15 := by ring
    linarith
  have hWlow : (1 / 2 ^ 27 : ℝ) * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb := by
    have e1 : (W : ℝ) ^ 2 ≤ Wb ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hWW 2
    have e2 : (W : ℝ) * T ≤ Wb * Tb := mul_le_mul hWW hTT (Nat.cast_nonneg T) hWb0
    have e3 : (1 / 2 ^ 27 : ℝ) * ((N : ℝ) ^ 2 * ell ε) = (N : ℝ) ^ 2 * ell ε / 2 ^ 27 := by ring
    linarith
  have hprod := product_of_width_and_noncliff (one_le_ell hε0 hε1) hWb0 hTb0
    (by positivity) hTlow hWlow
  have hmin : min ((1 / 2 ^ 27 : ℝ) / 2) ((1 / 2 ^ 15 : ℝ) ^ 2) = 1 / 2 ^ 30 := by norm_num
  rw [hmin] at hprod
  exact hprod

/-- This result holds under the hypotheses of `Graded.Lower.width_product_cliffordT`. **Standalone pure-product lower bound** for Clifford+`T` adaptive circuits (no `Gb` bound):
`1 / 2^30 * (N² * ℓ) ≤ Wb * Tb` for `N² * ℓ ≥ 2^100`. -/
theorem width_product_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε)
    {Tb Wb : ℝ} (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).circ.tcount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb) :
    1 / 2 ^ 30 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb := by
  have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 hU1).1
  have hWb0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 hU1).2
  set T := ⌊Tb⌋₊
  set W := ⌊Wb⌋₊
  have hTT : (T : ℝ) ≤ Tb := Nat.floor_le hTb0
  have hWW : (W : ℝ) ≤ Wb := Nat.floor_le hWb0
  have hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tcount ≤ T :=
    fun U hU => Nat.le_floor (hB U hU).1
  have hW : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, Circuit.nW (F U) ≤ W := by
    intro U hU
    rw [← width_eq_nW]
    exact Nat.le_floor (hB U hU).2
  have hW1 : 1 ≤ W := (one_le_n hN (F 1)).trans
    ((by unfold Circuit.nW; omega : (F 1).n ≤ Circuit.nW (F 1)).trans (hW 1 hU1))
  have hTmain := tof_main_cliffordT hN hε0 hε1 hL F hF T hT
  have hWmain := width_main_cliffordT hN hε0 hε1 (le_trans (by norm_num) hL) F hF W T hW1 hW hT
  have hTlow : (1 / 2 ^ 15 : ℝ) * ((N : ℝ) * Real.sqrt (ell ε)) ≤ Tb := by
    have : (1 / 2 ^ 15 : ℝ) * ((N : ℝ) * Real.sqrt (ell ε)) =
        (N : ℝ) * Real.sqrt (ell ε) / 2 ^ 15 := by ring
    linarith
  have hWlow : (1 / 2 ^ 27 : ℝ) * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb := by
    have e1 : (W : ℝ) ^ 2 ≤ Wb ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hWW 2
    have e2 : (W : ℝ) * T ≤ Wb * Tb := mul_le_mul hWW hTT (Nat.cast_nonneg T) hWb0
    have e3 : (1 / 2 ^ 27 : ℝ) * ((N : ℝ) ^ 2 * ell ε) = (N : ℝ) ^ 2 * ell ε / 2 ^ 27 := by ring
    linarith
  have hprod := product_of_width_and_noncliff (one_le_ell hε0 hε1) hWb0 hTb0
    (by positivity) hTlow hWlow
  have hmin : min ((1 / 2 ^ 27 : ℝ) / 2) ((1 / 2 ^ 15 : ℝ) ^ 2) = 1 / 2 ^ 30 := by norm_num
  rw [hmin] at hprod
  exact hprod

/-- This result holds under the hypotheses of `Graded.Lower.widthLower_cliffordT`. **Standalone width implication for Clifford+`T` adaptive circuits** (no `Gb` bound). -/
theorem widthLower_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε)
    {K Tb Wb : ℝ} (hK : 0 ≤ K) (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).circ.tcount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb)
    (hTb : Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε)) :
    min 1 (1 / 2 ^ 27 / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb := by
  have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 hU1).1
  have hWb0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 hU1).2
  set T := ⌊Tb⌋₊
  set W := ⌊Wb⌋₊
  have hTT : (T : ℝ) ≤ Tb := Nat.floor_le hTb0
  have hWW : (W : ℝ) ≤ Wb := Nat.floor_le hWb0
  have hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tcount ≤ T :=
    fun U hU => Nat.le_floor (hB U hU).1
  have hW : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, Circuit.nW (F U) ≤ W := by
    intro U hU
    rw [← width_eq_nW]
    exact Nat.le_floor (hB U hU).2
  have hW1 : 1 ≤ W := (one_le_n hN (F 1)).trans
    ((by unfold Circuit.nW; omega : (F 1).n ≤ Circuit.nW (F 1)).trans (hW 1 hU1))
  have hWidth := width_main_cliffordT hN hε0 hε1 hL F hF W T hW1 hW hT
  have h2 : (W : ℝ) ^ 2 + W * T ≤ Wb ^ 2 + Wb * Tb := by
    have e1 : (W : ℝ) ^ 2 ≤ Wb ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hWW 2
    have e2 : (W : ℝ) * T ≤ Wb * Tb := mul_le_mul hWW hTT (Nat.cast_nonneg T) hWb0
    linarith
  refine width_imp_sqrt (by omega) (one_le_ell hε0 hε1) hK hWb0 hTb (by positivity) ?_
  have e : 1 / 2 ^ 27 * ((N : ℝ) ^ 2 * ell ε) = (N : ℝ) ^ 2 * ell ε / 2 ^ 27 := by ring
  rw [e]
  exact hWidth.trans h2

/-! ### Standalone dynamic-model (`PaperCircuit`) lower bounds (no coupling of `Gb`) -/

/-- This result holds under the hypotheses of `Graded.Lower.tofLower_paper`. **Standalone Toffoli-count lower bound** for dynamic `PaperCircuit` programs (no `Gb`, no `Wb`). -/
theorem tofLower_paper {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    {Tb : ℝ} (hTb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).tofCount : ℝ) ≤ Tb) :
    1 / 2 ^ 19 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb :=
  tofLower hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_elem _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (fun U hU => by rw [compile_tofCount _ (hF U hU).1]; exact hTb U hU)

/-- This result holds under the hypotheses of `Graded.Lower.gateLower_paper`. **Standalone operation-count lower bound** for dynamic `PaperCircuit` programs (no `Tb`, no `Wb`). -/
theorem gateLower_paper {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    {Gb : ℝ} (hGb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) :
    1 / 2 ^ 18 / 132 * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb := by
  have h := gateLower hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_elem _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (Gb := 3 * Gb) (fun U hU => by
      have h3 : ((F U).compile.gateCount : ℝ) ≤ 3 * (F U).gateCount := by
        exact_mod_cast compile_gateCount_le _ (hF U hU).1
      linarith [hGb U hU])
  linarith

/-- This result holds under the hypotheses of `Graded.Lower.width_main_paper`. **Standalone `W² + W * T` lower bound** for dynamic `PaperCircuit` programs (no `Gb`). -/
theorem width_main_paper {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    (W T : ℕ) (hW : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).peakWidth ≤ W)
    (hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).tofCount ≤ T) :
    (N : ℝ) ^ 2 * ell ε / 2 ^ 27 ≤ (W : ℝ) ^ 2 + W * T := by
  have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  have hW' : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, Circuit.nW (F U).compile ≤ W := by
    intro U hU
    rw [← width_eq_nW, compile_width]
    exact hW U hU
  have hW1 : 1 ≤ W := (one_le_n hN (F 1).compile).trans
    ((by unfold Circuit.nW; omega : (F 1).compile.n ≤ Circuit.nW (F 1).compile).trans (hW' 1 hU1))
  exact width_main hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_elem _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    W T hW1 hW' (fun U hU => by
      have hc := compile_tofCount (F U) (hF U hU).1
      simpa [AdaptiveCircuit.tofCount] using hc.le.trans (hT U hU))

/-- This result holds under the hypotheses of `Graded.Lower.width_product_paper`. **Standalone pure-product lower bound** for dynamic `PaperCircuit` programs (no `Gb`):
`1 / 2^30 * (N² * ℓ) ≤ Wb * Tb` with `peakWidth ≤ Wb`. -/
theorem width_product_paper {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    {Tb Wb : ℝ} (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) :
    1 / 2 ^ 30 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb :=
  width_product_main hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_elem _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (fun U hU => ⟨by rw [compile_tofCount _ (hF U hU).1]; exact (hB U hU).1,
      by rw [compile_width]; exact (hB U hU).2⟩)

/-- This result holds under the hypotheses of `Graded.Lower.widthLower_paper`. **Standalone optimal-Toffoli width lower bound** for dynamic `PaperCircuit` programs (no `Gb`). -/
theorem widthLower_paper {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    {K Tb Wb : ℝ} (hK : 0 ≤ K) (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb)
    (hTb : Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε)) :
    min 1 (1 / 2 ^ 27 / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb :=
  widthLower hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_elem _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    hK (fun U hU => ⟨by rw [compile_tofCount _ (hF U hU).1]; exact (hB U hU).1,
      by rw [compile_width]; exact (hB U hU).2⟩) hTb

end Lower

/-! ### Headline statements with direct `Wb * Tb` product and uncoupled width -/

/-- **Static five-generator version of Proposition 10.4 with simultaneous count, operation and width caps (Eqs. 316–318)**
for elementary adaptive circuits, directly asserting the pure product `c * (N² * ℓ) ≤ Wb * Tb`. -/
def LowerStatementProduct : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).width : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb

/-- **Proposition 10.4 in the fixed-output five-generator model with all three caps (`PaperCircuit`, `peakWidth`)**, directly
asserting the pure product `c * (N² * ℓ) ≤ Wb * Tb`. -/
def LowerStatementPaperModelProduct : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb

/-- **The lower bounds of Proposition 10.4 for Clifford+`T` circuits, with Eq. (318),** for fixed wires with `NoToffoli` and all three caps, directly
asserting the pure product `c * (N² * ℓ) ≤ Wb * Tb`. -/
def LowerStatementCliffordTProduct : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).circ.tcount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).width : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb

/-- **Proposition 10.4 for elementary witness families with all three caps**, directly asserting `c * (N² * ℓ) ≤ Wb * Tb`. -/
def LowerStatementWitnessProduct : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, GradedWitness N U ε,
      (∀ U (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ), (F U hU).circ.Elem) →
      ∀ Tb Gb Wb : ℝ, (∀ U (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ),
        ((F U hU).tofCount : ℝ) ≤ Tb ∧ ((F U hU).gateCount : ℝ) ≤ Gb ∧
          ((F U hU).width : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb

/-- **Optimal-Toffoli width lower bound without an unused gate-count bound** (`AdaptiveCircuit`). -/
def LowerWidthStatementUncoupled : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb) →
      Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε) →
      min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb

/-- **Optimal-Toffoli width lower bound in the dynamic model (`PaperCircuit`, `peakWidth`)**,
with no unused gate-count bound. -/
def LowerWidthStatementPaperModel : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε) →
      min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb

/-- **Optimal-`T`-count width lower bound for Clifford+`T` adaptive circuits**, with no unused
gate-count bound. -/
def LowerWidthStatementCliffordT : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).circ.tcount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb) →
      Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε) →
      min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb

theorem lowerStatementProduct : LowerStatementProduct := by
  refine ⟨1 / 2 ^ 30, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb hB
  have hℓ := one_le_ell hε0 hε1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hT := Lower.tofLower hN hε0 hε1 hL F hF (fun U hU => (hB U hU).1)
  have hG := Lower.gateLower hN hε0 hε1 hL F hF (fun U hU => (hB U hU).2.1)
  have hP := Lower.width_product_main hN hε0 hε1 hL F hF
    (fun U hU => ⟨(hB U hU).1, (hB U hU).2.2⟩)
  refine ⟨?_, ?_, hP⟩
  · have hX : (0 : ℝ) ≤ N * Real.sqrt (ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 19) hX).trans hT
  · have hX : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 18 / 44) hX).trans hG

theorem lowerStatementCliffordTProduct : LowerStatementCliffordTProduct := by
  refine ⟨1 / 2 ^ 30, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb hB
  have hℓ := one_le_ell hε0 hε1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hT := Lower.tLower_cliffordT hN hε0 hε1 hL F hF (fun U hU => (hB U hU).1)
  have hG := Lower.gateLower_cliffordT hN hε0 hε1 hL F hF (fun U hU => (hB U hU).2.1)
  have hP := Lower.width_product_cliffordT hN hε0 hε1 hL F hF
    (fun U hU => ⟨(hB U hU).1, (hB U hU).2.2⟩)
  refine ⟨?_, ?_, hP⟩
  · have hX : (0 : ℝ) ≤ N * Real.sqrt (ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 19) hX).trans hT
  · have hX : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 18 / 44) hX).trans hG

namespace Lower

theorem lowerStatementPaperModelProduct : LowerStatementPaperModelProduct := by
  refine ⟨1 / 2 ^ 30, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb hB
  have hℓ := one_le_ell hε0 hε1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hT := tofLower_paper hN hε0 hε1 hL F hF (fun U hU => (hB U hU).1)
  have hG := gateLower_paper hN hε0 hε1 hL F hF (fun U hU => (hB U hU).2.1)
  have hP := width_product_paper hN hε0 hε1 hL F hF
    (fun U hU => ⟨(hB U hU).1, (hB U hU).2.2⟩)
  refine ⟨?_, ?_, hP⟩
  · have hX : (0 : ℝ) ≤ N * Real.sqrt (ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 19) hX).trans hT
  · have hX : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 18 / 132) hX).trans hG

theorem lowerStatementWitnessProduct : LowerStatementWitnessProduct := by
  obtain ⟨c, L₀, hc, h⟩ := lowerStatementProduct
  refine ⟨c, L₀, hc, fun N hN ε h0 h1 hL F hE Tb Gb Wb hB => ?_⟩
  classical
  let G : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N := fun U =>
    if hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ then (F U hU).toAdaptive
    else (F 1 (one_mem _)).toAdaptive
  have hG : ∀ U (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ), G U = (F U hU).toAdaptive :=
    fun U hU => dif_pos hU
  refine h N hN ε h0 h1 hL G (fun U hU => ?_) Tb Gb Wb (fun U hU => ?_)
  · rw [hG U hU]; exact ⟨hE U hU, toAdaptive_approximates _⟩
  · rw [hG U hU]; exact hB U hU

end Lower

theorem lowerWidthStatementUncoupled : LowerWidthStatementUncoupled :=
  ⟨1 / 2 ^ 27, 2 ^ 21, by positivity, fun _ hK _ hN _ hε0 hε1 hL F hF _ _ hB hTb =>
    Lower.widthLower hN hε0 hε1 hL F hF hK hB hTb⟩

theorem lowerWidthStatementPaperModel : LowerWidthStatementPaperModel :=
  ⟨1 / 2 ^ 27, 2 ^ 21, by positivity, fun _ hK _ hN _ hε0 hε1 hL F hF _ _ hB hTb =>
    Lower.widthLower_paper hN hε0 hε1 hL F hF hK hB hTb⟩

theorem lowerWidthStatementCliffordT : LowerWidthStatementCliffordT :=
  ⟨1 / 2 ^ 27, 2 ^ 21, by positivity, fun _ hK _ hN _ hε0 hε1 hL F hF _ _ hB hTb =>
    Lower.widthLower_cliffordT hN hε0 hε1 hL F hF hK hB hTb⟩

end Graded
