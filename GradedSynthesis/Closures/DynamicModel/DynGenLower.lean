import GradedSynthesis.Closures.DynamicModel.DynGenCompile
import GradedSynthesis.Lower.WidthImp
import GradedSynthesis.Lower.CliffordT

/-!
# The lower bounds of Section 10 in the live-output model with five primitive one-qubit Cliffords

Through the exact compilation `PaperCircuitGen.compile` (`GenModel.compile_spec`), the following lower
bounds transfer for circuits of the general dynamic model, in which any
qubit (input qubits included) may be discarded, discards are free, resets cost one operation,
and each branch names its output qubits in order; the width is the peak number of live qubits.

* Toffoli count (`tofLower_gen`), operation count (`gateLower_gen`), `W² + W T` (`width_main_gen`),
  the pure product `W T` (`width_product_gen`) and the optimal-Toffoli width bound
  (`widthLower_gen`). The first two use one cap apiece. The width results use count and peak width.
* The same for Clifford+`T` programs with the non-Clifford count (`tLower_gen_cliffordT`,
  `gateLower_gen_cliffordT`, `width_main_gen_cliffordT`, `width_product_gen_cliffordT`,
  `widthLower_gen_cliffordT`).
* The headline statements `LowerStatementGenModel`, `LowerStatementGenModelCliffordT`,
  `LowerWidthStatementGenModel`, `LowerWidthStatementGenModelCliffordT`.

The operation count of the compiled circuit is at most `4 gateCount + 5 n`; the additive `5 n`
(the final swaps and the discards of input qubits) is absorbed using `n ≤ gateCount + ⌈log₂ N⌉`
and the Toffoli (resp. non-Clifford) lower bound, since every Toffoli is an operation.
-/

open Matrix

namespace Graded

namespace GenModel

open DynCircGen Lower

/-- `W T ≥ min (c₂ / 2) (c₁²) N² ℓ` from `T ≥ c₁ N √ℓ` and `W² + W T ≥ c₂ N² ℓ`. -/
theorem product_of_bounds_gen {N : ℕ} {ℓ W T c₁ c₂ : ℝ}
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

/-- `⌈log₂ N⌉ ≤ N`. -/
lemma clog_le_self (N : ℕ) : Nat.clog 2 N ≤ N :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

/-- The absorption of the additive `5 n`: if `G ≤ Gb` for every circuit of the family and
`N ≤ 2^19 Gb`, the compiled circuits have at most `(9 + 5 ⋅ 2^19) Gb` operations. -/
lemma compiled_gate_le {N : ℕ} (p : PaperCircuitGen N) (hp : p.WF) {Gb : ℝ}
    (hG : (p.gateCount : ℝ) ≤ Gb) (hN : (N : ℝ) ≤ 2 ^ 19 * Gb) :
    (p.compile.gateCount : ℝ) ≤ (9 + 5 * 2 ^ 19) * Gb := by
  have h1 : (p.compile.gateCount : ℝ) ≤ 4 * p.gateCount + 5 * p.n := by
    exact_mod_cast compile_gateCount_le p hp
  have h2 : (p.n : ℝ) ≤ p.gateCount + N := by
    have a : p.n ≤ p.gateCount + N := by
      have := clog_le_self N
      unfold PaperCircuitGen.gateCount
      omega
    exact_mod_cast a
  have hGb0 : 0 ≤ Gb := (Nat.cast_nonneg _).trans hG
  nlinarith

/-! ### Lower bounds for elementary programs -/

/-- This result holds under the hypotheses of `Graded.GenModel.tofLower_gen`. **Toffoli-count lower bound** in the general dynamic model (no `Gb`, no `Wb`). -/
theorem tofLower_gen {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    {Tb : ℝ} (hTb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).tofCount : ℝ) ≤ Tb) :
    1 / 2 ^ 19 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb :=
  tofLower hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_elem _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (fun U hU => by rw [compile_tofCount _ (hF U hU).1]; exact hTb U hU)

/-- This result holds under the hypotheses of `Graded.GenModel.gateLower_gen`. **Operation-count lower bound** in the general dynamic model (no `Tb`, no `Wb`). -/
theorem gateLower_gen {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    {Gb : ℝ} (hGb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) :
    1 / 2 ^ 45 * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb := by
  have hℓ := one_le_ell hε0 hε1
  have hT := tofLower_gen hN hε0 hε1 hL F hF (Tb := Gb) (fun U hU => by
    have a : (F U).tofCount ≤ (F U).gateCount := by
      have := tofCount_le_opCount (F U).prog
      unfold PaperCircuitGen.tofCount PaperCircuitGen.gateCount
      omega
    exact (Nat.cast_le.2 a).trans (hGb U hU))
  have hs : 1 ≤ Real.sqrt (ell ε) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hℓ
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNb : (N : ℝ) ≤ 2 ^ 19 * Gb := by
    have : (N : ℝ) ≤ N * Real.sqrt (ell ε) := le_mul_of_one_le_right hN0 hs
    nlinarith
  have h := gateLower hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_elem _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (Gb := (9 + 5 * 2 ^ 19) * Gb) (fun U hU => compiled_gate_le _ (hF U hU).1 (hGb U hU) hNb)
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hX : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε := by positivity
  nlinarith

/-- This result holds under the hypotheses of `Graded.GenModel.width_main_gen`. **`W² + W T` lower bound** in the general dynamic model (no `Gb`). -/
theorem width_main_gen {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N)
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

/-- This result holds under the hypotheses of `Graded.GenModel.width_product_gen`. **Pure-product lower bound** `W T ≥ N² ℓ / 2^30` in the general dynamic model (no `Gb`). -/
theorem width_product_gen {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    {Tb Wb : ℝ} (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) :
    1 / 2 ^ 30 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb := by
  have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 hU1).1
  have hWb0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 hU1).2
  set T := ⌊Tb⌋₊
  set W := ⌊Wb⌋₊
  have hTT : (T : ℝ) ≤ Tb := Nat.floor_le hTb0
  have hWW : (W : ℝ) ≤ Wb := Nat.floor_le hWb0
  -- The main term alone has coefficient 2⁻¹⁵, before combining it with the additive term.
  have hTmain := tof_main hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_elem _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    T (fun U hU => by
      change (F U).compile.tofCount ≤ T
      rw [compile_tofCount _ (hF U hU).1]
      exact Nat.le_floor (hB U hU).1)
  have hWmain := width_main_gen hN hε0 hε1 (le_trans (by norm_num) hL) F hF W T
    (fun U hU => Nat.le_floor (hB U hU).2) (fun U hU => Nat.le_floor (hB U hU).1)
  have hTlow : (1 / 2 ^ 15 : ℝ) * ((N : ℝ) * Real.sqrt (ell ε)) ≤ Tb := by
    rw [one_div, inv_mul_eq_div]
    exact hTmain.trans hTT
  have hWlow : (1 / 2 ^ 27 : ℝ) * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb := by
    have e1 : (W : ℝ) ^ 2 ≤ Wb ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hWW 2
    have e2 : (W : ℝ) * T ≤ Wb * Tb := mul_le_mul hWW hTT (Nat.cast_nonneg T) hWb0
    have e3 : (1 / 2 ^ 27 : ℝ) * ((N : ℝ) ^ 2 * ell ε) = (N : ℝ) ^ 2 * ell ε / 2 ^ 27 := by ring
    linarith
  have hprod := product_of_bounds_gen (one_le_ell hε0 hε1) hWb0 hTb0
    (by positivity) hTlow hWlow
  have hmin : min ((1 / 2 ^ 27 : ℝ) / 2) ((1 / 2 ^ 15 : ℝ) ^ 2) = 1 / 2 ^ 30 := by norm_num
  rwa [hmin] at hprod

/-- This result holds under the hypotheses of `Graded.GenModel.widthLower_gen`. **Optimal-Toffoli width lower bound** in the general dynamic model (no `Gb`). -/
theorem widthLower_gen {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N)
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

/-! ### Lower bounds for Clifford+`T` programs -/

/-- This result holds under the hypotheses of `Graded.GenModel.tLower_gen_cliffordT`. **Non-Clifford-count lower bound** for Clifford+`T` programs of the general dynamic model. -/
theorem tLower_gen_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    {Tb : ℝ} (hTb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).tcount : ℝ) ≤ Tb) :
    1 / 2 ^ 19 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb :=
  tLower_cliffordT hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_noToffoli _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (fun U hU => by rw [compile_tcount _ (hF U hU).1]; exact hTb U hU)

/-- This result holds under the hypotheses of `Graded.GenModel.gateLower_gen_cliffordT`. **Operation-count lower bound** for Clifford+`T` programs of the general dynamic model. -/
theorem gateLower_gen_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    {Gb : ℝ} (hGb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) :
    1 / 2 ^ 45 * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb := by
  have hℓ := one_le_ell hε0 hε1
  have hT := tLower_gen_cliffordT hN hε0 hε1 hL F hF (Tb := Gb) (fun U hU => by
    have a : (F U).tcount ≤ (F U).gateCount := by
      have := tcount_le_opCount (F U).prog
      unfold PaperCircuitGen.tcount PaperCircuitGen.gateCount
      omega
    exact (Nat.cast_le.2 a).trans (hGb U hU))
  have hs : 1 ≤ Real.sqrt (ell ε) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hℓ
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNb : (N : ℝ) ≤ 2 ^ 19 * Gb := by
    have : (N : ℝ) ≤ N * Real.sqrt (ell ε) := le_mul_of_one_le_right hN0 hs
    nlinarith
  have h := gateLower_cliffordT hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_noToffoli _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (Gb := (9 + 5 * 2 ^ 19) * Gb) (fun U hU => compiled_gate_le _ (hF U hU).1 (hGb U hU) hNb)
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hX : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε := by positivity
  nlinarith

/-- This result holds under the hypotheses of `Graded.GenModel.width_main_gen_cliffordT`. **`W² + W t` lower bound** for Clifford+`T` programs of the general dynamic model. -/
theorem width_main_gen_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    (W T : ℕ) (hW : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).peakWidth ≤ W)
    (hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).tcount ≤ T) :
    (N : ℝ) ^ 2 * ell ε / 2 ^ 27 ≤ (W : ℝ) ^ 2 + W * T := by
  have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  have hW' : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, Circuit.nW (F U).compile ≤ W := by
    intro U hU
    rw [← width_eq_nW, compile_width]
    exact hW U hU
  have hW1 : 1 ≤ W := (one_le_n hN (F 1).compile).trans
    ((by unfold Circuit.nW; omega : (F 1).compile.n ≤ Circuit.nW (F 1).compile).trans (hW' 1 hU1))
  exact width_main_cliffordT hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_noToffoli _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    W T hW1 hW' (fun U hU => by rw [compile_tcount _ (hF U hU).1]; exact hT U hU)

/-- This result holds under the hypotheses of `Graded.GenModel.width_product_gen_cliffordT`. **Pure-product lower bound** `W t ≥ N² ℓ / 2^30` for Clifford+`T` programs of the general
dynamic model (no `Gb`). -/
theorem width_product_gen_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    {Tb Wb : ℝ} (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) :
    1 / 2 ^ 30 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb := by
  have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 hU1).1
  have hWb0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 hU1).2
  set T := ⌊Tb⌋₊
  set W := ⌊Wb⌋₊
  have hTT : (T : ℝ) ≤ Tb := Nat.floor_le hTb0
  have hWW : (W : ℝ) ≤ Wb := Nat.floor_le hWb0
  have hTmain := tof_main_cliffordT hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_noToffoli _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    T (fun U hU => by
      rw [compile_tcount _ (hF U hU).1]
      exact Nat.le_floor (hB U hU).1)
  have hWmain := width_main_gen_cliffordT hN hε0 hε1 (le_trans (by norm_num) hL) F hF W T
    (fun U hU => Nat.le_floor (hB U hU).2) (fun U hU => Nat.le_floor (hB U hU).1)
  have hTlow : (1 / 2 ^ 15 : ℝ) * ((N : ℝ) * Real.sqrt (ell ε)) ≤ Tb := by
    rw [one_div, inv_mul_eq_div]
    exact hTmain.trans hTT
  have hWlow : (1 / 2 ^ 27 : ℝ) * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb := by
    have e1 : (W : ℝ) ^ 2 ≤ Wb ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hWW 2
    have e2 : (W : ℝ) * T ≤ Wb * Tb := mul_le_mul hWW hTT (Nat.cast_nonneg T) hWb0
    have e3 : (1 / 2 ^ 27 : ℝ) * ((N : ℝ) ^ 2 * ell ε) = (N : ℝ) ^ 2 * ell ε / 2 ^ 27 := by ring
    linarith
  have hprod := product_of_bounds_gen (one_le_ell hε0 hε1) hWb0 hTb0
    (by positivity) hTlow hWlow
  have hmin : min ((1 / 2 ^ 27 : ℝ) / 2) ((1 / 2 ^ 15 : ℝ) ^ 2) = 1 / 2 ^ 30 := by norm_num
  rwa [hmin] at hprod

/-- This result holds under the hypotheses of `Graded.GenModel.widthLower_gen_cliffordT`. **Optimal-non-Clifford-count width lower bound** for Clifford+`T` programs of the general
dynamic model (no `Gb`). -/
theorem widthLower_gen_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    {K Tb Wb : ℝ} (hK : 0 ≤ K) (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb)
    (hTb : Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε)) :
    min 1 (1 / 2 ^ 27 / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb := by
  have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 hU1).1
  have hWb0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 hU1).2
  have h := width_main_gen_cliffordT hN hε0 hε1 hL F hF ⌊Wb⌋₊ ⌊Tb⌋₊
    (fun U hU => Nat.le_floor (hB U hU).2) (fun U hU => Nat.le_floor (hB U hU).1)
  refine width_imp_sqrt (by omega) (one_le_ell hε0 hε1) hK hWb0 hTb (by positivity) ?_
  rw [one_div, inv_mul_eq_div]
  exact h.trans (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hWb0) 2)
    (mul_le_mul (Nat.floor_le hWb0) (Nat.floor_le hTb0) (Nat.cast_nonneg _) hWb0))

end GenModel

/-! ### Headline statements in the general dynamic model -/

/-- **Proposition 10.4 in the general dynamic model** (`PaperCircuitGen`, `peakWidth`): Toffoli
count, operation count, `W² + W T` and the pure product `W T`, each conclusion from its own
uniform bounds. -/
def LowerStatementGenModel : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ,
      ((∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).tofCount : ℝ) ≤ Tb) →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb) ∧
      ((∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb) ∧
      ((∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
          ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb ∧ c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb)

/-- **Proposition 10.4 (Clifford+`T` circuits) in the general dynamic model**, with the non-Clifford count. -/
def LowerStatementGenModelCliffordT : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ,
      ((∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).tcount : ℝ) ≤ Tb) →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb) ∧
      ((∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb) ∧
      ((∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
          ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb ∧ c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb)

/-- **Optimal-Toffoli width lower bound in the general dynamic model.** -/
def LowerWidthStatementGenModel : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε) →
      min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb

/-- **Optimal-non-Clifford-count width lower bound for Clifford+`T` programs in the general
dynamic model.** -/
def LowerWidthStatementGenModelCliffordT : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε) →
      min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb

namespace GenModel

theorem lowerStatementGenModel : LowerStatementGenModel := by
  refine ⟨1 / 2 ^ 45, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb
  have hX1 : (0 : ℝ) ≤ N * Real.sqrt (ell ε) + ell ε := by
    have := one_le_ell hε0 hε1; positivity
  have hX3 : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε := by
    have := one_le_ell hε0 hε1; positivity
  refine ⟨fun hT => ?_, fun hG => gateLower_gen hN hε0 hε1 hL F hF hG, fun hB => ⟨?_, ?_⟩⟩
  · have h := tofLower_gen hN hε0 hε1 hL F hF hT
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 45 ≤ 1 / 2 ^ 19) hX1).trans h
  · have h := width_main_gen hN hε0 hε1 (le_trans (by norm_num) hL) F hF ⌊Wb⌋₊ ⌊Tb⌋₊
      (fun U hU => Nat.le_floor (hB U hU).2) (fun U hU => Nat.le_floor (hB U hU).1)
    have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
    have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 hU1).1
    have hWb0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 hU1).2
    have hTT : (⌊Tb⌋₊ : ℝ) ≤ Tb := Nat.floor_le hTb0
    have hWW : (⌊Wb⌋₊ : ℝ) ≤ Wb := Nat.floor_le hWb0
    have e1 : (⌊Wb⌋₊ : ℝ) ^ 2 ≤ Wb ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hWW 2
    have e2 : (⌊Wb⌋₊ : ℝ) * ⌊Tb⌋₊ ≤ Wb * Tb := mul_le_mul hWW hTT (Nat.cast_nonneg _) hWb0
    nlinarith
  · have h := width_product_gen hN hε0 hε1 hL F hF hB
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 45 ≤ 1 / 2 ^ 30) hX3).trans h

theorem lowerStatementGenModelCliffordT : LowerStatementGenModelCliffordT := by
  refine ⟨1 / 2 ^ 45, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb
  have hX1 : (0 : ℝ) ≤ N * Real.sqrt (ell ε) + ell ε := by
    have := one_le_ell hε0 hε1; positivity
  have hX3 : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε := by
    have := one_le_ell hε0 hε1; positivity
  refine ⟨fun hT => ?_, fun hG => gateLower_gen_cliffordT hN hε0 hε1 hL F hF hG,
    fun hB => ⟨?_, ?_⟩⟩
  · have h := tLower_gen_cliffordT hN hε0 hε1 hL F hF hT
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 45 ≤ 1 / 2 ^ 19) hX1).trans h
  · have h := width_main_gen_cliffordT hN hε0 hε1 (le_trans (by norm_num) hL) F hF ⌊Wb⌋₊ ⌊Tb⌋₊
      (fun U hU => Nat.le_floor (hB U hU).2) (fun U hU => Nat.le_floor (hB U hU).1)
    have hU1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
    have hTb0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 hU1).1
    have hWb0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 hU1).2
    have hTT : (⌊Tb⌋₊ : ℝ) ≤ Tb := Nat.floor_le hTb0
    have hWW : (⌊Wb⌋₊ : ℝ) ≤ Wb := Nat.floor_le hWb0
    have e1 : (⌊Wb⌋₊ : ℝ) ^ 2 ≤ Wb ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hWW 2
    have e2 : (⌊Wb⌋₊ : ℝ) * ⌊Tb⌋₊ ≤ Wb * Tb := mul_le_mul hWW hTT (Nat.cast_nonneg _) hWb0
    nlinarith
  · have h := width_product_gen_cliffordT hN hε0 hε1 hL F hF hB
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 45 ≤ 1 / 2 ^ 30) hX3).trans h

theorem lowerWidthStatementGenModel : LowerWidthStatementGenModel :=
  ⟨1 / 2 ^ 27, 2 ^ 21, by positivity, fun _ hK _ hN _ hε0 hε1 hL F hF _ _ hB hTb =>
    widthLower_gen hN hε0 hε1 hL F hF hK hB hTb⟩

theorem lowerWidthStatementGenModelCliffordT : LowerWidthStatementGenModelCliffordT :=
  ⟨1 / 2 ^ 27, 2 ^ 21, by positivity, fun _ hK _ hN _ hε0 hε1 hL F hF _ _ hB hTb =>
    widthLower_gen_cliffordT hN hε0 hε1 hL F hF hK hB hTb⟩

end GenModel

end Graded
