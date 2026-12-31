import GradedSynthesis.Lower.Product
import GradedSynthesis.Closures.CliffordNormalizer.LowerEndpoints

/-!
# Fixed-output dynamic `NoToffoli` lower bounds with five primitive one-qubit Cliffords

This version of the lower bounds of Proposition 10.4 restricts the dynamic circuit
model to fixed data outputs with reusable work wires and peak live width `W`.
This module uses the dynamic predicates and compilation lemmas from Lower.Product,
adds decidability of the Toffoli restriction, and lifts all Clifford+`T` lower bounds
(standalone `tLower`, `gateLower`, `width_main`, `width_product`, `widthLower`, and the full
statements with `W * t_max`) to dynamic `PaperCircuit` programs.
-/

open Matrix

namespace Graded

namespace DynCirc

variable {n : ℕ}

/-- Decidability of `DynCirc.NoToffoli`. -/
def decNoToffoli : (c : DynCirc n) → Decidable c.NoToffoli
  | stop => isTrue trivial
  | prep _ c => decNoToffoli c
  | gate g c =>
    haveI := decNoToffoli c
    inferInstanceAs (Decidable (g.isToffoli = false ∧ c.NoToffoli))
  | meas _ c₀ c₁ =>
    haveI := decNoToffoli c₀
    haveI := decNoToffoli c₁
    inferInstanceAs (Decidable (c₀.NoToffoli ∧ c₁.NoToffoli))
  | reset _ c => decNoToffoli c
  | discard _ c => decNoToffoli c

instance (c : DynCirc n) : Decidable c.NoToffoli := decNoToffoli c

end DynCirc

namespace PaperCircuit

variable {N : ℕ} (p : PaperCircuit N)

instance : Decidable p.NoToffoli := inferInstanceAs (Decidable p.prog.NoToffoli)

end PaperCircuit

namespace Lower

open DynCirc

lemma gate_isToffoli_map {ι κ : Type*} (f : ι → κ) (g : Gate ι) :
    (g.map f).isToffoli = g.isToffoli := by
  cases g <;> rfl

/-- Combined Clifford+`T` compilation specification for dynamic `PaperCircuit` programs. -/
theorem compile_spec_cliffordT {N : ℕ} (p : PaperCircuit N) (hp : p.WF) :
    (p.NoToffoli → p.compile.circ.NoToffoli) ∧
      (∀ (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ), p.compile.Approximates U ε ↔ p.Approximates U ε) ∧
      p.compile.circ.tcount = p.tcount ∧ p.compile.gateCount ≤ 3 * p.gateCount ∧
      p.compile.width = p.peakWidth :=
  ⟨compile_noToffoli p hp, compile_approximates_iff p hp, compile_tcount p hp,
    compile_gateCount_le p hp, compile_width p⟩

/-! ### Standalone dynamic-model Clifford+`T` lower bounds -/

/-- This result holds under the hypotheses of `Graded.Lower.tLower_paper_cliffordT`. **Standalone `T`-count lower bound** for dynamic Clifford+`T` programs (no `Gb`, no `Wb`). -/
theorem tLower_paper_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    {Tb : ℝ} (hTb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).tcount : ℝ) ≤ Tb) :
    1 / 2 ^ 19 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb :=
  tLower_cliffordT hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_noToffoli _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (fun U hU => by rw [compile_tcount _ (hF U hU).1]; exact hTb U hU)

/-- This result holds under the hypotheses of `Graded.Lower.gateLower_paper_cliffordT`. **Standalone operation-count lower bound** for dynamic Clifford+`T` programs (no `Tb`, no `Wb`). -/
theorem gateLower_paper_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    {Gb : ℝ} (hGb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) :
    1 / 2 ^ 18 / 132 * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb := by
  have h := gateLower_cliffordT hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_noToffoli _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (Gb := 3 * Gb) (fun U hU => by
      have h3 : ((F U).compile.gateCount : ℝ) ≤ 3 * (F U).gateCount := by
        exact_mod_cast compile_gateCount_le _ (hF U hU).1
      linarith [hGb U hU])
  linarith

/-- This result holds under the hypotheses of `Graded.Lower.width_main_paper_cliffordT`. **Standalone `W² + W * t_max` lower bound** for dynamic Clifford+`T` programs (no `Gb`). -/
theorem width_main_paper_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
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

/-- This result holds under the hypotheses of `Graded.Lower.width_product_paper_cliffordT`. **Standalone pure-product lower bound (Eq. (318))** for dynamic Clifford+`T` programs
(no `Gb`): `1 / 2^30 * (N² * ℓ) ≤ Wb * Tb` with `peakWidth ≤ Wb`. -/
theorem width_product_paper_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    {Tb Wb : ℝ} (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) :
    1 / 2 ^ 30 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb :=
  width_product_cliffordT hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_noToffoli _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (fun U hU => ⟨by rw [compile_tcount _ (hF U hU).1]; exact (hB U hU).1,
      by rw [compile_width]; exact (hB U hU).2⟩)

/-- This result holds under the hypotheses of `Graded.Lower.widthLower_paper_cliffordT`. **Standalone optimal-`T`-count width lower bound** for dynamic Clifford+`T` programs (no `Gb`). -/
theorem widthLower_paper_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    {K Tb Wb : ℝ} (hK : 0 ≤ K) (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb)
    (hTb : Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε)) :
    min 1 (1 / 2 ^ 27 / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb :=
  widthLower_cliffordT hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_noToffoli _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    hK (fun U hU => ⟨by rw [compile_tcount _ (hF U hU).1]; exact (hB U hU).1,
      by rw [compile_width]; exact (hB U hU).2⟩) hTb

end Lower

/-! ### Dynamic Clifford+`T` headline statements -/

/-- **Clifford+`T` lower bounds in the dynamic model (`PaperCircuit`, `peakWidth`)** with
`Wb² + Wb * Tb`. -/
def LowerStatementPaperModelCliffordT : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb

/-- **The lower bounds of Proposition 10.4 for Clifford+`T` circuits in the dynamic model (`PaperCircuit`, `peakWidth`)**,
directly asserting the pure product `c * (N² * ℓ) ≤ Wb * Tb` (Eq. (318)). -/
def LowerStatementPaperModelCliffordTProduct : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb

/-- **Optimal-`T`-count width lower bound in the dynamic model (`PaperCircuit`, `peakWidth`)**,
with no unused gate-count bound. -/
def LowerWidthStatementPaperModelCliffordT : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε) →
      min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb

namespace Lower

theorem lowerStatementPaperModelCliffordT : LowerStatementPaperModelCliffordT := by
  obtain ⟨c, L₀, hc, h⟩ := lowerStatementCliffordT
  refine ⟨c / 3, L₀, by positivity, fun N hN ε h0 h1 hL F hF Tb Gb Wb hB => ?_⟩
  obtain ⟨hT, hG, hW⟩ := h N hN ε h0 h1 hL (fun U => (F U).compile)
    (fun U hU => ⟨compile_noToffoli _ (hF U hU).1 (hF U hU).2.1,
      (compile_approximates_iff _ (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    Tb (3 * Gb) Wb (fun U hU => by
      obtain ⟨hT, hG, hW⟩ := hB U hU
      refine ⟨?_, ?_, ?_⟩
      · rw [compile_tcount _ (hF U hU).1]; exact hT
      · have h3 : ((F U).compile.gateCount : ℝ) ≤ 3 * (F U).gateCount := by
          exact_mod_cast compile_gateCount_le _ (hF U hU).1
        linarith
      · rw [compile_width]; exact hW)
  have hℓ := one_le_ell h0 h1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hX1 : 0 ≤ (N : ℝ) * Real.sqrt (ell ε) + ell ε :=
    add_nonneg (mul_nonneg hN0 (Real.sqrt_nonneg _)) (by linarith)
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hX2 : 0 ≤ (N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε :=
    add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hlog) (by linarith)
  have hX3 : 0 ≤ (N : ℝ) ^ 2 * ell ε := mul_nonneg (sq_nonneg _) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hc.le hX1]
  · nlinarith [mul_nonneg hc.le hX2]
  · nlinarith [mul_nonneg hc.le hX3]

theorem lowerStatementPaperModelCliffordTProduct : LowerStatementPaperModelCliffordTProduct := by
  refine ⟨1 / 2 ^ 30, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb hB
  have hℓ := one_le_ell hε0 hε1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hT := tLower_paper_cliffordT hN hε0 hε1 hL F hF (fun U hU => (hB U hU).1)
  have hG := gateLower_paper_cliffordT hN hε0 hε1 hL F hF (fun U hU => (hB U hU).2.1)
  have hP := width_product_paper_cliffordT hN hε0 hε1 hL F hF
    (fun U hU => ⟨(hB U hU).1, (hB U hU).2.2⟩)
  refine ⟨?_, ?_, hP⟩
  · have hX : (0 : ℝ) ≤ N * Real.sqrt (ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 19) hX).trans hT
  · have hX : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 18 / 132) hX).trans hG

theorem lowerWidthStatementPaperModelCliffordT : LowerWidthStatementPaperModelCliffordT :=
  ⟨1 / 2 ^ 27, 2 ^ 21, by positivity, fun _ hK _ hN _ hε0 hε1 hL F hF _ _ hB hTb =>
    widthLower_paper_cliffordT hN hε0 hε1 hL F hF hK hB hTb⟩

end Lower

end Graded
