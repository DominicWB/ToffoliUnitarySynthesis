import GradedSynthesis.Sec11.Uni.Block
import GradedSynthesis.Sec11.Uni.StageCost

/-!
# The half-residual terminal program (the terminal choice of the description)

The first-one selector of the graded endgame (`Sec11/Uni/Block.lean`) assigns to label `q < P` the
program compiled for the residual `X_q`. Three rules for the remaining labels (in particular
the all-zero coin string, of weight `2^{-P}`) occur in this project:

| construction | target of the terminal program | bound |
|---|---|---|
| `Layout.tgt` (`Block.lean`, the existence proof) | the zero matrix | `(c/2) 2^{-P}`, `P ≥ 1` |
| `Layout.block_closeS` (`Seq.lean`, the compiler) | the full residual `X_P` | `(c/2) 2^{-P}`, `P ≥ 1` |
| **`Layout.HalfResidual.tgt`** (this file; the description) | `X_P/2` | `(c/4) 2^{-P}`, `P ≥ 0` |

This construction uses the embedding `ιQ`, the actual clean block `blk`, the
residuals `Xr` and the first-one law `sum_firstOne`, and defines the half-target selector `tgt`,
its selected family `Ms`, the label blocks `gq` and the closing residual `Xc`:

* `block_formula`: `F = ∑_{q<P} 2^{-q-1} B_q + 2^{-P} B'_P` for `P < 2^L` (`B'_P` the actual block
  for `X_P/2`);
* `Xc_eq`: `X'_P = X_P − (2/c) B'_P`;
* `block_exact`: for `0 < c`, `‖Ū‖ ≤ 1` and programs with `‖blk X − c X‖ ≤ c/4` on contractions,
  `F = (c/2)(Ū − 2^{-P} X'_P)` with `‖X'_P‖ ≤ 1/2`;
* `block_close`: `‖F − (c/2) Ū‖ ≤ (c/4) 2^{-P}`;
* `P = 0` (`Ms_zero`, `block_close_zero`): the single program for `Ū/2`, within `c/4`;
* `cV_cost`: the forward and actual-adjoint circuits of the combination unitary for these targets
  and their costs (`Layout.cV_cost`, which needs `P ≥ 1`);
* `uniform_construction`, `graded_uniform_of_compiler`: the graded endgame with this terminal
  (the proof with `block_close` replaced).

The eager and lazy compilers do not return the half-target circuit.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Layout

namespace HalfResidual

variable {k a : ℕ}

variable (prog : Op (Fin k) → Op (Q k a))

variable (c : ℝ) (Ub : Op (Fin k)) (P L : ℕ)

/-- The target assigned to a label: `X_q` for `q < P`, and `X_P / 2` otherwise. -/
noncomputable def tgt (x : Bits (Fin L)) : Op (Fin k) :=
  if labelDec x < P then Xr prog c Ub (labelDec x) else (1 / 2 : ℂ) • Xr prog c Ub P

/-- The program selected by the coin string `s`. -/
noncomputable def Ms (s : Bits (Fin P)) : Op (Q k a) :=
  prog (tgt prog c Ub P L (binEnc L (firstOne P s)))

/-- The block for the label position `q`. -/
noncomputable def gq (q : ℕ) : Op (Fin k) :=
  if q < P then blk prog (Xr prog c Ub q) else blk prog ((1 / 2 : ℂ) • Xr prog c Ub P)

/-- The closing residual `X'_P = 2 (X_P/2 − B'_P/c) = X_P − 2 B'_P/c`, where `B'_P` is the actual
block of the program for `X_P/2`. -/
noncomputable def Xc : Op (Fin k) := resid c (blk prog) ((1 / 2 : ℂ) • Xr prog c Ub P) 1

variable {prog c Ub P L}

lemma block_Ms (hPL : P < 2 ^ L) (s : Bits (Fin P)) :
    ιQᴴ * Ms prog c Ub P L s * ιQ = gq prog c Ub P (firstOne P s) := by
  have hq : firstOne P s < 2 ^ L := lt_of_le_of_lt (firstOne_le P s) hPL
  simp only [Ms, tgt, gq, labelDec_binEnc hq]
  split_ifs <;> rfl

/-- The targets are contractions, for `0 < c`, `‖Ū‖ ≤ 1` and programs with
`‖blk X − c X‖ ≤ c/4` whenever `‖X‖ ≤ 1`. -/
lemma norm_tgt_le (hc : 0 < c) (hprog : ∀ X : Op (Fin k), ‖X‖ ≤ 1 →
      ‖blk prog X - ((c : ℝ) : ℂ) • X‖ ≤ c / 4) (hUb : ‖Ub‖ ≤ 1) (x : Bits (Fin L)) :
    ‖tgt prog c Ub P L x‖ ≤ 1 := by
  have hall := (residual_telescope hc (blk prog) hprog Ub hUb).1
  unfold tgt
  split_ifs
  · exact hall _
  · have h : ‖Xr prog c Ub P‖ ≤ 1 := hall P
    rw [norm_smul]
    norm_num
    linarith

/-- **The block formula.** -/
theorem block_formula (hPL : P < 2 ^ L) :
    ((1 / 2 : ℂ) ^ P) • (ιQᴴ * (∑ s, Ms prog c Ub P L s) * ιQ) =
      ∑ q ∈ Finset.range P, (((2 : ℝ) ^ (q + 1))⁻¹ : ℂ) • blk prog (Xr prog c Ub q) +
        ((1 / 2 : ℂ) ^ P) • blk prog ((1 / 2 : ℂ) • Xr prog c Ub P) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [block_Ms hPL]
  rw [sum_firstOne P (gq prog c Ub P), smul_add, Finset.smul_sum]
  have hgP : gq prog c Ub P P = blk prog ((1 / 2 : ℂ) • Xr prog c Ub P) := by simp [gq]
  rw [hgP]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  have hq' : q < P := Finset.mem_range.1 hq
  have hg : gq prog c Ub P q = blk prog (Xr prog c Ub q) := by simp [gq, hq']
  rw [hg, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  push_cast
  obtain ⟨m, hm⟩ : ∃ m, P = q + 1 + m := ⟨P - q - 1, by omega⟩
  have hm' : P - q - 1 = m := by omega
  rw [hm', hm, pow_add, one_div, inv_pow, inv_pow, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero m (two_ne_zero : (2 : ℂ) ≠ 0)), mul_one]

/-- **The exact block identity.** For `0 < c`, `‖Ū‖ ≤ 1`, `P < 2^L` and programs with
`‖blk X − c X‖ ≤ c/4` whenever `‖X‖ ≤ 1`, the clean block is `(c/2)(Ū − 2^{-P} X'_P)` with
`‖X'_P‖ ≤ 1/2`. -/
theorem block_exact (hc : 0 < c)
    (hprog : ∀ X : Op (Fin k), ‖X‖ ≤ 1 → ‖blk prog X - ((c : ℝ) : ℂ) • X‖ ≤ c / 4)
    (hUb : ‖Ub‖ ≤ 1) (hPL : P < 2 ^ L) :
    ((1 / 2 : ℂ) ^ P) • (ιQᴴ * (∑ s, Ms prog c Ub P L s) * ιQ) =
        ((c / 2 : ℝ) : ℂ) • (Ub - (((2 : ℝ) ^ P)⁻¹ : ℂ) • Xc prog c Ub P) ∧
      ‖Xc prog c Ub P‖ ≤ 1 / 2 := by
  obtain ⟨hall, -, htel⟩ := residual_telescope hc (blk prog) hprog Ub hUb
  set Y : Op (Fin k) := (1 / 2 : ℂ) • Xr prog c Ub P with hYdef
  have hY : ‖Y‖ ≤ 1 := by
    have h : ‖Xr prog c Ub P‖ ≤ 1 := hall P
    rw [hYdef, norm_smul]
    norm_num
    linarith
  obtain ⟨-, hhalfY, htelY⟩ := residual_telescope hc (blk prog) hprog Y hY
  refine ⟨?_, hhalfY 0⟩
  rw [block_formula hPL]
  have hT1 := htelY 1
  rw [Finset.sum_range_one] at hT1
  have hB : blk prog Y = ((c / 2 : ℝ) : ℂ) • (Xr prog c Ub P - Xc prog c Ub P) := by
    change (((2 : ℝ) ^ (0 + 1))⁻¹ : ℂ) • blk prog Y =
      ((c / 2 : ℝ) : ℂ) • (Y - (((2 : ℝ) ^ 1)⁻¹ : ℂ) • Xc prog c Ub P) at hT1
    rw [hYdef] at hT1 ⊢
    linear_combination (norm := module) (2 : ℂ) • hT1
  have hT' : ∑ q ∈ Finset.range P, (((2 : ℝ) ^ (q + 1))⁻¹ : ℂ) • blk prog (Xr prog c Ub q) =
      ((c / 2 : ℝ) : ℂ) • (Ub - (((2 : ℝ) ^ P)⁻¹ : ℂ) • Xr prog c Ub P) := htel P
  rw [← hYdef, hT', hB]
  simp only [one_div, inv_pow]
  module

/-- **The block is within `(c/4) 2^{-P}` of `(c/2) Ū`** for `0 < c`, `‖Ū‖ ≤ 1`, `P < 2^L` and
programs with `‖blk X − c X‖ ≤ c/4` whenever `‖X‖ ≤ 1`. -/
theorem block_close (hc : 0 < c)
    (hprog : ∀ X : Op (Fin k), ‖X‖ ≤ 1 → ‖blk prog X - ((c : ℝ) : ℂ) • X‖ ≤ c / 4)
    (hUb : ‖Ub‖ ≤ 1) (hPL : P < 2 ^ L) :
    ‖((1 / 2 : ℂ) ^ P) • (ιQᴴ * (∑ s, Ms prog c Ub P L s) * ιQ) - ((c / 2 : ℝ) : ℂ) • Ub‖ ≤
      c / 4 * (1 / 2) ^ P := by
  obtain ⟨hF, hXc⟩ := block_exact hc hprog hUb hPL
  rw [hF]
  have e : ((c / 2 : ℝ) : ℂ) • (Ub - (((2 : ℝ) ^ P)⁻¹ : ℂ) • Xc prog c Ub P) -
      ((c / 2 : ℝ) : ℂ) • Ub =
        -((((c / 2 : ℝ) : ℂ) * (((2 : ℝ) ^ P)⁻¹ : ℂ)) • Xc prog c Ub P) := by
    rw [smul_sub, smul_smul]; abel
  have hs : ‖((c / 2 : ℝ) : ℂ) * (((2 : ℝ) ^ P)⁻¹ : ℂ)‖ = c / 2 * (1 / 2) ^ P := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_inv, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num), one_div, inv_pow]
  rw [e, norm_neg, norm_smul, hs]
  have h0 : (0 : ℝ) ≤ c / 2 * (1 / 2) ^ P := mul_nonneg (by linarith) (by positivity)
  calc c / 2 * (1 / 2) ^ P * ‖Xc prog c Ub P‖ ≤ c / 2 * (1 / 2) ^ P * (1 / 2) :=
        mul_le_mul_of_nonneg_left hXc h0
    _ = c / 4 * (1 / 2) ^ P := by ring

/-- **The closing residual** `X'_P = X_P − (2/c) B'_P`, `B'_P` the actual block for `X_P/2`. -/
lemma Xc_eq : Xc prog c Ub P =
    Xr prog c Ub P - ((2 * c⁻¹ : ℝ) : ℂ) • blk prog ((1 / 2 : ℂ) • Xr prog c Ub P) := by
  show (2 : ℂ) • ((1 / 2 : ℂ) • Xr prog c Ub P -
      ((c⁻¹ : ℝ) : ℂ) • blk prog ((1 / 2 : ℂ) • Xr prog c Ub P)) = _
  rw [smul_sub, smul_smul, smul_smul]
  push_cast
  norm_num

/-- **`P = 0`**: every coin string (there is one) selects the program for `Ū/2`. -/
lemma Ms_zero (s : Bits (Fin 0)) : Ms prog c Ub 0 L s = prog ((1 / 2 : ℂ) • Ub) := by
  simp only [Ms, tgt, firstOne, labelDec_binEnc (Nat.pow_pos (by norm_num) : 0 < 2 ^ L),
    lt_irrefl, if_false]
  rfl

/-- **`P = 0`**: the block of the single program for `Ū/2` is within `c/4` of `(c/2) Ū`. -/
theorem block_close_zero (hc : 0 < c)
    (hprog : ∀ X : Op (Fin k), ‖X‖ ≤ 1 → ‖blk prog X - ((c : ℝ) : ℂ) • X‖ ≤ c / 4)
    (hUb : ‖Ub‖ ≤ 1) :
    ‖((1 / 2 : ℂ) ^ 0) • (ιQᴴ * (∑ s, Ms prog c Ub 0 L s) * ιQ) - ((c / 2 : ℝ) : ℂ) • Ub‖ ≤
      c / 4 := by
  have h := block_close hc hprog hUb (P := 0) (L := L) (Nat.pow_pos (by norm_num))
  simpa using h

/-- **The combination unitary for the half-residual targets**: forward and actual-adjoint
circuits and their costs, from the generic `Layout.cV_cost` (which needs `P ≥ 1`). -/
theorem cV_cost (F : FixedAccuracyCompiler) {q P : ℕ} (hq : F.q₀ ≤ q) (hP : 1 ≤ P)
    {c : ℝ} (hc : 0 < c)
    (hprog : ∀ X : Op (Fin q), ‖X‖ ≤ 1 →
      ‖blk (F.prog (Fin q)) X - ((c : ℝ) : ℂ) • X‖ ≤ c / 4)
    {Ub : Op (Fin q)} (hUb : ‖Ub‖ ≤ 1) :
    ∃ (t : ℕ) (cf ca : Circ ((Fin (Nat.clog 2 (P + 1)) ⊕
        Q q (F.work (Fintype.card (Fin q)))) ⊕ Fin t)),
      Implements (cV (P := P) cf) Eg
        (Hc * selectOp (Ms (F.prog (Fin q)) c Ub P (Nat.clog 2 (P + 1))) * Hc) ∧
      Implements (cV (P := P) ca) Eg
        (Hc * selectOp (Ms (F.prog (Fin q)) c Ub P (Nat.clog 2 (P + 1))) * Hc)ᴴ ∧
      ((cV (P := P) cf).tcount : ℝ) ≤ 12 * P + 4 + F.C₀ * (2 ^ q * Real.sqrt (2 * P)) ∧
      ((cV (P := P) ca).tcount : ℝ) ≤ 12 * P + 4 + F.C₀ * (2 ^ q * Real.sqrt (2 * P)) ∧
      (Fintype.card (G q P (Nat.clog 2 (P + 1)) t (F.work (Fintype.card (Fin q)))) : ℝ) ≤
        F.C₀ * (2 ^ q * Real.sqrt (2 * P)) + 3 * P + F.C₀ * 2 ^ q :=
  Layout.cV_cost F hq hP (tgt (F.prog (Fin q)) c Ub P (Nat.clog 2 (P + 1)))
    (fun x => norm_tgt_le hc hprog hUb x)

end HalfResidual

end Layout

end Graded
