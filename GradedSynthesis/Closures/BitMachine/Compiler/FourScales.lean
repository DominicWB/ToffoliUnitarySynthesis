import GradedSynthesis.Closures.BitMachine.Language.BitLib
import GradedSynthesis.Closures.BitMachine.Language.DyadicMach
import GradedSynthesis.Closures.BitMachine.Compiler.CanonLayout
import GradedSynthesis.Closures.BitMachine.Compiler.RandAndLeaf

/-!
# Exact 4-scale dyadic node evaluator and Section 8.2 bottom-up bit-length invariant

Implements the exact four-scale node map of Section 4.2 in `BitWhile.DetProg`:

* **Pure dyadic node algebra**: `asmScaledD`, `scaleGaussD`, `hdCpartD`, `ppMatD`, `oProdD`,
  `fmapD`, `gmapD`, `nodeBlkD`, together with exact semantic equivalence to `Sec2.Gmap`,
  `Round.blk`, uniform contraction bounds (`‖·‖ ≤ 1`) at every intermediate product, and exact
  common exponent `botExp q h ≤ CompilerMath.bBot 2 20 q h` (Section 8.2, independent of input
  precision).
* **Certified `BitWhile.DetProg` subroutines**: `progOneD`, `progAsmScaledD`, `progScaleGaussD`,
  `progHdCpartD`, `progPpMatD`, `progNegIBlk01`, `progFmapD`, `progCombineGmap`, `progGmapD`, and
  `progEvalNode4Scale`, each with `*_mods`, explicit polynomial `cost*`, and `DetSpec` proofs.
-/

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded.CompileV3

open BitWhile

/-! ## Section 1: Pure dyadic four-scale node algebra and semantic / norm / Section 8.2 theorems -/

section PureNode4Scale

/-- Identity `DyadicMat N` with common exponent `0`. -/
def oneD (N : ℕ) : DyadicMat N :=
  fun i j => if i = j then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩

lemma oneD_e (N : ℕ) (i j : Fin N) : (oneD N i j).e = 0 := by
  unfold oneD; split_ifs <;> rfl

lemma oneD_toMat (N : ℕ) : (oneD N).toMat = (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  simp only [DyadicMat.toMat, Matrix.of_apply, oneD, Matrix.one_apply]
  split_ifs <;> simp [DyadicC.toComplex]

lemma oneD_maxBitLen_le (N : ℕ) : (oneD N).maxBitLen ≤ 2 := by
  unfold DyadicMat.maxBitLen
  refine Finset.sup_le fun p _ => ?_
  unfold oneD DyadicC.coordBitLen
  split_ifs
  · simp [nat_size_one]
  · simp

/-- Exact dyadic block assembly scaled by `2 ^ (-sh)`: entry `(r, s)` reads cell
`(r % R, s % R)` at position `(r / R, s / R)` and adds `sh` to `.e`. -/
def asmScaledD {R N : ℕ} (hR : 0 < R) (C : Fin R → Fin R → DyadicMat N) (sh : ℕ) :
    DyadicMat (R * N) :=
  fun r s =>
    let i : Fin R := ⟨r.val % R, Nat.mod_lt _ hR⟩
    let j : Fin R := ⟨s.val % R, Nat.mod_lt _ hR⟩
    let x : Fin N := ⟨r.val / R, Nat.div_lt_of_lt_mul (by linarith [r.isLt])⟩
    let y : Fin N := ⟨s.val / R, Nat.div_lt_of_lt_mul (by linarith [s.isLt])⟩
    let c := C i j x y
    ⟨c.re, c.im, c.e + sh⟩

lemma asmScaledD_e {R N : ℕ} (hR : 0 < R) (C : Fin R → Fin R → DyadicMat N) (sh E : ℕ)
    (hE : ∀ i j x y, (C i j x y).e = E) (r s : Fin (R * N)) :
    (asmScaledD hR C sh r s).e = E + sh := by
  simp [asmScaledD, hE]

lemma asmScaledD_toComplex {R N : ℕ} (hR : 0 < R) (C : Fin R → Fin R → DyadicMat N) (sh : ℕ)
    (r s : Fin (R * N)) :
    (asmScaledD hR C sh r s).toComplex =
      ((1 / 2 : ℝ) ^ sh : ℂ) *
        (C ⟨r.val % R, Nat.mod_lt _ hR⟩ ⟨s.val % R, Nat.mod_lt _ hR⟩
           ⟨r.val / R, Nat.div_lt_of_lt_mul (by linarith [r.isLt])⟩
           ⟨s.val / R, Nat.div_lt_of_lt_mul (by linarith [s.isLt])⟩).toComplex := by
  unfold asmScaledD DyadicC.toComplex
  dsimp only
  rw [pow_add]
  push_cast
  rw [_root_.one_div_pow]
  have h1 : (2 : ℂ) ^ sh ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (2 : ℂ) ^ (C ⟨r.val % R, Nat.mod_lt _ hR⟩ ⟨s.val % R, Nat.mod_lt _ hR⟩
      ⟨r.val / R, Nat.div_lt_of_lt_mul (by linarith [r.isLt])⟩
      ⟨s.val / R, Nat.div_lt_of_lt_mul (by linarith [s.isLt])⟩).e ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  field_simp [h1, h2]

/-- Exact Gaussian integer scaling `(reS + imS * i) • A` preserving common exponent. -/
def scaleGaussD {M : ℕ} (A : DyadicMat M) (reS imS : ℤ) : DyadicMat M :=
  fun r s =>
    let d := A r s
    ⟨reS * d.re - imS * d.im, reS * d.im + imS * d.re, d.e⟩

lemma scaleGaussD_e {M : ℕ} (A : DyadicMat M) (reS imS : ℤ) (r s : Fin M) :
    (scaleGaussD A reS imS r s).e = (A r s).e := rfl

lemma scaleGaussD_toMat {M : ℕ} (A : DyadicMat M) (reS imS : ℤ) :
    (scaleGaussD A reS imS).toMat = ((reS : ℂ) + (imS : ℂ) * Complex.I) • A.toMat := by
  ext r s
  simp only [DyadicMat.toMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    scaleGaussD, DyadicC.toComplex]
  have hne : (2 : ℂ) ^ (A r s).e ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp [hne]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Canonical bijection `Fin M ⊕ Fin M ≃ Fin (2 * M)` mapping grade 0 (`inl`) to `0 .. M - 1`
and grade 1 (`inr`) to `M .. 2 * M - 1`. -/
def sumFinEquiv (M : ℕ) : Fin M ⊕ Fin M ≃ Fin (2 * M) where
  toFun
    | .inl a => ⟨a.val, by omega⟩
    | .inr b => ⟨M + b.val, by omega⟩
  invFun k :=
    if h : k.val < M then .inl ⟨k.val, h⟩
    else .inr ⟨k.val - M, by omega⟩
  left_inv x := by
    cases x with
    | inl a => simp [a.isLt]
    | inr b =>
      have hn : ¬ M + b.val < M := by omega
      simp [hn]
  right_inv k := by
    by_cases h : k.val < M
    · simp [h]
    · simp [h]; apply Fin.ext; simp; omega

/-- Colour-`t` part of a `Fin M × Fin M` matrix on the low `hc` bits. -/
def cpartFin {M : ℕ} (hc t : ℕ) (B : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun r s => if (r.val % 2 ^ hc) ^^^ (s.val % 2 ^ hc) = t then B r s else 0

/-- Exact dyadic Hermitian dilation `Hd (cpartFin hc t B)` on `Fin (2 * M)` with common exponent `E`. -/
def hdCpartD {M : ℕ} (hc t : ℕ) (B : DyadicMat M) (E : ℕ) : DyadicMat (2 * M) :=
  fun r c =>
    if hr : r.val < M then
      if hc_ge : M ≤ c.val then
        let a : Fin M := ⟨r.val, hr⟩
        let b : Fin M := ⟨c.val - M, by omega⟩
        if (a.val % 2 ^ hc) ^^^ (b.val % 2 ^ hc) = t then B a b else ⟨0, 0, E⟩
      else ⟨0, 0, E⟩
    else
      if hc_lt : c.val < M then
        let a : Fin M := ⟨r.val - M, by omega⟩
        let b : Fin M := ⟨c.val, hc_lt⟩
        if (a.val % 2 ^ hc) ^^^ (b.val % 2 ^ hc) = t then conjD (B b a) else ⟨0, 0, E⟩
      else ⟨0, 0, E⟩

lemma hdCpartD_e {M : ℕ} (hc t : ℕ) (B : DyadicMat M) (E : ℕ)
    (hE : ∀ i j, (B i j).e = E) (r c : Fin (2 * M)) :
    (hdCpartD hc t B E r c).e = E := by
  unfold hdCpartD
  dsimp only
  split_ifs <;> simp [conjD, hE]

lemma hdCpartD_toMat {M : ℕ} (hc t : ℕ) (B : DyadicMat M) (E : ℕ) :
    (hdCpartD hc t B E).toMat =
      Matrix.reindex (sumFinEquiv M) (sumFinEquiv M) (Sec2.Hd (cpartFin hc t B.toMat)) := by
  ext r c
  simp only [DyadicMat.toMat, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    hdCpartD, sumFinEquiv, Equiv.coe_fn_symm_mk]
  by_cases hr : r.val < M <;> by_cases hc_lt : c.val < M
  · have hnge : ¬ M ≤ c.val := by omega
    simp [hr, hc_lt, hnge, Sec2.Hd, DyadicC.toComplex]
  · have hge : M ≤ c.val := by omega
    simp only [hr, hge, hc_lt, ↓reduceDIte, Sec2.Hd, Matrix.fromBlocks_apply₁₂, cpartFin,
      Matrix.of_apply]
    split_ifs <;> simp [DyadicC.toComplex]
  · simp only [hr, hc_lt, ↓reduceDIte, Sec2.Hd, Matrix.fromBlocks_apply₂₁, cpartFin,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    have hcomm : (c.val % 2 ^ hc) ^^^ ((r.val - M) % 2 ^ hc) =
        ((r.val - M) % 2 ^ hc) ^^^ (c.val % 2 ^ hc) := Nat.xor_comm _ _
    rw [hcomm]
    split_ifs
    · exact conjD_toComplex _
    · simp [DyadicC.toComplex]
  · simp [hr, hc_lt, Sec2.Hd, DyadicC.toComplex]

/-- First factor `I + i Y` with common exponent `E`. -/
def ppF1D {K : ℕ} (Y : DyadicMat K) (E : ℕ) : DyadicMat K :=
  fun i j =>
    let d := Y i j
    if i = j then ⟨(2 : ℤ) ^ E - d.im, d.re, E⟩ else ⟨-d.im, d.re, E⟩

/-- Second factor `I - Y² / 2` with common exponent `2 * E + 1`. -/
def ppF2D {K : ℕ} (Y2 : DyadicMat K) (E : ℕ) : DyadicMat K :=
  fun i j =>
    let d := Y2 i j
    if i = j then ⟨(2 : ℤ) ^ (2 * E + 1) - d.re, -d.im, 2 * E + 1⟩
    else ⟨-d.re, -d.im, 2 * E + 1⟩

/-- Exact dyadic polynomial factor `P(Y) = (I + iY)(I - Y²/2)` with common exponent `3 * E + 1`. -/
def ppMatD {K : ℕ} (Y : DyadicMat K) (E : ℕ) : DyadicMat K :=
  matMulD (ppF1D Y E) (ppF2D (matMulD Y Y) E)

lemma ppF1D_e {K : ℕ} (Y : DyadicMat K) (E : ℕ) (i j : Fin K) : (ppF1D Y E i j).e = E := by
  unfold ppF1D; split_ifs <;> rfl

lemma ppF2D_e {K : ℕ} (Y2 : DyadicMat K) (E : ℕ) (i j : Fin K) :
    (ppF2D Y2 E i j).e = 2 * E + 1 := by
  unfold ppF2D; split_ifs <;> rfl

lemma ppF1D_toMat {K : ℕ} (Y : DyadicMat K) (E : ℕ) (hE : ∀ i j, (Y i j).e = E) :
    (ppF1D Y E).toMat = (1 : Matrix (Fin K) (Fin K) ℂ) + Complex.I • Y.toMat := by
  ext i j
  simp only [DyadicMat.toMat, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, ppF1D, DyadicC.toComplex, hE i j]
  have hne : (2 : ℂ) ^ E ≠ 0 := pow_ne_zero _ (by norm_num)
  split_ifs <;> (push_cast; field_simp [hne]; ring_nf; rw [Complex.I_sq]; ring)

lemma ppF2D_toMat {K : ℕ} (Y2 : DyadicMat K) (E : ℕ) (hE : ∀ i j, (Y2 i j).e = 2 * E) :
    (ppF2D Y2 E).toMat = (1 : Matrix (Fin K) (Fin K) ℂ) - (1 / 2 : ℂ) • Y2.toMat := by
  ext i j
  simp only [DyadicMat.toMat, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, ppF2D, DyadicC.toComplex, hE i j]
  have hne : (2 : ℂ) ^ (2 * E) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow : (2 : ℂ) ^ (2 * E + 1) = (2 : ℂ) ^ (2 * E) * 2 := by rw [pow_succ]
  split_ifs <;> (push_cast; rw [hpow]; field_simp [hne]; ring)

lemma matMaxExp_eq_of_const {K : ℕ} (hK : 0 < K) (A : DyadicMat K) (E : ℕ)
    (hE : ∀ i j, (A i j).e = E) : matMaxExp A = E := by
  unfold matMaxExp
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_; rw [hE]
  · have hmem : ((⟨0, hK⟩ : Fin K), (⟨0, hK⟩ : Fin K)) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.le_sup (f := fun p : Fin K × Fin K => (A p.1 p.2).e) hmem
    rwa [hE] at hle

lemma ppMatD_e {K : ℕ} (hK : 0 < K) (Y : DyadicMat K) (E : ℕ) :
    ∀ i j, (ppMatD Y E i j).e = 3 * E + 1 := by
  intro i j
  unfold ppMatD
  rw [matMulD_e, matMaxExp_eq_of_const hK (ppF1D Y E) E (ppF1D_e Y E),
    matMaxExp_eq_of_const hK (ppF2D (matMulD Y Y) E) (2 * E + 1) (ppF2D_e _ E)]
  omega

lemma ppMatD_toMat {K : ℕ} (hK : 0 < K) (Y : DyadicMat K) (E : ℕ) (hE : ∀ i j, (Y i j).e = E) :
    (ppMatD Y E).toMat = Sec2.Pp Y.toMat := by
  unfold ppMatD Sec2.Pp
  rw [matMulD_toMat, ppF1D_toMat Y E hE, ppF2D_toMat (matMulD Y Y) E, matMulD_toMat]
  intro i j
  rw [matMulD_e, matMaxExp_eq_of_const hK Y E hE]
  omega

/-- Partial ordered product `P(Y_{k-1}) ⋯ P(Y_0)` for `k` colour steps. -/
def oProdPartialD {M : ℕ} (hc : ℕ) (B : DyadicMat M) (E : ℕ) : ℕ → DyadicMat (2 * M)
  | 0 => oneD (2 * M)
  | k + 1 => matMulD (ppMatD (hdCpartD hc k B E) E) (oProdPartialD hc B E k)

lemma oProdPartialD_e {M : ℕ} (hM : 0 < M) (hc : ℕ) (B : DyadicMat M) (E : ℕ) :
    ∀ k i j, (oProdPartialD hc B E k i j).e = k * (3 * E + 1) := by
  intro k
  induction k with
  | zero => intro i j; simp [oProdPartialD, oneD_e]
  | succ k ih =>
    intro i j
    unfold oProdPartialD
    rw [matMulD_e, matMaxExp_eq_of_const (by omega) _ (3 * E + 1) (ppMatD_e (by omega) _ E),
      matMaxExp_eq_of_const (by omega) _ (k * (3 * E + 1)) ih]
    ring

/-- Full ordered product `P(Y_{2^hc - 1}) ⋯ P(Y_0)` on `Fin (2 * M)`. -/
def oProdD {M : ℕ} (hc : ℕ) (B : DyadicMat M) (E : ℕ) : DyadicMat (2 * M) :=
  oProdPartialD hc B E (2 ^ hc)

/-- Extract `(-i) • blk01 P` from `P : DyadicMat (2 * M)` into `DyadicMat M`. -/
def negIBlk01D {M : ℕ} (P : DyadicMat (2 * M)) : DyadicMat M :=
  fun i j =>
    let d := P ⟨i.val, by omega⟩ ⟨M + j.val, by omega⟩
    ⟨d.im, -d.re, d.e⟩

lemma negIBlk01D_e {M : ℕ} (P : DyadicMat (2 * M)) (E : ℕ) (hE : ∀ r c, (P r c).e = E)
    (i j : Fin M) : (negIBlk01D P i j).e = E := hE _ _

lemma negIBlk01D_toMat {M : ℕ} (P : DyadicMat (2 * M)) :
    (negIBlk01D P).toMat =
      (-Complex.I) • Sec2.blk01 (Matrix.reindex (sumFinEquiv M).symm (sumFinEquiv M).symm P.toMat) := by
  ext i j
  simp only [DyadicMat.toMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Sec2.blk01_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    sumFinEquiv, Equiv.coe_fn_mk, negIBlk01D, DyadicC.toComplex]
  have hne : (2 : ℂ) ^ (P ⟨i.val, by omega⟩ ⟨M + j.val, by omega⟩).e ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  push_cast
  field_simp [hne]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Exact dyadic graded map `𝓕(B)` with common exponent `2^hc * (3 * E + 1)`. -/
def fmapD {M : ℕ} (hc : ℕ) (B : DyadicMat M) (E : ℕ) : DyadicMat M :=
  negIBlk01D (oProdD hc B E)

lemma fmapD_e {M : ℕ} (hM : 0 < M) (hc : ℕ) (B : DyadicMat M) (E : ℕ) (i j : Fin M) :
    (fmapD hc B E i j).e = 2 ^ hc * (3 * E + 1) :=
  oProdPartialD_e hM hc B E (2 ^ hc) _ _

/-- Exact four-scale combination `(12 F₀ - F₁ - F₂ - F₃) / 16` from four common-exponent matrices. -/
def combineGmapD {M : ℕ} (F0 F1 F2 F3 : DyadicMat M) : DyadicMat M :=
  fun i j =>
    let d0 := F0 i j; let d1 := F1 i j; let d2 := F2 i j; let d3 := F3 i j
    ⟨12 * d0.re - d1.re - d2.re - d3.re,
     12 * d0.im - d1.im - d2.im - d3.im,
     d0.e + 4⟩

lemma combineGmapD_e {M : ℕ} (F0 F1 F2 F3 : DyadicMat M) (E : ℕ)
    (h0 : ∀ i j, (F0 i j).e = E) (i j : Fin M) :
    (combineGmapD F0 F1 F2 F3 i j).e = E + 4 := by
  simp [combineGmapD, h0]

lemma combineGmapD_toMat {M : ℕ} (F0 F1 F2 F3 : DyadicMat M) (E : ℕ)
    (h0 : ∀ i j, (F0 i j).e = E) (h1 : ∀ i j, (F1 i j).e = E)
    (h2 : ∀ i j, (F2 i j).e = E) (h3 : ∀ i j, (F3 i j).e = E) :
    (combineGmapD F0 F1 F2 F3).toMat =
      (1 / 16 : ℂ) • ((12 : ℂ) • F0.toMat - F1.toMat - F2.toMat - F3.toMat) := by
  ext i j
  simp only [DyadicMat.toMat, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    combineGmapD, DyadicC.toComplex, h0 i j, h1 i j, h2 i j, h3 i j]
  have hne : (2 : ℂ) ^ E ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow : (2 : ℂ) ^ (E + 4) = (2 : ℂ) ^ E * 16 := by rw [pow_add]; norm_num
  push_cast
  rw [hpow]
  field_simp [hne]
  ring

/-- Exact dyadic four-scale map `𝒢(B)` with common exponent `2^hc * (3 * E + 1) + 4`. -/
def gmapD {M : ℕ} (hc : ℕ) (B : DyadicMat M) (E : ℕ) : DyadicMat M :=
  combineGmapD
    (fmapD hc (scaleGaussD B 1 0) E)
    (fmapD hc (scaleGaussD B 2 0) E)
    (fmapD hc (scaleGaussD B 1 1) E)
    (fmapD hc (scaleGaussD B 1 (-1)) E)

lemma gmapD_e {M : ℕ} (hM : 0 < M) (hc : ℕ) (B : DyadicMat M) (E : ℕ) (i j : Fin M) :
    (gmapD hc B E i j).e = 2 ^ hc * (3 * E + 1) + 4 :=
  combineGmapD_e _ _ _ _ _ (fmapD_e hM hc _ E) i j

/-- Complete dyadic internal node block `Vᴴ 𝒢(2 α [C_c]) W`. -/
def nodeBlkD {R N : ℕ} (hR : 0 < R) (hc jc : ℕ) (V W : DyadicMat (R * N))
    (C : Fin R → Fin R → DyadicMat N) (e_h : ℕ) : DyadicMat (R * N) :=
  let B := asmScaledD hR C (jc + 1)
  let G := gmapD hc B (e_h + jc + 1)
  matMulD (matMulD (matConjTransD V) G) W

/-! ### Exact bridge to `Sec2.oProd`, `Sec2.Fmap`, `Sec2.Gmap`, and `Round.blk` -/

lemma grpLC_fiber_card {q h : ℕ} (hq : 4095 ≤ q) (c : Sec2.Col (Round.hcL q h)) :
    (Finset.univ.filter fun i : Fin ((Round.shp q).R h) => grpLC hq h i = c).card =
      2 ^ Round.jcL q h := by
  have hsum : Round.hcL q h + Round.jcL q h = Round.uB q h := Round.hc_add_jc hq h
  have hcval_lt : Sec2.cval c < 2 ^ Round.hcL q h := by
    change CompilerMath.maskOfBits c < 2 ^ Round.hcL q h
    exact CompilerMath.maskOfBits_lt c
  have hR_eq : (Round.shp q).R h = 2 ^ Round.uB q h := rfl
  have hbij : (Finset.univ.filter fun i : Fin ((Round.shp q).R h) => grpLC hq h i = c).card =
      (Finset.univ : Finset (Fin (2 ^ Round.jcL q h))).card := by
    refine Finset.card_bij
      (fun i _ => ⟨i.val / 2 ^ Round.hcL q h, by
        have hi : i.val < 2 ^ Round.hcL q h * 2 ^ Round.jcL q h := by
          rw [← pow_add, hsum]; exact i.isLt
        exact Nat.div_lt_of_lt_mul hi⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : grpLC hq h i₁ = c := (Finset.mem_filter.1 hi₁).2
      have h2 : grpLC hq h i₂ = c := (Finset.mem_filter.1 hi₂).2
      have hdiv : i₁.val / 2 ^ Round.hcL q h = i₂.val / 2 ^ Round.hcL q h := congrArg Fin.val heq
      have hmod : i₁.val % 2 ^ Round.hcL q h = i₂.val % 2 ^ Round.hcL q h := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases hj : j < Round.hcL q h
        · simp only [hj, decide_true, Bool.true_and]
          have hb1 := congrFun h1 ⟨j, hj⟩
          have hb2 := congrFun h2 ⟨j, hj⟩
          rw [grpLC_apply] at hb1 hb2
          exact hb1.trans hb2.symm
        · simp [hj]
      apply Fin.ext
      rw [← Nat.mod_add_div i₁.val (2 ^ Round.hcL q h),
          ← Nat.mod_add_div i₂.val (2 ^ Round.hcL q h), hmod, hdiv]
    · intro k _
      have hlt : Sec2.cval c + k.val * 2 ^ Round.hcL q h < (Round.shp q).R h := by
        rw [hR_eq, ← hsum, pow_add]
        have hk1 : k.val + 1 ≤ 2 ^ Round.jcL q h := k.isLt
        have hmul : (k.val + 1) * 2 ^ Round.hcL q h ≤ 2 ^ Round.jcL q h * 2 ^ Round.hcL q h :=
          Nat.mul_le_mul_right _ hk1
        nlinarith
      refine ⟨⟨Sec2.cval c + k.val * 2 ^ Round.hcL q h, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext b
        rw [grpLC_apply]
        dsimp only
        rw [Nat.add_comm, Nat.mul_comm k.val _, Nat.testBit_two_pow_mul_add _ hcval_lt,
          if_pos b.isLt]
        change (CompilerMath.maskOfBits c).testBit b.val = c b
        rw [CompilerMath.testBit_maskOfBits, dif_pos b.isLt]
      · apply Fin.ext
        simp only [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ Round.hcL q h),
          Nat.div_eq_of_lt hcval_lt, zero_add]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- This result holds under the hypotheses of `Graded.CompileV3.norm_cpart_asmScaled_le`. Exact colour-part contraction bound for `asmScaledD` with contraction children. -/
lemma norm_cpart_asmScaled_le {q h : ℕ} (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1)
    (C : Sec5.Cell (Round.shp q) h → Sec5.Mat (Round.shp q) h)
    (hC : ∀ c, ‖C c‖ ≤ 1) (t : Sec2.Col (Round.hcL q h)) :
    ‖Sec2.cpart (Sec2.nodeCol (grpLC hq h)) t
      ((2 : ℂ) • ((Round.alS q h : ℂ) • Sec5.asm C))‖ ≤ 1 / 2 := by
  rw [Sec2.cpart_smul, Sec2.cpart_smul, norm_smul, norm_smul]
  have hal : Round.alS q h = (1 / 2 : ℝ) ^ (Round.jcL q h + 2) := Round.alS_eq hq h
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have ha : ‖(Round.alS q h : ℂ)‖ = (1 / 2 : ℝ) ^ (Round.jcL q h + 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by rw [hal]; positivity), hal]
  rw [h2, ha]
  have hcp := Sec2.norm_cpart_asm_le (grpLC hq h) (grpLC_fiber_card hq) C zero_le_one hC t
  rw [mul_one] at hcp
  calc 2 * ((1 / 2 : ℝ) ^ (Round.jcL q h + 2) *
          ‖Sec2.cpart (Sec2.nodeCol (grpLC hq h)) t (Sec5.asm C)‖)
      ≤ 2 * ((1 / 2 : ℝ) ^ (Round.jcL q h + 2) * (2 ^ Round.jcL q h : ℕ)) := by gcongr
    _ = 1 / 2 := by
        push_cast
        rw [pow_add, _root_.one_div_pow]
        have hne : (2 : ℝ) ^ Round.jcL q h ≠ 0 := by positivity
        field_simp [hne]

private lemma cval_eq_iff_col {hc : ℕ} (t : Sec2.Col hc) (k : ℕ) (hk : k < 2 ^ hc) :
    Sec2.cval t = k ↔ t = BitWhile.finBitsEquiv hc ⟨k, hk⟩ := by
  have hcval : Sec2.cval t = CompilerMath.maskOfBits t := rfl
  constructor
  · intro heq
    funext b
    have hbit := congrArg (fun n => n.testBit b.val) heq
    rw [hcval, CompilerMath.testBit_maskOfBits, dif_pos b.isLt] at hbit
    exact hbit
  · rintro rfl
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < hc
    · rw [hcval, CompilerMath.testBit_maskOfBits, dif_pos hj]
      rfl
    · rw [hcval, CompilerMath.testBit_eq_false_of_lt_two_pow
          (lt_of_lt_of_le (CompilerMath.maskOfBits_lt _)
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj))),
        CompilerMath.testBit_eq_false_of_lt_two_pow
          (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)))]

private lemma colList_eq_map_reverse (hc : ℕ) :
    Sec2.colList hc = ((List.range (2 ^ hc)).reverse).map
      (fun k => if h : k < 2 ^ hc then BitWhile.finBitsEquiv hc ⟨k, h⟩ else fun _ => false) := by
  have h1 := Sec2.colList_cval hc
  have hlen : (Sec2.colList hc).length = (List.range (2 ^ hc)).reverse.length := by
    have := congrArg List.length h1; simpa using this
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    have hget := congrArg (fun l => l[i]?) h1
    rw [List.getElem?_eq_getElem (by simpa using hi1),
        List.getElem?_eq_getElem (by simpa using hi2)] at hget
    simp only [List.getElem_map, Option.some.injEq] at hget ⊢
    set k := (List.range (2 ^ hc)).reverse[i]'(by simpa using hi2)
    have hk : k < 2 ^ hc := by
      have hmem : k ∈ (List.range (2 ^ hc)).reverse := List.getElem_mem _
      rw [List.mem_reverse, List.mem_range] at hmem
      exact hmem
    rw [dif_pos hk]
    exact (cval_eq_iff_col _ k hk).1 hget

/-- Exact match between `oProdPartialD` (and hence `oProdD` / `fmapD`) and `Sec2.oProd` / `Sec2.Fmap`,
together with `‖oProdPartialD ...‖ ≤ 1` at every step `k ≤ 2^hc`. -/
theorem oProdPartialD_toMat_and_norm {q h : ℕ} (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1)
    (B : DyadicMat (2 ^ Round.bB q (h + 1))) (E : ℕ)
    (hE : ∀ i j, (B i j).e = E)
    (hCpart : ∀ t : Sec2.Col (Round.hcL q h),
      ‖Sec2.cpart (Sec2.nodeCol (grpLC hq h)) t (matToIx hq hh B.toMat)‖ ≤ 1) :
    let hc := Round.hcL q h
    let M := 2 ^ Round.bB q (h + 1)
    let eDouble : Sec5.Ix (Round.shp q) (h + 1) ⊕ Sec5.Ix (Round.shp q) (h + 1) ≃ Fin (2 * M) :=
      (Equiv.sumCongr (ixFin hq (h + 1) hh).symm (ixFin hq (h + 1) hh).symm).trans (sumFinEquiv M)
    (∀ k ≤ 2 ^ hc,
      (oProdPartialD hc B E k).toMat =
        Matrix.reindex eDouble eDouble
          (((List.range k).reverse.map fun t =>
            Sec2.Pp (Sec2.cpart (Sec2.gcol (Sec2.nodeCol (grpLC hq h)))
              (if ht : t < 2 ^ hc then BitWhile.finBitsEquiv hc ⟨t, ht⟩ else fun _ => false)
              (Sec2.Hd (matToIx hq hh B.toMat)))).prod) ∧
      ‖(oProdPartialD hc B E k).toMat‖ ≤ 1) := by
  intro hc M eDouble k hk
  have hMpos : 0 < M := by positivity
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [oProdPartialD, List.range_zero, List.reverse_nil, List.map_nil, List.prod_nil,
        oneD_toMat]
      ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
    · rw [oProdPartialD, oneD_toMat]; exact opNorm_one_le
  | succ k ih =>
    obtain ⟨ih_eq, ih_norm⟩ := ih (by omega)
    have hk_lt : k < 2 ^ hc := by omega
    set col_k : Sec2.Col hc := BitWhile.finBitsEquiv hc ⟨k, hk_lt⟩
    have hcval_k : Sec2.cval col_k = k := (cval_eq_iff_col col_k k hk_lt).2 rfl
    have hhd_eq : (hdCpartD hc k B E).toMat =
        Matrix.reindex eDouble eDouble
          (Sec2.cpart (Sec2.gcol (Sec2.nodeCol (grpLC hq h))) col_k
            (Sec2.Hd (matToIx hq hh B.toMat))) := by
      rw [hdCpartD_toMat, Sec2.cpart_gcol_Hd, cpart_matToIx hq hh col_k B.toMat, hcval_k]
      ext r c
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eDouble, Equiv.symm_trans_apply,
        Equiv.sumCongr_symm, Equiv.symm_symm, Equiv.sumCongr_apply]
      cases h1 : (sumFinEquiv M).symm r with
      | inl a =>
        cases h2 : (sumFinEquiv M).symm c with
        | inl b => simp [Sec2.Hd]
        | inr b => simp [Sec2.Hd, matToIx_apply, cpartFin]; rfl
      | inr a =>
        cases h2 : (sumFinEquiv M).symm c with
        | inl b => simp [Sec2.Hd, matToIx_apply, cpartFin, Matrix.conjTranspose_apply]; rfl
        | inr b => simp [Sec2.Hd]
    have hpp_eq : (ppMatD (hdCpartD hc k B E) E).toMat =
        Matrix.reindex eDouble eDouble
          (Sec2.Pp (Sec2.cpart (Sec2.gcol (Sec2.nodeCol (grpLC hq h))) col_k
            (Sec2.Hd (matToIx hq hh B.toMat)))) := by
      rw [ppMatD_toMat (Nat.mul_pos (by decide) hMpos) _ E (hdCpartD_e hc k B E hE), hhd_eq]
      unfold Sec2.Pp
      have hsmul : ∀ (c : ℂ) (X : Matrix _ _ ℂ),
          Matrix.reindex eDouble eDouble (c • X) = c • Matrix.reindex eDouble eDouble X := by
        intro c X; ext a b; simp [Matrix.reindex_apply]
      rw [← Matrix.coe_reindexRingEquiv ℂ eDouble, map_mul, map_add, map_sub, map_one]
      simp only [Matrix.coe_reindexRingEquiv, hsmul]
      rw [← Matrix.coe_reindexRingEquiv ℂ eDouble, map_mul]
    have hpp_norm : ‖(ppMatD (hdCpartD hc k B E) E).toMat‖ ≤ 1 := by
      rw [hpp_eq, Round.normB_reindex, Sec2.cpart_gcol_Hd]
      apply Sec2.norm_Pp_le_one (Sec2.Hd_conjTranspose _)
      have h1 := (Sec2.norm_Hd_le _).trans (hCpart col_k)
      have h0 := norm_nonneg (Sec2.Hd (Sec2.cpart (Sec2.nodeCol (grpLC hq h)) col_k (matToIx hq hh B.toMat)))
      nlinarith
    refine ⟨?_, ?_⟩
    · unfold oProdPartialD
      rw [matMulD_toMat, hpp_eq, ih_eq, ← Matrix.coe_reindexRingEquiv ℂ eDouble, ← map_mul]
      congr 1
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append,
        List.map_singleton, List.prod_append, List.prod_singleton, dif_pos hk_lt]
    · unfold oProdPartialD
      rw [matMulD_toMat]
      calc ‖(ppMatD (hdCpartD hc k B E) E).toMat * (oProdPartialD hc B E k).toMat‖
          ≤ ‖(ppMatD (hdCpartD hc k B E) E).toMat‖ * ‖(oProdPartialD hc B E k).toMat‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hpp_norm ih_norm (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

lemma fmapD_toMat {q h : ℕ} (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1)
    (B : DyadicMat (2 ^ Round.bB q (h + 1))) (E : ℕ)
    (hE : ∀ i j, (B i j).e = E)
    (hCpart : ∀ t : Sec2.Col (Round.hcL q h),
      ‖Sec2.cpart (Sec2.nodeCol (grpLC hq h)) t (matToIx hq hh B.toMat)‖ ≤ 1) :
    matToIx hq hh (fmapD (Round.hcL q h) B E).toMat =
      Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) (matToIx hq hh B.toMat) := by
  have ho := (oProdPartialD_toMat_and_norm hq hh B E hE hCpart (2 ^ Round.hcL q h) le_rfl).1
  unfold fmapD Sec2.Fmap Sec2.oProd
  rw [negIBlk01D_toMat, matToIx_smul]
  congr 1
  rw [oProdD, ho, colList_eq_map_reverse, List.map_map]
  ext a b
  simp only [matToIx_apply, Sec2.blk01_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rfl

lemma gmapD_toMat_and_norm {q h : ℕ} (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1)
    (B : DyadicMat (2 ^ Round.bB q (h + 1))) (E : ℕ)
    (hE : ∀ i j, (B i j).e = E)
    (hCpart : ∀ t : Sec2.Col (Round.hcL q h),
      ‖Sec2.cpart (Sec2.nodeCol (grpLC hq h)) t (matToIx hq hh B.toMat)‖ ≤ 1 / 2) :
    matToIx hq hh (gmapD (Round.hcL q h) B E).toMat =
      Sec2.Gmap (Sec2.nodeCol (grpLC hq h)) (matToIx hq hh B.toMat) ∧
    ‖(gmapD (Round.hcL q h) B E).toMat‖ ≤ 1 := by
  have hMpos : 0 < 2 ^ Round.bB q (h + 1) := by positivity
  have hcp_scale : ∀ (reS imS : ℤ), ‖(reS : ℂ) + (imS : ℂ) * Complex.I‖ ≤ 2 →
      ∀ t : Sec2.Col (Round.hcL q h),
        ‖Sec2.cpart (Sec2.nodeCol (grpLC hq h)) t
          (matToIx hq hh (scaleGaussD B reS imS).toMat)‖ ≤ 1 := by
    intro reS imS hle t
    rw [scaleGaussD_toMat, matToIx_smul, Sec2.cpart_smul, norm_smul]
    calc ‖(reS : ℂ) + (imS : ℂ) * Complex.I‖ *
            ‖Sec2.cpart (Sec2.nodeCol (grpLC hq h)) t (matToIx hq hh B.toMat)‖
        ≤ 2 * (1 / 2) := mul_le_mul hle (hCpart t) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have h10 : ‖((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I‖ ≤ 2 := by norm_num
  have h20 : ‖((2 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I‖ ≤ 2 := by norm_num
  have h11 : ‖((1 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * Complex.I‖ ≤ 2 := by
    simp only [Int.cast_one, one_mul, Sec2.norm_one_add_I]
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h1m1 : ‖((1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * Complex.I‖ ≤ 2 := by
    have : ((1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * Complex.I = 1 - Complex.I := by push_cast; ring
    rw [this, Sec2.norm_one_sub_I, Real.sqrt_le_left (by norm_num)]; norm_num
  have hF0 := fmapD_toMat hq hh (scaleGaussD B 1 0) E hE (hcp_scale 1 0 h10)
  have hF1 := fmapD_toMat hq hh (scaleGaussD B 2 0) E hE (hcp_scale 2 0 h20)
  have hF2 := fmapD_toMat hq hh (scaleGaussD B 1 1) E hE (hcp_scale 1 1 h11)
  have hF3 := fmapD_toMat hq hh (scaleGaussD B 1 (-1)) E hE (hcp_scale 1 (-1) h1m1)
  have hGeq : matToIx hq hh (gmapD (Round.hcL q h) B E).toMat =
      Sec2.Gmap (Sec2.nodeCol (grpLC hq h)) (matToIx hq hh B.toMat) := by
    unfold gmapD Sec2.Gmap
    rw [combineGmapD_toMat _ _ _ _ (2 ^ Round.hcL q h * (3 * E + 1))
      (fmapD_e hMpos _ _ E) (fmapD_e hMpos _ _ E) (fmapD_e hMpos _ _ E) (fmapD_e hMpos _ _ E)]
    rw [matToIx_smul, matToIx_sub, matToIx_sub, matToIx_sub, matToIx_smul,
      hF0, hF1, hF2, hF3, scaleGaussD_toMat, scaleGaussD_toMat, scaleGaussD_toMat, scaleGaussD_toMat]
    have s0 : (((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) = 1 := by norm_num
    have s1 : (((2 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) = 2 := by norm_num
    have s2 : (((1 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * Complex.I) = 1 + Complex.I := by push_cast; ring
    have s3 : (((1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * Complex.I) = 1 - Complex.I := by push_cast; ring
    rw [s0, s1, s2, s3, one_smul, matToIx_smul, matToIx_smul, matToIx_smul]
  refine ⟨hGeq, ?_⟩
  rw [← norm_matToIx hq hh, hGeq]
  unfold Sec2.Gmap
  have hn0 : ‖Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) (matToIx hq hh B.toMat)‖ ≤ 1 :=
    Sec2.norm_Fmap_le_one _ _ fun t => (hCpart t).trans (by norm_num)
  have hn1 : ‖Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) ((2 : ℂ) • matToIx hq hh B.toMat)‖ ≤ 1 := by
    refine Sec2.norm_Fmap_le_one _ _ fun t => ?_
    rw [Sec2.cpart_smul, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [hCpart t]
  have hn2 : ‖Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) ((1 + Complex.I) • matToIx hq hh B.toMat)‖ ≤ 1 := by
    refine Sec2.norm_Fmap_le_one _ _ fun t => ?_
    rw [Sec2.cpart_smul, norm_smul, Sec2.norm_one_add_I]
    have hsq : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [hCpart t, norm_nonneg (Sec2.cpart (Sec2.nodeCol (grpLC hq h)) t (matToIx hq hh B.toMat))]
  have hn3 : ‖Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) ((1 - Complex.I) • matToIx hq hh B.toMat)‖ ≤ 1 := by
    refine Sec2.norm_Fmap_le_one _ _ fun t => ?_
    rw [Sec2.cpart_smul, norm_smul, Sec2.norm_one_sub_I]
    have hsq : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [hCpart t, norm_nonneg (Sec2.cpart (Sec2.nodeCol (grpLC hq h)) t (matToIx hq hh B.toMat))]
  rw [norm_smul, show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num]
  have ht1 := norm_sub_le ((12 : ℂ) • Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) (matToIx hq hh B.toMat) -
    Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) ((2 : ℂ) • matToIx hq hh B.toMat) -
    Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) ((1 + Complex.I) • matToIx hq hh B.toMat))
    (Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) ((1 - Complex.I) • matToIx hq hh B.toMat))
  have ht2 := norm_sub_le ((12 : ℂ) • Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) (matToIx hq hh B.toMat) -
    Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) ((2 : ℂ) • matToIx hq hh B.toMat))
    (Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) ((1 + Complex.I) • matToIx hq hh B.toMat))
  have ht3 := norm_sub_le ((12 : ℂ) • Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) (matToIx hq hh B.toMat))
    (Sec2.Fmap (Sec2.nodeCol (grpLC hq h)) ((2 : ℂ) • matToIx hq hh B.toMat))
  rw [norm_smul, show ‖(12 : ℂ)‖ = 12 by norm_num] at ht3
  linarith

/-- Exact Section 8.2 bottom-up common exponent at height `h`. -/
noncomputable def botExp (q : ℕ) : ℕ → ℕ
  | 0 => Round.gridExp q
  | h + 1 =>
    2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 4 +
      2 * (4 * Round.tW q * (Round.uB q h + Round.bB q h))

/-- This result holds under the hypotheses of `Graded.CompileV3.botExp_le_bBot`. Every bottom-up common exponent satisfies `botExp q h ≤ CompilerMath.bBot 2 20 q h`. -/
theorem botExp_le_bBot {q : ℕ} (hq : 4095 ≤ q) :
    ∀ h ≤ Depth.kk q + 1, botExp q h ≤ CompilerMath.bBot 2 20 q h
  | 0, _ => le_rfl
  | h + 1, hh => by
    have ih := botExp_le_bBot hq h (by omega)
    unfold botExp CompilerMath.bBot
    have hjc_le : Round.jcL q h ≤ q := by
      have h1 := Round.hc_add_jc hq h
      have h2 := uB_le_l hq hh
      dsimp only [Round.uB] at h1 h2
      omega
    have hub_le : Round.uB q h + Round.bB q h ≤ q := uB_add_bB_le_l hq hh
    have htw_eq : Round.tW q = 2 * (q + 1) := rfl
    have h1 : 3 * (botExp q h + Round.jcL q h + 1) + 1 ≤
        3 * (CompilerMath.bBot 2 20 q h + 2 * (q + 1)) := by omega
    have h2 : 4 + 2 * (4 * Round.tW q * (Round.uB q h + Round.bB q h)) ≤ 20 * (q + 1) ^ 4 := by
      rw [htw_eq]
      have hle2 : 4 + 2 * (4 * (2 * (q + 1)) * (Round.uB q h + Round.bB q h)) ≤
          20 * (q + 1) ^ 2 := by nlinarith only [hub_le]
      exact le_trans hle2 (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_right (by omega) (by decide)))
    have hmul : 2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) ≤
        3 * 2 ^ Round.cbS q h * (CompilerMath.bBot 2 20 q h + 2 * (q + 1)) := by
      have heq : Round.hcL q h = Round.cbS q h := rfl
      rw [heq]
      calc 2 ^ Round.cbS q h * (3 * (botExp q h + Round.jcL q h + 1) + 1)
          ≤ 2 ^ Round.cbS q h * (3 * (CompilerMath.bBot 2 20 q h + 2 * (q + 1))) :=
            Nat.mul_le_mul_left _ h1
        _ = 3 * 2 ^ Round.cbS q h * (CompilerMath.bBot 2 20 q h + 2 * (q + 1)) := by ring
    omega

/-- This result holds under the hypotheses of `Graded.CompileV3.nodeBlkD_spec`. Main pure node theorem: `nodeBlkD` matches `Round.blk`, is a contraction (`‖·‖ ≤ 1`),
and has exact common exponent `botExp q (h + 1)`. -/
theorem nodeBlkD_spec {q h : ℕ} (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1)
    (V W : DyadicMat ((Round.shp q).R h * 2 ^ Round.bB q h))
    (C : Fin ((Round.shp q).R h) → Fin ((Round.shp q).R h) → DyadicMat (2 ^ Round.bB q h))
    (hV_u : V.toMat ∈ Matrix.unitaryGroup _ ℂ) (hW_u : W.toMat ∈ Matrix.unitaryGroup _ ℂ)
    (hV_e : ∀ r c, (V r c).e = 4 * Round.tW q * (Round.uB q h + Round.bB q h))
    (hW_e : ∀ r c, (W r c).e = 4 * Round.tW q * (Round.uB q h + Round.bB q h))
    (hC_e : ∀ i j x y, (C i j x y).e = botExp q h)
    (hC_n : ∀ i j, ‖(C i j).toMat‖ ≤ 1) :
    let hdim : (Round.shp q).R h * 2 ^ Round.bB q h = 2 ^ Round.bB q (h + 1) := by
      rw [← bB_succ hq hh, pow_add]; rfl
    let out := nodeBlkD ((Round.shp q).hR h) (Round.hcL q h) (Round.jcL q h) V W C (botExp q h)
    let out' : DyadicMat (2 ^ Round.bB q (h + 1)) :=
      Matrix.reindex (finCongr hdim) (finCongr hdim) out
    let V' : DyadicMat (2 ^ Round.bB q (h + 1)) :=
      Matrix.reindex (finCongr hdim) (finCongr hdim) V
    let W' : DyadicMat (2 ^ Round.bB q (h + 1)) :=
      Matrix.reindex (finCongr hdim) (finCongr hdim) W
    matToIx hq hh out'.toMat =
      (matToIx hq hh V'.toMat)ᴴ *
        Sec2.Gmap (Sec2.nodeCol (grpLC hq h))
          ((2 : ℂ) • ((Round.alS q h : ℂ) •
            Sec5.asm (fun c : Sec5.Cell (Round.shp q) h =>
              matToIx hq (Nat.le_of_lt hh) (C c.1 c.2).toMat))) *
        matToIx hq hh W'.toMat ∧
    ‖out.toMat‖ ≤ 1 ∧
    (∀ r c, (out r c).e = botExp q (h + 1)) := by
  intro hdim out out' V' W'
  have hRNpos : 0 < (Round.shp q).R h * 2 ^ Round.bB q h :=
    Nat.mul_pos ((Round.shp q).hR h) (by positivity)
  set B := asmScaledD ((Round.shp q).hR h) C (Round.jcL q h + 1)
  set B' : DyadicMat (2 ^ Round.bB q (h + 1)) :=
    Matrix.reindex (finCongr hdim) (finCongr hdim) B
  set G := gmapD (Round.hcL q h) B (botExp q h + Round.jcL q h + 1)
  set G' : DyadicMat (2 ^ Round.bB q (h + 1)) :=
    Matrix.reindex (finCongr hdim) (finCongr hdim) G
  have hB_e : ∀ r c, (B r c).e = botExp q h + Round.jcL q h + 1 := by
    intro r c; rw [asmScaledD_e _ C _ (botExp q h) hC_e r c]; omega
  have hB'_e : ∀ r c, (B' r c).e = botExp q h + Round.jcL q h + 1 :=
    fun r c => hB_e _ _
  have hB'_toMat : matToIx hq hh B'.toMat =
      (2 : ℂ) • ((Round.alS q h : ℂ) •
        Sec5.asm (fun c : Sec5.Cell (Round.shp q) h =>
          matToIx hq (Nat.le_of_lt hh) (C c.1 c.2).toMat)) := by
    rw [asm_matToIx hq hh (fun c => (C c.1 c.2).toMat), ← matToIx_smul, ← matToIx_smul]
    congr 1
    ext r s
    simp only [B', DyadicMat.toMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, B, asmScaledD_toComplex, finCongr_symm, finCongr_apply,
      Fin.val_cast]
    have hal : (2 : ℂ) * (Round.alS q h : ℂ) = ((1 / 2 : ℝ) ^ (Round.jcL q h + 1) : ℂ) := by
      rw [Round.alS_eq hq h]
      push_cast
      rw [pow_succ]
      ring
    rw [← hal, mul_assoc]
    rfl
  have hCpart : ∀ t : Sec2.Col (Round.hcL q h),
      ‖Sec2.cpart (Sec2.nodeCol (grpLC hq h)) t (matToIx hq hh B'.toMat)‖ ≤ 1 / 2 := by
    intro t
    rw [hB'_toMat]
    exact norm_cpart_asmScaled_le hq hh (fun c => matToIx hq (Nat.le_of_lt hh) (C c.1 c.2).toMat)
      (fun c => by rw [norm_matToIx]; exact hC_n c.1 c.2) t
  -- Note `G' = gmapD hc B' E` up to `finCongr`
  have hG'_eq_toMat : G'.toMat = (gmapD (Round.hcL q h) B' (botExp q h + Round.jcL q h + 1)).toMat := by
    have hre_g : ∀ {m n : ℕ} (hmn : m = n) (X : DyadicMat m) (hc E : ℕ),
        Matrix.reindex (finCongr hmn) (finCongr hmn) (gmapD hc X E) =
          gmapD hc (Matrix.reindex (finCongr hmn) (finCongr hmn) X) E := by
      intro m n hmn; subst hmn; intros; rfl
    have heq := hre_g hdim B (Round.hcL q h) (botExp q h + Round.jcL q h + 1)
    change DyadicMat.toMat (Matrix.reindex (finCongr hdim) (finCongr hdim) G) = _
    rw [heq]
  obtain ⟨hG_mat, hG_norm⟩ :=
    gmapD_toMat_and_norm hq hh B' (botExp q h + Round.jcL q h + 1) hB'_e hCpart
  have hG_norm_unre : ‖G.toMat‖ ≤ 1 := by
    have : ‖G.toMat‖ = ‖G'.toMat‖ := by
      change ‖G.toMat‖ = ‖Matrix.reindex (finCongr hdim) (finCongr hdim) G.toMat‖
      exact (Round.normB_reindex _ _).symm
    rw [this, hG'_eq_toMat]
    exact hG_norm
  have hout_toMat : out.toMat = V.toMatᴴ * G.toMat * W.toMat := by
    unfold out nodeBlkD
    rw [matMulD_toMat, matMulD_toMat, matConjTransD_toMat]
  refine ⟨?_, ?_, ?_⟩
  · have hout'_toMat : out'.toMat = V'.toMatᴴ * G'.toMat * W'.toMat := by
      change Matrix.reindex (finCongr hdim) (finCongr hdim) out.toMat = _
      rw [hout_toMat, ← Matrix.coe_reindexRingEquiv ℂ (finCongr hdim), map_mul, map_mul]
      refine congrArg (· * _) (congrArg (· * _) ?_)
      ext a b; simp [V', DyadicMat.toMat, Matrix.reindex_apply, Matrix.conjTranspose_apply]
    rw [hout'_toMat, matToIx_mul, matToIx_mul, matToIx_conjTranspose, hG'_eq_toMat, hG_mat, hB'_toMat]
  · haveI : Nonempty (Fin ((Round.shp q).R h * 2 ^ Round.bB q h)) := ⟨⟨0, hRNpos⟩⟩
    rw [hout_toMat]
    have h1 := Round.norm_conj_le hV_u hW_u G.toMat
    exact h1.trans hG_norm_unre
  · intro r c
    have hGe : ∀ a b, (G a b).e =
        2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 4 :=
      gmapD_e hRNpos (Round.hcL q h) B (botExp q h + Round.jcL q h + 1)
    have hVHe : ∀ a b, (matConjTransD V a b).e = 4 * Round.tW q * (Round.uB q h + Round.bB q h) :=
      fun a b => hV_e b a
    have hTmpE : ∀ a b, (matMulD (matConjTransD V) G a b).e =
        4 * Round.tW q * (Round.uB q h + Round.bB q h) +
          (2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 4) := by
      intro a b
      rw [matMulD_e, matMaxExp_eq_of_const hRNpos _ _ hVHe, matMaxExp_eq_of_const hRNpos _ _ hGe]
    change (matMulD (matMulD (matConjTransD V) G) W r c).e =
      2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 4 +
        2 * (4 * Round.tW q * (Round.uB q h + Round.bB q h))
    rw [matMulD_e, matMaxExp_eq_of_const hRNpos _ _ hTmpE, matMaxExp_eq_of_const hRNpos _ _ hW_e]
    ring

end PureNode4Scale

/-! ## Section 3: Certified `BitWhile.DetProg` subroutines for `Node4Scale` -/

section Node4ScalePrograms

/-! ### Generic entrywise dyadic matrix builder -/

/-- Generic entrywise dyadic matrix builder: for every `i, j < N` (held in registers `base` and
`base + 1`) it runs `cell`, which must leave entry `(i, j)` in register `base + 4`, and collects
the entries row by row into `dst`. Scratch: `[base, base + 4)` plus the cell block. -/
def progBuildMat (nReg dst base : ℕ) (cell : DetProg) : DetProg :=
  .assign (base + 3) .emptyArr ;;
  progFor base nReg (
    .assign (base + 2) .emptyArr ;;
    progFor (base + 1) nReg
      (cell ;; .assign (base + 2) (.push (.var (base + 2)) (.var (base + 4)))) ;;
    .assign (base + 3) (.push (.var (base + 3)) (.var (base + 2)))) ;;
  .assign dst (.var (base + 3))

lemma progBuildMat_mods (nReg dst base W : ℕ) (cell : DetProg) (hW : 5 ≤ W)
    (hcell_mods : ∀ r ∈ cell.mods, InBlock r (base + 4) (W - 4)) :
    ∀ r ∈ (progBuildMat nReg dst base cell).mods, r = dst ∨ InBlock r base W := by
  intro r hr
  have key : r = base + 3 ∨ r = base ∨ r = base + 2 ∨ r = base + 1 ∨ r ∈ cell.mods ∨ r = dst := by
    simp only [progBuildMat, progFor_mods, Stmt.mods, Finset.mem_union,
      Finset.mem_singleton] at hr
    tauto
  rcases key with h | h | h | h | h | h
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := hcell_mods r h
    exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl h

/-- Polynomial bit-cost bound for `progBuildMat` with per-cell cost `Bc`. -/
def costBuildMat (N b Bc : ℕ) : ℕ :=
  2 * (N + 1) ^ 2 * Bc + 300 * (N + 1) ^ 3 * (b + 10)

private lemma n4_poly_mat (N b : ℕ) :
    1 + N * (2 + N * (3 * b + 8)) ≤ 20 * (N + 1) ^ 2 * (b + 10) := by
  have h1 : 2 + N * (3 * b + 8) ≤ (N + 1) * (3 * b + 10) := by nlinarith
  have h2 : N * (2 + N * (3 * b + 8)) ≤ (N + 1) * ((N + 1) * (3 * b + 10)) :=
    Nat.mul_le_mul (by omega) h1
  have h3 : (N + 1) * ((N + 1) * (3 * b + 10)) ≤ 3 * ((N + 1) ^ 2 * (b + 10)) := by
    have h4 : (N + 1) * ((N + 1) * (3 * b + 10)) = (N + 1) ^ 2 * (3 * b + 10) := by ring
    rw [h4]
    have h5 : (N + 1) ^ 2 * (3 * b + 10) ≤ (N + 1) ^ 2 * (3 * (b + 10)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h6 : (N + 1) ^ 2 * (3 * (b + 10)) = 3 * ((N + 1) ^ 2 * (b + 10)) := by ring
    omega
  have h7 : 1 ≤ (N + 1) ^ 2 * (b + 10) :=
    Nat.one_le_of_lt (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos N)) (by omega))
  have h8 : 20 * (N + 1) ^ 2 * (b + 10) = 20 * ((N + 1) ^ 2 * (b + 10)) := by ring
  omega

lemma bitLen_valOfDyadicMat_le_of_entries {N : ℕ} (F : DyadicMat N) (b : ℕ)
    (hF : ∀ i j, (F i j).coordBitLen ≤ b) :
    (valOfDyadicMat F).bitLen ≤ 20 * (N + 1) ^ 2 * (b + 10) := by
  have hmax : F.maxBitLen ≤ b := Finset.sup_le fun p _ => hF p.1 p.2
  have h1 := bitLen_valOfDyadicMat_le F
  have h2 : N * (3 * F.maxBitLen + 8) ≤ N * (3 * b + 8) := Nat.mul_le_mul_left N (by omega)
  have h3 : N * (2 + N * (3 * F.maxBitLen + 8)) ≤ N * (2 + N * (3 * b + 8)) :=
    Nat.mul_le_mul_left N (by omega)
  have h4 := n4_poly_mat N b
  omega

private lemma buildMat_push_entry_le (N b j a c : ℕ) (hj : j < N)
    (ha : a ≤ 1 + j * (1 + (3 * b + 7))) (hc : c ≤ 3 * b + 7) :
    a + c + a + c ≤ 20 * (N + 1) * (b + 10) := by
  have h1 : j * (1 + (3 * b + 7)) ≤ N * (3 * b + 8) := Nat.mul_le_mul (le_of_lt hj) (by omega)
  have h2 : 20 * (N + 1) * (b + 10) = 20 * (N * b) + 200 * N + 20 * b + 200 := by ring
  have h3 : N * (3 * b + 8) = 3 * (N * b) + 8 * N := by ring
  omega

private lemma buildMat_push_row_le (N b i a c : ℕ) (hi : i < N)
    (ha : a ≤ 1 + i * (1 + (1 + N * (3 * b + 8)))) (hc : c ≤ 1 + N * (3 * b + 8)) :
    a + c + a + c ≤ 50 * (N + 1) ^ 2 * (b + 10) := by
  have h1 : i * (1 + (1 + N * (3 * b + 8))) ≤ N * (2 + N * (3 * b + 8)) :=
    Nat.mul_le_mul (le_of_lt hi) (by omega)
  have h2 := n4_poly_mat N b
  set X := (N + 1) ^ 2 * (b + 10)
  have hc' : N * (3 * b + 8) ≤ 3 * ((N + 1) * (b + 10)) := by nlinarith
  have hX1 : (N + 1) * (b + 10) ≤ X := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have h20 : 20 * (N + 1) ^ 2 * (b + 10) = 20 * X := by dsimp only [X]; ring
  have h50 : 50 * (N + 1) ^ 2 * (b + 10) = 50 * X := by dsimp only [X]; ring
  omega

private lemma buildMat_outer_cost_le (N b Bc ns : ℕ) (hns : ns ≤ N) :
    1 + 2 + (1 + (1 + 2 + (N * ((5 * ns + 17) + (1 + (1 + Bc + 20 * (N + 1) * (b + 10)) +
      (2 * ns + 10))) + (5 * ns + 17))) + 50 * (N + 1) ^ 2 * (b + 10)) ≤
    2 * (N + 1) * Bc + 150 * (N + 1) ^ 2 * (b + 10) := by
  set X := (N + 1) ^ 2 * (b + 10)
  have h1 : N * ((5 * ns + 17) + (1 + (1 + Bc + 20 * (N + 1) * (b + 10)) + (2 * ns + 10))) =
      N * Bc + N * (7 * ns + 29) + 20 * (N * (N + 1) * (b + 10)) := by ring
  have hX2 : (N + 1) ^ 2 ≤ X := Nat.le_mul_of_pos_right _ (by omega)
  have hX1 : N + 1 ≤ X := le_trans (Nat.le_self_pow (by decide) _) hX2
  have h2 : N * (N + 1) * (b + 10) ≤ X := by
    dsimp only [X]; rw [sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have h3 : N * (7 * ns + 29) ≤ 36 * X := by
    have h4 : N * (7 * ns + 29) ≤ (N + 1) * (36 * (N + 1)) := Nat.mul_le_mul (by omega) (by omega)
    have h5 : (N + 1) * (36 * (N + 1)) = 36 * (N + 1) ^ 2 := by ring
    omega
  have h7 : 2 * (N + 1) * Bc = 2 * (N * Bc) + 2 * Bc := by ring
  have h8 : 50 * (N + 1) ^ 2 * (b + 10) = 50 * X := by dsimp only [X]; ring
  have h9 : 150 * (N + 1) ^ 2 * (b + 10) = 150 * X := by dsimp only [X]; ring
  omega

private lemma buildMat_main_cost_le (N b Bc ns : ℕ) (hns : ns ≤ N) :
    1 + 2 + (1 + (1 + 2 + (N * ((5 * ns + 17) + (1 + (2 * (N + 1) * Bc +
      150 * (N + 1) ^ 2 * (b + 10)) + (2 * ns + 10))) + (5 * ns + 17))) +
      20 * (N + 1) ^ 2 * (b + 10)) ≤ costBuildMat N b Bc := by
  unfold costBuildMat
  set X := (N + 1) ^ 2 * (b + 10)
  set Y := (N + 1) ^ 3 * (b + 10)
  have h1 : N * ((5 * ns + 17) + (1 + (2 * (N + 1) * Bc + 150 * (N + 1) ^ 2 * (b + 10)) +
      (2 * ns + 10))) = 2 * (N * (N + 1) * Bc) + 150 * (N * X) + N * (7 * ns + 28) := by
    dsimp only [X]; ring
  have h2 : N * (N + 1) * Bc ≤ (N + 1) ^ 2 * Bc :=
    Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
  have h3 : N * X ≤ Y := by
    calc N * X ≤ (N + 1) * X := Nat.mul_le_mul_right _ (by omega)
      _ = Y := by dsimp only [X, Y]; ring
  have hXY : X ≤ Y := by
    dsimp only [X, Y]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hX2 : (N + 1) ^ 2 ≤ X := Nat.le_mul_of_pos_right _ (by omega)
  have hX1 : N + 1 ≤ X := le_trans (Nat.le_self_pow (by decide) _) hX2
  have h4 : N * (7 * ns + 28) ≤ 35 * X := by
    have h5 : N * (7 * ns + 28) ≤ (N + 1) * (35 * (N + 1)) := Nat.mul_le_mul (by omega) (by omega)
    have h6 : (N + 1) * (35 * (N + 1)) = 35 * (N + 1) ^ 2 := by ring
    omega
  have e1 : 2 * (N + 1) ^ 2 * Bc = 2 * ((N + 1) ^ 2 * Bc) := by ring
  have e2 : 300 * (N + 1) ^ 3 * (b + 10) = 300 * Y := by dsimp only [Y]; ring
  have e3 : 20 * (N + 1) ^ 2 * (b + 10) = 20 * X := by dsimp only [X]; ring
  omega

theorem progBuildMat_spec (nReg dst base W N b Bc : ℕ) (cell : DetProg)
    (Inv : (ℕ → Val) → Prop) (F : Fin N → Fin N → DyadicC)
    (hW : 5 ≤ W) (hn_out : OutBlock nReg base W)
    (hInv_out : ∀ e e', Inv e → (∀ r, ¬ InBlock r base W → e' r = e r) → Inv e')
    (hInv_n : ∀ e, Inv e → e nReg = valOfNat N)
    (hcell_mods : ∀ r ∈ cell.mods, InBlock r (base + 4) (W - 4))
    (hcell : ∀ i j (hi : i < N) (hj : j < N), DetSpec cell
        (fun e => Inv e ∧ e base = valOfNat i ∧ e (base + 1) = valOfNat j)
        (fun _ e' => e' (base + 4) = valOfDyadicC (F ⟨i, hi⟩ ⟨j, hj⟩)) (fun _ => Bc))
    (hF_bl : ∀ i j, (F i j).coordBitLen ≤ b) :
    DetSpec (progBuildMat nReg dst base cell) Inv
      (fun _ e' => e' dst = valOfDyadicMat F) (fun _ => costBuildMat N b Bc) := by
  have hne : ∀ off < 5, nReg ≠ base + off := fun off hoff =>
    outBlock_ne_inBlock hn_out ⟨by omega, by omega⟩
  have hInv_set : ∀ e off, off < W → ∀ v, Inv e → Inv (envSet e (base + off) v) := by
    intro e off hoff v hI
    exact hInv_out e _ hI fun r hr => envSet_ne _ (fun h => hr ⟨by omega, by omega⟩) v
  have hnotin : ∀ k, k < 4 → base + k ∉ cell.mods := fun k hk hm => by
    obtain ⟨h1, _⟩ := hcell_mods _ hm
    omega
  have hnotin0 : base ∉ cell.mods := fun hm => by
    obtain ⟨h1, _⟩ := hcell_mods _ hm
    omega
  have hnotinN : nReg ∉ cell.mods := fun hm => by
    obtain ⟨h1, h2⟩ := hcell_mods _ hm
    rcases hn_out with h | h <;> omega
  have hNs : N.size ≤ N := nat_size_le_self N
  let fRows : Fin N → Val := fun i => valOfFinVec valOfDyadicC (F i)
  have hent_bl : ∀ i j, (valOfDyadicC (F i j)).bitLen ≤ 3 * b + 7 := fun i j =>
    le_trans (bitLen_valOfDyadicC_le _) (by have := hF_bl i j; omega)
  have hrow_bl : ∀ i, (fRows i).bitLen ≤ 1 + N * (3 * b + 8) := fun i => by
    have h := bitLen_valOfFinVec_le (fun j => hent_bl i j)
    rw [show 1 + (3 * b + 7) = 3 * b + 8 by omega] at h
    exact h
  have hOuter : ∀ i (hi : i < N), DetSpec
      (.assign (base + 2) .emptyArr ;;
        progFor (base + 1) nReg
          (cell ;; .assign (base + 2) (.push (.var (base + 2)) (.var (base + 4)))) ;;
        .assign (base + 3) (.push (.var (base + 3)) (.var (base + 2))))
      (fun e => (Inv e ∧ e (base + 3) = partialRow fRows i (le_of_lt hi)) ∧
        e base = valOfNat i ∧ e nReg = valOfNat N)
      (fun _ e' => Inv e' ∧ e' (base + 3) = partialRow fRows (i + 1) hi)
      (fun _ => 2 * (N + 1) * Bc + 150 * (N + 1) ^ 2 * (b + 10)) := by
    intro i hi
    let fi : Fin N := ⟨i, hi⟩
    let fCols : Fin N → Val := fun j => valOfDyadicC (F fi j)
    have hInner : ∀ j (hj : j < N), DetSpec
        (cell ;; .assign (base + 2) (.push (.var (base + 2)) (.var (base + 4))))
        (fun e => (Inv e ∧ e (base + 3) = partialRow fRows i (le_of_lt hi) ∧
            e base = valOfNat i ∧ e (base + 2) = partialRow fCols j (le_of_lt hj)) ∧
          e (base + 1) = valOfNat j ∧ e nReg = valOfNat N)
        (fun _ e' => Inv e' ∧ e' (base + 3) = partialRow fRows i (le_of_lt hi) ∧
          e' base = valOfNat i ∧ e' (base + 2) = partialRow fCols (j + 1) hj)
        (fun _ => 1 + Bc + 20 * (N + 1) * (b + 10)) := by
      intro j hj
      have hc : DetSpec cell
          (fun e => (Inv e ∧ e (base + 3) = partialRow fRows i (le_of_lt hi) ∧
              e base = valOfNat i ∧ e (base + 2) = partialRow fCols j (le_of_lt hj)) ∧
            e (base + 1) = valOfNat j ∧ e nReg = valOfNat N)
          (fun _ e' => Inv e' ∧ e' (base + 3) = partialRow fRows i (le_of_lt hi) ∧
            e' base = valOfNat i ∧ e' (base + 2) = partialRow fCols j (le_of_lt hj) ∧
            e' (base + 4) = fCols ⟨j, hj⟩)
          (fun _ => Bc) :=
        detSpec_weaken (hcell i j hi hj)
          (fun _ ⟨⟨hI, _, hBi, _⟩, hBj, _⟩ => ⟨hI, hBi, hBj⟩)
          (fun e e' ⟨⟨hI, hO, hBi, hR⟩, _, _⟩ hpost hframe =>
            ⟨hInv_out e e' hI (fun r hr => hframe r (fun hm => by
                obtain ⟨h1, h2⟩ := hcell_mods r hm
                exact hr ⟨by omega, by omega⟩)),
              by rw [hframe (base + 3) (hnotin 3 (by omega)), hO],
              by rw [hframe base hnotin0, hBi],
              by rw [hframe (base + 2) (hnotin 2 (by omega)), hR],
              hpost⟩)
          (fun _ _ => le_rfl)
      refine detSpec_step hc (fun _ _ _ hp _ => hp) ?_
      refine detSpec_last_assign (B := 20 * (N + 1) * (b + 10)) ?_
      intro e ⟨hI, hO, hBi, hR, hE⟩
      obtain ⟨hv, hcst⟩ :=
        evalExpr_push_partialRow fCols hj e (.var (base + 2)) (.var (base + 4)) hR hE
      refine ⟨⟨hInv_set e 2 (by omega) _ hI,
        by rw [envSet_ne _ (by omega : base + 3 ≠ base + 2), hO],
        by rw [envSet_ne _ (by omega : base ≠ base + 2), hBi],
        by rw [envSet_self, hv]⟩, ?_⟩
      rw [hcst]
      have hpr := bitLen_partialRow_le fCols j (le_of_lt hj) (fun k => hent_bl fi k)
      have hel := hent_bl fi ⟨j, hj⟩
      simp only [evalExpr, hR, hE]
      exact buildMat_push_entry_le N b j _ _ hj hpr hel
    have hnotinJ : base + 1 ∉
        (cell ;; .assign (base + 2) (.push (.var (base + 2)) (.var (base + 4)))).mods := by
      intro hm
      simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hnotin 1 (by omega) hm
      · omega
    have hnotinN' : nReg ∉
        (cell ;; .assign (base + 2) (.push (.var (base + 2)) (.var (base + 4)))).mods := by
      intro hm
      simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hnotinN hm
      · exact hne 2 (by omega) hm
    have hForJ := detSpec_for (base + 1) nReg N
      (cell ;; .assign (base + 2) (.push (.var (base + 2)) (.var (base + 4))))
      (fun j e => ∃ hj : j ≤ N, Inv e ∧ e (base + 3) = partialRow fRows i (le_of_lt hi) ∧
        e base = valOfNat i ∧ e (base + 2) = partialRow fCols j hj)
      (1 + Bc + 20 * (N + 1) * (b + 10)) (hne 1 (by omega)).symm hnotinJ hnotinN'
      (fun _ e v ⟨hj, hI, hO, hBi, hR⟩ =>
        ⟨hj, hInv_set e 1 (by omega) v hI,
          by rw [envSet_ne _ (by omega : base + 3 ≠ base + 1), hO],
          by rw [envSet_ne _ (by omega : base ≠ base + 1), hBi],
          by rw [envSet_ne _ (by omega : base + 2 ≠ base + 1), hR]⟩)
      (fun j hj => detSpec_weaken (hInner j hj)
        (fun _ ⟨⟨_, h1, h2, h3, h4⟩, h5, h6⟩ => ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩)
        (fun _ _ _ ⟨h1, h2, h3, h4⟩ _ => ⟨hj, h1, h2, h3, h4⟩)
        (fun _ _ => le_rfl))
    apply detSpec_weaken_const
    · apply detSpec_step_assign (B₁ := 2)
        (Mid := fun e => (∃ hj : 0 ≤ N, Inv e ∧ e (base + 3) = partialRow fRows i (le_of_lt hi) ∧
          e base = valOfNat i ∧ e (base + 2) = partialRow fCols 0 hj) ∧ e nReg = valOfNat N)
      · intro e ⟨⟨hI, hO⟩, hBi, hN⟩
        refine ⟨⟨⟨Nat.zero_le N, hInv_set e 2 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : base + 3 ≠ base + 2), hO],
          by rw [envSet_ne _ (by omega : base ≠ base + 2), hBi],
          by simp [evalExpr, partialRow]⟩,
          by rw [envSet_ne _ (hne 2 (by omega)), hN]⟩, by simp [evalExpr]⟩
      apply detSpec_step hForJ
        (Mid := fun e => Inv e ∧ e (base + 3) = partialRow fRows i (le_of_lt hi) ∧
          e (base + 2) = fRows fi)
        (fun _ _ _ ⟨⟨_, hI, hO, _, hR⟩, _, _⟩ _ =>
          ⟨hI, hO, by rw [hR]; exact partialRow_valOfFinVec valOfDyadicC (F fi)⟩)
      refine detSpec_last_assign (B := 50 * (N + 1) ^ 2 * (b + 10)) ?_
      intro e ⟨hI, hO, hR⟩
      obtain ⟨hv, hcst⟩ :=
        evalExpr_push_partialRow fRows hi e (.var (base + 3)) (.var (base + 2)) hO hR
      refine ⟨⟨hInv_set e 3 (by omega) _ hI, by rw [envSet_self, hv]⟩, ?_⟩
      rw [hcst]
      have hpo := bitLen_partialRow_le fRows i (le_of_lt hi) hrow_bl
      have hro := hrow_bl fi
      simp only [evalExpr, hO, hR]
      exact buildMat_push_row_le N b i _ _ hi hpo hro
    · exact buildMat_outer_cost_le N b Bc N.size hNs
  have hnotinI : base ∉ (.assign (base + 2) .emptyArr ;;
      progFor (base + 1) nReg
        (cell ;; .assign (base + 2) (.push (.var (base + 2)) (.var (base + 4)))) ;;
      .assign (base + 3) (.push (.var (base + 3)) (.var (base + 2))) : DetProg).mods := by
    intro hm
    simp only [progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
    rcases hm with hm | (hm | hm | hm) | hm
    · omega
    · omega
    · exact hnotin0 hm
    · omega
    · omega
  have hnotinN'' : nReg ∉ (.assign (base + 2) .emptyArr ;;
      progFor (base + 1) nReg
        (cell ;; .assign (base + 2) (.push (.var (base + 2)) (.var (base + 4)))) ;;
      .assign (base + 3) (.push (.var (base + 3)) (.var (base + 2))) : DetProg).mods := by
    intro hm
    simp only [progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
    rcases hm with hm | (hm | hm | hm) | hm
    · exact hne 2 (by omega) hm
    · exact hne 1 (by omega) hm
    · exact hnotinN hm
    · exact hne 2 (by omega) hm
    · exact hne 3 (by omega) hm
  have hForI := detSpec_for base nReg N
    (.assign (base + 2) .emptyArr ;;
      progFor (base + 1) nReg
        (cell ;; .assign (base + 2) (.push (.var (base + 2)) (.var (base + 4)))) ;;
      .assign (base + 3) (.push (.var (base + 3)) (.var (base + 2))))
    (fun i e => ∃ hi : i ≤ N, Inv e ∧ e (base + 3) = partialRow fRows i hi)
    (2 * (N + 1) * Bc + 150 * (N + 1) ^ 2 * (b + 10))
    (hne 0 (by omega)).symm hnotinI hnotinN''
    (fun _ e v ⟨hi, hI, hO⟩ =>
      ⟨hi, hInv_set e 0 (by omega) v hI, by rw [envSet_ne _ (by omega : base + 3 ≠ base), hO]⟩)
    (fun i hi => detSpec_weaken (hOuter i hi)
      (fun _ ⟨⟨_, h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩)
      (fun _ _ _ ⟨h1, h2⟩ _ => ⟨hi, h1, h2⟩)
      (fun _ _ => le_rfl))
  unfold progBuildMat
  apply detSpec_weaken_const
  · apply detSpec_step_assign (B₁ := 2)
      (Mid := fun e => (∃ hi : 0 ≤ N, Inv e ∧ e (base + 3) = partialRow fRows 0 hi) ∧
        e nReg = valOfNat N)
    · intro e hI
      exact ⟨⟨⟨Nat.zero_le N, hInv_set e 3 (by omega) _ hI, by simp [evalExpr, partialRow]⟩,
        by rw [envSet_ne _ (hne 3 (by omega)), hInv_n e hI]⟩, by simp [evalExpr]⟩
    apply detSpec_step hForI
      (Mid := fun e => e (base + 3) = valOfDyadicMat F)
      (fun _ _ _ ⟨⟨_, _, hO⟩, _, _⟩ _ => by
        rw [hO]
        exact partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfDyadicC (F i)) id)
    refine detSpec_last_assign (B := 20 * (N + 1) ^ 2 * (b + 10)) ?_
    intro e hO
    refine ⟨by rw [envSet_self]; exact hO, ?_⟩
    simp only [evalExpr, hO]
    exact bitLen_valOfDyadicMat_le_of_entries F b hF_bl
  · exact buildMat_main_cost_le N b Bc N.size hNs

/-! ### Shared `evalExpr` and `maxBitLen` helpers for `Node4Scale` -/

private lemma evalExpr_eNeg_int (env : ℕ → Val) (e : Expr) (z : ℤ)
    (h : (evalExpr env e).1 = valOfInt z) :
    (evalExpr env (eNeg e)).1 = valOfInt (-z) ∧
    (evalExpr env (eNeg e)).2 = (evalExpr env e).2 + z.natAbs.size + 6 := by
  unfold eNeg
  have h0 : (evalExpr env (.const 0)).1 = valOfInt 0 := rfl
  obtain ⟨hv, hc⟩ := evalExpr_sub_int env (.const 0) e 0 z h0 h
  rw [zero_sub] at hv
  refine ⟨hv, ?_⟩
  rw [hc]
  simp only [evalExpr, bitLen_valOfInt, Int.natAbs_zero, Nat.size_zero]
  omega

private lemma evalExpr_get2_valOfDyadicMat {N : ℕ} (M : DyadicMat N) (b : ℕ)
    (hMb : M.maxBitLen ≤ b) (env : ℕ → Val) (aReg iReg jReg : ℕ) {i j : ℕ}
    (hi : i < N) (hj : j < N)
    (ha : env aReg = valOfDyadicMat M) (hi_e : env iReg = valOfNat i)
    (hj_e : env jReg = valOfNat j) :
    (evalExpr env (.get (.get (.var aReg) (.var iReg)) (.var jReg))).1 =
      valOfDyadicC (M ⟨i, hi⟩ ⟨j, hj⟩) ∧
    (evalExpr env (.get (.get (.var aReg) (.var iReg)) (.var jReg))).2 ≤
      80 * (N + 1) ^ 2 * (b + 10) := by
  obtain ⟨hv1, hc1⟩ := evalExpr_get_valOfDyadicMat M env (.var aReg) (.var iReg) hi ha hi_e
  obtain ⟨hv2, hc2⟩ := evalExpr_get_valOfFinVec valOfDyadicC (M ⟨i, hi⟩) env
    (.get (.var aReg) (.var iReg)) (.var jReg) hj hv1 hj_e
  refine ⟨hv2, ?_⟩
  rw [hc2, hc1]
  have hM_bl : (valOfDyadicMat M).bitLen ≤ 20 * (N + 1) ^ 2 * (b + 10) :=
    bitLen_valOfDyadicMat_le_of_entries M b (fun r c =>
      le_trans (DyadicMat.coordBitLen_le_maxBitLen M r c) hMb)
  have hrow_bl : (valOfFinVec valOfDyadicC (M ⟨i, hi⟩)).bitLen ≤ 20 * (N + 1) ^ 2 * (b + 10) := by
    have h1 : ∀ c : Fin N, (valOfDyadicC (M ⟨i, hi⟩ c)).bitLen ≤ 3 * b + 7 := fun c =>
      le_trans (bitLen_valOfDyadicC_le _) (by
        have := le_trans (DyadicMat.coordBitLen_le_maxBitLen M ⟨i, hi⟩ c) hMb; omega)
    have h2 := bitLen_valOfFinVec_le h1
    have h3 : N * (1 + (3 * b + 7)) ≤ N * (2 + N * (3 * b + 8)) := by
      have hN1 : 1 ≤ N := by omega
      have h3a : 1 + (3 * b + 7) ≤ 2 + N * (3 * b + 8) := by
        have := Nat.le_mul_of_pos_left (3 * b + 8) hN1; omega
      exact Nat.mul_le_mul_left N h3a
    have h4 := n4_poly_mat N b
    omega
  have his : i.size ≤ N := le_trans (nat_size_mono (le_of_lt hi)) (nat_size_le_self N)
  have hjs : j.size ≤ N := le_trans (nat_size_mono (le_of_lt hj)) (nat_size_le_self N)
  set X := (N + 1) ^ 2 * (b + 10)
  have hNX : N + 1 ≤ X := le_trans (Nat.le_self_pow (by decide) _)
    (Nat.le_mul_of_pos_right _ (by omega))
  have h20 : 20 * (N + 1) ^ 2 * (b + 10) = 20 * X := by dsimp only [X]; ring
  have h80 : 80 * (N + 1) ^ 2 * (b + 10) = 80 * X := by dsimp only [X]; ring
  simp only [evalExpr, ha, hi_e, hj_e, bitLen_valOfNat]
  omega

lemma costMatMulD_mono {N b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    costMatMulD N b₁ ≤ costMatMulD N b₂ := by
  unfold costMatMulD
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (by omega))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))

lemma costMatTransOpD_mono {N b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    costMatTransOpD N b₁ ≤ costMatTransOpD N b₂ := by
  unfold costMatTransOpD
  exact Nat.mul_le_mul_left _ (by omega)

lemma matConjTransD_maxBitLen_le {N : ℕ} (A : DyadicMat N) :
    (matConjTransD A).maxBitLen ≤ A.maxBitLen := by
  unfold DyadicMat.maxBitLen
  refine Finset.sup_le fun p _ => ?_
  have h1 : (matConjTransD A p.1 p.2).coordBitLen = (A p.2 p.1).coordBitLen := by
    simp [matConjTransD, conjD, DyadicC.coordBitLen]
  rw [h1]
  exact DyadicMat.coordBitLen_le_maxBitLen A p.2 p.1

lemma asmScaledD_maxBitLen_le {R N : ℕ} (hR : 0 < R) (C : Fin R → Fin R → DyadicMat N)
    (sh b : ℕ) (hb : ∀ i j, (C i j).maxBitLen ≤ b) :
    (asmScaledD hR C sh).maxBitLen ≤ b + sh := by
  unfold DyadicMat.maxBitLen
  refine Finset.sup_le fun p _ => ?_
  unfold asmScaledD DyadicC.coordBitLen
  dsimp only
  set i : Fin R := ⟨p.1.val % R, Nat.mod_lt _ hR⟩
  set j : Fin R := ⟨p.2.val % R, Nat.mod_lt _ hR⟩
  set x : Fin N := ⟨p.1.val / R, Nat.div_lt_of_lt_mul (by linarith [p.1.isLt])⟩
  set y : Fin N := ⟨p.2.val / R, Nat.div_lt_of_lt_mul (by linarith [p.2.isLt])⟩
  have hc : (C i j x y).coordBitLen ≤ b :=
    le_trans (DyadicMat.coordBitLen_le_maxBitLen (C i j) x y) (hb i j)
  have hre := dyadicC_re_size_le (C i j x y)
  have him := dyadicC_im_size_le (C i j x y)
  have he := dyadicC_e_le (C i j x y)
  simp only [max_le_iff]; omega

lemma scaleGaussD_maxBitLen_le {M : ℕ} (A : DyadicMat M) (reS imS : ℤ)
    (hre : reS.natAbs ≤ 2) (him : imS.natAbs ≤ 2) :
    (scaleGaussD A reS imS).maxBitLen ≤ A.maxBitLen + 3 := by
  show Finset.univ.sup (fun p : Fin M × Fin M => (scaleGaussD A reS imS p.1 p.2).coordBitLen) ≤
    A.maxBitLen + 3
  refine Finset.sup_le fun p _ => ?_
  unfold scaleGaussD DyadicC.coordBitLen
  dsimp only
  set d := A p.1 p.2
  have hd : d.coordBitLen ≤ A.maxBitLen := DyadicMat.coordBitLen_le_maxBitLen A p.1 p.2
  have hr : d.re.natAbs.size + 1 ≤ A.maxBitLen := le_trans (dyadicC_re_size_le d) hd
  have hi : d.im.natAbs.size + 1 ≤ A.maxBitLen := le_trans (dyadicC_im_size_le d) hd
  have he : d.e + 1 ≤ A.maxBitLen := le_trans (dyadicC_e_le d) hd
  have hlin : ∀ a b : ℤ, (reS * a + imS * b).natAbs.size ≤ max a.natAbs.size b.natAbs.size + 2 := by
    intro a b
    apply Nat.size_le.mpr
    have ha : a.natAbs < 2 ^ max a.natAbs.size b.natAbs.size :=
      lt_of_lt_of_le (nat_lt_two_pow_size _) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hb : b.natAbs < 2 ^ max a.natAbs.size b.natAbs.size :=
      lt_of_lt_of_le (nat_lt_two_pow_size _) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have htri : (reS * a + imS * b).natAbs ≤ reS.natAbs * a.natAbs + imS.natAbs * b.natAbs := by
      calc (reS * a + imS * b).natAbs ≤ (reS * a).natAbs + (imS * b).natAbs := Int.natAbs_add_le _ _
        _ = reS.natAbs * a.natAbs + imS.natAbs * b.natAbs := by rw [Int.natAbs_mul, Int.natAbs_mul]
    have h4 : 2 ^ (max a.natAbs.size b.natAbs.size + 2) = 4 * 2 ^ max a.natAbs.size b.natAbs.size := by
      rw [pow_add]; ring
    have h1 : reS.natAbs * a.natAbs ≤ 2 * a.natAbs := Nat.mul_le_mul_right _ hre
    have h2 : imS.natAbs * b.natAbs ≤ 2 * b.natAbs := Nat.mul_le_mul_right _ him
    omega
  have hsub : (reS * d.re - imS * d.im).natAbs.size ≤ max d.re.natAbs.size d.im.natAbs.size + 2 := by
    have heq : reS * d.re - imS * d.im = reS * d.re + imS * (-d.im) := by ring
    rw [heq]; simpa [Int.natAbs_neg] using hlin d.re (-d.im)
  have hadd := hlin d.im d.re
  simp only [max_le_iff]
  refine ⟨by omega, by omega, by omega⟩

lemma hdCpartD_maxBitLen_le {M : ℕ} (hc t : ℕ) (B : DyadicMat M) (E : ℕ) :
    (hdCpartD hc t B E).maxBitLen ≤ max B.maxBitLen (E + 1) := by
  show Finset.univ.sup (fun p : Fin (2 * M) × Fin (2 * M) => (hdCpartD hc t B E p.1 p.2).coordBitLen) ≤
    max B.maxBitLen (E + 1)
  refine Finset.sup_le fun p _ => ?_
  unfold hdCpartD
  dsimp only
  have h0 : (⟨0, 0, E⟩ : DyadicC).coordBitLen ≤ max B.maxBitLen (E + 1) := by
    simp [DyadicC.coordBitLen]
  split_ifs
  · exact le_trans (DyadicMat.coordBitLen_le_maxBitLen B _ _) (le_max_left _ _)
  · exact h0
  · exact h0
  · have hc_eq : ∀ d : DyadicC, (conjD d).coordBitLen = d.coordBitLen := fun d => by
      simp [conjD, DyadicC.coordBitLen]
    rw [hc_eq]
    exact le_trans (DyadicMat.coordBitLen_le_maxBitLen B _ _) (le_max_left _ _)
  · exact h0
  · exact h0

lemma ppF1D_maxBitLen_le {K : ℕ} (Y : DyadicMat K) (E : ℕ) :
    (ppF1D Y E).maxBitLen ≤ max Y.maxBitLen E + 3 := by
  show Finset.univ.sup (fun p : Fin K × Fin K => (ppF1D Y E p.1 p.2).coordBitLen) ≤
    max Y.maxBitLen E + 3
  refine Finset.sup_le fun p _ => ?_
  unfold ppF1D DyadicC.coordBitLen
  dsimp only
  set d := Y p.1 p.2
  have hd := DyadicMat.coordBitLen_le_maxBitLen Y p.1 p.2
  have hr := le_trans (dyadicC_re_size_le d) hd
  have hi := le_trans (dyadicC_im_size_le d) hd
  have hsub : ((2 : ℤ) ^ E - d.im).natAbs.size ≤ max E d.im.natAbs.size + 2 := by
    apply Nat.size_le.mpr
    have htri : ((2 : ℤ) ^ E - d.im).natAbs ≤ 2 ^ E + d.im.natAbs := by
      calc ((2 : ℤ) ^ E - d.im).natAbs = ((2 : ℤ) ^ E + (-d.im)).natAbs := by ring_nf
        _ ≤ ((2 : ℤ) ^ E).natAbs + (-d.im).natAbs := Int.natAbs_add_le _ _
        _ = 2 ^ E + d.im.natAbs := by rw [Int.natAbs_pow, Int.natAbs_neg]; rfl
    have h1 : 2 ^ E ≤ 2 ^ max E d.im.natAbs.size := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have h2 : d.im.natAbs < 2 ^ max E d.im.natAbs.size :=
      lt_of_lt_of_le (nat_lt_two_pow_size _) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have h4 : 2 ^ (max E d.im.natAbs.size + 2) = 4 * 2 ^ max E d.im.natAbs.size := by
      rw [pow_add]; ring
    omega
  split_ifs <;> simp only [Int.natAbs_neg, max_le_iff] <;> exact ⟨by omega, by omega, by omega⟩

lemma ppF2D_maxBitLen_le {K : ℕ} (Y2 : DyadicMat K) (E : ℕ) :
    (ppF2D Y2 E).maxBitLen ≤ max Y2.maxBitLen (2 * E + 1) + 3 := by
  show Finset.univ.sup (fun p : Fin K × Fin K => (ppF2D Y2 E p.1 p.2).coordBitLen) ≤
    max Y2.maxBitLen (2 * E + 1) + 3
  refine Finset.sup_le fun p _ => ?_
  unfold ppF2D DyadicC.coordBitLen
  dsimp only
  set d := Y2 p.1 p.2
  have hd := DyadicMat.coordBitLen_le_maxBitLen Y2 p.1 p.2
  have hr := le_trans (dyadicC_re_size_le d) hd
  have hi := le_trans (dyadicC_im_size_le d) hd
  have hsub : ((2 : ℤ) ^ (2 * E + 1) - d.re).natAbs.size ≤ max (2 * E + 1) d.re.natAbs.size + 2 := by
    apply Nat.size_le.mpr
    have htri : ((2 : ℤ) ^ (2 * E + 1) - d.re).natAbs ≤ 2 ^ (2 * E + 1) + d.re.natAbs := by
      calc ((2 : ℤ) ^ (2 * E + 1) - d.re).natAbs = ((2 : ℤ) ^ (2 * E + 1) + (-d.re)).natAbs := by ring_nf
        _ ≤ ((2 : ℤ) ^ (2 * E + 1)).natAbs + (-d.re).natAbs := Int.natAbs_add_le _ _
        _ = 2 ^ (2 * E + 1) + d.re.natAbs := by rw [Int.natAbs_pow, Int.natAbs_neg]; rfl
    have h1 : 2 ^ (2 * E + 1) ≤ 2 ^ max (2 * E + 1) d.re.natAbs.size :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have h2 : d.re.natAbs < 2 ^ max (2 * E + 1) d.re.natAbs.size :=
      lt_of_lt_of_le (nat_lt_two_pow_size _) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have h4 : 2 ^ (max (2 * E + 1) d.re.natAbs.size + 2) =
        4 * 2 ^ max (2 * E + 1) d.re.natAbs.size := by rw [pow_add]; ring
    omega
  split_ifs <;> simp only [Int.natAbs_neg, max_le_iff] <;> exact ⟨by omega, by omega, by omega⟩

lemma ppMatD_maxBitLen_le {K : ℕ} (Y : DyadicMat K) (E : ℕ) :
    (ppMatD Y E).maxBitLen ≤ 3 * K.size + 10 * Y.maxBitLen + 6 * E + 22 := by
  unfold ppMatD
  have h1 := matMulD_maxBitLen_le (ppF1D Y E) (ppF2D (matMulD Y Y) E)
  have h2 := ppF1D_maxBitLen_le Y E
  have h3 := ppF2D_maxBitLen_le (matMulD Y Y) E
  have h4 := matMulD_maxBitLen_le Y Y
  omega

lemma negIBlk01D_maxBitLen_le {M : ℕ} (P : DyadicMat (2 * M)) :
    (negIBlk01D P).maxBitLen ≤ P.maxBitLen := by
  show Finset.univ.sup (fun p : Fin M × Fin M => (negIBlk01D P p.1 p.2).coordBitLen) ≤
    P.maxBitLen
  refine Finset.sup_le fun p _ => ?_
  unfold negIBlk01D DyadicC.coordBitLen
  dsimp only
  set d := P ⟨p.1.val, by omega⟩ ⟨M + p.2.val, by omega⟩
  have hd := DyadicMat.coordBitLen_le_maxBitLen P ⟨p.1.val, by omega⟩ ⟨M + p.2.val, by omega⟩
  have hr := le_trans (dyadicC_re_size_le d) hd
  have hi := le_trans (dyadicC_im_size_le d) hd
  have he := le_trans (dyadicC_e_le d) hd
  simp only [Int.natAbs_neg, max_le_iff]
  exact ⟨by omega, by omega, by omega⟩

private lemma evalExpr_len_valOfDyadicMat_cost {M : ℕ} (A : DyadicMat M) (b : ℕ)
    (hb : A.maxBitLen ≤ b) (e : ℕ → Val) (r : ℕ) (hA : e r = valOfDyadicMat A) :
    (evalExpr e (.len (.var r))).2 ≤ 40 * (M + 1) ^ 2 * (b + 10) := by
  obtain ⟨_, hc⟩ := evalExpr_len_valOfDyadicMat A e (.var r) hA
  have hbl := bitLen_valOfDyadicMat_le_of_entries A b (fun i j =>
    le_trans (DyadicMat.coordBitLen_le_maxBitLen A i j) hb)
  rw [hc]; simp only [evalExpr, hA]
  set X := (M + 1) ^ 2 * (b + 10)
  have h20 : 20 * (M + 1) ^ 2 * (b + 10) = 20 * X := by dsimp only [X]; ring
  have h40 : 40 * (M + 1) ^ 2 * (b + 10) = 40 * X := by dsimp only [X]; ring
  omega

lemma combineGmapD_maxBitLen_le {M : ℕ} (F0 F1 F2 F3 : DyadicMat M) (bF : ℕ)
    (h0 : F0.maxBitLen ≤ bF) (h1 : F1.maxBitLen ≤ bF)
    (h2 : F2.maxBitLen ≤ bF) (h3 : F3.maxBitLen ≤ bF) :
    (combineGmapD F0 F1 F2 F3).maxBitLen ≤ bF + 5 := by
  unfold DyadicMat.maxBitLen
  refine Finset.sup_le fun p _ => ?_
  unfold combineGmapD DyadicC.coordBitLen
  dsimp only
  have hlin : ∀ z0 z1 z2 z3 : ℤ,
      z0.natAbs.size + 1 ≤ bF → z1.natAbs.size + 1 ≤ bF →
      z2.natAbs.size + 1 ≤ bF → z3.natAbs.size + 1 ≤ bF →
      (12 * z0 - z1 - z2 - z3).natAbs.size + 1 ≤ bF + 5 := by
    intro z0 z1 z2 z3 s0 s1 s2 s3
    have hsz : (12 * z0 - z1 - z2 - z3).natAbs.size ≤ bF + 4 := by
      apply Nat.size_le.mpr
      have k0 : z0.natAbs < 2 ^ bF := lt_of_lt_of_le (nat_lt_two_pow_size _)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have k1 : z1.natAbs < 2 ^ bF := lt_of_lt_of_le (nat_lt_two_pow_size _)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have k2 : z2.natAbs < 2 ^ bF := lt_of_lt_of_le (nat_lt_two_pow_size _)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have k3 : z3.natAbs < 2 ^ bF := lt_of_lt_of_le (nat_lt_two_pow_size _)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have htri : (12 * z0 - z1 - z2 - z3).natAbs ≤
          12 * z0.natAbs + z1.natAbs + z2.natAbs + z3.natAbs := by
        have t1 := Int.natAbs_sub_le (12 * z0 - z1 - z2) z3
        have t2 := Int.natAbs_sub_le (12 * z0 - z1) z2
        have t3 := Int.natAbs_sub_le (12 * z0) z1
        have t4 : (12 * z0).natAbs = 12 * z0.natAbs := by rw [Int.natAbs_mul]; rfl
        omega
      have h16 : 2 ^ (bF + 4) = 16 * 2 ^ bF := by rw [pow_add]; ring
      omega
    omega
  have c0 := le_trans (DyadicMat.coordBitLen_le_maxBitLen F0 p.1 p.2) h0
  have c1 := le_trans (DyadicMat.coordBitLen_le_maxBitLen F1 p.1 p.2) h1
  have c2 := le_trans (DyadicMat.coordBitLen_le_maxBitLen F2 p.1 p.2) h2
  have c3 := le_trans (DyadicMat.coordBitLen_le_maxBitLen F3 p.1 p.2) h3
  simp only [max_le_iff]
  refine ⟨hlin _ _ _ _ (le_trans (dyadicC_re_size_le _) c0) (le_trans (dyadicC_re_size_le _) c1)
      (le_trans (dyadicC_re_size_le _) c2) (le_trans (dyadicC_re_size_le _) c3),
    hlin _ _ _ _ (le_trans (dyadicC_im_size_le _) c0) (le_trans (dyadicC_im_size_le _) c1)
      (le_trans (dyadicC_im_size_le _) c2) (le_trans (dyadicC_im_size_le _) c3), ?_⟩
  have he := le_trans (dyadicC_e_le (F0 p.1 p.2)) c0
  omega

/-! ### `progOneD`: identity dyadic matrix -/

/-- Build `oneD N` (identity dyadic matrix with `.e = 0`) into `dst`.
Scratch block: `[base, base + 6)`. -/
def progOneD (nReg dst base : ℕ) : DetProg :=
  progBuildMat nReg dst base
    (.ite (.eq (.var base) (.var (base + 1)))
      (.assign (base + 4) (eTriple (.const 1) (.const 0) (.const 0)))
      (.assign (base + 4) (eTriple (.const 0) (.const 0) (.const 0))))

lemma progOneD_mods (nReg dst base : ℕ) :
    ∀ r ∈ (progOneD nReg dst base).mods, r = dst ∨ InBlock r base 6 :=
  progBuildMat_mods nReg dst base 6 _ (by omega) fun r hr => by
    simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> exact ⟨by omega, by omega⟩

def costOneD (N : ℕ) : ℕ := costBuildMat N 2 (4 * N + 60)

theorem progOneD_spec (nReg dst base N : ℕ) (hn_out : OutBlock nReg base 6) :
    DetSpec (progOneD nReg dst base)
      (fun env => env nReg = valOfNat N)
      (fun _ env' => env' dst = valOfDyadicMat (oneD N))
      (fun _ => costOneD N) := by
  unfold progOneD costOneD
  refine progBuildMat_spec nReg dst base 6 N 2 (4 * N + 60) _
    (fun e => e nReg = valOfNat N) (oneD N) (by omega) hn_out
    (fun e e' hN hfr => by rw [hfr nReg (fun h => outBlock_ne_inBlock hn_out h rfl), hN])
    (fun _ h => h)
    (fun r hr => by
      simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact ⟨by omega, by omega⟩)
    (fun i j hi hj => ?_)
    (fun i j => le_trans (DyadicMat.coordBitLen_le_maxBitLen (oneD N) i j) (oneD_maxBitLen_le N))
  have his : i.size ≤ N := le_trans (nat_size_mono (le_of_lt hi)) (nat_size_le_self N)
  have hjs : j.size ≤ N := le_trans (nat_size_mono (le_of_lt hj)) (nat_size_le_self N)
  apply detSpec_weaken_const
  · refine detSpec_ite_const (Bg := 4 * N + 12) (Bt := 40) (Bf := 40) ?_ ?_ ?_
    · intro e ⟨_, hI, hJ⟩
      simp only [evalExpr, hI, hJ, bitLen_valOfNat]; omega
    · refine detSpec_last_assign (B := 40) ?_
      intro e ⟨⟨_, hI, hJ⟩, hct⟩
      have hij : (⟨i, hi⟩ : Fin N) = ⟨j, hj⟩ := by
        simp only [evalExpr, hI, hJ, valOfNat] at hct
        split_ifs at hct with heq
        · exact Fin.ext (Int.ofNat_inj.mp (Val.int.inj heq))
        · simp at hct
      obtain ⟨hv, hc⟩ := evalExpr_eTriple e (.const 1) (.const 0) (.const 0)
        (valOfInt 1) (valOfInt 0) (valOfNat 0) rfl rfl rfl
      refine ⟨by rw [envSet_self, hv]; simp [oneD, hij, valOfDyadicC], ?_⟩
      rw [hc]; simp [evalExpr, bitLen_valOfInt, bitLen_valOfNat, nat_size_one]
    · refine detSpec_last_assign (B := 40) ?_
      intro e ⟨⟨_, hI, hJ⟩, hcf⟩
      have hij : (⟨i, hi⟩ : Fin N) ≠ ⟨j, hj⟩ := by
        intro heq
        have : i = j := congrArg Fin.val heq
        subst this; simp [evalExpr, hI, hJ, valOfNat] at hcf
      obtain ⟨hv, hc⟩ := evalExpr_eTriple e (.const 0) (.const 0) (.const 0)
        (valOfInt 0) (valOfInt 0) (valOfNat 0) rfl rfl rfl
      refine ⟨by rw [envSet_self, hv]; simp [oneD, hij, valOfDyadicC], ?_⟩
      rw [hc]; simp [evalExpr, bitLen_valOfInt, bitLen_valOfNat]
  · omega

/-! ### `progAsmScaledD`: scaled block assembly from flat child array -/

/-- Assemble `asmScaledD hR C sh` directly from a flat array `cArrReg` containing `C i j` at
index `off + i * R + j`. Scratch block: `[base, base + 14)`. -/
def progAsmScaledD (cArrReg offReg rReg nReg shReg dst base : ℕ) : DetProg :=
  let rDim := base
  let sub := base + 1 -- progBuildMat uses [base+1, base+14), cell uses [base+5, base+14)
  let rR := sub
  let rS := sub + 1
  let rOut := sub + 4
  let rI := sub + 5
  let rJ := sub + 6
  let rX := sub + 7
  let rY := sub + 8
  let rCIdx := sub + 9
  let rCMat := sub + 10
  let rEnt := sub + 11
  let cell : DetProg :=
    .assign rI (.mod (.var rR) (.var rReg)) ;;
    .assign rX (.div (.var rR) (.var rReg)) ;;
    .assign rJ (.mod (.var rS) (.var rReg)) ;;
    .assign rY (.div (.var rS) (.var rReg)) ;;
    .assign rCIdx (.add (.var offReg) (.add (.mul (.var rI) (.var rReg)) (.var rJ))) ;;
    .assign rCMat (.get (.var cArrReg) (.var rCIdx)) ;;
    .assign rEnt (.get (.get (.var rCMat) (.var rX)) (.var rY)) ;;
    .assign rOut (eTriple (.get (.var rEnt) (.const 0)) (.get (.var rEnt) (.const 1))
      (.add (.get (.var rEnt) (.const 2)) (.var shReg)))
  .assign rDim (.mul (.var rReg) (.var nReg)) ;;
  progBuildMat rDim dst sub cell

lemma progAsmScaledD_mods (cArrReg offReg rReg nReg shReg dst base : ℕ) :
    ∀ r ∈ (progAsmScaledD cArrReg offReg rReg nReg shReg dst base).mods,
      r = dst ∨ InBlock r base 14 := by
  intro r hr
  simp only [progAsmScaledD, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | hb
  · exact Or.inr ⟨le_rfl, by omega⟩
  · rcases progBuildMat_mods base dst (base + 1) 13 _ (by omega) (fun s hs => by
        simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
      r hb with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost upper bound for `progAsmScaledD`. -/
def costAsmScaledD (M_arr R N b sh : ℕ) : ℕ :=
  let Bc := 250 * (M_arr + 1) * (N + 1) ^ 2 * (b + sh + 10) +
    200 * (R * N + M_arr + sh + 10) ^ 2
  1 + 10 * (R + N + 4) ^ 2 + costBuildMat (R * N) (b + sh) Bc

theorem progAsmScaledD_spec (cArrReg offReg rReg nReg shReg dst base M_arr R N b sh : ℕ)
    (hR : 0 < R) (cArr : Fin M_arr → DyadicMat N) (hc_b : ∀ k, (cArr k).maxBitLen ≤ b)
    (off : ℕ) (hoff : off + R * R ≤ M_arr)
    (hc_out : OutBlock cArrReg base 14) (ho_out : OutBlock offReg base 14)
    (hr_out : OutBlock rReg base 14) (hn_out : OutBlock nReg base 14)
    (hsh_out : OutBlock shReg base 14) :
    let C : Fin R → Fin R → DyadicMat N := fun i j =>
      cArr ⟨off + i.val * R + j.val, by
        have hi : i.val + 1 ≤ R := i.isLt
        have hm : (i.val + 1) * R ≤ R * R := Nat.mul_le_mul_right R hi
        have hj : j.val < R := j.isLt
        nlinarith only [hm, hj, hoff]⟩
    DetSpec (progAsmScaledD cArrReg offReg rReg nReg shReg dst base)
      (fun env => env cArrReg = valOfFinVec valOfDyadicMat cArr ∧ env offReg = valOfNat off ∧
        env rReg = valOfNat R ∧ env nReg = valOfNat N ∧ env shReg = valOfNat sh)
      (fun _ env' => env' dst = valOfDyadicMat (asmScaledD hR C sh))
      (fun _ => costAsmScaledD M_arr R N b sh) := by
  intro C
  unfold progAsmScaledD costAsmScaledD
  let rDim := base; set sub := base + 1
  set rR := sub; set rS := sub + 1; set rOut := sub + 4
  set rI := sub + 5; set rJ := sub + 6; set rX := sub + 7; set rY := sub + 8
  set rCIdx := sub + 9; set rCMat := sub + 10; set rEnt := sub + 11
  set Bc := 250 * (M_arr + 1) * (N + 1) ^ 2 * (b + sh + 10) +
    200 * (R * N + M_arr + sh + 10) ^ 2
  have hRs : R.size ≤ R := nat_size_le_self R
  have hNs : N.size ≤ N := nat_size_le_self N
  have hshs : sh.size ≤ sh := nat_size_le_self sh
  have hRNs : (R * N).size ≤ R * N := nat_size_le_self (R * N)
  have hMs : M_arr.size ≤ M_arr := nat_size_le_self M_arr
  have hArr_bl : (valOfFinVec valOfDyadicMat cArr).bitLen ≤
      25 * (M_arr + 1) * (N + 1) ^ 2 * (b + 10) := by
    have h1 := bitLen_valOfFinVec_le (enc := valOfDyadicMat) (f := cArr)
      (B := 20 * (N + 1) ^ 2 * (b + 10)) (fun k =>
        bitLen_valOfDyadicMat_le_of_entries (cArr k) b (fun r c =>
          le_trans (DyadicMat.coordBitLen_le_maxBitLen (cArr k) r c) (hc_b k)))
    set X := (N + 1) ^ 2 * (b + 10)
    have hX1 : 1 ≤ X := Nat.one_le_of_lt (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos N)) (by omega))
    have h2 : M_arr * (1 + 20 * X) ≤ M_arr * (21 * X) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 1 + M_arr * (21 * X) ≤ 25 * (M_arr + 1) * X := by
      have h3a : M_arr * (21 * X) = 21 * (M_arr * X) := by ring
      have h3b : 25 * (M_arr + 1) * X = 25 * (M_arr * X) + 25 * X := by ring
      omega
    have h20 : 20 * (N + 1) ^ 2 * (b + 10) = 20 * X := by dsimp only [X]; ring
    have h25 : 25 * (M_arr + 1) * (N + 1) ^ 2 * (b + 10) = 25 * (M_arr + 1) * X := by
      dsimp only [X]; ring
    rw [h20] at h1; rw [h25]; omega
  let Inv : (ℕ → Val) → Prop := fun e =>
    e cArrReg = valOfFinVec valOfDyadicMat cArr ∧ e offReg = valOfNat off ∧
    e rReg = valOfNat R ∧ e nReg = valOfNat N ∧ e shReg = valOfNat sh ∧ e rDim = valOfNat (R * N)
  have hInv_out : ∀ e e', Inv e → (∀ r, ¬ InBlock r sub 13 → e' r = e r) → Inv e' := by
    intro e e' ⟨h1, h2, h3, h4, h5, h6⟩ hfr
    exact ⟨by rw [hfr cArrReg (fun h => outBlock_ne_inBlock (outBlock_sub hc_out (by omega)) h rfl), h1],
      by rw [hfr offReg (fun h => outBlock_ne_inBlock (outBlock_sub ho_out (by omega)) h rfl), h2],
      by rw [hfr rReg (fun h => outBlock_ne_inBlock (outBlock_sub hr_out (by omega)) h rfl), h3],
      by rw [hfr nReg (fun h => outBlock_ne_inBlock (outBlock_sub hn_out (by omega)) h rfl), h4],
      by rw [hfr shReg (fun h => outBlock_ne_inBlock (outBlock_sub hsh_out (by omega)) h rfl), h5],
      by rw [hfr rDim (fun ⟨h1', _⟩ => by omega), h6]⟩
  have hInv_set : ∀ e off', off' < 13 → ∀ v, Inv e → Inv (envSet e (sub + off') v) := fun e off' ho' v hI =>
    hInv_out e _ hI fun r hr => envSet_ne _ (fun h => hr ⟨by omega, by omega⟩) v
  apply detSpec_step_assign (B₁ := 10 * (R + N + 4) ^ 2) (Mid := Inv)
  · intro e ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨hv, hc⟩ := evalExpr_mul_nat e (.var rReg) (.var nReg) R N h3 h4
    refine ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hc_out ⟨le_rfl, by omega⟩), h1],
      by rw [envSet_ne _ (outBlock_ne_inBlock ho_out ⟨le_rfl, by omega⟩), h2],
      by rw [envSet_ne _ (outBlock_ne_inBlock hr_out ⟨le_rfl, by omega⟩), h3],
      by rw [envSet_ne _ (outBlock_ne_inBlock hn_out ⟨le_rfl, by omega⟩), h4],
      by rw [envSet_ne _ (outBlock_ne_inBlock hsh_out ⟨le_rfl, by omega⟩), h5],
      by rw [envSet_self, hv]⟩, ?_⟩
    rw [hc]; simp only [evalExpr, h3, h4, bitLen_valOfNat]
    nlinarith only [hRs, hNs]
  refine progBuildMat_spec rDim dst sub 13 (R * N) (b + sh) Bc _ Inv (asmScaledD hR C sh)
      (by omega) (Or.inl (by omega)) hInv_out (fun _ h => h.2.2.2.2.2)
      (fun r hr => by
        simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
      (fun r s hr hs => ?_)
      (fun r s => le_trans (DyadicMat.coordBitLen_le_maxBitLen _ r s)
        (asmScaledD_maxBitLen_le hR C sh b (fun i j => hc_b _)))
  · let i : Fin R := ⟨r % R, Nat.mod_lt _ hR⟩
    let j : Fin R := ⟨s % R, Nat.mod_lt _ hR⟩
    let x : Fin N := ⟨r / R, Nat.div_lt_of_lt_mul (by linarith)⟩
    let y : Fin N := ⟨s / R, Nat.div_lt_of_lt_mul (by linarith)⟩
    let cIdx : ℕ := off + i.val * R + j.val
    have hcIdx_lt : cIdx < M_arr := by
      have hi' : i.val + 1 ≤ R := i.isLt
      have hm : (i.val + 1) * R ≤ R * R := Nat.mul_le_mul_right R hi'
      have hj' : j.val < R := j.isLt
      dsimp only [cIdx]; nlinarith only [hm, hj', hoff]
    have hrs : r.size ≤ R * N := le_trans (nat_size_mono (le_of_lt hr)) hRNs
    have hss : s.size ≤ R * N := le_trans (nat_size_mono (le_of_lt hs)) hRNs
    have his : i.val.size ≤ R := le_trans (nat_size_mono (le_of_lt i.isLt)) hRs
    have hjs : j.val.size ≤ R := le_trans (nat_size_mono (le_of_lt j.isLt)) hRs
    have hxs : x.val.size ≤ N := le_trans (nat_size_mono (le_of_lt x.isLt)) hNs
    have hys : y.val.size ≤ N := le_trans (nat_size_mono (le_of_lt y.isLt)) hNs
    have hoffs : off.size ≤ M_arr := le_trans (nat_size_mono (by omega : off ≤ M_arr)) hMs
    have hcIdxs : cIdx.size ≤ M_arr := le_trans (nat_size_mono (le_of_lt hcIdx_lt)) hMs
    have hiRs : (i.val * R).size ≤ M_arr := by
      have h1 : i.val * R ≤ M_arr := by dsimp only [cIdx] at hcIdx_lt; omega
      exact le_trans (nat_size_mono h1) hMs
    have hiRjs : (i.val * R + j.val).size ≤ M_arr := by
      have h1 : i.val * R + j.val ≤ M_arr := by dsimp only [cIdx] at hcIdx_lt; omega
      exact le_trans (nat_size_mono h1) hMs
    have hR_le_RN : R ≤ R * N := Nat.le_mul_of_pos_right R (by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hr)
    set U := R * N + M_arr + sh + 10
    set ent := C i j x y
    have hent_b : ent.coordBitLen ≤ b :=
      le_trans (DyadicMat.coordBitLen_le_maxBitLen (C i j) x y) (hc_b _)
    have hent_bl : (valOfDyadicC ent).bitLen ≤ 3 * b + 7 :=
      le_trans (bitLen_valOfDyadicC_le ent) (by omega)
    have hent_re : ent.re.natAbs.size + 1 ≤ b := le_trans (dyadicC_re_size_le ent) hent_b
    have hent_im : ent.im.natAbs.size + 1 ≤ b := le_trans (dyadicC_im_size_le ent) hent_b
    have hent_e : ent.e + 1 ≤ b := le_trans (dyadicC_e_le ent) hent_b
    have hent_es : ent.e.size + 1 ≤ b := le_trans (dyadicC_e_size_le ent) hent_b
    apply detSpec_weaken_const
    · apply detSpec_step_assign (B₁ := 10 * U ^ 2)
        (Mid := fun e => Inv e ∧ e rR = valOfNat r ∧ e rS = valOfNat s ∧ e rI = valOfNat i.val)
      · intro e ⟨hI, hEr, hEs⟩
        refine ⟨⟨hInv_set e 5 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rR ≠ rI), hEr],
          by rw [envSet_ne _ (by omega : rS ≠ rI), hEs],
          by rw [envSet_self]; simp [evalExpr, rR, hEr, hI.2.2.1, valOfNat, i, Int.natCast_emod]⟩, ?_⟩
        simp only [evalExpr, rR, hEr, hI.2.2.1, bitLen_valOfNat, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
        have h1 : r.size + 2 ≤ U := by dsimp only [U]; omega
        have h2 : R.size + 2 ≤ U := by dsimp only [U]; omega
        have hU10 : 10 ≤ U := by dsimp only [U]; omega
        nlinarith only [h1, h2, hU10]
      apply detSpec_step_assign (B₁ := 10 * U ^ 2)
        (Mid := fun e => Inv e ∧ e rS = valOfNat s ∧ e rI = valOfNat i.val ∧ e rX = valOfNat x.val)
      · intro e ⟨hI, hEr, hEs, hEi⟩
        refine ⟨⟨hInv_set e 7 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rS ≠ rX), hEs],
          by rw [envSet_ne _ (by omega : rI ≠ rX), hEi],
          by rw [envSet_self]; simp [evalExpr, rR, hEr, hI.2.2.1, valOfNat, x, Int.natCast_ediv]⟩, ?_⟩
        simp only [evalExpr, rR, hEr, hI.2.2.1, bitLen_valOfNat, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
        have h1 : r.size + 2 ≤ U := by dsimp only [U]; omega
        have h2 : R.size + 2 ≤ U := by dsimp only [U]; omega
        have hU10 : 10 ≤ U := by dsimp only [U]; omega
        nlinarith only [h1, h2, hU10]
      apply detSpec_step_assign (B₁ := 10 * U ^ 2)
        (Mid := fun e => Inv e ∧ e rS = valOfNat s ∧ e rI = valOfNat i.val ∧
          e rX = valOfNat x.val ∧ e rJ = valOfNat j.val)
      · intro e ⟨hI, hEs, hEi, hEx⟩
        have hEs' : e (rR + 1) = valOfNat s := hEs
        refine ⟨⟨hInv_set e 6 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rS ≠ rJ), hEs],
          by rw [envSet_ne _ (by omega : rI ≠ rJ), hEi],
          by rw [envSet_ne _ (by omega : rX ≠ rJ), hEx],
          by rw [envSet_self]; simp [evalExpr, hEs', hI.2.2.1, valOfNat, j, Int.natCast_emod]⟩, ?_⟩
        simp only [evalExpr, hEs', hI.2.2.1, bitLen_valOfNat, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
        have h1 : s.size + 2 ≤ U := by dsimp only [U]; omega
        have h2 : R.size + 2 ≤ U := by dsimp only [U]; omega
        have hU10 : 10 ≤ U := by dsimp only [U]; omega
        nlinarith only [h1, h2, hU10]
      apply detSpec_step_assign (B₁ := 10 * U ^ 2)
        (Mid := fun e => Inv e ∧ e rI = valOfNat i.val ∧ e rX = valOfNat x.val ∧
          e rJ = valOfNat j.val ∧ e rY = valOfNat y.val)
      · intro e ⟨hI, hEs, hEi, hEx, hEj⟩
        have hEs' : e (rR + 1) = valOfNat s := hEs
        refine ⟨⟨hInv_set e 8 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rI ≠ rY), hEi],
          by rw [envSet_ne _ (by omega : rX ≠ rY), hEx],
          by rw [envSet_ne _ (by omega : rJ ≠ rY), hEj],
          by rw [envSet_self]; simp [evalExpr, hEs', hI.2.2.1, valOfNat, y, Int.natCast_ediv]⟩, ?_⟩
        simp only [evalExpr, hEs', hI.2.2.1, bitLen_valOfNat, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
        have h1 : s.size + 2 ≤ U := by dsimp only [U]; omega
        have h2 : R.size + 2 ≤ U := by dsimp only [U]; omega
        have hU10 : 10 ≤ U := by dsimp only [U]; omega
        nlinarith only [h1, h2, hU10]
      apply detSpec_step_assign (B₁ := 20 * U ^ 2)
        (Mid := fun e => Inv e ∧ e rX = valOfNat x.val ∧ e rY = valOfNat y.val ∧
          e rCIdx = valOfNat cIdx)
      · intro e ⟨hI, hEi, hEx, hEj, hEy⟩
        obtain ⟨hm_v, hm_c⟩ := evalExpr_mul_nat e (.var rI) (.var rReg) i.val R hEi hI.2.2.1
        obtain ⟨ha1_v, ha1_c⟩ := evalExpr_add_nat e _ (.var rJ) (i.val * R) j.val hm_v hEj
        obtain ⟨ha2_v, ha2_c⟩ := evalExpr_add_nat e (.var offReg) _ off (i.val * R + j.val)
          hI.2.1 ha1_v
        refine ⟨⟨hInv_set e 9 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rX ≠ rCIdx), hEx],
          by rw [envSet_ne _ (by omega : rY ≠ rCIdx), hEy],
          by rw [envSet_self, ha2_v]; simp [cIdx, add_assoc]⟩, ?_⟩
        rw [ha2_c, ha1_c, hm_c]
        simp only [evalExpr, hI.2.1, hEi, hI.2.2.1, hEj, bitLen_valOfNat]
        have h1 : i.val.size + 2 ≤ U := by dsimp only [U]; omega
        have h2 : R.size + 2 ≤ U := by dsimp only [U]; omega
        have h3 : j.val.size + 2 ≤ U := by dsimp only [U]; omega
        have h4 : off.size + 2 ≤ U := by dsimp only [U]; omega
        have h5 : (i.val * R).size + 2 ≤ U := by dsimp only [U]; omega
        have h6 : (i.val * R + j.val).size + 2 ≤ U := by dsimp only [U]; omega
        nlinarith only [h1, h2, h3, h4, h5, h6]
      apply detSpec_step_assign (B₁ := 60 * (M_arr + 1) * (N + 1) ^ 2 * (b + 10) + 10 * U)
        (Mid := fun e => Inv e ∧ e rX = valOfNat x.val ∧ e rY = valOfNat y.val ∧
          e rCMat = valOfDyadicMat (C i j))
      · intro e ⟨hI, hEx, hEy, hCI⟩
        obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec valOfDyadicMat cArr e
          (.var cArrReg) (.var rCIdx) hcIdx_lt hI.1 hCI
        refine ⟨⟨hInv_set e 10 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rX ≠ rCMat), hEx],
          by rw [envSet_ne _ (by omega : rY ≠ rCMat), hEy],
          by rw [envSet_self, hv]⟩, ?_⟩
        rw [hc]; simp only [evalExpr, hI.1, hCI, bitLen_valOfNat]
        set X := (M_arr + 1) * (N + 1) ^ 2 * (b + 10)
        have h25 : 25 * (M_arr + 1) * (N + 1) ^ 2 * (b + 10) = 25 * X := by dsimp only [X]; ring
        have h60 : 60 * (M_arr + 1) * (N + 1) ^ 2 * (b + 10) = 60 * X := by dsimp only [X]; ring
        dsimp only [U]; omega
      apply detSpec_step_assign (B₁ := 80 * (N + 1) ^ 2 * (b + 10))
        (Mid := fun e => Inv e ∧ e rEnt = valOfDyadicC ent)
      · intro e ⟨hI, hEx, hEy, hCM⟩
        obtain ⟨hv, hc⟩ := evalExpr_get2_valOfDyadicMat (C i j) b (hc_b _) e rCMat rX rY
          x.isLt y.isLt hCM hEx hEy
        refine ⟨⟨hInv_set e 11 (by omega) _ hI, by rw [envSet_self, hv]⟩, hc⟩
      refine detSpec_last_assign (B := 80 * (b + sh + 10)) ?_
      intro e ⟨hI, hE⟩
      obtain ⟨h0v, h0c⟩ := evalExpr_get_valOfDyadicC_0 e (.var rEnt) ent hE
      obtain ⟨h1v, h1c⟩ := evalExpr_get_valOfDyadicC_1 e (.var rEnt) ent hE
      obtain ⟨h2v, h2c⟩ := evalExpr_get_valOfDyadicC_2 e (.var rEnt) ent hE
      obtain ⟨hav, hac⟩ := evalExpr_add_nat e (.get (.var rEnt) (.const 2)) (.var shReg)
        ent.e sh h2v hI.2.2.2.2.1
      obtain ⟨hv, hc⟩ := evalExpr_eTriple e _ _ _ _ _ _ h0v h1v hav
      refine ⟨by rw [envSet_self, hv]; rfl, ?_⟩
      have hes : (ent.e + sh).size ≤ b + sh := le_trans (nat_size_le_self _) (by omega)
      rw [hc, hac, h0c, h1c, h2c]
      simp only [evalExpr, hE, hI.2.2.2.2.1, bitLen_valOfInt, bitLen_valOfNat]
      omega
    · set P := (M_arr + 1) * (N + 1) ^ 2 * (b + sh + 10)
      have hP1 : (N + 1) ^ 2 * (b + 10) ≤ P := by
        dsimp only [P]
        calc (N + 1) ^ 2 * (b + 10) = 1 * (N + 1) ^ 2 * (b + 10) := by ring
          _ ≤ (M_arr + 1) * (N + 1) ^ 2 * (b + sh + 10) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
      have hP2 : (M_arr + 1) * (N + 1) ^ 2 * (b + 10) ≤ P :=
        Nat.mul_le_mul_left _ (by omega)
      have hP3 : b + sh + 10 ≤ P := Nat.le_mul_of_pos_left _
        (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.succ_pos N)))
      have hU2 : U ≤ U ^ 2 := Nat.le_self_pow (by decide) U
      have hU1 : 1 ≤ U ^ 2 := Nat.one_le_of_lt (Nat.pow_pos (by dsimp only [U]; omega))
      have h80 : 80 * (N + 1) ^ 2 * (b + 10) = 80 * ((N + 1) ^ 2 * (b + 10)) := by ring
      have h60 : 60 * (M_arr + 1) * (N + 1) ^ 2 * (b + 10) =
          60 * ((M_arr + 1) * (N + 1) ^ 2 * (b + 10)) := by ring
      have hBc : Bc = 250 * P + 200 * U ^ 2 := by dsimp only [Bc, P, U]; ring
      rw [hBc]; omega

/-! ### `progScaleGaussD`: Gaussian-integer matrix scaling -/

/-- Scale a `DyadicMat M` by compile-time Gaussian integer `(reS, imS)`, keeping `.e` unchanged.
Scratch block: `[base, base + 10)`. -/
def progScaleGaussD (reS imS : ℤ) (aReg dst base : ℕ) : DetProg :=
  let rM := base
  let sub := base + 1 -- progBuildMat uses [base+1, base+10), cell uses [base+5, base+10)
  let rI := sub
  let rJ := sub + 1
  let rOut := sub + 4
  let rEnt := sub + 5
  let rRe := sub + 6
  let rIm := sub + 7
  let rE := sub + 8
  let cell : DetProg :=
    .assign rEnt (.get (.get (.var aReg) (.var rI)) (.var rJ)) ;;
    .assign rRe (.get (.var rEnt) (.const 0)) ;;
    .assign rIm (.get (.var rEnt) (.const 1)) ;;
    .assign rE (.get (.var rEnt) (.const 2)) ;;
    .assign rOut (eTriple
      (.sub (.mul (.const reS) (.var rRe)) (.mul (.const imS) (.var rIm)))
      (.add (.mul (.const reS) (.var rIm)) (.mul (.const imS) (.var rRe)))
      (.var rE))
  .assign rM (.len (.var aReg)) ;;
  progBuildMat rM dst sub cell

lemma progScaleGaussD_mods (reS imS : ℤ) (aReg dst base : ℕ) :
    ∀ r ∈ (progScaleGaussD reS imS aReg dst base).mods, r = dst ∨ InBlock r base 10 := by
  intro r hr
  simp only [progScaleGaussD, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | hb
  · exact Or.inr ⟨le_rfl, by omega⟩
  · rcases progBuildMat_mods base dst (base + 1) 9 _ (by omega) (fun s hs => by
        simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
      r hb with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost upper bound for `progScaleGaussD` (for `|reS|, |imS| ≤ 2`). -/
def costScaleGaussD (M b : ℕ) : ℕ :=
  1 + 40 * (M + 1) ^ 2 * (b + 10) +
    costBuildMat M (b + 3) (120 * (M + 1) ^ 2 * (b + 10) + 120 * (b + 10))

theorem progScaleGaussD_spec (reS imS : ℤ) (hre : reS.natAbs ≤ 2) (him : imS.natAbs ≤ 2)
    (aReg dst base M : ℕ) (A : DyadicMat M) (ha_out : OutBlock aReg base 10) :
    DetSpec (progScaleGaussD reS imS aReg dst base)
      (fun env => env aReg = valOfDyadicMat A)
      (fun _ env' => env' dst = valOfDyadicMat (scaleGaussD A reS imS))
      (fun _ => costScaleGaussD M A.maxBitLen) := by
  unfold progScaleGaussD costScaleGaussD
  let rM := base; set sub := base + 1
  set rI := sub; set rJ := sub + 1; set rOut := sub + 4
  set rEnt := sub + 5; set rRe := sub + 6; set rIm := sub + 7; set rE := sub + 8
  set b := A.maxBitLen
  have hre_sz : reS.natAbs.size ≤ 2 := Nat.size_le.mpr (by omega)
  have him_sz : imS.natAbs.size ≤ 2 := Nat.size_le.mpr (by omega)
  let Inv : (ℕ → Val) → Prop := fun e => e aReg = valOfDyadicMat A ∧ e rM = valOfNat M
  have hInv_out : ∀ e e', Inv e → (∀ r, ¬ InBlock r sub 9 → e' r = e r) → Inv e' := by
    intro e e' ⟨h1, h2⟩ hfr
    exact ⟨by rw [hfr aReg (fun h => outBlock_ne_inBlock (outBlock_sub ha_out (by omega)) h rfl), h1],
      by rw [hfr rM (fun ⟨h1', _⟩ => by omega), h2]⟩
  have hInv_set : ∀ e off, off < 9 → ∀ v, Inv e → Inv (envSet e (sub + off) v) := fun e off ho v hI =>
    hInv_out e _ hI fun r hr => envSet_ne _ (fun h => hr ⟨by omega, by omega⟩) v
  apply detSpec_step_assign (B₁ := 40 * (M + 1) ^ 2 * (b + 10)) (Mid := Inv)
  · intro e hA
    obtain ⟨hv, _⟩ := evalExpr_len_valOfDyadicMat A e (.var aReg) hA
    exact ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock ha_out ⟨le_rfl, by omega⟩), hA],
      by rw [envSet_self, hv]⟩, evalExpr_len_valOfDyadicMat_cost A b le_rfl e aReg hA⟩
  refine progBuildMat_spec rM dst sub 9 M (b + 3)
    (120 * (M + 1) ^ 2 * (b + 10) + 120 * (b + 10)) _ Inv (scaleGaussD A reS imS)
    (by omega) (Or.inl (by omega)) hInv_out (fun _ h => h.2)
    (fun r hr => by
      simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
    (fun i j hi hj => ?_)
    (fun i j => le_trans (DyadicMat.coordBitLen_le_maxBitLen _ i j)
      (scaleGaussD_maxBitLen_le A reS imS hre him))
  set d := A ⟨i, hi⟩ ⟨j, hj⟩
  have hd : d.coordBitLen ≤ b := DyadicMat.coordBitLen_le_maxBitLen A ⟨i, hi⟩ ⟨j, hj⟩
  have hdr : d.re.natAbs.size + 1 ≤ b := le_trans (dyadicC_re_size_le d) hd
  have hdi : d.im.natAbs.size + 1 ≤ b := le_trans (dyadicC_im_size_le d) hd
  have hdes : d.e.size + 1 ≤ b := le_trans (dyadicC_e_size_le d) hd
  have hdbl : (valOfDyadicC d).bitLen ≤ 3 * b + 7 := le_trans (bitLen_valOfDyadicC_le d) (by omega)
  have hms : ∀ (c x : ℤ), c.natAbs ≤ 2 → x.natAbs.size + 1 ≤ b → (c * x).natAbs.size ≤ b + 1 := by
    intro c x hc hx
    apply Nat.size_le.mpr
    rw [Int.natAbs_mul]
    have h1 : x.natAbs < 2 ^ b := lt_of_lt_of_le (nat_lt_two_pow_size _)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : c.natAbs * x.natAbs ≤ 2 * x.natAbs := Nat.mul_le_mul_right _ hc
    rw [pow_succ']; omega
  have hsc := le_trans (DyadicMat.coordBitLen_le_maxBitLen (scaleGaussD A reS imS) ⟨i, hi⟩ ⟨j, hj⟩)
    (scaleGaussD_maxBitLen_le A reS imS hre him)
  have hsr : (reS * d.re - imS * d.im).natAbs.size + 1 ≤ b + 3 :=
    le_trans (dyadicC_re_size_le (scaleGaussD A reS imS ⟨i, hi⟩ ⟨j, hj⟩)) hsc
  have hsi : (reS * d.im + imS * d.re).natAbs.size + 1 ≤ b + 3 :=
    le_trans (dyadicC_im_size_le (scaleGaussD A reS imS ⟨i, hi⟩ ⟨j, hj⟩)) hsc
  apply detSpec_weaken_const
  · apply detSpec_step_assign (B₁ := 80 * (M + 1) ^ 2 * (b + 10))
      (Mid := fun e => Inv e ∧ e rEnt = valOfDyadicC d)
    · intro e ⟨hI, hEi, hEj⟩
      obtain ⟨hv, hc⟩ := evalExpr_get2_valOfDyadicMat A b le_rfl e aReg rI rJ hi hj hI.1 hEi hEj
      exact ⟨⟨hInv_set e 5 (by omega) _ hI, by rw [envSet_self, hv]⟩, hc⟩
    apply detSpec_step_assign (B₁ := 6 * b + 20)
      (Mid := fun e => Inv e ∧ e rEnt = valOfDyadicC d ∧ e rRe = valOfInt d.re)
    · intro e ⟨hI, hE⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicC_0 e (.var rEnt) d hE
      refine ⟨⟨hInv_set e 6 (by omega) _ hI,
        by rw [envSet_ne _ (by omega : rEnt ≠ rRe), hE], by rw [envSet_self, hv]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, hE]; omega
    apply detSpec_step_assign (B₁ := 6 * b + 22)
      (Mid := fun e => Inv e ∧ e rEnt = valOfDyadicC d ∧ e rRe = valOfInt d.re ∧
        e rIm = valOfInt d.im)
    · intro e ⟨hI, hE, hRe⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicC_1 e (.var rEnt) d hE
      refine ⟨⟨hInv_set e 7 (by omega) _ hI,
        by rw [envSet_ne _ (by omega : rEnt ≠ rIm), hE],
        by rw [envSet_ne _ (by omega : rRe ≠ rIm), hRe], by rw [envSet_self, hv]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, hE]; omega
    apply detSpec_step_assign (B₁ := 6 * b + 24)
      (Mid := fun e => e rRe = valOfInt d.re ∧ e rIm = valOfInt d.im ∧ e rE = valOfNat d.e)
    · intro e ⟨_, hE, hRe, hIm⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicC_2 e (.var rEnt) d hE
      refine ⟨⟨by rw [envSet_ne _ (by omega : rRe ≠ rE), hRe],
        by rw [envSet_ne _ (by omega : rIm ≠ rE), hIm], by rw [envSet_self, hv]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, hE]; omega
    refine detSpec_last_assign (B := 80 * (b + 10)) ?_
    intro e ⟨hRe, hIm, hEe⟩
    obtain ⟨hm1v, hm1c⟩ := evalExpr_mul_int e (.const reS) (.var rRe) reS d.re rfl hRe
    obtain ⟨hm2v, hm2c⟩ := evalExpr_mul_int e (.const imS) (.var rIm) imS d.im rfl hIm
    obtain ⟨hsv, hsc_c⟩ := evalExpr_sub_int e _ _ _ _ hm1v hm2v
    obtain ⟨hm3v, hm3c⟩ := evalExpr_mul_int e (.const reS) (.var rIm) reS d.im rfl hIm
    obtain ⟨hm4v, hm4c⟩ := evalExpr_mul_int e (.const imS) (.var rRe) imS d.re rfl hRe
    obtain ⟨hav, hac⟩ := evalExpr_add_int e _ _ _ _ hm3v hm4v
    obtain ⟨hv, hc⟩ := evalExpr_eTriple e _ _ (.var rE) _ _ _ hsv hav hEe
    refine ⟨by rw [envSet_self, hv]; rfl, ?_⟩
    rw [hc, hsc_c, hac, hm1c, hm2c, hm3c, hm4c]
    have s1 := hms reS d.re hre hdr
    have s2 := hms imS d.im him hdi
    have s3 := hms reS d.im hre hdi
    have s4 := hms imS d.re him hdr
    simp only [evalExpr, hRe, hIm, hEe, bitLen_valOfInt, bitLen_valOfNat]
    have hre4 : reS.natAbs.size + 2 ≤ 4 := by omega
    have him4 : imS.natAbs.size + 2 ≤ 4 := by omega
    have hp1 : (reS.natAbs.size + 2) * (d.re.natAbs.size + 2) ≤ 4 * (b + 2) :=
      Nat.mul_le_mul hre4 (by omega)
    have hp2 : (imS.natAbs.size + 2) * (d.im.natAbs.size + 2) ≤ 4 * (b + 2) :=
      Nat.mul_le_mul him4 (by omega)
    have hp3 : (reS.natAbs.size + 2) * (d.im.natAbs.size + 2) ≤ 4 * (b + 2) :=
      Nat.mul_le_mul hre4 (by omega)
    have hp4 : (imS.natAbs.size + 2) * (d.re.natAbs.size + 2) ≤ 4 * (b + 2) :=
      Nat.mul_le_mul him4 (by omega)
    omega
  · set X := (M + 1) ^ 2 * (b + 10)
    have h80 : 80 * (M + 1) ^ 2 * (b + 10) = 80 * X := by dsimp only [X]; ring
    have h120 : 120 * (M + 1) ^ 2 * (b + 10) = 120 * X := by dsimp only [X]; ring
    omega

/-! ### `progHdCpartD`: dyadic Hermitian dilation of a colour part -/

/-- Build `hdCpartD hc t B E : DyadicMat (2 * M)` into `dst`.
Scratch block: `[base, base + 20)` (`progXorNat` uses `[base + 15, base + 20)`). -/
def progHdCpartD (hcReg tReg bReg eReg dst base : ℕ) : DetProg :=
  let rM := base
  let r2M := base + 1
  let rS := base + 2
  let rZero := base + 3
  let sub := base + 4 -- progBuildMat uses [base+4, base+20), cell uses [base+8, base+20)
  let rR := sub
  let rC := sub + 1
  let rOut := sub + 4
  let rA := sub + 5
  let rB := sub + 6
  let rXA := sub + 7
  let rXB := sub + 8
  let rXor := sub + 9
  let rTmp := sub + 10
  let xorBase := sub + 11 -- [base + 15, base + 20)
  let cell : DetProg :=
    .ite (eLt (.var rR) (.var rM))
      (.ite (.le (.var rM) (.var rC))
        (.assign rA (.var rR) ;;
         .assign rB (.sub (.var rC) (.var rM)) ;;
         .assign rXA (.mod (.var rA) (.var rS)) ;;
         .assign rXB (.mod (.var rB) (.var rS)) ;;
         progXorNat rXA rXB rXor xorBase ;;
         .ite (.eq (.var rXor) (.var tReg))
           (.assign rOut (.get (.get (.var bReg) (.var rA)) (.var rB)))
           (.assign rOut (.var rZero)))
        (.assign rOut (.var rZero)))
      (.ite (eLt (.var rC) (.var rM))
        (.assign rA (.sub (.var rR) (.var rM)) ;;
         .assign rB (.var rC) ;;
         .assign rXA (.mod (.var rA) (.var rS)) ;;
         .assign rXB (.mod (.var rB) (.var rS)) ;;
         progXorNat rXA rXB rXor xorBase ;;
         .ite (.eq (.var rXor) (.var tReg))
           (.assign rTmp (.get (.get (.var bReg) (.var rB)) (.var rA)) ;;
            .assign rOut (eTriple (.get (.var rTmp) (.const 0))
              (eNeg (.get (.var rTmp) (.const 1))) (.get (.var rTmp) (.const 2))))
           (.assign rOut (.var rZero)))
        (.assign rOut (.var rZero)))
  .assign rM (.len (.var bReg)) ;;
  .assign r2M (.mul (.const 2) (.var rM)) ;;
  .assign rS (.shiftL (.const 1) (.var hcReg)) ;;
  .assign rZero (eTriple (.const 0) (.const 0) (.var eReg)) ;;
  progBuildMat r2M dst sub cell

lemma progHdCpartD_mods (hcReg tReg bReg eReg dst base : ℕ) :
    ∀ r ∈ (progHdCpartD hcReg tReg bReg eReg dst base).mods, r = dst ∨ InBlock r base 20 := by
  have hxor := progXorNat_mods (base + 11) (base + 12) (base + 13) (base + 15)
  intro r hr
  simp only [progHdCpartD, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | hb
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progBuildMat_mods (base + 1) dst (base + 4) 16 _ (by omega) (fun s hs => by
        simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hs
        rcases hs with (((rfl | rfl | rfl | rfl | h1 | rfl | rfl) | rfl) |
          ((rfl | rfl | rfl | rfl | h2 | (rfl | rfl) | rfl) | rfl))
        all_goals try exact ⟨by omega, by omega⟩
        · rcases hxor s h1 with rfl | ⟨ha, hb⟩ <;> exact ⟨by omega, by omega⟩
        · rcases hxor s h2 with rfl | ⟨ha, hb⟩ <;> exact ⟨by omega, by omega⟩)
      r hb with rfl | ⟨ha, hb'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost upper bound for `progHdCpartD`. -/
def costHdCpartD (M hc b E : ℕ) : ℕ :=
  let Bc := 200 * (M + 1) ^ 2 * (b + 10) + 500 * (M + hc + b + E + 20) ^ 2
  1 + 40 * (M + 1) ^ 2 * (b + 10) +
    (1 + (6 * M + 20) + (1 + (2 * hc + 20) + (1 + (10 * E + 40) +
      costBuildMat (2 * M) (max b (E + 1)) Bc)))

theorem progHdCpartD_spec (hcReg tReg bReg eReg dst base M hc t E : ℕ)
    (ht : t < 2 ^ hc) (B : DyadicMat M)
    (hhc_out : OutBlock hcReg base 20) (ht_out : OutBlock tReg base 20)
    (hb_out : OutBlock bReg base 20) (he_out : OutBlock eReg base 20) :
    DetSpec (progHdCpartD hcReg tReg bReg eReg dst base)
      (fun env => env hcReg = valOfNat hc ∧ env tReg = valOfNat t ∧
        env bReg = valOfDyadicMat B ∧ env eReg = valOfNat E)
      (fun _ env' => env' dst = valOfDyadicMat (hdCpartD hc t B E))
      (fun _ => costHdCpartD M hc B.maxBitLen E) := by
  unfold progHdCpartD costHdCpartD
  let rM := base; set r2M := base + 1; set rS := base + 2; set rZero := base + 3
  set sub := base + 4; set rR := sub; set rC := sub + 1; set rOut := sub + 4
  set rA := sub + 5; set rB := sub + 6; set rXA := sub + 7; set rXB := sub + 8
  set rXor := sub + 9; set rTmp := sub + 10; set xorBase := sub + 11
  set b := B.maxBitLen
  set Bc := 200 * (M + 1) ^ 2 * (b + 10) + 500 * (M + hc + b + E + 20) ^ 2
  set S := M + hc + b + E + 20
  have hMs : M.size ≤ M := nat_size_le_self M
  have h2Ms : (2 * M).size ≤ 2 * M := nat_size_le_self (2 * M)
  have hhcs : hc.size ≤ hc := nat_size_le_self hc
  have hEs : E.size ≤ E := nat_size_le_self E
  have hts : t.size ≤ hc := Nat.size_le.mpr ht
  have h2hcs : (2 ^ hc).size = hc + 1 := nat_size_two_pow hc
  have hzero_bl : (valOfDyadicC ⟨0, 0, E⟩).bitLen ≤ E + 10 := by
    rw [bitLen_valOfDyadicC]; simp; omega
  let Inv : (ℕ → Val) → Prop := fun e =>
    e hcReg = valOfNat hc ∧ e tReg = valOfNat t ∧ e bReg = valOfDyadicMat B ∧
    e eReg = valOfNat E ∧ e rM = valOfNat M ∧ e r2M = valOfNat (2 * M) ∧
    e rS = valOfNat (2 ^ hc) ∧ e rZero = valOfDyadicC ⟨0, 0, E⟩
  have hInv_out : ∀ e e', Inv e → (∀ r, ¬ InBlock r sub 16 → e' r = e r) → Inv e' := by
    intro e e' ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ hfr
    exact ⟨by rw [hfr hcReg (fun h => outBlock_ne_inBlock (outBlock_sub hhc_out (by omega)) h rfl), h1],
      by rw [hfr tReg (fun h => outBlock_ne_inBlock (outBlock_sub ht_out (by omega)) h rfl), h2],
      by rw [hfr bReg (fun h => outBlock_ne_inBlock (outBlock_sub hb_out (by omega)) h rfl), h3],
      by rw [hfr eReg (fun h => outBlock_ne_inBlock (outBlock_sub he_out (by omega)) h rfl), h4],
      by rw [hfr rM (fun ⟨h1', _⟩ => by omega), h5],
      by rw [hfr r2M (fun ⟨h1', _⟩ => by omega), h6],
      by rw [hfr rS (fun ⟨h1', _⟩ => by omega), h7],
      by rw [hfr rZero (fun ⟨h1', _⟩ => by omega), h8]⟩
  have hInv_set : ∀ e off, off < 16 → ∀ v, Inv e → Inv (envSet e (sub + off) v) := fun e off ho v hI =>
    hInv_out e _ hI fun r hr => envSet_ne _ (fun h => hr ⟨by omega, by omega⟩) v
  have hInv_xor : ∀ e e', Inv e → (∀ r ∉ (progXorNat rXA rXB rXor xorBase).mods, e' r = e r) → Inv e' := by
    intro e e' hI hfr
    refine hInv_out e e' hI fun r hr => hfr r fun hm => ?_
    rcases progXorNat_mods rXA rXB rXor xorBase r hm with rfl | ⟨ha, hb⟩ <;> exact hr ⟨by omega, by omega⟩
  have hxor_mods_sub : ∀ r ∈ (progXorNat rXA rXB rXor xorBase).mods,
      r = rXor ∨ InBlock r xorBase 5 := progXorNat_mods rXA rXB rXor xorBase
  -- Init 4 registers
  apply detSpec_step_assign (B₁ := 40 * (M + 1) ^ 2 * (b + 10))
    (Mid := fun e => e hcReg = valOfNat hc ∧ e tReg = valOfNat t ∧ e bReg = valOfDyadicMat B ∧
      e eReg = valOfNat E ∧ e rM = valOfNat M)
  · intro e ⟨h1, h2, h3, h4⟩
    obtain ⟨hv, _⟩ := evalExpr_len_valOfDyadicMat B e (.var bReg) h3
    exact ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hhc_out ⟨le_rfl, by omega⟩), h1],
      by rw [envSet_ne _ (outBlock_ne_inBlock ht_out ⟨le_rfl, by omega⟩), h2],
      by rw [envSet_ne _ (outBlock_ne_inBlock hb_out ⟨le_rfl, by omega⟩), h3],
      by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨le_rfl, by omega⟩), h4],
      by rw [envSet_self, hv]⟩, evalExpr_len_valOfDyadicMat_cost B b le_rfl e bReg h3⟩
  apply detSpec_step_assign (B₁ := 6 * M + 20)
    (Mid := fun e => e hcReg = valOfNat hc ∧ e tReg = valOfNat t ∧ e bReg = valOfDyadicMat B ∧
      e eReg = valOfNat E ∧ e rM = valOfNat M ∧ e r2M = valOfNat (2 * M))
  · intro e ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨hv, hc_c⟩ := evalExpr_mul_nat e (.const 2) (.var rM) 2 M rfl h5
    refine ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩), h1],
      by rw [envSet_ne _ (outBlock_ne_inBlock ht_out ⟨by omega, by omega⟩), h2],
      by rw [envSet_ne _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩), h3],
      by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩), h4],
      by rw [envSet_ne _ (by omega : rM ≠ r2M), h5], by rw [envSet_self, hv]⟩, ?_⟩
    have h2s : (2 : ℤ).natAbs.size = 2 := by decide
    rw [hc_c]; simp only [evalExpr, h5, bitLen_valOfNat, nat_size_two, h2s]; omega
  apply detSpec_step_assign (B₁ := 2 * hc + 20)
    (Mid := fun e => e hcReg = valOfNat hc ∧ e tReg = valOfNat t ∧ e bReg = valOfDyadicMat B ∧
      e eReg = valOfNat E ∧ e rM = valOfNat M ∧ e r2M = valOfNat (2 * M) ∧ e rS = valOfNat (2 ^ hc))
  · intro e ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨hv, hc_c⟩ := evalExpr_shiftL_int e (.const 1) (.var hcReg) 1 hc rfl h1
    refine ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩), h1],
      by rw [envSet_ne _ (outBlock_ne_inBlock ht_out ⟨by omega, by omega⟩), h2],
      by rw [envSet_ne _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩), h3],
      by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩), h4],
      by rw [envSet_ne _ (by omega : rM ≠ rS), h5],
      by rw [envSet_ne _ (by omega : r2M ≠ rS), h6],
      by rw [envSet_self, hv]; simp [valOfInt, valOfNat]⟩, ?_⟩
    rw [hc_c]; simp only [evalExpr, h1, Val.bitLen_int, bitLen_valOfInt, bitLen_valOfNat,
      Int.natAbs_one, nat_size_one]; omega
  apply detSpec_step_assign (B₁ := 10 * E + 40) (Mid := Inv)
  · intro e ⟨h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨hv, hc_c⟩ := evalExpr_eTriple e (.const 0) (.const 0) (.var eReg)
      (valOfInt 0) (valOfInt 0) (valOfNat E) rfl rfl h4
    refine ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩), h1],
      by rw [envSet_ne _ (outBlock_ne_inBlock ht_out ⟨by omega, by omega⟩), h2],
      by rw [envSet_ne _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩), h3],
      by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩), h4],
      by rw [envSet_ne _ (by omega : rM ≠ rZero), h5],
      by rw [envSet_ne _ (by omega : r2M ≠ rZero), h6],
      by rw [envSet_ne _ (by omega : rS ≠ rZero), h7],
      by rw [envSet_self, hv]; rfl⟩, ?_⟩
    rw [hc_c]; simp only [evalExpr, h4, bitLen_valOfInt, bitLen_valOfNat, Int.natAbs_zero,
      Nat.size_zero]; omega
  refine progBuildMat_spec r2M dst sub 16 (2 * M) (max b (E + 1)) Bc _ Inv (hdCpartD hc t B E)
    (by omega) (Or.inl (by omega)) hInv_out (fun _ h => h.2.2.2.2.2.1)
    (fun r hr => by
      simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
      rcases hr with (((rfl | rfl | rfl | rfl | h1 | rfl | rfl) | rfl) |
        ((rfl | rfl | rfl | rfl | h2 | (rfl | rfl) | rfl) | rfl))
      all_goals try exact ⟨by omega, by omega⟩
      · rcases hxor_mods_sub r h1 with rfl | ⟨ha, hb⟩ <;> exact ⟨by omega, by omega⟩
      · rcases hxor_mods_sub r h2 with rfl | ⟨ha, hb⟩ <;> exact ⟨by omega, by omega⟩)
    (fun r c hr hc_lt => ?_)
    (fun r c => le_trans (DyadicMat.coordBitLen_le_maxBitLen _ r c) (hdCpartD_maxBitLen_le hc t B E))
  have hrs : r.size ≤ 2 * M := le_trans (nat_size_mono (le_of_lt hr)) h2Ms
  have hcs : c.size ≤ 2 * M := le_trans (nat_size_mono (le_of_lt hc_lt)) h2Ms
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide) S
  have hLt_eval : ∀ (e : ℕ → Val) (reg : ℕ) (v : ℕ), v < 2 * M → e reg = valOfNat v →
      e rM = valOfNat M →
      (evalExpr e (eLt (.var reg) (.var rM))).1 = (if v < M then .int 1 else .int 0) ∧
      (evalExpr e (eLt (.var reg) (.var rM))).2 ≤ 12 * S := by
    intro e reg v hv hrv hM'
    obtain ⟨ha_v, ha_c⟩ := evalExpr_add_nat e (.var reg) (.const 1) v 1 hrv rfl
    obtain ⟨hl_v, hl_c⟩ := evalExpr_le_nat e _ (.var rM) (v + 1) M ha_v hM'
    have hiff : v + 1 ≤ M ↔ v < M := by omega
    refine ⟨?_, ?_⟩
    · dsimp only [eLt]; rw [hl_v]; by_cases hlt : v < M <;> simp [hlt, hiff]
    · have hvs : v.size ≤ 2 * M := le_trans (nat_size_mono (le_of_lt hv)) h2Ms
      have hv1s : (v + 1).size ≤ 2 * M + 1 := le_trans (nat_size_succ_le v) (by omega)
      dsimp only [eLt]; rw [hl_c, ha_c]
      simp only [evalExpr, hrv, hM', bitLen_valOfNat, Int.natAbs_one, nat_size_one]
      dsimp only [S]; omega
  have hLe_eval : ∀ (e : ℕ → Val), e rM = valOfNat M → e rC = valOfNat c →
      (evalExpr e (.le (.var rM) (.var rC))).1 = (if M ≤ c then .int 1 else .int 0) ∧
      (evalExpr e (.le (.var rM) (.var rC))).2 ≤ 12 * S := by
    intro e hM' hC'
    obtain ⟨hv, hc_c⟩ := evalExpr_le_nat e (.var rM) (.var rC) M c hM' hC'
    refine ⟨hv, ?_⟩
    rw [hc_c]; simp only [evalExpr, hM', hC', bitLen_valOfNat]; dsimp only [S]; omega
  -- Helper for the inner `rXA, rXB, progXorNat ;; rest` continuation on `a, b < M`
  have hXorCont : ∀ (a b' : ℕ) (ha : a < M) (hb' : b' < M) (rest : DetProg)
      (Post : (ℕ → Val) → Prop) (Brest : ℕ),
      DetSpec rest
        (fun e => Inv e ∧ e rA = valOfNat a ∧ e rB = valOfNat b' ∧
          e rXor = valOfNat ((a % 2 ^ hc) ^^^ (b' % 2 ^ hc)))
        (fun _ e' => Post e') (fun _ => Brest) →
      DetSpec
        (.assign rXA (.mod (.var rA) (.var rS)) ;;
         .assign rXB (.mod (.var rB) (.var rS)) ;;
         progXorNat rXA rXB rXor xorBase ;;
         rest)
        (fun e => Inv e ∧ e rA = valOfNat a ∧ e rB = valOfNat b')
        (fun _ e' => Post e')
        (fun _ => 300 * S ^ 2 + Brest) := by
    intro a b' ha hb' rest Post Brest hRest
    have has : a.size ≤ M := le_trans (nat_size_mono (le_of_lt ha)) hMs
    have hbs : b'.size ≤ M := le_trans (nat_size_mono (le_of_lt hb')) hMs
    have hxa_s : (a % 2 ^ hc).size ≤ M := le_trans (nat_size_mono (Nat.mod_le _ _)) has
    have hxb_s : (b' % 2 ^ hc).size ≤ M := le_trans (nat_size_mono (Nat.mod_le _ _)) hbs
    apply detSpec_weaken_const
    · apply detSpec_step_assign (B₁ := 10 * S ^ 2)
        (Mid := fun e => Inv e ∧ e rA = valOfNat a ∧ e rB = valOfNat b' ∧
          e rXA = valOfNat (a % 2 ^ hc))
      · intro e ⟨hI, hEa, hEb⟩
        refine ⟨⟨hInv_set e 7 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rA ≠ rXA), hEa],
          by rw [envSet_ne _ (by omega : rB ≠ rXA), hEb],
          by rw [envSet_self]; simp [evalExpr, hEa, hI.2.2.2.2.2.2.1, valOfNat, Int.natCast_emod]⟩, ?_⟩
        simp only [evalExpr, hEa, hI.2.2.2.2.2.2.1, bitLen_valOfNat, h2hcs, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
        have h1 : a.size + 2 ≤ S := by dsimp only [S]; omega
        have h2 : hc + 3 ≤ S := by dsimp only [S]; omega
        have hS20 : 20 ≤ S := by dsimp only [S]; omega
        nlinarith only [h1, h2, hS20]
      apply detSpec_step_assign (B₁ := 10 * S ^ 2)
        (Mid := fun e => Inv e ∧ e rA = valOfNat a ∧ e rB = valOfNat b' ∧
          e rXA = valOfNat (a % 2 ^ hc) ∧ e rXB = valOfNat (b' % 2 ^ hc))
      · intro e ⟨hI, hEa, hEb, hXa⟩
        refine ⟨⟨hInv_set e 8 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rA ≠ rXB), hEa],
          by rw [envSet_ne _ (by omega : rB ≠ rXB), hEb],
          by rw [envSet_ne _ (by omega : rXA ≠ rXB), hXa],
          by rw [envSet_self]; simp [evalExpr, hEb, hI.2.2.2.2.2.2.1, valOfNat, Int.natCast_emod]⟩, ?_⟩
        simp only [evalExpr, hEb, hI.2.2.2.2.2.2.1, bitLen_valOfNat, h2hcs, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
        have h1 : b'.size + 2 ≤ S := by dsimp only [S]; omega
        have h2 : hc + 3 ≤ S := by dsimp only [S]; omega
        have hS20 : 20 ≤ S := by dsimp only [S]; omega
        nlinarith only [h1, h2, hS20]
      apply detSpec_step (Mid := fun e => Inv e ∧ e rA = valOfNat a ∧ e rB = valOfNat b' ∧
          e rXor = valOfNat ((a % 2 ^ hc) ^^^ (b' % 2 ^ hc)))
        (detSpec_weaken (progXorNat_spec rXA rXB rXor xorBase (a % 2 ^ hc) (b' % 2 ^ hc)
          (Or.inl (by omega)))
        (fun _ ⟨_, _, _, hXa, hXb⟩ => ⟨hXa, hXb⟩)
        (fun e e' ⟨hI, hEa, hEb, _, _⟩ hpost hfr =>
          ⟨hInv_xor e e' hI hfr,
           by rw [hfr rA (fun hm => by rcases hxor_mods_sub _ hm with h | ⟨h1, _⟩ <;> omega), hEa],
           by rw [hfr rB (fun hm => by rcases hxor_mods_sub _ hm with h | ⟨h1, _⟩ <;> omega), hEb],
           hpost⟩)
        (fun _ _ => by
          unfold costXorNat
          have h1 : (a % 2 ^ hc).size + (b' % 2 ^ hc).size + 4 ≤ 2 * S := by dsimp only [S]; omega
          have h2 : ((a % 2 ^ hc).size + (b' % 2 ^ hc).size + 4) ^ 2 ≤ 4 * S ^ 2 := by
            nlinarith only [h1]
          exact le_trans (Nat.mul_le_mul_left 60 h2) (by omega : 60 * (4 * S ^ 2) ≤ 240 * S ^ 2)))
        (fun _ _ _ hp _ => hp)
      exact hRest
    · omega
  -- Main nested `.ite`
  have hS20 : 20 * S ≤ S ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right S (by dsimp only [S]; omega)
  have h80_150 : 80 * (M + 1) ^ 2 * (b + 10) + 40 * (b + 10) ≤ 150 * (M + 1) ^ 2 * (b + 10) := by
    have h1 : 40 * (b + 10) ≤ 40 * (M + 1) ^ 2 * (b + 10) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 40 (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos M)))
    have h2 : 80 * (M + 1) ^ 2 * (b + 10) + 40 * (M + 1) ^ 2 * (b + 10) = 120 * (M + 1) ^ 2 * (b + 10) := by ring
    have h3 : 120 * (M + 1) ^ 2 * (b + 10) ≤ 150 * (M + 1) ^ 2 * (b + 10) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    exact le_trans (Nat.add_le_add_left h1 _) (h2 ▸ h3)
  refine detSpec_weaken_const (detSpec_ite_const (Bg := 12 * S)
    (Bt := 150 * (M + 1) ^ 2 * (b + 10) + 400 * S ^ 2)
    (Bf := 150 * (M + 1) ^ 2 * (b + 10) + 400 * S ^ 2)
    (fun e ⟨hI, hEr, _⟩ => (hLt_eval e rR r hr hEr hI.2.2.2.2.1).2) ?_ ?_) ?_
  · -- Branch `r < M`
    refine detSpec_weaken_const (detSpec_ite_const (Bg := 12 * S)
      (Bt := 1 + 4 * S + (1 + 8 * S + (300 * S ^ 2 +
        (8 * S + max (80 * (M + 1) ^ 2 * (b + 10)) (E + 10)))))
      (Bf := E + 10)
      (fun e ⟨⟨hI, _, hEc⟩, _⟩ => (hLe_eval e hI.2.2.2.2.1 hEc).2) ?_ ?_) (by
        have hES : E + 10 ≤ S := by dsimp only [S]; omega
        omega :
        12 * S + max (1 + 4 * S + (1 + 8 * S + (300 * S ^ 2 +
          (8 * S + max (80 * (M + 1) ^ 2 * (b + 10)) (E + 10))))) (E + 10) ≤
        150 * (M + 1) ^ 2 * (b + 10) + 400 * S ^ 2)
    · -- `r < M ∧ M ≤ c`
      intro env ⟨⟨⟨hI, hEr, hEc⟩, hrt⟩, hct⟩
      have hr_lt : r < M := by
        rw [(hLt_eval env rR r hr hEr hI.2.2.2.2.1).1] at hrt
        by_contra h; rw [if_neg h] at hrt; simp at hrt
      have hc_ge : M ≤ c := by
        rw [(hLe_eval env hI.2.2.2.2.1 hEc).1] at hct
        by_contra h; rw [if_neg h] at hct; simp at hct
      let a := r; let b' := c - M
      have hb'_lt : b' < M := by omega
      have hSpec : DetSpec
          (.assign rA (.var rR) ;;
           .assign rB (.sub (.var rC) (.var rM)) ;;
           .assign rXA (.mod (.var rA) (.var rS)) ;;
           .assign rXB (.mod (.var rB) (.var rS)) ;;
           progXorNat rXA rXB rXor xorBase ;;
           .ite (.eq (.var rXor) (.var tReg))
             (.assign rOut (.get (.get (.var bReg) (.var rA)) (.var rB)))
             (.assign rOut (.var rZero)))
          (fun e => Inv e ∧ e rR = valOfNat r ∧ e rC = valOfNat c)
          (fun _ e' => e' rOut = valOfDyadicC (hdCpartD hc t B E ⟨r, hr⟩ ⟨c, hc_lt⟩))
          (fun _ => 1 + 4 * S + (1 + 8 * S + (300 * S ^ 2 +
            (8 * S + max (80 * (M + 1) ^ 2 * (b + 10)) (E + 10))))) := by
        apply detSpec_step_assign (B₁ := 4 * S)
          (Mid := fun e => Inv e ∧ e rC = valOfNat c ∧ e rA = valOfNat a)
        · intro e ⟨hI', hEr', hEc'⟩
          refine ⟨⟨hInv_set e 5 (by omega) _ hI',
            by rw [envSet_ne _ (by omega : rC ≠ rA), hEc'], by rw [envSet_self]; exact hEr'⟩, ?_⟩
          simp only [evalExpr, hEr', bitLen_valOfNat]; dsimp only [S]; omega
        apply detSpec_step_assign (B₁ := 8 * S)
          (Mid := fun e => Inv e ∧ e rA = valOfNat a ∧ e rB = valOfNat b')
        · intro e ⟨hI', hEc', hEa'⟩
          obtain ⟨hv, hc_c⟩ := evalExpr_sub_nat e (.var rC) (.var rM) c M hc_ge hEc' hI'.2.2.2.2.1
          refine ⟨⟨hInv_set e 6 (by omega) _ hI',
            by rw [envSet_ne _ (by omega : rA ≠ rB), hEa'], by rw [envSet_self, hv]⟩, ?_⟩
          rw [hc_c]; simp only [evalExpr, hEc', hI'.2.2.2.2.1, bitLen_valOfNat]; dsimp only [S]; omega
        apply hXorCont a b' hr_lt hb'_lt
        refine detSpec_ite_const (Bg := 8 * S) (Bt := 80 * (M + 1) ^ 2 * (b + 10)) (Bf := E + 10) ?_ ?_ ?_
        · intro e ⟨hI', _, _, hXo⟩
          have hxos : ((a % 2 ^ hc) ^^^ (b' % 2 ^ hc)).size ≤ hc :=
            Nat.size_le.mpr (CompilerMath.xor_lt_two_pow
              (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)))
          simp only [evalExpr, hXo, hI'.2.1, bitLen_valOfNat]; dsimp only [S]; omega
        · refine detSpec_last_assign (B := 80 * (M + 1) ^ 2 * (b + 10)) ?_
          intro e ⟨⟨hI', hEa', hEb', hXo⟩, hxt⟩
          have heq : (a % 2 ^ hc) ^^^ (b' % 2 ^ hc) = t := by
            simp only [evalExpr, hXo, hI'.2.1, valOfNat] at hxt
            split_ifs at hxt with h
            · exact Int.ofNat_inj.mp (Val.int.inj h)
            · simp at hxt
          obtain ⟨hv, hc_c⟩ := evalExpr_get2_valOfDyadicMat B b le_rfl e bReg rA rB
            hr_lt hb'_lt hI'.2.2.1 hEa' hEb'
          refine ⟨?_, hc_c⟩
          rw [envSet_self, hv]
          unfold hdCpartD; dsimp only; rw [dif_pos hr_lt, dif_pos hc_ge, if_pos heq]
        · refine detSpec_last_assign (B := E + 10) ?_
          intro e ⟨⟨hI', _, _, hXo⟩, hxf⟩
          have hne : (a % 2 ^ hc) ^^^ (b' % 2 ^ hc) ≠ t := by
            intro h; rw [h] at hXo; simp [evalExpr, hXo, hI'.2.1] at hxf
          refine ⟨?_, by simp only [evalExpr, hI'.2.2.2.2.2.2.2]; exact hzero_bl⟩
          rw [envSet_self]; simp only [evalExpr, hI'.2.2.2.2.2.2.2]
          unfold hdCpartD; dsimp only; rw [dif_pos hr_lt, dif_pos hc_ge, if_neg hne]
      exact hSpec env ⟨hI, hEr, hEc⟩
    · -- `r < M ∧ ¬ (M ≤ c)`
      refine detSpec_last_assign (B := E + 10) ?_
      intro e ⟨⟨⟨hI, hEr, hEc⟩, hrt⟩, hcf⟩
      have hr_lt : r < M := by
        rw [(hLt_eval e rR r hr hEr hI.2.2.2.2.1).1] at hrt
        by_contra h; rw [if_neg h] at hrt; simp at hrt
      have hc_nge : ¬ M ≤ c := by
        rw [(hLe_eval e hI.2.2.2.2.1 hEc).1] at hcf
        intro h; rw [if_pos h] at hcf; simp at hcf
      refine ⟨?_, by simp only [evalExpr, hI.2.2.2.2.2.2.2]; exact hzero_bl⟩
      rw [envSet_self]; simp only [evalExpr, hI.2.2.2.2.2.2.2]
      unfold hdCpartD; dsimp only; rw [dif_pos hr_lt, dif_neg hc_nge]
  · -- Branch `¬ (r < M)`
    refine detSpec_weaken_const (detSpec_ite_const (Bg := 12 * S)
      (Bt := 1 + 8 * S + (1 + 4 * S + (300 * S ^ 2 +
        (8 * S + max (1 + 80 * (M + 1) ^ 2 * (b + 10) + 40 * (b + 10)) (E + 10)))))
      (Bf := E + 10)
      (fun e ⟨⟨hI, _, hEc⟩, _⟩ => (hLt_eval e rC c hc_lt hEc hI.2.2.2.2.1).2) ?_ ?_) (by
        have hES : E + 10 ≤ S := by dsimp only [S]; omega
        omega :
        12 * S + max (1 + 8 * S + (1 + 4 * S + (300 * S ^ 2 +
          (8 * S + max (1 + 80 * (M + 1) ^ 2 * (b + 10) + 40 * (b + 10)) (E + 10))))) (E + 10) ≤
        150 * (M + 1) ^ 2 * (b + 10) + 400 * S ^ 2)
    · -- `¬ (r < M) ∧ c < M`
      intro env ⟨⟨⟨hI, hEr, hEc⟩, hrf⟩, hct⟩
      have hr_nlt : ¬ r < M := by
        rw [(hLt_eval env rR r hr hEr hI.2.2.2.2.1).1] at hrf
        intro h; rw [if_pos h] at hrf; simp at hrf
      have hc_m : c < M := by
        rw [(hLt_eval env rC c hc_lt hEc hI.2.2.2.2.1).1] at hct
        by_contra h; rw [if_neg h] at hct; simp at hct
      let a := r - M; let b' := c
      have ha_lt : a < M := by omega
      have hSpec : DetSpec
          (.assign rA (.sub (.var rR) (.var rM)) ;;
           .assign rB (.var rC) ;;
           .assign rXA (.mod (.var rA) (.var rS)) ;;
           .assign rXB (.mod (.var rB) (.var rS)) ;;
           progXorNat rXA rXB rXor xorBase ;;
           .ite (.eq (.var rXor) (.var tReg))
             (.assign rTmp (.get (.get (.var bReg) (.var rB)) (.var rA)) ;;
              .assign rOut (eTriple (.get (.var rTmp) (.const 0))
                (eNeg (.get (.var rTmp) (.const 1))) (.get (.var rTmp) (.const 2))))
             (.assign rOut (.var rZero)))
          (fun e => Inv e ∧ e rR = valOfNat r ∧ e rC = valOfNat c)
          (fun _ e' => e' rOut = valOfDyadicC (hdCpartD hc t B E ⟨r, hr⟩ ⟨c, hc_lt⟩))
          (fun _ => 1 + 8 * S + (1 + 4 * S + (300 * S ^ 2 +
            (8 * S + max (1 + 80 * (M + 1) ^ 2 * (b + 10) + 40 * (b + 10)) (E + 10))))) := by
        apply detSpec_step_assign (B₁ := 8 * S)
          (Mid := fun e => Inv e ∧ e rC = valOfNat c ∧ e rA = valOfNat a)
        · intro e ⟨hI', hEr', hEc'⟩
          obtain ⟨hv, hc_c⟩ := evalExpr_sub_nat e (.var rR) (.var rM) r M (by omega) hEr' hI'.2.2.2.2.1
          refine ⟨⟨hInv_set e 5 (by omega) _ hI',
            by rw [envSet_ne _ (by omega : rC ≠ rA), hEc'], by rw [envSet_self, hv]⟩, ?_⟩
          rw [hc_c]; simp only [evalExpr, hEr', hI'.2.2.2.2.1, bitLen_valOfNat]; dsimp only [S]; omega
        apply detSpec_step_assign (B₁ := 4 * S)
          (Mid := fun e => Inv e ∧ e rA = valOfNat a ∧ e rB = valOfNat b')
        · intro e ⟨hI', hEc', hEa'⟩
          refine ⟨⟨hInv_set e 6 (by omega) _ hI',
            by rw [envSet_ne _ (by omega : rA ≠ rB), hEa'], by rw [envSet_self]; exact hEc'⟩, ?_⟩
          simp only [evalExpr, hEc', bitLen_valOfNat]; dsimp only [S]; omega
        apply hXorCont a b' ha_lt hc_m
        refine detSpec_ite_const (Bg := 8 * S)
          (Bt := 1 + 80 * (M + 1) ^ 2 * (b + 10) + 40 * (b + 10)) (Bf := E + 10) ?_ ?_ ?_
        · intro e ⟨hI', _, _, hXo⟩
          have hxos : ((a % 2 ^ hc) ^^^ (b' % 2 ^ hc)).size ≤ hc :=
            Nat.size_le.mpr (CompilerMath.xor_lt_two_pow
              (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)))
          simp only [evalExpr, hXo, hI'.2.1, bitLen_valOfNat]; dsimp only [S]; omega
        · set d := B ⟨b', hc_m⟩ ⟨a, ha_lt⟩
          have hd : d.coordBitLen ≤ b := DyadicMat.coordBitLen_le_maxBitLen B ⟨b', hc_m⟩ ⟨a, ha_lt⟩
          have hdbl : (valOfDyadicC d).bitLen ≤ 3 * b + 7 := le_trans (bitLen_valOfDyadicC_le d) (by omega)
          have hdr := le_trans (dyadicC_re_size_le d) hd
          have hdi := le_trans (dyadicC_im_size_le d) hd
          have hdes := le_trans (dyadicC_e_size_le d) hd
          apply detSpec_step_assign (B₁ := 80 * (M + 1) ^ 2 * (b + 10))
            (Mid := fun e => e rTmp = valOfDyadicC d ∧ (a % 2 ^ hc) ^^^ (b' % 2 ^ hc) = t)
          · intro e ⟨⟨hI', hEa', hEb', hXo⟩, hxt⟩
            have heq : (a % 2 ^ hc) ^^^ (b' % 2 ^ hc) = t := by
              simp only [evalExpr, hXo, hI'.2.1, valOfNat] at hxt
              split_ifs at hxt with h
              · exact Int.ofNat_inj.mp (Val.int.inj h)
              · simp at hxt
            obtain ⟨hv, hc_c⟩ := evalExpr_get2_valOfDyadicMat B b le_rfl e bReg rB rA
              hc_m ha_lt hI'.2.2.1 hEb' hEa'
            exact ⟨⟨by rw [envSet_self, hv], heq⟩, hc_c⟩
          refine detSpec_last_assign (B := 40 * (b + 10)) ?_
          intro e ⟨hT, heq⟩
          obtain ⟨h0v, h0c⟩ := evalExpr_get_valOfDyadicC_0 e (.var rTmp) d hT
          obtain ⟨h1v, h1c⟩ := evalExpr_get_valOfDyadicC_1 e (.var rTmp) d hT
          obtain ⟨hnv, hnc⟩ := evalExpr_eNeg_int e _ d.im h1v
          obtain ⟨h2v, h2c⟩ := evalExpr_get_valOfDyadicC_2 e (.var rTmp) d hT
          obtain ⟨hv, hc_c⟩ := evalExpr_eTriple e _ _ _ _ _ _ h0v hnv h2v
          refine ⟨?_, ?_⟩
          · rw [envSet_self, hv]
            unfold hdCpartD; dsimp only; rw [dif_neg hr_nlt, dif_pos hc_m, if_pos heq]; rfl
          · rw [hc_c, h0c, hnc, h1c, h2c]
            simp only [evalExpr, hT, bitLen_valOfInt, bitLen_valOfNat, Int.natAbs_neg]; omega
        · refine detSpec_last_assign (B := E + 10) ?_
          intro e ⟨⟨hI', _, _, hXo⟩, hxf⟩
          have hne : (a % 2 ^ hc) ^^^ (b' % 2 ^ hc) ≠ t := by
            intro h; rw [h] at hXo; simp [evalExpr, hXo, hI'.2.1] at hxf
          refine ⟨?_, by simp only [evalExpr, hI'.2.2.2.2.2.2.2]; exact hzero_bl⟩
          rw [envSet_self]; simp only [evalExpr, hI'.2.2.2.2.2.2.2]
          unfold hdCpartD; dsimp only; rw [dif_neg hr_nlt, dif_pos hc_m, if_neg hne]
      exact hSpec env ⟨hI, hEr, hEc⟩
    · -- `¬ (r < M) ∧ ¬ (c < M)`
      refine detSpec_last_assign (B := E + 10) ?_
      intro e ⟨⟨⟨hI, hEr, hEc⟩, hrf⟩, hcf⟩
      have hr_nlt : ¬ r < M := by
        rw [(hLt_eval e rR r hr hEr hI.2.2.2.2.1).1] at hrf
        intro h; rw [if_pos h] at hrf; simp at hrf
      have hc_nlt : ¬ c < M := by
        rw [(hLt_eval e rC c hc_lt hEc hI.2.2.2.2.1).1] at hcf
        intro h; rw [if_pos h] at hcf; simp at hcf
      refine ⟨?_, by simp only [evalExpr, hI.2.2.2.2.2.2.2]; exact hzero_bl⟩
      rw [envSet_self]; simp only [evalExpr, hI.2.2.2.2.2.2.2]
      unfold hdCpartD; dsimp only; rw [dif_neg hr_nlt, dif_neg hc_nlt]
  · set X := (M + 1) ^ 2 * (b + 10)
    have h150 : 150 * (M + 1) ^ 2 * (b + 10) = 150 * X := by dsimp only [X]; ring
    have h200 : 200 * (M + 1) ^ 2 * (b + 10) = 200 * X := by dsimp only [X]; ring
    have hBc : Bc = 200 * X + 500 * S ^ 2 := by dsimp only [Bc, X, S]; ring
    omega

/-! ### `progPpMatD`: exact dyadic polynomial factor `(I + iY)(I - Y²/2)` -/

/-- Compute `ppMatD Y E = (I + iY)(I - Y²/2)` into `dst`.
Scratch block: `[base, base + 47)` (`progMatMulD` uses `[base + 10, base + 47)`). -/
def progPpMatD (yReg eReg dst base : ℕ) : DetProg :=
  let rK := base
  let rY2 := base + 1
  let rE2 := base + 2
  let rPow1 := base + 3
  let rPow2 := base + 4
  let rF1 := base + 5
  let rF2 := base + 6
  let sub := base + 10 -- width 37: [base + 10, base + 47)
  let rI := sub
  let rJ := sub + 1
  let rOut := sub + 4
  let rEnt := sub + 5
  let rRe := sub + 6
  let rIm := sub + 7
  let cellF1 : DetProg :=
    .assign rEnt (.get (.get (.var yReg) (.var rI)) (.var rJ)) ;;
    .assign rRe (.get (.var rEnt) (.const 0)) ;;
    .assign rIm (.get (.var rEnt) (.const 1)) ;;
    .ite (.eq (.var rI) (.var rJ))
      (.assign rOut (eTriple (.sub (.var rPow1) (.var rIm)) (.var rRe) (.var eReg)))
      (.assign rOut (eTriple (eNeg (.var rIm)) (.var rRe) (.var eReg)))
  let cellF2 : DetProg :=
    .assign rEnt (.get (.get (.var rY2) (.var rI)) (.var rJ)) ;;
    .assign rRe (.get (.var rEnt) (.const 0)) ;;
    .assign rIm (.get (.var rEnt) (.const 1)) ;;
    .ite (.eq (.var rI) (.var rJ))
      (.assign rOut (eTriple (.sub (.var rPow2) (.var rRe)) (eNeg (.var rIm)) (.var rE2)))
      (.assign rOut (eTriple (eNeg (.var rRe)) (eNeg (.var rIm)) (.var rE2)))
  .assign rK (.len (.var yReg)) ;;
  .assign rE2 (.add (.mul (.const 2) (.var eReg)) (.const 1)) ;;
  .assign rPow1 (.shiftL (.const 1) (.var eReg)) ;;
  .assign rPow2 (.shiftL (.const 1) (.var rE2)) ;;
  progMatMulD yReg yReg rY2 sub ;;
  progBuildMat rK rF1 sub cellF1 ;;
  progBuildMat rK rF2 sub cellF2 ;;
  progMatMulD rF1 rF2 dst sub

lemma progPpMatD_mods (yReg eReg dst base : ℕ) :
    ∀ r ∈ (progPpMatD yReg eReg dst base).mods, r = dst ∨ InBlock r base 47 := by
  have hm1 := progMatMulD_mods yReg yReg (base + 1) (base + 10)
  have hm2 := progMatMulD_mods (base + 5) (base + 6) dst (base + 10)
  intro r hr
  simp only [progPpMatD, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | h1 | h2 | h3 | h4
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases hm1 r h1 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progBuildMat_mods base (base + 5) (base + 10) 8 _ (by omega) (fun s hs => by
        simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
      r h2 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progBuildMat_mods base (base + 6) (base + 10) 8 _ (by omega) (fun s hs => by
        simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
      r h3 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases hm2 r h4 with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost upper bound for `progPpMatD`. -/
def costPpMatD (K b E : ℕ) : ℕ :=
  let b2 := K.size + 4 * b + 2
  1 + 40 * (K + 1) ^ 2 * (b + 10) +
    (1 + (10 * E + 40) + (1 + (2 * E + 20) + (1 + (4 * E + 25) +
      (1 + costMatMulD K b +
        (1 + costBuildMat K (max b E + 3) (120 * (K + 1) ^ 2 * (b + 10) + 80 * (K + b + E + 10)) +
          (1 + costBuildMat K (max b2 (2 * E + 1) + 3)
              (120 * (K + 1) ^ 2 * (b2 + 10) + 80 * (K + b2 + 2 * E + 10)) +
            costMatMulD K (max (max b E + 3) (max b2 (2 * E + 1) + 3))))))))

theorem progPpMatD_spec (yReg eReg dst base K : ℕ) (Y : DyadicMat K) (E : ℕ)
    (hy_out : OutBlock yReg base 47) (he_out : OutBlock eReg base 47) :
    DetSpec (progPpMatD yReg eReg dst base)
      (fun env => env yReg = valOfDyadicMat Y ∧ env eReg = valOfNat E)
      (fun _ env' => env' dst = valOfDyadicMat (ppMatD Y E))
      (fun _ => costPpMatD K Y.maxBitLen E) := by
  unfold progPpMatD costPpMatD
  let rK := base; set rY2 := base + 1; set rE2 := base + 2
  set rPow1 := base + 3; set rPow2 := base + 4; set rF1 := base + 5; set rF2 := base + 6
  set sub := base + 10; set rI := sub; set rJ := sub + 1; set rOut := sub + 4
  set rEnt := sub + 5; set rRe := sub + 6; set rIm := sub + 7
  set b := Y.maxBitLen
  set Y2 := matMulD Y Y
  set b2 := K.size + 4 * b + 2
  have hY2_b : Y2.maxBitLen ≤ b2 := by
    have := matMulD_maxBitLen_le Y Y; dsimp only [Y2, b2, b]; omega
  have hKs : K.size ≤ K := nat_size_le_self K
  have hEs : E.size ≤ E := nat_size_le_self E
  have hE2s : (2 * E + 1).size ≤ 2 * E + 1 := nat_size_le_self (2 * E + 1)
  have h2Es : (2 * E).size ≤ 2 * E := nat_size_le_self (2 * E)
  have hp1_sz : ((2 : ℤ) ^ E).natAbs.size = E + 1 := by
    rw [Int.natAbs_pow]; exact nat_size_two_pow E
  have hp2_sz : ((2 : ℤ) ^ (2 * E + 1)).natAbs.size = 2 * E + 2 := by
    rw [Int.natAbs_pow]; exact nat_size_two_pow (2 * E + 1)
  -- Init 4 registers
  apply detSpec_step_assign (B₁ := 40 * (K + 1) ^ 2 * (b + 10))
    (Mid := fun e => e yReg = valOfDyadicMat Y ∧ e eReg = valOfNat E ∧ e rK = valOfNat K)
  · intro e ⟨hY, hE⟩
    obtain ⟨hv, _⟩ := evalExpr_len_valOfDyadicMat Y e (.var yReg) hY
    exact ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hy_out ⟨le_rfl, by omega⟩), hY],
      by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨le_rfl, by omega⟩), hE],
      by rw [envSet_self, hv]⟩, evalExpr_len_valOfDyadicMat_cost Y b le_rfl e yReg hY⟩
  apply detSpec_step_assign (B₁ := 10 * E + 40)
    (Mid := fun e => e yReg = valOfDyadicMat Y ∧ e eReg = valOfNat E ∧ e rK = valOfNat K ∧
      e rE2 = valOfNat (2 * E + 1))
  · intro e ⟨hY, hE, hK⟩
    obtain ⟨hmv, hmc⟩ := evalExpr_mul_nat e (.const 2) (.var eReg) 2 E rfl hE
    obtain ⟨hav, hac⟩ := evalExpr_add_nat e _ (.const 1) (2 * E) 1 hmv rfl
    refine ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hy_out ⟨by omega, by omega⟩), hY],
      by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩), hE],
      by rw [envSet_ne _ (by omega : rK ≠ rE2), hK], by rw [envSet_self, hav]⟩, ?_⟩
    have h2s : (2 : ℤ).natAbs.size = 2 := by decide
    rw [hac, hmc]
    simp only [evalExpr, hE, bitLen_valOfNat, Int.natAbs_one, nat_size_two, nat_size_one, h2s]; omega
  apply detSpec_step_assign (B₁ := 2 * E + 20)
    (Mid := fun e => e yReg = valOfDyadicMat Y ∧ e eReg = valOfNat E ∧ e rK = valOfNat K ∧
      e rE2 = valOfNat (2 * E + 1) ∧ e rPow1 = valOfInt ((2 : ℤ) ^ E))
  · intro e ⟨hY, hE, hK, hE2⟩
    obtain ⟨hv, hc⟩ := evalExpr_shiftL_int e (.const 1) (.var eReg) 1 E rfl hE
    refine ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hy_out ⟨by omega, by omega⟩), hY],
      by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩), hE],
      by rw [envSet_ne _ (by omega : rK ≠ rPow1), hK],
      by rw [envSet_ne _ (by omega : rE2 ≠ rPow1), hE2],
      by rw [envSet_self, hv]; simp [one_mul]⟩, ?_⟩
    rw [hc]; simp only [evalExpr, hE, Val.bitLen_int, bitLen_valOfInt, bitLen_valOfNat,
      Int.natAbs_one, nat_size_one]; omega
  apply detSpec_step_assign (B₁ := 4 * E + 25)
    (Mid := fun e => e yReg = valOfDyadicMat Y ∧ e eReg = valOfNat E ∧ e rK = valOfNat K ∧
      e rE2 = valOfNat (2 * E + 1) ∧ e rPow1 = valOfInt ((2 : ℤ) ^ E) ∧
      e rPow2 = valOfInt ((2 : ℤ) ^ (2 * E + 1)))
  · intro e ⟨hY, hE, hK, hE2, hP1⟩
    obtain ⟨hv, hc⟩ := evalExpr_shiftL_int e (.const 1) (.var rE2) 1 (2 * E + 1) rfl hE2
    refine ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hy_out ⟨by omega, by omega⟩), hY],
      by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩), hE],
      by rw [envSet_ne _ (by omega : rK ≠ rPow2), hK],
      by rw [envSet_ne _ (by omega : rE2 ≠ rPow2), hE2],
      by rw [envSet_ne _ (by omega : rPow1 ≠ rPow2), hP1],
      by rw [envSet_self, hv]; simp [one_mul]⟩, ?_⟩
    rw [hc]; simp only [evalExpr, hE2, Val.bitLen_int, bitLen_valOfInt, bitLen_valOfNat,
      Int.natAbs_one, nat_size_one]; omega
  -- Step 5: Y2 := Y * Y
  have hM1 := progMatMulD_spec yReg yReg rY2 sub K Y Y (outBlock_sub hy_out (by omega))
  apply detSpec_step (detSpec_weaken hM1 (fun _ h => ⟨h.1, h.1⟩) (fun _ _ _ hp _ => hp)
      (fun _ _ => by rw [max_self]))
    (Mid := fun e => e yReg = valOfDyadicMat Y ∧ e eReg = valOfNat E ∧ e rK = valOfNat K ∧
      e rE2 = valOfNat (2 * E + 1) ∧ e rPow1 = valOfInt ((2 : ℤ) ^ E) ∧
      e rPow2 = valOfInt ((2 : ℤ) ^ (2 * E + 1)) ∧ e rY2 = valOfDyadicMat Y2)
    (fun e e' ⟨hY, hE, hK, hE2, hP1, hP2⟩ hp hfr => by
      have hno : ∀ r, r ≠ rY2 → OutBlock r sub 37 → r ∉ (progMatMulD yReg yReg rY2 sub).mods := by
        intro r hr1 hr2 hm
        rcases progMatMulD_mods yReg yReg rY2 sub r hm with rfl | h
        · exact hr1 rfl
        · exact outBlock_ne_inBlock hr2 h rfl
      exact ⟨by rw [hfr yReg (hno _ (outBlock_ne_inBlock hy_out ⟨by omega, by omega⟩) (outBlock_sub hy_out (by omega))), hY],
        by rw [hfr eReg (hno _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩) (outBlock_sub he_out (by omega))), hE],
        by rw [hfr rK (hno _ (by omega) (Or.inl (by omega))), hK],
        by rw [hfr rE2 (hno _ (by omega) (Or.inl (by omega))), hE2],
        by rw [hfr rPow1 (hno _ (by omega) (Or.inl (by omega))), hP1],
        by rw [hfr rPow2 (hno _ (by omega) (Or.inl (by omega))), hP2], hp⟩)
  -- Step 6: buildF1
  let Inv1 : (ℕ → Val) → Prop := fun e =>
    e yReg = valOfDyadicMat Y ∧ e eReg = valOfNat E ∧ e rK = valOfNat K ∧
    e rE2 = valOfNat (2 * E + 1) ∧ e rPow1 = valOfInt ((2 : ℤ) ^ E) ∧
    e rPow2 = valOfInt ((2 : ℤ) ^ (2 * E + 1)) ∧ e rY2 = valOfDyadicMat Y2
  have hInv1_out : ∀ e e', Inv1 e → (∀ r, ¬ InBlock r sub 8 → e' r = e r) → Inv1 e' := by
    intro e e' ⟨h1, h2, h3, h4, h5, h6, h7⟩ hfr
    exact ⟨by rw [hfr yReg (fun h => outBlock_ne_inBlock (outBlock_sub hy_out (by omega)) h rfl), h1],
      by rw [hfr eReg (fun h => outBlock_ne_inBlock (outBlock_sub he_out (by omega)) h rfl), h2],
      by rw [hfr rK (fun ⟨ha, _⟩ => by omega), h3],
      by rw [hfr rE2 (fun ⟨ha, _⟩ => by omega), h4],
      by rw [hfr rPow1 (fun ⟨ha, _⟩ => by omega), h5],
      by rw [hfr rPow2 (fun ⟨ha, _⟩ => by omega), h6],
      by rw [hfr rY2 (fun ⟨ha, _⟩ => by omega), h7]⟩
  let cellF1 : DetProg :=
    .assign rEnt (.get (.get (.var yReg) (.var rI)) (.var rJ)) ;;
    .assign rRe (.get (.var rEnt) (.const 0)) ;;
    .assign rIm (.get (.var rEnt) (.const 1)) ;;
    .ite (.eq (.var rI) (.var rJ))
      (.assign rOut (eTriple (.sub (.var rPow1) (.var rIm)) (.var rRe) (.var eReg)))
      (.assign rOut (eTriple (eNeg (.var rIm)) (.var rRe) (.var eReg)))
  let cellF2 : DetProg :=
    .assign rEnt (.get (.get (.var rY2) (.var rI)) (.var rJ)) ;;
    .assign rRe (.get (.var rEnt) (.const 0)) ;;
    .assign rIm (.get (.var rEnt) (.const 1)) ;;
    .ite (.eq (.var rI) (.var rJ))
      (.assign rOut (eTriple (.sub (.var rPow2) (.var rRe)) (eNeg (.var rIm)) (.var rE2)))
      (.assign rOut (eTriple (eNeg (.var rRe)) (eNeg (.var rIm)) (.var rE2)))
  have hF1 : DetSpec (progBuildMat rK rF1 sub cellF1) Inv1
      (fun _ e' => e' rF1 = valOfDyadicMat (ppF1D Y E))
      (fun _ => costBuildMat K (max b E + 3) (120 * (K + 1) ^ 2 * (b + 10) + 80 * (K + b + E + 10))) := by
    refine progBuildMat_spec rK rF1 sub 8 K (max b E + 3)
      (120 * (K + 1) ^ 2 * (b + 10) + 80 * (K + b + E + 10)) _ Inv1 (ppF1D Y E)
      (by omega) (Or.inl (by omega)) hInv1_out (fun _ h => h.2.2.1)
      (fun r hr => by
        simp only [cellF1, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
      (fun i j hi hj => ?_)
      (fun i j => le_trans (DyadicMat.coordBitLen_le_maxBitLen _ i j) (ppF1D_maxBitLen_le Y E))
    set d := Y ⟨i, hi⟩ ⟨j, hj⟩
    have hd : d.coordBitLen ≤ b := DyadicMat.coordBitLen_le_maxBitLen Y ⟨i, hi⟩ ⟨j, hj⟩
    have hdr := le_trans (dyadicC_re_size_le d) hd
    have hdi := le_trans (dyadicC_im_size_le d) hd
    have hdbl : (valOfDyadicC d).bitLen ≤ 3 * b + 7 := le_trans (bitLen_valOfDyadicC_le d) (by omega)
    have his : i.size ≤ K := le_trans (nat_size_mono (le_of_lt hi)) hKs
    have hjs : j.size ≤ K := le_trans (nat_size_mono (le_of_lt hj)) hKs
    have hsub_sz : ((2 : ℤ) ^ E - d.im).natAbs.size ≤ b + E + 2 := by
      apply Nat.size_le.mpr
      have htri : ((2 : ℤ) ^ E - d.im).natAbs ≤ 2 ^ E + d.im.natAbs := by
        calc ((2 : ℤ) ^ E - d.im).natAbs = ((2 : ℤ) ^ E + (-d.im)).natAbs := by ring_nf
          _ ≤ ((2 : ℤ) ^ E).natAbs + (-d.im).natAbs := Int.natAbs_add_le _ _
          _ = 2 ^ E + d.im.natAbs := by rw [Int.natAbs_pow, Int.natAbs_neg]; rfl
      have ha : 2 ^ E ≤ 2 ^ (b + E) := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : d.im.natAbs < 2 ^ (b + E) := lt_of_lt_of_le (nat_lt_two_pow_size _)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have h4 : 2 ^ (b + E + 2) = 4 * 2 ^ (b + E) := by rw [pow_add]; ring
      omega
    have hInv1_s : ∀ e off, off < 8 → ∀ v, Inv1 e → Inv1 (envSet e (sub + off) v) := fun e off ho v hI =>
      hInv1_out e _ hI fun r hr => envSet_ne _ (fun h => hr ⟨by omega, by omega⟩) v
    apply detSpec_weaken_const
    · apply detSpec_step_assign (B₁ := 80 * (K + 1) ^ 2 * (b + 10))
        (Mid := fun e => Inv1 e ∧ e rI = valOfNat i ∧ e rJ = valOfNat j ∧ e rEnt = valOfDyadicC d)
      · intro e ⟨hI, hEi, hEj⟩
        obtain ⟨hv, hc⟩ := evalExpr_get2_valOfDyadicMat Y b le_rfl e yReg rI rJ hi hj hI.1 hEi hEj
        exact ⟨⟨hInv1_s e 5 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rI ≠ rEnt), hEi],
          by rw [envSet_ne _ (by omega : rJ ≠ rEnt), hEj], by rw [envSet_self, hv]⟩, hc⟩
      apply detSpec_step_assign (B₁ := 6 * b + 20)
        (Mid := fun e => Inv1 e ∧ e rI = valOfNat i ∧ e rJ = valOfNat j ∧
          e rEnt = valOfDyadicC d ∧ e rRe = valOfInt d.re)
      · intro e ⟨hI, hEi, hEj, hE⟩
        obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicC_0 e (.var rEnt) d hE
        refine ⟨⟨hInv1_s e 6 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rI ≠ rRe), hEi],
          by rw [envSet_ne _ (by omega : rJ ≠ rRe), hEj],
          by rw [envSet_ne _ (by omega : rEnt ≠ rRe), hE], by rw [envSet_self, hv]⟩, ?_⟩
        rw [hc]; simp only [evalExpr, hE]; omega
      apply detSpec_step_assign (B₁ := 6 * b + 22)
        (Mid := fun e => Inv1 e ∧ e rI = valOfNat i ∧ e rJ = valOfNat j ∧
          e rRe = valOfInt d.re ∧ e rIm = valOfInt d.im)
      · intro e ⟨hI, hEi, hEj, hE, hRe⟩
        obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicC_1 e (.var rEnt) d hE
        refine ⟨⟨hInv1_s e 7 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rI ≠ rIm), hEi],
          by rw [envSet_ne _ (by omega : rJ ≠ rIm), hEj],
          by rw [envSet_ne _ (by omega : rRe ≠ rIm), hRe], by rw [envSet_self, hv]⟩, ?_⟩
        rw [hc]; simp only [evalExpr, hE]; omega
      refine detSpec_ite_const (Bg := 4 * K + 12) (Bt := 25 * (b + E + 10))
        (Bf := 25 * (b + E + 10)) ?_ ?_ ?_
      · intro e ⟨_, hEi, hEj, _, _⟩
        simp only [evalExpr, hEi, hEj, bitLen_valOfNat]; omega
      · refine detSpec_last_assign (B := 25 * (b + E + 10)) ?_
        intro e ⟨⟨hI, hEi, hEj, hRe, hIm⟩, hct⟩
        have hij : (⟨i, hi⟩ : Fin K) = ⟨j, hj⟩ := by
          simp only [evalExpr, hEi, hEj, valOfNat] at hct
          split_ifs at hct with h
          · exact Fin.ext (Int.ofNat_inj.mp (Val.int.inj h))
          · simp at hct
        obtain ⟨hsv, hsc⟩ := evalExpr_sub_int e (.var rPow1) (.var rIm) ((2 : ℤ) ^ E) d.im
          hI.2.2.2.2.1 hIm
        obtain ⟨hv, hc⟩ := evalExpr_eTriple e _ (.var rRe) (.var eReg) _ _ _ hsv hRe hI.2.1
        refine ⟨by rw [envSet_self, hv]; simp [ppF1D, hij, valOfDyadicC, d], ?_⟩
        rw [hc, hsc]
        simp only [evalExpr, hI.2.2.2.2.1, hIm, hRe, hI.2.1, bitLen_valOfInt, bitLen_valOfNat,
          hp1_sz]; omega
      · refine detSpec_last_assign (B := 25 * (b + E + 10)) ?_
        intro e ⟨⟨hI, hEi, hEj, hRe, hIm⟩, hcf⟩
        have hij : (⟨i, hi⟩ : Fin K) ≠ ⟨j, hj⟩ := by
          intro h; have : i = j := congrArg Fin.val h; subst this
          simp [evalExpr, hEi, hEj, valOfNat] at hcf
        obtain ⟨hnv, hnc⟩ := evalExpr_eNeg_int e (.var rIm) d.im hIm
        obtain ⟨hv, hc⟩ := evalExpr_eTriple e _ (.var rRe) (.var eReg) _ _ _ hnv hRe hI.2.1
        refine ⟨by rw [envSet_self, hv]; simp [ppF1D, hij, valOfDyadicC, d], ?_⟩
        rw [hc, hnc]
        simp only [evalExpr, hIm, hRe, hI.2.1, bitLen_valOfInt, bitLen_valOfNat,
          Int.natAbs_neg]; omega
    · set X := (K + 1) ^ 2 * (b + 10)
      have h80 : 80 * (K + 1) ^ 2 * (b + 10) = 80 * X := by dsimp only [X]; ring
      have h120 : 120 * (K + 1) ^ 2 * (b + 10) = 120 * X := by dsimp only [X]; ring
      omega
  apply detSpec_step hF1
    (Mid := fun e => e rK = valOfNat K ∧ e rE2 = valOfNat (2 * E + 1) ∧
      e rPow2 = valOfInt ((2 : ℤ) ^ (2 * E + 1)) ∧ e rY2 = valOfDyadicMat Y2 ∧
      e rF1 = valOfDyadicMat (ppF1D Y E))
    (fun e e' ⟨_, _, hK, hE2, _, hP2, hY2⟩ hp hfr => by
      have hno : ∀ r, r < sub → r ≠ rF1 → r ∉ (progBuildMat rK rF1 sub cellF1).mods := by
        intro r hr1 hr2 hm
        have hbm := progBuildMat_mods rK rF1 sub 8 cellF1 (by omega) (fun s hs => by
          simp only [cellF1, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
        rcases hbm r hm with rfl | ⟨ha, _⟩ <;> omega
      exact ⟨by rw [hfr rK (hno _ (by omega) (by omega)), hK],
        by rw [hfr rE2 (hno _ (by omega) (by omega)), hE2],
        by rw [hfr rPow2 (hno _ (by omega) (by omega)), hP2],
        by rw [hfr rY2 (hno _ (by omega) (by omega)), hY2], hp⟩)
  -- Step 7: buildF2
  let Inv2 : (ℕ → Val) → Prop := fun e =>
    e rK = valOfNat K ∧ e rE2 = valOfNat (2 * E + 1) ∧
    e rPow2 = valOfInt ((2 : ℤ) ^ (2 * E + 1)) ∧ e rY2 = valOfDyadicMat Y2 ∧
    e rF1 = valOfDyadicMat (ppF1D Y E)
  have hInv2_out : ∀ e e', Inv2 e → (∀ r, ¬ InBlock r sub 8 → e' r = e r) → Inv2 e' := by
    intro e e' ⟨h1, h2, h3, h4, h5⟩ hfr
    exact ⟨by rw [hfr rK (fun ⟨ha, _⟩ => by omega), h1],
      by rw [hfr rE2 (fun ⟨ha, _⟩ => by omega), h2],
      by rw [hfr rPow2 (fun ⟨ha, _⟩ => by omega), h3],
      by rw [hfr rY2 (fun ⟨ha, _⟩ => by omega), h4],
      by rw [hfr rF1 (fun ⟨ha, _⟩ => by omega), h5]⟩
  have hF2 : DetSpec (progBuildMat rK rF2 sub cellF2) Inv2
      (fun _ e' => e' rF2 = valOfDyadicMat (ppF2D Y2 E))
      (fun _ => costBuildMat K (max b2 (2 * E + 1) + 3)
        (120 * (K + 1) ^ 2 * (b2 + 10) + 80 * (K + b2 + 2 * E + 10))) := by
    refine progBuildMat_spec rK rF2 sub 8 K (max b2 (2 * E + 1) + 3)
      (120 * (K + 1) ^ 2 * (b2 + 10) + 80 * (K + b2 + 2 * E + 10)) _ Inv2 (ppF2D Y2 E)
      (by omega) (Or.inl (by omega)) hInv2_out (fun _ h => h.1)
      (fun r hr => by
        simp only [cellF2, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
      (fun i j hi hj => ?_)
      (fun i j => le_trans (DyadicMat.coordBitLen_le_maxBitLen _ i j)
        (le_trans (ppF2D_maxBitLen_le Y2 E) (by omega)))
    set d := Y2 ⟨i, hi⟩ ⟨j, hj⟩
    have hd : d.coordBitLen ≤ b2 := le_trans (DyadicMat.coordBitLen_le_maxBitLen Y2 ⟨i, hi⟩ ⟨j, hj⟩) hY2_b
    have hdr := le_trans (dyadicC_re_size_le d) hd
    have hdi := le_trans (dyadicC_im_size_le d) hd
    have hdbl : (valOfDyadicC d).bitLen ≤ 3 * b2 + 7 := le_trans (bitLen_valOfDyadicC_le d) (by omega)
    have his : i.size ≤ K := le_trans (nat_size_mono (le_of_lt hi)) hKs
    have hjs : j.size ≤ K := le_trans (nat_size_mono (le_of_lt hj)) hKs
    have hsub_sz : ((2 : ℤ) ^ (2 * E + 1) - d.re).natAbs.size ≤ b2 + 2 * E + 3 := by
      apply Nat.size_le.mpr
      have htri : ((2 : ℤ) ^ (2 * E + 1) - d.re).natAbs ≤ 2 ^ (2 * E + 1) + d.re.natAbs := by
        calc ((2 : ℤ) ^ (2 * E + 1) - d.re).natAbs = ((2 : ℤ) ^ (2 * E + 1) + (-d.re)).natAbs := by ring_nf
          _ ≤ ((2 : ℤ) ^ (2 * E + 1)).natAbs + (-d.re).natAbs := Int.natAbs_add_le _ _
          _ = 2 ^ (2 * E + 1) + d.re.natAbs := by rw [Int.natAbs_pow, Int.natAbs_neg]; rfl
      have ha : 2 ^ (2 * E + 1) ≤ 2 ^ (b2 + 2 * E + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : d.re.natAbs < 2 ^ (b2 + 2 * E + 1) := lt_of_lt_of_le (nat_lt_two_pow_size _)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have h4 : 2 ^ (b2 + 2 * E + 3) = 4 * 2 ^ (b2 + 2 * E + 1) := by rw [pow_add]; ring
      omega
    have hInv2_s : ∀ e off, off < 8 → ∀ v, Inv2 e → Inv2 (envSet e (sub + off) v) := fun e off ho v hI =>
      hInv2_out e _ hI fun r hr => envSet_ne _ (fun h => hr ⟨by omega, by omega⟩) v
    apply detSpec_weaken_const
    · apply detSpec_step_assign (B₁ := 80 * (K + 1) ^ 2 * (b2 + 10))
        (Mid := fun e => Inv2 e ∧ e rI = valOfNat i ∧ e rJ = valOfNat j ∧ e rEnt = valOfDyadicC d)
      · intro e ⟨hI, hEi, hEj⟩
        obtain ⟨hv, hc⟩ := evalExpr_get2_valOfDyadicMat Y2 b2 hY2_b e rY2 rI rJ hi hj
          hI.2.2.2.1 hEi hEj
        exact ⟨⟨hInv2_s e 5 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rI ≠ rEnt), hEi],
          by rw [envSet_ne _ (by omega : rJ ≠ rEnt), hEj], by rw [envSet_self, hv]⟩, hc⟩
      apply detSpec_step_assign (B₁ := 6 * b2 + 20)
        (Mid := fun e => Inv2 e ∧ e rI = valOfNat i ∧ e rJ = valOfNat j ∧
          e rEnt = valOfDyadicC d ∧ e rRe = valOfInt d.re)
      · intro e ⟨hI, hEi, hEj, hE⟩
        obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicC_0 e (.var rEnt) d hE
        refine ⟨⟨hInv2_s e 6 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rI ≠ rRe), hEi],
          by rw [envSet_ne _ (by omega : rJ ≠ rRe), hEj],
          by rw [envSet_ne _ (by omega : rEnt ≠ rRe), hE], by rw [envSet_self, hv]⟩, ?_⟩
        rw [hc]; simp only [evalExpr, hE]; omega
      apply detSpec_step_assign (B₁ := 6 * b2 + 22)
        (Mid := fun e => Inv2 e ∧ e rI = valOfNat i ∧ e rJ = valOfNat j ∧
          e rRe = valOfInt d.re ∧ e rIm = valOfInt d.im)
      · intro e ⟨hI, hEi, hEj, hE, hRe⟩
        obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicC_1 e (.var rEnt) d hE
        refine ⟨⟨hInv2_s e 7 (by omega) _ hI,
          by rw [envSet_ne _ (by omega : rI ≠ rIm), hEi],
          by rw [envSet_ne _ (by omega : rJ ≠ rIm), hEj],
          by rw [envSet_ne _ (by omega : rRe ≠ rIm), hRe], by rw [envSet_self, hv]⟩, ?_⟩
        rw [hc]; simp only [evalExpr, hE]; omega
      refine detSpec_ite_const (Bg := 4 * K + 12) (Bt := 25 * (b2 + 2 * E + 10))
        (Bf := 25 * (b2 + 2 * E + 10)) ?_ ?_ ?_
      · intro e ⟨_, hEi, hEj, _, _⟩
        simp only [evalExpr, hEi, hEj, bitLen_valOfNat]; omega
      · refine detSpec_last_assign (B := 25 * (b2 + 2 * E + 10)) ?_
        intro e ⟨⟨hI, hEi, hEj, hRe, hIm⟩, hct⟩
        have hij : (⟨i, hi⟩ : Fin K) = ⟨j, hj⟩ := by
          simp only [evalExpr, hEi, hEj, valOfNat] at hct
          split_ifs at hct with h
          · exact Fin.ext (Int.ofNat_inj.mp (Val.int.inj h))
          · simp at hct
        obtain ⟨hsv, hsc⟩ := evalExpr_sub_int e (.var rPow2) (.var rRe) ((2 : ℤ) ^ (2 * E + 1)) d.re
          hI.2.2.1 hRe
        obtain ⟨hnv, hnc⟩ := evalExpr_eNeg_int e (.var rIm) d.im hIm
        obtain ⟨hv, hc⟩ := evalExpr_eTriple e _ _ (.var rE2) _ _ _ hsv hnv hI.2.1
        refine ⟨by rw [envSet_self, hv]; simp [ppF2D, hij, valOfDyadicC, d], ?_⟩
        rw [hc, hsc, hnc]
        simp only [evalExpr, hI.2.2.1, hRe, hIm, hI.2.1, bitLen_valOfInt, bitLen_valOfNat,
          Int.natAbs_neg, hp2_sz]; omega
      · refine detSpec_last_assign (B := 25 * (b2 + 2 * E + 10)) ?_
        intro e ⟨⟨hI, hEi, hEj, hRe, hIm⟩, hcf⟩
        have hij : (⟨i, hi⟩ : Fin K) ≠ ⟨j, hj⟩ := by
          intro h; have : i = j := congrArg Fin.val h; subst this
          simp [evalExpr, hEi, hEj, valOfNat] at hcf
        obtain ⟨hn1v, hn1c⟩ := evalExpr_eNeg_int e (.var rRe) d.re hRe
        obtain ⟨hn2v, hn2c⟩ := evalExpr_eNeg_int e (.var rIm) d.im hIm
        obtain ⟨hv, hc⟩ := evalExpr_eTriple e _ _ (.var rE2) _ _ _ hn1v hn2v hI.2.1
        refine ⟨by rw [envSet_self, hv]; simp [ppF2D, hij, valOfDyadicC, d], ?_⟩
        rw [hc, hn1c, hn2c]
        simp only [evalExpr, hRe, hIm, hI.2.1, bitLen_valOfInt, bitLen_valOfNat,
          Int.natAbs_neg]; omega
    · set X := (K + 1) ^ 2 * (b2 + 10)
      have h80 : 80 * (K + 1) ^ 2 * (b2 + 10) = 80 * X := by dsimp only [X]; ring
      have h120 : 120 * (K + 1) ^ 2 * (b2 + 10) = 120 * X := by dsimp only [X]; ring
      omega
  apply detSpec_step hF2
    (Mid := fun e => e rF1 = valOfDyadicMat (ppF1D Y E) ∧ e rF2 = valOfDyadicMat (ppF2D Y2 E))
    (fun e e' ⟨_, _, _, _, hF1'⟩ hp hfr => by
      have hbm := progBuildMat_mods rK rF2 sub 8 cellF2 (by omega) (fun s hs => by
        simp only [cellF2, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
      have hno : rF1 ∉ (progBuildMat rK rF2 sub cellF2).mods := fun hm => by
        rcases hbm _ hm with h | ⟨ha, _⟩ <;> omega
      exact ⟨by rw [hfr rF1 hno, hF1'], hp⟩)
  -- Step 8: dst := F1 * F2
  refine detSpec_weaken (progMatMulD_spec rF1 rF2 dst sub K (ppF1D Y E) (ppF2D Y2 E)
      (Or.inl (by omega)))
    (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => costMatMulD_mono ?_)
  have h1 := ppF1D_maxBitLen_le Y E
  have h2 := le_trans (ppF2D_maxBitLen_le Y2 E) (by omega : max Y2.maxBitLen (2 * E + 1) + 3 ≤ max b2 (2 * E + 1) + 3)
  exact max_le (le_trans h1 (le_max_left _ _)) (le_trans h2 (le_max_right _ _))

/-! ### `progNegIBlk01`: extract `(-i) • blk01 P` -/

/-- Extract `negIBlk01D P : DyadicMat M` from `P : DyadicMat (2 * M)` into `dst`.
Scratch block: `[base, base + 7)`. -/
def progNegIBlk01 (pReg mReg dst base : ℕ) : DetProg :=
  let rI := base
  let rJ := base + 1
  let rOut := base + 4
  let rCol := base + 5
  let rEnt := base + 6
  progBuildMat mReg dst base (
    .assign rCol (.add (.var mReg) (.var rJ)) ;;
    .assign rEnt (.get (.get (.var pReg) (.var rI)) (.var rCol)) ;;
    .assign rOut (eTriple (.get (.var rEnt) (.const 1)) (eNeg (.get (.var rEnt) (.const 0)))
      (.get (.var rEnt) (.const 2))))

lemma progNegIBlk01_mods (pReg mReg dst base : ℕ) :
    ∀ r ∈ (progNegIBlk01 pReg mReg dst base).mods, r = dst ∨ InBlock r base 7 :=
  progBuildMat_mods mReg dst base 7 _ (by omega) fun r hr => by
    simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩

def costNegIBlk01 (M b : ℕ) : ℕ :=
  costBuildMat M b (120 * (2 * M + 1) ^ 2 * (b + 10) + 100 * (M + b + 10))

theorem progNegIBlk01_spec (pReg mReg dst base M : ℕ) (P : DyadicMat (2 * M))
    (hp_out : OutBlock pReg base 7) (hm_out : OutBlock mReg base 7) :
    DetSpec (progNegIBlk01 pReg mReg dst base)
      (fun env => env pReg = valOfDyadicMat P ∧ env mReg = valOfNat M)
      (fun _ env' => env' dst = valOfDyadicMat (negIBlk01D P))
      (fun _ => costNegIBlk01 M P.maxBitLen) := by
  unfold progNegIBlk01 costNegIBlk01
  let rI := base; set rJ := base + 1; set rOut := base + 4
  set rCol := base + 5; set rEnt := base + 6
  set b := P.maxBitLen
  let Inv : (ℕ → Val) → Prop := fun e => e pReg = valOfDyadicMat P ∧ e mReg = valOfNat M
  have hInv_out : ∀ e e', Inv e → (∀ r, ¬ InBlock r base 7 → e' r = e r) → Inv e' := by
    intro e e' ⟨h1, h2⟩ hfr
    exact ⟨by rw [hfr pReg (fun h => outBlock_ne_inBlock hp_out h rfl), h1],
      by rw [hfr mReg (fun h => outBlock_ne_inBlock hm_out h rfl), h2]⟩
  have hInv_set : ∀ e off, off < 7 → ∀ v, Inv e → Inv (envSet e (base + off) v) := fun e off ho v hI =>
    hInv_out e _ hI fun r hr => envSet_ne _ (fun h => hr ⟨by omega, by omega⟩) v
  refine progBuildMat_spec mReg dst base 7 M b
    (120 * (2 * M + 1) ^ 2 * (b + 10) + 100 * (M + b + 10)) _ Inv (negIBlk01D P)
    (by omega) hm_out hInv_out (fun _ h => h.2)
    (fun r hr => by
      simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
    (fun i j hi hj => ?_)
    (fun i j => le_trans (DyadicMat.coordBitLen_le_maxBitLen _ i j) (negIBlk01D_maxBitLen_le P))
  set d := P ⟨i, by omega⟩ ⟨M + j, by omega⟩
  have hd : d.coordBitLen ≤ b := DyadicMat.coordBitLen_le_maxBitLen P ⟨i, by omega⟩ ⟨M + j, by omega⟩
  have hdr := le_trans (dyadicC_re_size_le d) hd
  have hdi := le_trans (dyadicC_im_size_le d) hd
  have hdes := le_trans (dyadicC_e_size_le d) hd
  have hdbl : (valOfDyadicC d).bitLen ≤ 3 * b + 7 := le_trans (bitLen_valOfDyadicC_le d) (by omega)
  have hMs : M.size ≤ M := nat_size_le_self M
  have hjs : j.size ≤ M := le_trans (nat_size_mono (le_of_lt hj)) hMs
  apply detSpec_weaken_const
  · apply detSpec_step_assign (B₁ := 4 * M + 10)
      (Mid := fun e => Inv e ∧ e rI = valOfNat i ∧ e rCol = valOfNat (M + j))
    · intro e ⟨hI, hEi, hEj⟩
      obtain ⟨hv, hc⟩ := evalExpr_add_nat e (.var mReg) (.var rJ) M j hI.2 hEj
      refine ⟨⟨hInv_set e 5 (by omega) _ hI,
        by rw [envSet_ne _ (by omega : rI ≠ rCol), hEi], by rw [envSet_self, hv]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, rJ, hI.2, hEj, bitLen_valOfNat]; omega
    apply detSpec_step_assign (B₁ := 80 * (2 * M + 1) ^ 2 * (b + 10))
      (Mid := fun e => e rEnt = valOfDyadicC d)
    · intro e ⟨hI, hEi, hCol⟩
      obtain ⟨hv, hc⟩ := evalExpr_get2_valOfDyadicMat P b le_rfl e pReg rI rCol
        (by omega : i < 2 * M) (by omega : M + j < 2 * M) hI.1 hEi hCol
      exact ⟨by rw [envSet_self, hv], hc⟩
    refine detSpec_last_assign (B := 40 * (b + 10)) ?_
    intro e hE
    obtain ⟨h0v, h0c⟩ := evalExpr_get_valOfDyadicC_0 e (.var rEnt) d hE
    obtain ⟨hnv, hnc⟩ := evalExpr_eNeg_int e _ d.re h0v
    obtain ⟨h1v, h1c⟩ := evalExpr_get_valOfDyadicC_1 e (.var rEnt) d hE
    obtain ⟨h2v, h2c⟩ := evalExpr_get_valOfDyadicC_2 e (.var rEnt) d hE
    obtain ⟨hv, hc⟩ := evalExpr_eTriple e _ _ _ _ _ _ h1v hnv h2v
    refine ⟨by rw [envSet_self, hv]; rfl, ?_⟩
    rw [hc, h1c, hnc, h0c, h2c]
    simp only [evalExpr, hE, bitLen_valOfInt, bitLen_valOfNat, Int.natAbs_neg]; omega
  · set X := (2 * M + 1) ^ 2 * (b + 10)
    have h80 : 80 * (2 * M + 1) ^ 2 * (b + 10) = 80 * X := by dsimp only [X]; ring
    have h120 : 120 * (2 * M + 1) ^ 2 * (b + 10) = 120 * X := by dsimp only [X]; ring
    omega

/-! ### `progCombineGmap`: 4-scale linear combination `(12 F₀ - F₁ - F₂ - F₃) / 16` -/

/-- Combine four common-exponent matrices into `combineGmapD F0 F1 F2 F3`.
Scratch block: `[base, base + 15)`. -/
def progCombineGmap (f0Reg f1Reg f2Reg f3Reg dst base : ℕ) : DetProg :=
  let rM := base
  let sub := base + 1 -- progBuildMat uses [base+1, base+15), cell uses [base+5, base+15)
  let rI := sub
  let rJ := sub + 1
  let rOut := sub + 4
  let rE0 := sub + 5
  let rE1 := sub + 6
  let rE2 := sub + 7
  let rE3 := sub + 8
  let rRe := sub + 9
  let rIm := sub + 10
  let cell : DetProg :=
    .assign rE0 (.get (.get (.var f0Reg) (.var rI)) (.var rJ)) ;;
    .assign rE1 (.get (.get (.var f1Reg) (.var rI)) (.var rJ)) ;;
    .assign rE2 (.get (.get (.var f2Reg) (.var rI)) (.var rJ)) ;;
    .assign rE3 (.get (.get (.var f3Reg) (.var rI)) (.var rJ)) ;;
    .assign rRe (.sub (.sub (.sub (.mul (.const 12) (.get (.var rE0) (.const 0)))
      (.get (.var rE1) (.const 0))) (.get (.var rE2) (.const 0)))
      (.get (.var rE3) (.const 0))) ;;
    .assign rIm (.sub (.sub (.sub (.mul (.const 12) (.get (.var rE0) (.const 1)))
      (.get (.var rE1) (.const 1))) (.get (.var rE2) (.const 1)))
      (.get (.var rE3) (.const 1))) ;;
    .assign rOut (eTriple (.var rRe) (.var rIm) (.add (.get (.var rE0) (.const 2)) (.const 4)))
  .assign rM (.len (.var f0Reg)) ;;
  progBuildMat rM dst sub cell

lemma progCombineGmap_mods (f0Reg f1Reg f2Reg f3Reg dst base : ℕ) :
    ∀ r ∈ (progCombineGmap f0Reg f1Reg f2Reg f3Reg dst base).mods, r = dst ∨ InBlock r base 15 := by
  intro r hr
  simp only [progCombineGmap, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | hb
  · exact Or.inr ⟨le_rfl, by omega⟩
  · rcases progBuildMat_mods base dst (base + 1) 14 _ (by omega) (fun s hs => by
        simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
      r hb with rfl | ⟨ha, hb'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩

def costCombineGmap (M bF : ℕ) : ℕ :=
  1 + 40 * (M + 1) ^ 2 * (bF + 10) +
    costBuildMat M (bF + 5) (400 * (M + 1) ^ 2 * (bF + 10) + 300 * (bF + 10))

theorem progCombineGmap_spec (f0Reg f1Reg f2Reg f3Reg dst base M bF : ℕ)
    (F0 F1 F2 F3 : DyadicMat M)
    (hb0 : F0.maxBitLen ≤ bF) (hb1 : F1.maxBitLen ≤ bF)
    (hb2 : F2.maxBitLen ≤ bF) (hb3 : F3.maxBitLen ≤ bF)
    (h0_out : OutBlock f0Reg base 15) (h1_out : OutBlock f1Reg base 15)
    (h2_out : OutBlock f2Reg base 15) (h3_out : OutBlock f3Reg base 15) :
    DetSpec (progCombineGmap f0Reg f1Reg f2Reg f3Reg dst base)
      (fun env => env f0Reg = valOfDyadicMat F0 ∧ env f1Reg = valOfDyadicMat F1 ∧
        env f2Reg = valOfDyadicMat F2 ∧ env f3Reg = valOfDyadicMat F3)
      (fun _ env' => env' dst = valOfDyadicMat (combineGmapD F0 F1 F2 F3))
      (fun _ => costCombineGmap M bF) := by
  unfold progCombineGmap costCombineGmap
  let rM := base; set sub := base + 1; set rI := sub; set rJ := sub + 1; set rOut := sub + 4
  set rE0 := sub + 5; set rE1 := sub + 6; set rE2 := sub + 7; set rE3 := sub + 8
  set rRe := sub + 9; set rIm := sub + 10
  let Inv : (ℕ → Val) → Prop := fun e =>
    e f0Reg = valOfDyadicMat F0 ∧ e f1Reg = valOfDyadicMat F1 ∧
    e f2Reg = valOfDyadicMat F2 ∧ e f3Reg = valOfDyadicMat F3 ∧ e rM = valOfNat M
  have hInv_out : ∀ e e', Inv e → (∀ r, ¬ InBlock r sub 14 → e' r = e r) → Inv e' := by
    intro e e' ⟨h0, h1, h2, h3, hM⟩ hfr
    exact ⟨by rw [hfr f0Reg (fun h => outBlock_ne_inBlock (outBlock_sub h0_out (by omega)) h rfl), h0],
      by rw [hfr f1Reg (fun h => outBlock_ne_inBlock (outBlock_sub h1_out (by omega)) h rfl), h1],
      by rw [hfr f2Reg (fun h => outBlock_ne_inBlock (outBlock_sub h2_out (by omega)) h rfl), h2],
      by rw [hfr f3Reg (fun h => outBlock_ne_inBlock (outBlock_sub h3_out (by omega)) h rfl), h3],
      by rw [hfr rM (fun ⟨ha, _⟩ => by omega), hM]⟩
  have hInv_set : ∀ e off, off < 14 → ∀ v, Inv e → Inv (envSet e (sub + off) v) := fun e off ho v hI =>
    hInv_out e _ hI fun r hr => envSet_ne _ (fun h => hr ⟨by omega, by omega⟩) v
  apply detSpec_step_assign (B₁ := 40 * (M + 1) ^ 2 * (bF + 10)) (Mid := Inv)
  · intro e ⟨h0, h1, h2, h3⟩
    obtain ⟨hv, _⟩ := evalExpr_len_valOfDyadicMat F0 e (.var f0Reg) h0
    exact ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock h0_out ⟨le_rfl, by omega⟩), h0],
      by rw [envSet_ne _ (outBlock_ne_inBlock h1_out ⟨le_rfl, by omega⟩), h1],
      by rw [envSet_ne _ (outBlock_ne_inBlock h2_out ⟨le_rfl, by omega⟩), h2],
      by rw [envSet_ne _ (outBlock_ne_inBlock h3_out ⟨le_rfl, by omega⟩), h3],
      by rw [envSet_self, hv]⟩, evalExpr_len_valOfDyadicMat_cost F0 bF hb0 e f0Reg h0⟩
  refine progBuildMat_spec rM dst sub 14 M (bF + 5)
    (400 * (M + 1) ^ 2 * (bF + 10) + 300 * (bF + 10)) _ Inv (combineGmapD F0 F1 F2 F3)
    (by omega) (Or.inl (by omega)) hInv_out (fun _ h => h.2.2.2.2)
    (fun r hr => by
      simp only [Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
    (fun i j hi hj => ?_)
    (fun i j => le_trans (DyadicMat.coordBitLen_le_maxBitLen _ i j)
      (combineGmapD_maxBitLen_le F0 F1 F2 F3 bF hb0 hb1 hb2 hb3))
  set d0 := F0 ⟨i, hi⟩ ⟨j, hj⟩; set d1 := F1 ⟨i, hi⟩ ⟨j, hj⟩
  set d2 := F2 ⟨i, hi⟩ ⟨j, hj⟩; set d3 := F3 ⟨i, hi⟩ ⟨j, hj⟩
  have c0 : d0.coordBitLen ≤ bF := le_trans (DyadicMat.coordBitLen_le_maxBitLen F0 _ _) hb0
  have c1 : d1.coordBitLen ≤ bF := le_trans (DyadicMat.coordBitLen_le_maxBitLen F1 _ _) hb1
  have c2 : d2.coordBitLen ≤ bF := le_trans (DyadicMat.coordBitLen_le_maxBitLen F2 _ _) hb2
  have c3 : d3.coordBitLen ≤ bF := le_trans (DyadicMat.coordBitLen_le_maxBitLen F3 _ _) hb3
  have bl0 : (valOfDyadicC d0).bitLen ≤ 3 * bF + 7 := le_trans (bitLen_valOfDyadicC_le d0) (by omega)
  have bl1 : (valOfDyadicC d1).bitLen ≤ 3 * bF + 7 := le_trans (bitLen_valOfDyadicC_le d1) (by omega)
  have bl2 : (valOfDyadicC d2).bitLen ≤ 3 * bF + 7 := le_trans (bitLen_valOfDyadicC_le d2) (by omega)
  have bl3 : (valOfDyadicC d3).bitLen ≤ 3 * bF + 7 := le_trans (bitLen_valOfDyadicC_le d3) (by omega)
  have h12s : (12 : ℤ).natAbs.size = 4 := by decide
  have h4s : (4 : ℤ).natAbs.size = 3 := by decide
  have hlin_sz : ∀ (z0 z1 z2 z3 : ℤ),
      z0.natAbs.size + 1 ≤ bF → z1.natAbs.size + 1 ≤ bF →
      z2.natAbs.size + 1 ≤ bF → z3.natAbs.size + 1 ≤ bF →
      (12 * z0).natAbs.size ≤ bF + 4 ∧ (12 * z0 - z1).natAbs.size ≤ bF + 4 ∧
      (12 * z0 - z1 - z2).natAbs.size ≤ bF + 4 ∧ (12 * z0 - z1 - z2 - z3).natAbs.size ≤ bF + 4 := by
    intro z0 z1 z2 z3 s0 s1 s2 s3
    have k0 : z0.natAbs < 2 ^ bF := lt_of_lt_of_le (nat_lt_two_pow_size _)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have k1 : z1.natAbs < 2 ^ bF := lt_of_lt_of_le (nat_lt_two_pow_size _)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have k2 : z2.natAbs < 2 ^ bF := lt_of_lt_of_le (nat_lt_two_pow_size _)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have k3 : z3.natAbs < 2 ^ bF := lt_of_lt_of_le (nat_lt_two_pow_size _)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h16 : 2 ^ (bF + 4) = 16 * 2 ^ bF := by rw [pow_add]; ring
    have t0 : (12 * z0).natAbs = 12 * z0.natAbs := by rw [Int.natAbs_mul]; rfl
    have t1 := Int.natAbs_sub_le (12 * z0) z1
    have t2 := Int.natAbs_sub_le (12 * z0 - z1) z2
    have t3 := Int.natAbs_sub_le (12 * z0 - z1 - z2) z3
    exact ⟨Nat.size_le.mpr (by omega), Nat.size_le.mpr (by omega),
      Nat.size_le.mpr (by omega), Nat.size_le.mpr (by omega)⟩
  apply detSpec_weaken_const
  · apply detSpec_step_assign (B₁ := 80 * (M + 1) ^ 2 * (bF + 10))
      (Mid := fun e => Inv e ∧ e rI = valOfNat i ∧ e rJ = valOfNat j ∧ e rE0 = valOfDyadicC d0)
    · intro e ⟨hI, hEi, hEj⟩
      obtain ⟨hv, hc⟩ := evalExpr_get2_valOfDyadicMat F0 bF hb0 e f0Reg rI rJ hi hj hI.1 hEi hEj
      exact ⟨⟨hInv_set e 5 (by omega) _ hI,
        by rw [envSet_ne _ (by omega : rI ≠ rE0), hEi],
        by rw [envSet_ne _ (by omega : rJ ≠ rE0), hEj], by rw [envSet_self, hv]⟩, hc⟩
    apply detSpec_step_assign (B₁ := 80 * (M + 1) ^ 2 * (bF + 10))
      (Mid := fun e => Inv e ∧ e rI = valOfNat i ∧ e rJ = valOfNat j ∧
        e rE0 = valOfDyadicC d0 ∧ e rE1 = valOfDyadicC d1)
    · intro e ⟨hI, hEi, hEj, hE0⟩
      obtain ⟨hv, hc⟩ := evalExpr_get2_valOfDyadicMat F1 bF hb1 e f1Reg rI rJ hi hj hI.2.1 hEi hEj
      exact ⟨⟨hInv_set e 6 (by omega) _ hI,
        by rw [envSet_ne _ (by omega : rI ≠ rE1), hEi],
        by rw [envSet_ne _ (by omega : rJ ≠ rE1), hEj],
        by rw [envSet_ne _ (by omega : rE0 ≠ rE1), hE0], by rw [envSet_self, hv]⟩, hc⟩
    apply detSpec_step_assign (B₁ := 80 * (M + 1) ^ 2 * (bF + 10))
      (Mid := fun e => Inv e ∧ e rI = valOfNat i ∧ e rJ = valOfNat j ∧
        e rE0 = valOfDyadicC d0 ∧ e rE1 = valOfDyadicC d1 ∧ e rE2 = valOfDyadicC d2)
    · intro e ⟨hI, hEi, hEj, hE0, hE1⟩
      obtain ⟨hv, hc⟩ := evalExpr_get2_valOfDyadicMat F2 bF hb2 e f2Reg rI rJ hi hj hI.2.2.1 hEi hEj
      exact ⟨⟨hInv_set e 7 (by omega) _ hI,
        by rw [envSet_ne _ (by omega : rI ≠ rE2), hEi],
        by rw [envSet_ne _ (by omega : rJ ≠ rE2), hEj],
        by rw [envSet_ne _ (by omega : rE0 ≠ rE2), hE0],
        by rw [envSet_ne _ (by omega : rE1 ≠ rE2), hE1], by rw [envSet_self, hv]⟩, hc⟩
    apply detSpec_step_assign (B₁ := 80 * (M + 1) ^ 2 * (bF + 10))
      (Mid := fun e => e rE0 = valOfDyadicC d0 ∧ e rE1 = valOfDyadicC d1 ∧
        e rE2 = valOfDyadicC d2 ∧ e rE3 = valOfDyadicC d3)
    · intro e ⟨hI, hEi, hEj, hE0, hE1, hE2⟩
      obtain ⟨hv, hc⟩ := evalExpr_get2_valOfDyadicMat F3 bF hb3 e f3Reg rI rJ hi hj hI.2.2.2.1 hEi hEj
      exact ⟨⟨by rw [envSet_ne _ (by omega : rE0 ≠ rE3), hE0],
        by rw [envSet_ne _ (by omega : rE1 ≠ rE3), hE1],
        by rw [envSet_ne _ (by omega : rE2 ≠ rE3), hE2], by rw [envSet_self, hv]⟩, hc⟩
    apply detSpec_step_assign (B₁ := 80 * (bF + 10))
      (Mid := fun e => e rE0 = valOfDyadicC d0 ∧ e rE1 = valOfDyadicC d1 ∧
        e rE2 = valOfDyadicC d2 ∧ e rE3 = valOfDyadicC d3 ∧
        e rRe = valOfInt (12 * d0.re - d1.re - d2.re - d3.re))
    · intro e ⟨hE0, hE1, hE2, hE3⟩
      obtain ⟨g0v, g0c⟩ := evalExpr_get_valOfDyadicC_0 e (.var rE0) d0 hE0
      obtain ⟨g1v, g1c⟩ := evalExpr_get_valOfDyadicC_0 e (.var rE1) d1 hE1
      obtain ⟨g2v, g2c⟩ := evalExpr_get_valOfDyadicC_0 e (.var rE2) d2 hE2
      obtain ⟨g3v, g3c⟩ := evalExpr_get_valOfDyadicC_0 e (.var rE3) d3 hE3
      obtain ⟨mv, mc⟩ := evalExpr_mul_int e (.const 12) _ 12 d0.re rfl g0v
      obtain ⟨s1v, s1c⟩ := evalExpr_sub_int e _ _ _ _ mv g1v
      obtain ⟨s2v, s2c⟩ := evalExpr_sub_int e _ _ _ _ s1v g2v
      obtain ⟨s3v, s3c⟩ := evalExpr_sub_int e _ _ _ _ s2v g3v
      refine ⟨⟨by rw [envSet_ne _ (by omega : rE0 ≠ rRe), hE0],
        by rw [envSet_ne _ (by omega : rE1 ≠ rRe), hE1],
        by rw [envSet_ne _ (by omega : rE2 ≠ rRe), hE2],
        by rw [envSet_ne _ (by omega : rE3 ≠ rRe), hE3], by rw [envSet_self, s3v]⟩, ?_⟩
      have r0 := le_trans (dyadicC_re_size_le d0) c0
      have r1 := le_trans (dyadicC_re_size_le d1) c1
      have r2 := le_trans (dyadicC_re_size_le d2) c2
      have r3 := le_trans (dyadicC_re_size_le d3) c3
      obtain ⟨z0, z1, z2, _⟩ := hlin_sz d0.re d1.re d2.re d3.re r0 r1 r2 r3
      rw [s3c, s2c, s1c, mc, g0c, g1c, g2c, g3c]
      simp only [evalExpr, hE0, hE1, hE2, hE3, bitLen_valOfInt, h12s]; omega
    apply detSpec_step_assign (B₁ := 80 * (bF + 10))
      (Mid := fun e => e rE0 = valOfDyadicC d0 ∧
        e rRe = valOfInt (12 * d0.re - d1.re - d2.re - d3.re) ∧
        e rIm = valOfInt (12 * d0.im - d1.im - d2.im - d3.im))
    · intro e ⟨hE0, hE1, hE2, hE3, hRe⟩
      obtain ⟨g0v, g0c⟩ := evalExpr_get_valOfDyadicC_1 e (.var rE0) d0 hE0
      obtain ⟨g1v, g1c⟩ := evalExpr_get_valOfDyadicC_1 e (.var rE1) d1 hE1
      obtain ⟨g2v, g2c⟩ := evalExpr_get_valOfDyadicC_1 e (.var rE2) d2 hE2
      obtain ⟨g3v, g3c⟩ := evalExpr_get_valOfDyadicC_1 e (.var rE3) d3 hE3
      obtain ⟨mv, mc⟩ := evalExpr_mul_int e (.const 12) _ 12 d0.im rfl g0v
      obtain ⟨s1v, s1c⟩ := evalExpr_sub_int e _ _ _ _ mv g1v
      obtain ⟨s2v, s2c⟩ := evalExpr_sub_int e _ _ _ _ s1v g2v
      obtain ⟨s3v, s3c⟩ := evalExpr_sub_int e _ _ _ _ s2v g3v
      refine ⟨⟨by rw [envSet_ne _ (by omega : rE0 ≠ rIm), hE0],
        by rw [envSet_ne _ (by omega : rRe ≠ rIm), hRe], by rw [envSet_self, s3v]⟩, ?_⟩
      have r0 := le_trans (dyadicC_im_size_le d0) c0
      have r1 := le_trans (dyadicC_im_size_le d1) c1
      have r2 := le_trans (dyadicC_im_size_le d2) c2
      have r3 := le_trans (dyadicC_im_size_le d3) c3
      obtain ⟨z0, z1, z2, _⟩ := hlin_sz d0.im d1.im d2.im d3.im r0 r1 r2 r3
      rw [s3c, s2c, s1c, mc, g0c, g1c, g2c, g3c]
      simp only [evalExpr, hE0, hE1, hE2, hE3, bitLen_valOfInt, h12s]; omega
    refine detSpec_last_assign (B := 40 * (bF + 10)) ?_
    intro e ⟨hE0, hRe, hIm⟩
    obtain ⟨g2v, g2c⟩ := evalExpr_get_valOfDyadicC_2 e (.var rE0) d0 hE0
    obtain ⟨hav, hac⟩ := evalExpr_add_nat e _ (.const 4) d0.e 4 g2v rfl
    obtain ⟨hv, hc⟩ := evalExpr_eTriple e (.var rRe) (.var rIm) _ _ _ _ hRe hIm hav
    refine ⟨by rw [envSet_self, hv]; rfl, ?_⟩
    have r0 := le_trans (dyadicC_re_size_le d0) c0
    have r1 := le_trans (dyadicC_re_size_le d1) c1
    have r2 := le_trans (dyadicC_re_size_le d2) c2
    have r3 := le_trans (dyadicC_re_size_le d3) c3
    have i0 := le_trans (dyadicC_im_size_le d0) c0
    have i1 := le_trans (dyadicC_im_size_le d1) c1
    have i2 := le_trans (dyadicC_im_size_le d2) c2
    have i3 := le_trans (dyadicC_im_size_le d3) c3
    have zr := (hlin_sz d0.re d1.re d2.re d3.re r0 r1 r2 r3).2.2.2
    have zi := (hlin_sz d0.im d1.im d2.im d3.im i0 i1 i2 i3).2.2.2
    have hes : d0.e.size + 1 ≤ bF := le_trans (dyadicC_e_size_le d0) c0
    have he4s : (d0.e + 4).size ≤ bF + 4 := le_trans (nat_size_le_self _)
      (by have := le_trans (dyadicC_e_le d0) c0; omega)
    have h4sn : (4 : ℕ).size = 3 := by decide
    rw [hc, hac, g2c]
    simp only [evalExpr, hE0, hRe, hIm, bitLen_valOfInt, bitLen_valOfNat, h4s, h4sn]; omega
  · set X := (M + 1) ^ 2 * (bF + 10)
    have h80 : 80 * (M + 1) ^ 2 * (bF + 10) = 80 * X := by dsimp only [X]; ring
    have h400 : 400 * (M + 1) ^ 2 * (bF + 10) = 400 * X := by dsimp only [X]; ring
    omega

/-! ### `progFmapD`: ordered product `𝓕(B)` -/
def progFmapD (hcReg bReg eReg dst base : ℕ) : DetProg :=
  let rM := base
  let r2M := base + 1
  let rS := base + 2
  let rT := base + 3
  let rY := base + 4
  let rPp := base + 5
  let rP := base + 6
  let rPNew := base + 7
  let subBase := base + 8 -- width 47: [base + 8, base + 55)
  .assign rM (.len (.var bReg)) ;;
  .assign r2M (.mul (.const 2) (.var rM)) ;;
  .assign rS (.shiftL (.const 1) (.var hcReg)) ;;
  progOneD r2M rP subBase ;;
  progFor rT rS (
    progHdCpartD hcReg rT bReg eReg rY subBase ;;
    progPpMatD rY eReg rPp subBase ;;
    progMatMulD rPp rP rPNew subBase ;;
    .assign rP (.var rPNew)
  ) ;;
  progNegIBlk01 rP rM dst subBase

lemma progFmapD_mods (hcReg bReg eReg dst base : ℕ) :
    ∀ r ∈ (progFmapD hcReg bReg eReg dst base).mods, r = dst ∨ InBlock r base 55 := by
  have h1 := progOneD_mods (base + 1) (base + 6) (base + 8)
  have h2 := progHdCpartD_mods hcReg (base + 3) bReg eReg (base + 4) (base + 8)
  have h3 := progPpMatD_mods (base + 4) eReg (base + 5) (base + 8)
  have h4 := progMatMulD_mods (base + 5) (base + 6) (base + 7) (base + 8)
  have h5 := progNegIBlk01_mods (base + 6) base dst (base + 8)
  intro r hr
  revert r hr
  simp only [progFmapD, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    or_imp, forall_and, forall_eq]
  repeat' (apply And.intro)
  all_goals try exact Or.inl trivial
  all_goals try exact Or.inl rfl
  all_goals try exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases h1 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases h2 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases h3 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases h4 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases h5 r h with rfl | ⟨ha, hb⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨by omega, by omega⟩]

private lemma costBuildMat_mono {N b₁ b₂ Bc₁ Bc₂ : ℕ} (hb : b₁ ≤ b₂) (hBc : Bc₁ ≤ Bc₂) :
    costBuildMat N b₁ Bc₁ ≤ costBuildMat N b₂ Bc₂ := by
  unfold costBuildMat
  have h1 : 2 * (N + 1) ^ 2 * Bc₁ ≤ 2 * (N + 1) ^ 2 * Bc₂ := Nat.mul_le_mul_left _ hBc
  have h2 : 300 * (N + 1) ^ 3 * (b₁ + 10) ≤ 300 * (N + 1) ^ 3 * (b₂ + 10) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private lemma costPpMatD_mono {K b₁ b₂ E : ℕ} (hb : b₁ ≤ b₂) :
    costPpMatD K b₁ E ≤ costPpMatD K b₂ E := by
  unfold costPpMatD; dsimp only
  have h0 : 40 * (K + 1) ^ 2 * (b₁ + 10) ≤ 40 * (K + 1) ^ 2 * (b₂ + 10) :=
    Nat.mul_le_mul_left _ (by omega)
  have h1 : costMatMulD K b₁ ≤ costMatMulD K b₂ := costMatMulD_mono hb
  have h2 : costBuildMat K (max b₁ E + 3)
      (120 * (K + 1) ^ 2 * (b₁ + 10) + 80 * (K + b₁ + E + 10)) ≤
      costBuildMat K (max b₂ E + 3)
      (120 * (K + 1) ^ 2 * (b₂ + 10) + 80 * (K + b₂ + E + 10)) :=
    costBuildMat_mono (by omega) (by
      have := Nat.mul_le_mul_left (120 * (K + 1) ^ 2) (by omega : b₁ + 10 ≤ b₂ + 10); omega)
  set c₁ := K.size + 4 * b₁ + 2
  set c₂ := K.size + 4 * b₂ + 2
  have hc : c₁ ≤ c₂ := by dsimp only [c₁, c₂]; omega
  have h3 : costBuildMat K (max c₁ (2 * E + 1) + 3)
      (120 * (K + 1) ^ 2 * (c₁ + 10) + 80 * (K + c₁ + 2 * E + 10)) ≤
      costBuildMat K (max c₂ (2 * E + 1) + 3)
      (120 * (K + 1) ^ 2 * (c₂ + 10) + 80 * (K + c₂ + 2 * E + 10)) :=
    costBuildMat_mono (by omega) (by
      have := Nat.mul_le_mul_left (120 * (K + 1) ^ 2) (by omega : c₁ + 10 ≤ c₂ + 10); omega)
  have h4 : costMatMulD K (max (max b₁ E + 3) (max c₁ (2 * E + 1) + 3)) ≤
      costMatMulD K (max (max b₂ E + 3) (max c₂ (2 * E + 1) + 3)) :=
    costMatMulD_mono (by omega)
  omega

private lemma costNegIBlk01_mono {M b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    costNegIBlk01 M b₁ ≤ costNegIBlk01 M b₂ := by
  unfold costNegIBlk01
  exact costBuildMat_mono hb (by
    have := Nat.mul_le_mul_left (120 * (2 * M + 1) ^ 2) (by omega : b₁ + 10 ≤ b₂ + 10); omega)

/-- Polynomial bit-cost upper bound for `progFmapD`. -/
def costFmapD (M hc b E bP : ℕ) : ℕ :=
  let bY := max b (E + 1)
  let bPp := 3 * (2 * M).size + 10 * bY + 6 * E + 22
  let bodyB := 1 + costHdCpartD M hc b E +
    (1 + costPpMatD (2 * M) bY E +
      (1 + costMatMulD (2 * M) (max bPp bP) + 40 * (2 * M + 1) ^ 2 * (bP + 10)))
  let loopB := 1 + (1 + 2 + (2 ^ hc * ((5 * (hc + 1) + 17) +
    (1 + bodyB + (2 * (hc + 1) + 10))) + (5 * (hc + 1) + 17)))
  1 + 40 * (M + 1) ^ 2 * (b + 10) +
    (1 + (6 * M + 20) + (1 + (2 * hc + 20) +
      (1 + costOneD (2 * M) + (1 + loopB + costNegIBlk01 M bP))))

private lemma costFmapD_mono {M hc b₁ b₂ E bP : ℕ} (hb : b₁ ≤ b₂) :
    costFmapD M hc b₁ E bP ≤ costFmapD M hc b₂ E bP := by
  unfold costFmapD; dsimp only
  have h0 : 40 * (M + 1) ^ 2 * (b₁ + 10) ≤ 40 * (M + 1) ^ 2 * (b₂ + 10) :=
    Nat.mul_le_mul_left _ (by omega)
  have hHd : costHdCpartD M hc b₁ E ≤ costHdCpartD M hc b₂ E := by
    unfold costHdCpartD; dsimp only
    have hA : 40 * (M + 1) ^ 2 * (b₁ + 10) ≤ 40 * (M + 1) ^ 2 * (b₂ + 10) := h0
    have hB : 200 * (M + 1) ^ 2 * (b₁ + 10) ≤ 200 * (M + 1) ^ 2 * (b₂ + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    have hC : 500 * (M + hc + b₁ + E + 20) ^ 2 ≤ 500 * (M + hc + b₂ + E + 20) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have hBM := costBuildMat_mono (N := 2 * M) (by omega : max b₁ (E + 1) ≤ max b₂ (E + 1))
      (by omega : 200 * (M + 1) ^ 2 * (b₁ + 10) + 500 * (M + hc + b₁ + E + 20) ^ 2 ≤
        200 * (M + 1) ^ 2 * (b₂ + 10) + 500 * (M + hc + b₂ + E + 20) ^ 2)
    omega
  have hPp : costPpMatD (2 * M) (max b₁ (E + 1)) E ≤ costPpMatD (2 * M) (max b₂ (E + 1)) E :=
    costPpMatD_mono (by omega)
  have hMul : costMatMulD (2 * M) (max (3 * (2 * M).size + 10 * max b₁ (E + 1) + 6 * E + 22) bP) ≤
      costMatMulD (2 * M) (max (3 * (2 * M).size + 10 * max b₂ (E + 1) + 6 * E + 22) bP) :=
    costMatMulD_mono (by omega)
  have hLoop : 2 ^ hc * ((5 * (hc + 1) + 17) +
      (1 + (1 + costHdCpartD M hc b₁ E + (1 + costPpMatD (2 * M) (max b₁ (E + 1)) E +
        (1 + costMatMulD (2 * M) (max (3 * (2 * M).size + 10 * max b₁ (E + 1) + 6 * E + 22) bP) +
          40 * (2 * M + 1) ^ 2 * (bP + 10)))) + (2 * (hc + 1) + 10))) ≤
      2 ^ hc * ((5 * (hc + 1) + 17) +
      (1 + (1 + costHdCpartD M hc b₂ E + (1 + costPpMatD (2 * M) (max b₂ (E + 1)) E +
        (1 + costMatMulD (2 * M) (max (3 * (2 * M).size + 10 * max b₂ (E + 1) + 6 * E + 22) bP) +
          40 * (2 * M + 1) ^ 2 * (bP + 10)))) + (2 * (hc + 1) + 10))) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem progFmapD_spec (hcReg bReg eReg dst base M hc E bP : ℕ) (B : DyadicMat M)
    (hP_bd : ∀ t ≤ 2 ^ hc, (oProdPartialD hc B E t).maxBitLen ≤ bP)
    (hhc_out : OutBlock hcReg base 55) (hb_out : OutBlock bReg base 55)
    (he_out : OutBlock eReg base 55) :
    DetSpec (progFmapD hcReg bReg eReg dst base)
      (fun env => env hcReg = valOfNat hc ∧ env bReg = valOfDyadicMat B ∧ env eReg = valOfNat E)
      (fun _ env' => env' dst = valOfDyadicMat (fmapD hc B E))
      (fun _ => costFmapD M hc B.maxBitLen E bP) := by
  unfold progFmapD costFmapD
  let rM := base; set r2M := base + 1; set rS := base + 2; set rT := base + 3
  set rY := base + 4; set rPp := base + 5; set rP := base + 6; set rPNew := base + 7
  set subBase := base + 8
  set b := B.maxBitLen
  set bY := max b (E + 1)
  set bPp := 3 * (2 * M).size + 10 * bY + 6 * E + 22
  set bodyB := 1 + costHdCpartD M hc b E +
    (1 + costPpMatD (2 * M) bY E +
      (1 + costMatMulD (2 * M) (max bPp bP) + 40 * (2 * M + 1) ^ 2 * (bP + 10)))
  have hMs : M.size ≤ M := nat_size_le_self M
  have hhcs : hc.size ≤ hc := nat_size_le_self hc
  have h2hcs : (2 ^ hc).size = hc + 1 := nat_size_two_pow hc
  -- Step 1..3: init rM, r2M, rS
  apply detSpec_step_assign (B₁ := 40 * (M + 1) ^ 2 * (b + 10))
    (Mid := fun e => e hcReg = valOfNat hc ∧ e bReg = valOfDyadicMat B ∧ e eReg = valOfNat E ∧
      e rM = valOfNat M)
  · intro e ⟨h1, h2, h3⟩
    obtain ⟨hv, _⟩ := evalExpr_len_valOfDyadicMat B e (.var bReg) h2
    exact ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hhc_out ⟨le_rfl, by omega⟩), h1],
      by rw [envSet_ne _ (outBlock_ne_inBlock hb_out ⟨le_rfl, by omega⟩), h2],
      by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨le_rfl, by omega⟩), h3],
      by rw [envSet_self, hv]⟩, evalExpr_len_valOfDyadicMat_cost B b le_rfl e bReg h2⟩
  apply detSpec_step_assign (B₁ := 6 * M + 20)
    (Mid := fun e => e hcReg = valOfNat hc ∧ e bReg = valOfDyadicMat B ∧ e eReg = valOfNat E ∧
      e rM = valOfNat M ∧ e r2M = valOfNat (2 * M))
  · intro e ⟨h1, h2, h3, h4⟩
    obtain ⟨hv, hc_c⟩ := evalExpr_mul_nat e (.const 2) (.var rM) 2 M rfl h4
    refine ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩), h1],
      by rw [envSet_ne _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩), h2],
      by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩), h3],
      by rw [envSet_ne _ (by omega : rM ≠ r2M), h4], by rw [envSet_self, hv]⟩, ?_⟩
    have h2s : (2 : ℤ).natAbs.size = 2 := by decide
    rw [hc_c]; simp only [evalExpr, h4, bitLen_valOfNat, nat_size_two, h2s]; omega
  apply detSpec_step_assign (B₁ := 2 * hc + 20)
    (Mid := fun e => e hcReg = valOfNat hc ∧ e bReg = valOfDyadicMat B ∧ e eReg = valOfNat E ∧
      e rM = valOfNat M ∧ e r2M = valOfNat (2 * M) ∧ e rS = valOfNat (2 ^ hc))
  · intro e ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨hv, hc_c⟩ := evalExpr_shiftL_int e (.const 1) (.var hcReg) 1 hc rfl h1
    refine ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩), h1],
      by rw [envSet_ne _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩), h2],
      by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩), h3],
      by rw [envSet_ne _ (by omega : rM ≠ rS), h4],
      by rw [envSet_ne _ (by omega : r2M ≠ rS), h5],
      by rw [envSet_self, hv]; simp [valOfInt, valOfNat]⟩, ?_⟩
    rw [hc_c]; simp only [evalExpr, h1, Val.bitLen_int, bitLen_valOfInt, bitLen_valOfNat,
      Int.natAbs_one, nat_size_one]; omega
  -- Step 4: progOneD r2M rP subBase
  let InvL : ℕ → (ℕ → Val) → Prop := fun t e =>
    t ≤ 2 ^ hc ∧ e hcReg = valOfNat hc ∧ e bReg = valOfDyadicMat B ∧ e eReg = valOfNat E ∧
    e rM = valOfNat M ∧ e r2M = valOfNat (2 * M) ∧ e rS = valOfNat (2 ^ hc) ∧
    e rP = valOfDyadicMat (oProdPartialD hc B E t)
  apply detSpec_step (detSpec_weaken (progOneD_spec r2M rP subBase (2 * M) (Or.inl (by omega)))
      (fun _ h => h.2.2.2.2.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
    (Mid := fun e => InvL 0 e ∧ e rS = valOfNat (2 ^ hc))
    (fun e e' ⟨h1, h2, h3, h4, h5, h6⟩ hp hfr => by
      have hno : ∀ r, r ≠ rP → OutBlock r subBase 6 → r ∉ (progOneD r2M rP subBase).mods := by
        intro r hr1 hr2 hm
        rcases progOneD_mods r2M rP subBase r hm with rfl | h
        · exact hr1 rfl
        · exact outBlock_ne_inBlock hr2 h rfl
      refine ⟨⟨Nat.zero_le _,
        by rw [hfr hcReg (hno _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩) (outBlock_sub hhc_out (by omega))), h1],
        by rw [hfr bReg (hno _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩) (outBlock_sub hb_out (by omega))), h2],
        by rw [hfr eReg (hno _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩) (outBlock_sub he_out (by omega))), h3],
        by rw [hfr rM (hno _ (by omega) (Or.inl (by omega))), h4],
        by rw [hfr r2M (hno _ (by omega) (Or.inl (by omega))), h5],
        by rw [hfr rS (hno _ (by omega) (Or.inl (by omega))), h6],
        hp⟩,
        by rw [hfr rS (hno _ (by omega) (Or.inl (by omega))), h6]⟩)
  -- Step 5: progFor rT rS body
  let body := progHdCpartD hcReg rT bReg eReg rY subBase ;;
    progPpMatD rY eReg rPp subBase ;;
    progMatMulD rPp rP rPNew subBase ;;
    .assign rP (.var rPNew)
  have hbody_mods : ∀ r ∈ body.mods,
      r = rY ∨ r = rPp ∨ r = rPNew ∨ r = rP ∨ InBlock r subBase 47 := by
    intro r hr
    simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
    rcases hr with h1 | h2 | h3 | rfl
    · rcases progHdCpartD_mods hcReg rT bReg eReg rY subBase r h1 with rfl | ⟨ha, hb⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    · rcases progPpMatD_mods rY eReg rPp subBase r h2 with rfl | ⟨ha, hb⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    · rcases progMatMulD_mods rPp rP rPNew subBase r h3 with rfl | ⟨ha, hb⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hnotinT : rT ∉ body.mods := fun hm => by
    rcases hbody_mods rT hm with h | h | h | h | ⟨ha, _⟩ <;> omega
  have hnotinS : rS ∉ body.mods := fun hm => by
    rcases hbody_mods rS hm with h | h | h | h | ⟨ha, _⟩ <;> omega
  have hFor := detSpec_for rT rS (2 ^ hc) body InvL bodyB (by omega) hnotinT hnotinS
    (fun t e v ⟨ht, h1, h2, h3, h4, h5, h6, h7⟩ =>
      ⟨ht,
       by rw [envSet_ne _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩), h1],
       by rw [envSet_ne _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩), h2],
       by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩), h3],
       by rw [envSet_ne _ (by omega : rM ≠ rT), h4],
       by rw [envSet_ne _ (by omega : r2M ≠ rT), h5],
       by rw [envSet_ne _ (by omega : rS ≠ rT), h6],
       by rw [envSet_ne _ (by omega : rP ≠ rT), h7]⟩)
    (fun t ht => by
      set Y := hdCpartD hc t B E
      set Pp := ppMatD Y E
      set Pt := oProdPartialD hc B E t
      set Pnext := oProdPartialD hc B E (t + 1)
      have hYb : Y.maxBitLen ≤ bY := hdCpartD_maxBitLen_le hc t B E
      have hPpb : Pp.maxBitLen ≤ bPp := by
        have h1 := ppMatD_maxBitLen_le Y E; dsimp only [Pp, bPp]; omega
      have hPtb : Pt.maxBitLen ≤ bP := hP_bd t (le_of_lt ht)
      have hPnb : Pnext.maxBitLen ≤ bP := hP_bd (t + 1) ht
      dsimp only [body, bodyB]
      -- Step 5a: progHdCpartD
      apply detSpec_step (detSpec_weaken (progHdCpartD_spec hcReg rT bReg eReg rY subBase M hc t E
          ht B (outBlock_sub hhc_out (by omega)) (Or.inl (by omega))
          (outBlock_sub hb_out (by omega)) (outBlock_sub he_out (by omega)))
          (fun _ ⟨⟨_, h1, h2, h3, _, _, _, _⟩, hT, _⟩ => ⟨h1, hT, h2, h3⟩)
          (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
        (Mid := fun e => e hcReg = valOfNat hc ∧ e bReg = valOfDyadicMat B ∧ e eReg = valOfNat E ∧
          e rM = valOfNat M ∧ e r2M = valOfNat (2 * M) ∧ e rS = valOfNat (2 ^ hc) ∧
          e rP = valOfDyadicMat Pt ∧ e rY = valOfDyadicMat Y)
        (fun e e' ⟨⟨_, h1, h2, h3, h4, h5, h6, h7⟩, _, _⟩ hp hfr => by
          have hno : ∀ r, r ≠ rY → OutBlock r subBase 20 →
              r ∉ (progHdCpartD hcReg rT bReg eReg rY subBase).mods := by
            intro r hr1 hr2 hm
            rcases progHdCpartD_mods hcReg rT bReg eReg rY subBase r hm with rfl | h
            · exact hr1 rfl
            · exact outBlock_ne_inBlock hr2 h rfl
          exact ⟨by rw [hfr hcReg (hno _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩) (outBlock_sub hhc_out (by omega))), h1],
            by rw [hfr bReg (hno _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩) (outBlock_sub hb_out (by omega))), h2],
            by rw [hfr eReg (hno _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩) (outBlock_sub he_out (by omega))), h3],
            by rw [hfr rM (hno _ (by omega) (Or.inl (by omega))), h4],
            by rw [hfr r2M (hno _ (by omega) (Or.inl (by omega))), h5],
            by rw [hfr rS (hno _ (by omega) (Or.inl (by omega))), h6],
            by rw [hfr rP (hno _ (by omega) (Or.inl (by omega))), h7], hp⟩)
      -- Step 5b: progPpMatD
      apply detSpec_step (detSpec_weaken (progPpMatD_spec rY eReg rPp subBase (2 * M) Y E
          (Or.inl (by omega)) (outBlock_sub he_out (by omega)))
          (fun _ h => ⟨h.2.2.2.2.2.2.2, h.2.2.1⟩)
          (fun _ _ _ hp _ => hp) (fun _ _ => costPpMatD_mono hYb))
        (Mid := fun e => e hcReg = valOfNat hc ∧ e bReg = valOfDyadicMat B ∧ e eReg = valOfNat E ∧
          e rM = valOfNat M ∧ e r2M = valOfNat (2 * M) ∧ e rS = valOfNat (2 ^ hc) ∧
          e rP = valOfDyadicMat Pt ∧ e rPp = valOfDyadicMat Pp)
        (fun e e' ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ hp hfr => by
          have hno : ∀ r, r ≠ rPp → OutBlock r subBase 47 →
              r ∉ (progPpMatD rY eReg rPp subBase).mods := by
            intro r hr1 hr2 hm
            rcases progPpMatD_mods rY eReg rPp subBase r hm with rfl | h
            · exact hr1 rfl
            · exact outBlock_ne_inBlock hr2 h rfl
          exact ⟨by rw [hfr hcReg (hno _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩) (outBlock_sub hhc_out (by omega))), h1],
            by rw [hfr bReg (hno _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩) (outBlock_sub hb_out (by omega))), h2],
            by rw [hfr eReg (hno _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩) (outBlock_sub he_out (by omega))), h3],
            by rw [hfr rM (hno _ (by omega) (Or.inl (by omega))), h4],
            by rw [hfr r2M (hno _ (by omega) (Or.inl (by omega))), h5],
            by rw [hfr rS (hno _ (by omega) (Or.inl (by omega))), h6],
            by rw [hfr rP (hno _ (by omega) (Or.inl (by omega))), h7], hp⟩)
      -- Step 5c: progMatMulD
      apply detSpec_step (detSpec_weaken (progMatMulD_spec rPp rP rPNew subBase (2 * M) Pp Pt
          (Or.inl (by omega)))
          (fun _ h => ⟨h.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1⟩)
          (fun _ _ _ hp _ => hp)
          (fun _ _ => costMatMulD_mono (max_le (le_trans hPpb (le_max_left _ _))
            (le_trans hPtb (le_max_right _ _)))))
        (Mid := fun e => e hcReg = valOfNat hc ∧ e bReg = valOfDyadicMat B ∧ e eReg = valOfNat E ∧
          e rM = valOfNat M ∧ e r2M = valOfNat (2 * M) ∧ e rS = valOfNat (2 ^ hc) ∧
          e rPNew = valOfDyadicMat Pnext)
        (fun e e' ⟨h1, h2, h3, h4, h5, h6, _, _⟩ hp hfr => by
          have hno : ∀ r, r ≠ rPNew → OutBlock r subBase 37 →
              r ∉ (progMatMulD rPp rP rPNew subBase).mods := by
            intro r hr1 hr2 hm
            rcases progMatMulD_mods rPp rP rPNew subBase r hm with rfl | h
            · exact hr1 rfl
            · exact outBlock_ne_inBlock hr2 h rfl
          exact ⟨by rw [hfr hcReg (hno _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩) (outBlock_sub hhc_out (by omega))), h1],
            by rw [hfr bReg (hno _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩) (outBlock_sub hb_out (by omega))), h2],
            by rw [hfr eReg (hno _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩) (outBlock_sub he_out (by omega))), h3],
            by rw [hfr rM (hno _ (by omega) (Or.inl (by omega))), h4],
            by rw [hfr r2M (hno _ (by omega) (Or.inl (by omega))), h5],
            by rw [hfr rS (hno _ (by omega) (Or.inl (by omega))), h6], hp⟩)
      -- Step 5d: .assign rP (.var rPNew)
      refine detSpec_last_assign (B := 40 * (2 * M + 1) ^ 2 * (bP + 10)) ?_
      intro e ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨⟨ht,
        by rw [envSet_ne _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩), h1],
        by rw [envSet_ne _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩), h2],
        by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩), h3],
        by rw [envSet_ne _ (by omega : rM ≠ rP), h4],
        by rw [envSet_ne _ (by omega : r2M ≠ rP), h5],
        by rw [envSet_ne _ (by omega : rS ≠ rP), h6],
        by rw [envSet_self]; simp only [evalExpr, h7]; rfl⟩, ?_⟩
      have hbl := bitLen_valOfDyadicMat_le_of_entries Pnext bP (fun r c =>
        le_trans (DyadicMat.coordBitLen_le_maxBitLen Pnext r c) hPnb)
      simp only [evalExpr, h7]
      set X := (2 * M + 1) ^ 2 * (bP + 10)
      have h20 : 20 * (2 * M + 1) ^ 2 * (bP + 10) = 20 * X := by dsimp only [X]; ring
      have h40 : 40 * (2 * M + 1) ^ 2 * (bP + 10) = 40 * X := by dsimp only [X]; ring
      omega)
  apply detSpec_step (detSpec_weaken hFor (fun _ h => h) (fun _ _ _ hp _ => hp)
      (fun _ _ => by rw [h2hcs]; dsimp only [bodyB, bPp]; omega))
    (Mid := fun e => e rP = valOfDyadicMat (oProdD hc B E) ∧ e rM = valOfNat M)
    (fun _ _ _ ⟨⟨_, _, _, _, hM, _, _, hP⟩, _, _⟩ _ => ⟨hP, hM⟩)
  -- Step 6: progNegIBlk01 rP rM dst subBase
  refine detSpec_weaken (progNegIBlk01_spec rP rM dst subBase M (oProdD hc B E)
      (Or.inl (by omega)) (Or.inl (by omega)))
    (fun _ h => h) (fun _ _ _ hp _ => hp)
    (fun _ _ => costNegIBlk01_mono (hP_bd (2 ^ hc) le_rfl))

/-- Compute `gmapD hc B E` into `dst`. Scratch block: `[base, base + 60)`. -/
def progGmapD (hcReg bReg eReg dst base : ℕ) : DetProg :=
  let rB0 := base
  let rF0 := base + 1
  let rF1 := base + 2
  let rF2 := base + 3
  let rF3 := base + 4
  let subBase := base + 5 -- width 55: [base + 5, base + 60)
  progScaleGaussD 1 0 bReg rB0 subBase ;;
  progFmapD hcReg rB0 eReg rF0 subBase ;;
  progScaleGaussD 2 0 bReg rB0 subBase ;;
  progFmapD hcReg rB0 eReg rF1 subBase ;;
  progScaleGaussD 1 1 bReg rB0 subBase ;;
  progFmapD hcReg rB0 eReg rF2 subBase ;;
  progScaleGaussD 1 (-1) bReg rB0 subBase ;;
  progFmapD hcReg rB0 eReg rF3 subBase ;;
  progCombineGmap rF0 rF1 rF2 rF3 dst subBase

lemma progGmapD_mods (hcReg bReg eReg dst base : ℕ) :
    ∀ r ∈ (progGmapD hcReg bReg eReg dst base).mods, r = dst ∨ InBlock r base 60 := by
  have hs1 := progScaleGaussD_mods 1 0 bReg base (base + 5)
  have hs2 := progScaleGaussD_mods 2 0 bReg base (base + 5)
  have hs3 := progScaleGaussD_mods 1 1 bReg base (base + 5)
  have hs4 := progScaleGaussD_mods 1 (-1) bReg base (base + 5)
  have hf0 := progFmapD_mods hcReg base eReg (base + 1) (base + 5)
  have hf1 := progFmapD_mods hcReg base eReg (base + 2) (base + 5)
  have hf2 := progFmapD_mods hcReg base eReg (base + 3) (base + 5)
  have hf3 := progFmapD_mods hcReg base eReg (base + 4) (base + 5)
  have hc := progCombineGmap_mods (base + 1) (base + 2) (base + 3) (base + 4) dst (base + 5)
  intro r hr
  revert r hr
  simp only [progGmapD, Stmt.mods, Finset.mem_union, or_imp, forall_and]
  repeat' (apply And.intro)
  · intro r h; rcases hs1 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases hf0 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases hs2 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases hf1 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases hs3 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases hf2 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases hs4 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases hf3 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases hc r h with rfl | ⟨ha, hb⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨by omega, by omega⟩]

/-- Polynomial bit-cost upper bound for `progGmapD`. -/
def costGmapD (M hc b E bP : ℕ) : ℕ :=
  let cs := costScaleGaussD M b
  let cf := costFmapD M hc (b + 3) E bP
  1 + cs + (1 + cf + (1 + cs + (1 + cf + (1 + cs + (1 + cf + (1 + cs + (1 + cf +
    costCombineGmap M bP)))))))

theorem progGmapD_spec (hcReg bReg eReg dst base M hc E bP : ℕ) (B : DyadicMat M)
    (hP_bd : ∀ reS imS : ℤ, reS.natAbs + imS.natAbs ≤ 2 →
      ∀ t ≤ 2 ^ hc, (oProdPartialD hc (scaleGaussD B reS imS) E t).maxBitLen ≤ bP)
    (hhc_out : OutBlock hcReg base 60) (hb_out : OutBlock bReg base 60)
    (he_out : OutBlock eReg base 60) :
    DetSpec (progGmapD hcReg bReg eReg dst base)
      (fun env => env hcReg = valOfNat hc ∧ env bReg = valOfDyadicMat B ∧ env eReg = valOfNat E)
      (fun _ env' => env' dst = valOfDyadicMat (gmapD hc B E))
      (fun _ => costGmapD M hc B.maxBitLen E bP) := by
  unfold progGmapD costGmapD
  let rB0 := base; set rF0 := base + 1; set rF1 := base + 2; set rF2 := base + 3
  set rF3 := base + 4; set subBase := base + 5
  set B0 := scaleGaussD B 1 0; set B1 := scaleGaussD B 2 0
  set B2 := scaleGaussD B 1 1; set B3 := scaleGaussD B 1 (-1)
  set F0 := fmapD hc B0 E; set F1 := fmapD hc B1 E
  set F2 := fmapD hc B2 E; set F3 := fmapD hc B3 E
  have hS_no : ∀ reS imS r, r ≠ rB0 → OutBlock r subBase 10 →
      r ∉ (progScaleGaussD reS imS bReg rB0 subBase).mods := by
    intro reS imS r hr1 hr2 hm
    rcases progScaleGaussD_mods reS imS bReg rB0 subBase r hm with rfl | h
    · exact hr1 rfl
    · exact outBlock_ne_inBlock hr2 h rfl
  have hF_no : ∀ dst' r, r ≠ dst' → OutBlock r subBase 55 →
      r ∉ (progFmapD hcReg rB0 eReg dst' subBase).mods := by
    intro dst' r hr1 hr2 hm
    rcases progFmapD_mods hcReg rB0 eReg dst' subBase r hm with rfl | h
    · exact hr1 rfl
    · exact outBlock_ne_inBlock hr2 h rfl
  -- Pair 0: (1, 0)
  apply detSpec_step (detSpec_weaken (progScaleGaussD_spec 1 0 (by decide) (by decide) bReg rB0
      subBase M B (outBlock_sub hb_out (by omega)))
      (fun _ h => h.2.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
    (Mid := fun e => e hcReg = valOfNat hc ∧ e bReg = valOfDyadicMat B ∧ e eReg = valOfNat E ∧
      e rB0 = valOfDyadicMat B0)
    (fun e e' ⟨h1, h2, h3⟩ hp hfr =>
      ⟨by rw [hfr hcReg (hS_no _ _ _ (outBlock_ne_inBlock hhc_out ⟨le_rfl, by omega⟩) (outBlock_sub hhc_out (by omega))), h1],
       by rw [hfr bReg (hS_no _ _ _ (outBlock_ne_inBlock hb_out ⟨le_rfl, by omega⟩) (outBlock_sub hb_out (by omega))), h2],
       by rw [hfr eReg (hS_no _ _ _ (outBlock_ne_inBlock he_out ⟨le_rfl, by omega⟩) (outBlock_sub he_out (by omega))), h3], hp⟩)
  apply detSpec_step (detSpec_weaken (progFmapD_spec hcReg rB0 eReg rF0 subBase M hc E bP B0
      (hP_bd 1 0 (by decide)) (outBlock_sub hhc_out (by omega)) (Or.inl (by omega))
      (outBlock_sub he_out (by omega)))
      (fun _ h => ⟨h.1, h.2.2.2, h.2.2.1⟩) (fun _ _ _ hp _ => hp)
      (fun _ _ => costFmapD_mono (scaleGaussD_maxBitLen_le B 1 0 (by decide) (by decide))))
    (Mid := fun e => e hcReg = valOfNat hc ∧ e bReg = valOfDyadicMat B ∧ e eReg = valOfNat E ∧
      e rF0 = valOfDyadicMat F0)
    (fun e e' ⟨h1, h2, h3, _⟩ hp hfr =>
      ⟨by rw [hfr hcReg (hF_no _ _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩) (outBlock_sub hhc_out (by omega))), h1],
       by rw [hfr bReg (hF_no _ _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩) (outBlock_sub hb_out (by omega))), h2],
       by rw [hfr eReg (hF_no _ _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩) (outBlock_sub he_out (by omega))), h3], hp⟩)
  -- Pair 1: (2, 0)
  apply detSpec_step (detSpec_weaken (progScaleGaussD_spec 2 0 (by decide) (by decide) bReg rB0
      subBase M B (outBlock_sub hb_out (by omega)))
      (fun _ h => h.2.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
    (Mid := fun e => e hcReg = valOfNat hc ∧ e bReg = valOfDyadicMat B ∧ e eReg = valOfNat E ∧
      e rF0 = valOfDyadicMat F0 ∧ e rB0 = valOfDyadicMat B1)
    (fun e e' ⟨h1, h2, h3, hF0⟩ hp hfr =>
      ⟨by rw [hfr hcReg (hS_no _ _ _ (outBlock_ne_inBlock hhc_out ⟨le_rfl, by omega⟩) (outBlock_sub hhc_out (by omega))), h1],
       by rw [hfr bReg (hS_no _ _ _ (outBlock_ne_inBlock hb_out ⟨le_rfl, by omega⟩) (outBlock_sub hb_out (by omega))), h2],
       by rw [hfr eReg (hS_no _ _ _ (outBlock_ne_inBlock he_out ⟨le_rfl, by omega⟩) (outBlock_sub he_out (by omega))), h3],
       by rw [hfr rF0 (hS_no _ _ _ (by omega) (Or.inl (by omega))), hF0], hp⟩)
  apply detSpec_step (detSpec_weaken (progFmapD_spec hcReg rB0 eReg rF1 subBase M hc E bP B1
      (hP_bd 2 0 (by decide)) (outBlock_sub hhc_out (by omega)) (Or.inl (by omega))
      (outBlock_sub he_out (by omega)))
      (fun _ h => ⟨h.1, h.2.2.2.2, h.2.2.1⟩) (fun _ _ _ hp _ => hp)
      (fun _ _ => costFmapD_mono (scaleGaussD_maxBitLen_le B 2 0 (by decide) (by decide))))
    (Mid := fun e => e hcReg = valOfNat hc ∧ e bReg = valOfDyadicMat B ∧ e eReg = valOfNat E ∧
      e rF0 = valOfDyadicMat F0 ∧ e rF1 = valOfDyadicMat F1)
    (fun e e' ⟨h1, h2, h3, hF0, _⟩ hp hfr =>
      ⟨by rw [hfr hcReg (hF_no _ _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩) (outBlock_sub hhc_out (by omega))), h1],
       by rw [hfr bReg (hF_no _ _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩) (outBlock_sub hb_out (by omega))), h2],
       by rw [hfr eReg (hF_no _ _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩) (outBlock_sub he_out (by omega))), h3],
       by rw [hfr rF0 (hF_no _ _ (by omega) (Or.inl (by omega))), hF0], hp⟩)
  -- Pair 2: (1, 1)
  apply detSpec_step (detSpec_weaken (progScaleGaussD_spec 1 1 (by decide) (by decide) bReg rB0
      subBase M B (outBlock_sub hb_out (by omega)))
      (fun _ h => h.2.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
    (Mid := fun e => e hcReg = valOfNat hc ∧ e bReg = valOfDyadicMat B ∧ e eReg = valOfNat E ∧
      e rF0 = valOfDyadicMat F0 ∧ e rF1 = valOfDyadicMat F1 ∧ e rB0 = valOfDyadicMat B2)
    (fun e e' ⟨h1, h2, h3, hF0, hF1⟩ hp hfr =>
      ⟨by rw [hfr hcReg (hS_no _ _ _ (outBlock_ne_inBlock hhc_out ⟨le_rfl, by omega⟩) (outBlock_sub hhc_out (by omega))), h1],
       by rw [hfr bReg (hS_no _ _ _ (outBlock_ne_inBlock hb_out ⟨le_rfl, by omega⟩) (outBlock_sub hb_out (by omega))), h2],
       by rw [hfr eReg (hS_no _ _ _ (outBlock_ne_inBlock he_out ⟨le_rfl, by omega⟩) (outBlock_sub he_out (by omega))), h3],
       by rw [hfr rF0 (hS_no _ _ _ (by omega) (Or.inl (by omega))), hF0],
       by rw [hfr rF1 (hS_no _ _ _ (by omega) (Or.inl (by omega))), hF1], hp⟩)
  apply detSpec_step (detSpec_weaken (progFmapD_spec hcReg rB0 eReg rF2 subBase M hc E bP B2
      (hP_bd 1 1 (by decide)) (outBlock_sub hhc_out (by omega)) (Or.inl (by omega))
      (outBlock_sub he_out (by omega)))
      (fun _ h => ⟨h.1, h.2.2.2.2.2, h.2.2.1⟩) (fun _ _ _ hp _ => hp)
      (fun _ _ => costFmapD_mono (scaleGaussD_maxBitLen_le B 1 1 (by decide) (by decide))))
    (Mid := fun e => e hcReg = valOfNat hc ∧ e bReg = valOfDyadicMat B ∧ e eReg = valOfNat E ∧
      e rF0 = valOfDyadicMat F0 ∧ e rF1 = valOfDyadicMat F1 ∧ e rF2 = valOfDyadicMat F2)
    (fun e e' ⟨h1, h2, h3, hF0, hF1, _⟩ hp hfr =>
      ⟨by rw [hfr hcReg (hF_no _ _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩) (outBlock_sub hhc_out (by omega))), h1],
       by rw [hfr bReg (hF_no _ _ (outBlock_ne_inBlock hb_out ⟨by omega, by omega⟩) (outBlock_sub hb_out (by omega))), h2],
       by rw [hfr eReg (hF_no _ _ (outBlock_ne_inBlock he_out ⟨by omega, by omega⟩) (outBlock_sub he_out (by omega))), h3],
       by rw [hfr rF0 (hF_no _ _ (by omega) (Or.inl (by omega))), hF0],
       by rw [hfr rF1 (hF_no _ _ (by omega) (Or.inl (by omega))), hF1], hp⟩)
  -- Pair 3: (1, -1)
  apply detSpec_step (detSpec_weaken (progScaleGaussD_spec 1 (-1) (by decide) (by decide) bReg rB0
      subBase M B (outBlock_sub hb_out (by omega)))
      (fun _ h => h.2.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
    (Mid := fun e => e hcReg = valOfNat hc ∧ e eReg = valOfNat E ∧
      e rF0 = valOfDyadicMat F0 ∧ e rF1 = valOfDyadicMat F1 ∧ e rF2 = valOfDyadicMat F2 ∧
      e rB0 = valOfDyadicMat B3)
    (fun e e' ⟨h1, _, h3, hF0, hF1, hF2⟩ hp hfr =>
      ⟨by rw [hfr hcReg (hS_no _ _ _ (outBlock_ne_inBlock hhc_out ⟨le_rfl, by omega⟩) (outBlock_sub hhc_out (by omega))), h1],
       by rw [hfr eReg (hS_no _ _ _ (outBlock_ne_inBlock he_out ⟨le_rfl, by omega⟩) (outBlock_sub he_out (by omega))), h3],
       by rw [hfr rF0 (hS_no _ _ _ (by omega) (Or.inl (by omega))), hF0],
       by rw [hfr rF1 (hS_no _ _ _ (by omega) (Or.inl (by omega))), hF1],
       by rw [hfr rF2 (hS_no _ _ _ (by omega) (Or.inl (by omega))), hF2], hp⟩)
  apply detSpec_step (detSpec_weaken (progFmapD_spec hcReg rB0 eReg rF3 subBase M hc E bP B3
      (hP_bd 1 (-1) (by decide)) (outBlock_sub hhc_out (by omega)) (Or.inl (by omega))
      (outBlock_sub he_out (by omega)))
      (fun _ h => ⟨h.1, h.2.2.2.2.2, h.2.1⟩) (fun _ _ _ hp _ => hp)
      (fun _ _ => costFmapD_mono (scaleGaussD_maxBitLen_le B 1 (-1) (by decide) (by decide))))
    (Mid := fun e => e rF0 = valOfDyadicMat F0 ∧ e rF1 = valOfDyadicMat F1 ∧
      e rF2 = valOfDyadicMat F2 ∧ e rF3 = valOfDyadicMat F3)
    (fun e e' ⟨_, _, hF0, hF1, hF2, _⟩ hp hfr =>
      ⟨by rw [hfr rF0 (hF_no _ _ (by omega) (Or.inl (by omega))), hF0],
       by rw [hfr rF1 (hF_no _ _ (by omega) (Or.inl (by omega))), hF1],
       by rw [hfr rF2 (hF_no _ _ (by omega) (Or.inl (by omega))), hF2], hp⟩)
  -- Final combine
  exact progCombineGmap_spec rF0 rF1 rF2 rF3 dst subBase M bP F0 F1 F2 F3
    (le_trans (negIBlk01D_maxBitLen_le _) (hP_bd 1 0 (by decide) (2 ^ hc) le_rfl))
    (le_trans (negIBlk01D_maxBitLen_le _) (hP_bd 2 0 (by decide) (2 ^ hc) le_rfl))
    (le_trans (negIBlk01D_maxBitLen_le _) (hP_bd 1 1 (by decide) (2 ^ hc) le_rfl))
    (le_trans (negIBlk01D_maxBitLen_le _) (hP_bd 1 (-1) (by decide) (2 ^ hc) le_rfl))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))

/-- Complete certified internal node evaluator `progEvalNode4Scale` computing `nodeBlkD` into `dst`.
Scratch block: `[base, base + 66)`. -/
def progEvalNode4Scale (cArrReg offReg rReg nReg hcReg jcReg vReg wReg eHReg dst base : ℕ) :
    DetProg :=
  let rSh := base
  let rE := base + 1
  let rB := base + 2
  let rG := base + 3
  let rVH := base + 4
  let rTmp := base + 5
  let subBase := base + 6 -- width 60: [base + 6, base + 66)
  .assign rSh (.add (.var jcReg) (.const 1)) ;;
  .assign rE (.add (.var eHReg) (.var rSh)) ;;
  progAsmScaledD cArrReg offReg rReg nReg rSh rB subBase ;;
  progGmapD hcReg rB rE rG subBase ;;
  progMatConjTransD vReg rVH subBase ;;
  progMatMulD rVH rG rTmp subBase ;;
  progMatMulD rTmp wReg dst subBase

lemma progEvalNode4Scale_mods (cArrReg offReg rReg nReg hcReg jcReg vReg wReg eHReg dst base : ℕ) :
    ∀ r ∈ (progEvalNode4Scale cArrReg offReg rReg nReg hcReg jcReg vReg wReg eHReg dst base).mods,
      r = dst ∨ InBlock r base 66 := by
  have h1 := progAsmScaledD_mods cArrReg offReg rReg nReg base (base + 2) (base + 6)
  have h2 := progGmapD_mods hcReg (base + 2) (base + 1) (base + 3) (base + 6)
  have h3 := progMatConjTransD_mods vReg (base + 4) (base + 6)
  have h4 := progMatMulD_mods (base + 4) (base + 3) (base + 5) (base + 6)
  have h5 := progMatMulD_mods (base + 5) wReg dst (base + 6)
  intro r hr
  revert r hr
  simp only [progEvalNode4Scale, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    or_imp, forall_and, forall_eq]
  repeat' (apply And.intro)
  all_goals try exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases h1 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases h2 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases h3 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases h4 r h with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases h5 r h with rfl | ⟨ha, hb⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨by omega, by omega⟩]

/-- Polynomial bit-cost upper bound for `progEvalNode4Scale`. -/
def costEvalNode4Scale (M_arr R N hc jc e_h bC bV bW bP : ℕ) : ℕ :=
  let M := R * N
  let bB := bC + jc + 1
  let bG := bP + 5
  let bTmp := M.size + 4 * max bV bG + 2
  1 + (4 * jc + 12) + (1 + (4 * (e_h + jc) + 20) +
    (1 + costAsmScaledD M_arr R N bC (jc + 1) +
      (1 + costGmapD M hc bB (e_h + jc + 1) bP +
        (1 + costMatTransOpD M bV +
          (1 + costMatMulD M (max bV bG) + costMatMulD M (max bTmp bW))))))

private lemma costGmapD_mono {M hc b₁ b₂ E bP : ℕ} (hb : b₁ ≤ b₂) :
    costGmapD M hc b₁ E bP ≤ costGmapD M hc b₂ E bP := by
  unfold costGmapD; dsimp only
  have hs : costScaleGaussD M b₁ ≤ costScaleGaussD M b₂ := by
    unfold costScaleGaussD
    have h0 : 40 * (M + 1) ^ 2 * (b₁ + 10) ≤ 40 * (M + 1) ^ 2 * (b₂ + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    have h1 : 120 * (M + 1) ^ 2 * (b₁ + 10) ≤ 120 * (M + 1) ^ 2 * (b₂ + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    have hbm := costBuildMat_mono (N := M) (by omega : b₁ + 3 ≤ b₂ + 3)
      (by omega : 120 * (M + 1) ^ 2 * (b₁ + 10) + 120 * (b₁ + 10) ≤
        120 * (M + 1) ^ 2 * (b₂ + 10) + 120 * (b₂ + 10))
    omega
  have hf : costFmapD M hc (b₁ + 3) E bP ≤ costFmapD M hc (b₂ + 3) E bP :=
    costFmapD_mono (by omega)
  omega

/-- Generic specification for `progEvalNode4Scale` given an upper bound `bP` on the partial
ordered products `oProdPartialD`. -/
theorem progEvalNode4Scale_spec_raw
    (cArrReg offReg rReg nReg hcReg jcReg vReg wReg eHReg dst base : ℕ)
    (M_arr R N hc jc e_h bC bV bW bP : ℕ) (hR : 0 < R)
    (cArr : Fin M_arr → DyadicMat N) (hc_b : ∀ k, (cArr k).maxBitLen ≤ bC)
    (off : ℕ) (hoff : off + R * R ≤ M_arr)
    (V W : DyadicMat (R * N)) (hVb : V.maxBitLen ≤ bV) (hWb : W.maxBitLen ≤ bW)
    (hP_bd :
      let C : Fin R → Fin R → DyadicMat N := fun i j =>
        cArr ⟨off + i.val * R + j.val, by
          have hi : i.val + 1 ≤ R := i.isLt
          have hm : (i.val + 1) * R ≤ R * R := Nat.mul_le_mul_right R hi
          have hj : j.val < R := j.isLt
          nlinarith only [hm, hj, hoff]⟩
      ∀ reS imS : ℤ, reS.natAbs + imS.natAbs ≤ 2 →
        ∀ t ≤ 2 ^ hc,
          (oProdPartialD hc (scaleGaussD (asmScaledD hR C (jc + 1)) reS imS) (e_h + jc + 1) t).maxBitLen ≤ bP)
    (hc_out : OutBlock cArrReg base 66) (ho_out : OutBlock offReg base 66)
    (hr_out : OutBlock rReg base 66) (hn_out : OutBlock nReg base 66)
    (hhc_out : OutBlock hcReg base 66) (hjc_out : OutBlock jcReg base 66)
    (hv_out : OutBlock vReg base 66) (hw_out : OutBlock wReg base 66)
    (he_out : OutBlock eHReg base 66) :
    let C : Fin R → Fin R → DyadicMat N := fun i j =>
      cArr ⟨off + i.val * R + j.val, by
        have hi : i.val + 1 ≤ R := i.isLt
        have hm : (i.val + 1) * R ≤ R * R := Nat.mul_le_mul_right R hi
        have hj : j.val < R := j.isLt
        nlinarith only [hm, hj, hoff]⟩
    DetSpec (progEvalNode4Scale cArrReg offReg rReg nReg hcReg jcReg vReg wReg eHReg dst base)
      (fun env => env cArrReg = valOfFinVec valOfDyadicMat cArr ∧ env offReg = valOfNat off ∧
        env rReg = valOfNat R ∧ env nReg = valOfNat N ∧ env hcReg = valOfNat hc ∧
        env jcReg = valOfNat jc ∧ env vReg = valOfDyadicMat V ∧ env wReg = valOfDyadicMat W ∧
        env eHReg = valOfNat e_h)
      (fun _ env' => env' dst = valOfDyadicMat (nodeBlkD hR hc jc V W C e_h))
      (fun _ => costEvalNode4Scale M_arr R N hc jc e_h bC bV bW bP) := by
  intro C
  unfold progEvalNode4Scale costEvalNode4Scale
  let rSh := base; set rE := base + 1; set rB := base + 2; set rG := base + 3
  set rVH := base + 4; set rTmp := base + 5; set subBase := base + 6
  set B := asmScaledD hR C (jc + 1)
  set G := gmapD hc B (e_h + jc + 1)
  set VH := matConjTransD V
  set Tmp := matMulD VH G
  have hB_b : B.maxBitLen ≤ bC + jc + 1 := by
    have := asmScaledD_maxBitLen_le hR C (jc + 1) bC (fun i j => hc_b _); dsimp only [B]; omega
  have hG_b : G.maxBitLen ≤ bP + 5 :=
    combineGmapD_maxBitLen_le _ _ _ _ bP
      (le_trans (negIBlk01D_maxBitLen_le _) (hP_bd 1 0 (by decide) (2 ^ hc) le_rfl))
      (le_trans (negIBlk01D_maxBitLen_le _) (hP_bd 2 0 (by decide) (2 ^ hc) le_rfl))
      (le_trans (negIBlk01D_maxBitLen_le _) (hP_bd 1 1 (by decide) (2 ^ hc) le_rfl))
      (le_trans (negIBlk01D_maxBitLen_le _) (hP_bd 1 (-1) (by decide) (2 ^ hc) le_rfl))
  have hVH_b : VH.maxBitLen ≤ bV := le_trans (matConjTransD_maxBitLen_le V) hVb
  have hTmp_b : Tmp.maxBitLen ≤ (R * N).size + 4 * max bV (bP + 5) + 2 := by
    have h1 := matMulD_maxBitLen_le VH G; dsimp only [Tmp]; omega
  -- Step 1: rSh := jc + 1
  apply detSpec_step_assign (B₁ := 4 * jc + 12)
    (Mid := fun e => e cArrReg = valOfFinVec valOfDyadicMat cArr ∧ e offReg = valOfNat off ∧
      e rReg = valOfNat R ∧ e nReg = valOfNat N ∧ e hcReg = valOfNat hc ∧
      e vReg = valOfDyadicMat V ∧ e wReg = valOfDyadicMat W ∧ e eHReg = valOfNat e_h ∧
      e rSh = valOfNat (jc + 1))
  swap
  · -- Step 2: rE := e_h + (jc + 1)
    apply detSpec_step_assign (B₁ := 4 * (e_h + jc) + 20)
      (Mid := fun e => e cArrReg = valOfFinVec valOfDyadicMat cArr ∧ e offReg = valOfNat off ∧
        e rReg = valOfNat R ∧ e nReg = valOfNat N ∧ e hcReg = valOfNat hc ∧
        e vReg = valOfDyadicMat V ∧ e wReg = valOfDyadicMat W ∧ e rSh = valOfNat (jc + 1) ∧
        e rE = valOfNat (e_h + jc + 1))
    · intro e ⟨h1, h2, h3, h4, h5, h7, h8, h9, hSh⟩
      obtain ⟨hv, hc_c⟩ := evalExpr_add_nat e (.var eHReg) (.var rSh) e_h (jc + 1) h9 hSh
      have he_s : e_h.size ≤ e_h := nat_size_le_self e_h
      have hj1_s : (jc + 1).size ≤ jc + 1 := nat_size_le_self (jc + 1)
      refine ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hc_out ⟨by omega, by omega⟩), h1],
        by rw [envSet_ne _ (outBlock_ne_inBlock ho_out ⟨by omega, by omega⟩), h2],
        by rw [envSet_ne _ (outBlock_ne_inBlock hr_out ⟨by omega, by omega⟩), h3],
        by rw [envSet_ne _ (outBlock_ne_inBlock hn_out ⟨by omega, by omega⟩), h4],
        by rw [envSet_ne _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩), h5],
        by rw [envSet_ne _ (outBlock_ne_inBlock hv_out ⟨by omega, by omega⟩), h7],
        by rw [envSet_ne _ (outBlock_ne_inBlock hw_out ⟨by omega, by omega⟩), h8],
        by rw [envSet_ne _ (by omega : rSh ≠ rE), hSh],
        by rw [envSet_self, hv]; rw [add_assoc]⟩, ?_⟩
      rw [hc_c]; simp only [evalExpr, h9, hSh, bitLen_valOfNat]; omega
    -- Step 3: progAsmScaledD
    apply detSpec_step (detSpec_weaken (progAsmScaledD_spec cArrReg offReg rReg nReg rSh rB
        subBase M_arr R N bC (jc + 1) hR cArr hc_b off hoff
        (outBlock_sub hc_out (by omega)) (outBlock_sub ho_out (by omega))
        (outBlock_sub hr_out (by omega)) (outBlock_sub hn_out (by omega)) (Or.inl (by omega)))
        (fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1⟩)
        (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
      (Mid := fun e => e hcReg = valOfNat hc ∧ e vReg = valOfDyadicMat V ∧
        e wReg = valOfDyadicMat W ∧ e rE = valOfNat (e_h + jc + 1) ∧ e rB = valOfDyadicMat B)
      (fun e e' ⟨_, _, _, _, h5, h7, h8, _, hE⟩ hp hfr => by
        have hno : ∀ r, r ≠ rB → OutBlock r subBase 14 →
            r ∉ (progAsmScaledD cArrReg offReg rReg nReg rSh rB subBase).mods := by
          intro r hr1 hr2 hm
          rcases progAsmScaledD_mods cArrReg offReg rReg nReg rSh rB subBase r hm with rfl | h
          · exact hr1 rfl
          · exact outBlock_ne_inBlock hr2 h rfl
        exact ⟨by rw [hfr hcReg (hno _ (outBlock_ne_inBlock hhc_out ⟨by omega, by omega⟩) (outBlock_sub hhc_out (by omega))), h5],
          by rw [hfr vReg (hno _ (outBlock_ne_inBlock hv_out ⟨by omega, by omega⟩) (outBlock_sub hv_out (by omega))), h7],
          by rw [hfr wReg (hno _ (outBlock_ne_inBlock hw_out ⟨by omega, by omega⟩) (outBlock_sub hw_out (by omega))), h8],
          by rw [hfr rE (hno _ (by omega) (Or.inl (by omega))), hE], hp⟩)
    -- Step 4: progGmapD
    apply detSpec_step (detSpec_weaken (progGmapD_spec hcReg rB rE rG subBase (R * N) hc
        (e_h + jc + 1) bP B hP_bd
        (outBlock_sub hhc_out (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
        (fun _ h => ⟨h.1, h.2.2.2.2, h.2.2.2.1⟩)
        (fun _ _ _ hp _ => hp) (fun _ _ => costGmapD_mono hB_b))
      (Mid := fun e => e vReg = valOfDyadicMat V ∧ e wReg = valOfDyadicMat W ∧
        e rG = valOfDyadicMat G)
      (fun e e' ⟨_, h7, h8, _, _⟩ hp hfr => by
        have hno : ∀ r, r ≠ rG → OutBlock r subBase 60 →
            r ∉ (progGmapD hcReg rB rE rG subBase).mods := by
          intro r hr1 hr2 hm
          rcases progGmapD_mods hcReg rB rE rG subBase r hm with rfl | h
          · exact hr1 rfl
          · exact outBlock_ne_inBlock hr2 h rfl
        exact ⟨by rw [hfr vReg (hno _ (outBlock_ne_inBlock hv_out ⟨by omega, by omega⟩) (outBlock_sub hv_out (by omega))), h7],
          by rw [hfr wReg (hno _ (outBlock_ne_inBlock hw_out ⟨by omega, by omega⟩) (outBlock_sub hw_out (by omega))), h8], hp⟩)
    -- Step 5: progMatConjTransD
    apply detSpec_step (detSpec_weaken (progMatConjTransD_spec vReg rVH subBase (R * N) V)
        (fun _ h => h.1) (fun _ _ _ hp _ => hp) (fun _ _ => costMatTransOpD_mono hVb))
      (Mid := fun e => e wReg = valOfDyadicMat W ∧ e rG = valOfDyadicMat G ∧
        e rVH = valOfDyadicMat VH)
      (fun e e' ⟨_, h8, hG⟩ hp hfr => by
        have hno : ∀ r, r ≠ rVH → OutBlock r subBase 13 →
            r ∉ (progMatConjTransD vReg rVH subBase).mods := by
          intro r hr1 hr2 hm
          rcases progMatConjTransD_mods vReg rVH subBase r hm with rfl | h
          · exact hr1 rfl
          · exact outBlock_ne_inBlock hr2 h rfl
        exact ⟨by rw [hfr wReg (hno _ (outBlock_ne_inBlock hw_out ⟨by omega, by omega⟩) (outBlock_sub hw_out (by omega))), h8],
          by rw [hfr rG (hno _ (by omega) (Or.inl (by omega))), hG], hp⟩)
    -- Step 6: progMatMulD rVH rG rTmp subBase
    apply detSpec_step (detSpec_weaken (progMatMulD_spec rVH rG rTmp subBase (R * N) VH G
        (Or.inl (by omega)))
        (fun _ h => ⟨h.2.2, h.2.1⟩) (fun _ _ _ hp _ => hp)
        (fun _ _ => costMatMulD_mono (max_le (le_trans hVH_b (le_max_left _ _))
          (le_trans hG_b (le_max_right _ _)))))
      (Mid := fun e => e wReg = valOfDyadicMat W ∧ e rTmp = valOfDyadicMat Tmp)
      (fun e e' ⟨h8, _, _⟩ hp hfr => by
        have hno : ∀ r, r ≠ rTmp → OutBlock r subBase 37 →
            r ∉ (progMatMulD rVH rG rTmp subBase).mods := by
          intro r hr1 hr2 hm
          rcases progMatMulD_mods rVH rG rTmp subBase r hm with rfl | h
          · exact hr1 rfl
          · exact outBlock_ne_inBlock hr2 h rfl
        exact ⟨by rw [hfr wReg (hno _ (outBlock_ne_inBlock hw_out ⟨by omega, by omega⟩) (outBlock_sub hw_out (by omega))), h8], hp⟩)
    -- Step 7: progMatMulD rTmp wReg dst subBase
    exact detSpec_weaken (progMatMulD_spec rTmp wReg dst subBase (R * N) Tmp W
        (outBlock_sub hw_out (by omega)))
      (fun _ h => ⟨h.2, h.1⟩) (fun _ _ _ hp _ => hp)
      (fun _ _ => costMatMulD_mono (max_le (le_trans hTmp_b (le_max_left _ _))
        (le_trans hWb (le_max_right _ _))))
  · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    obtain ⟨hv, hc_c⟩ := evalExpr_add_nat e (.var jcReg) (.const 1) jc 1 h6 rfl
    have hjcs : jc.size ≤ jc := nat_size_le_self jc
    refine ⟨⟨by rw [envSet_ne _ (outBlock_ne_inBlock hc_out ⟨le_rfl, by omega⟩), h1],
      by rw [envSet_ne _ (outBlock_ne_inBlock ho_out ⟨le_rfl, by omega⟩), h2],
      by rw [envSet_ne _ (outBlock_ne_inBlock hr_out ⟨le_rfl, by omega⟩), h3],
      by rw [envSet_ne _ (outBlock_ne_inBlock hn_out ⟨le_rfl, by omega⟩), h4],
      by rw [envSet_ne _ (outBlock_ne_inBlock hhc_out ⟨le_rfl, by omega⟩), h5],
      by rw [envSet_ne _ (outBlock_ne_inBlock hv_out ⟨le_rfl, by omega⟩), h7],
      by rw [envSet_ne _ (outBlock_ne_inBlock hw_out ⟨le_rfl, by omega⟩), h8],
      by rw [envSet_ne _ (outBlock_ne_inBlock he_out ⟨le_rfl, by omega⟩), h9],
      by rw [envSet_self, hv]⟩, ?_⟩
    rw [hc_c]; simp only [evalExpr, h6, bitLen_valOfNat, Int.natAbs_one, nat_size_one]; omega

/-- This result holds under the hypotheses of `Graded.CompileV3.progEvalNode4Scale_spec`. Certified height-`h` node evaluation theorem for `progEvalNode4Scale`: proves exact
agreement with `Round.blk`, contraction norm `≤ 1`, exact common exponent `botExp q (h + 1)`,
and `maxBitLen ≤ botExp q (h + 1) + 2`, with polynomial cost `costEvalNode4Scale`. -/
theorem progEvalNode4Scale_spec {q h : ℕ} (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1)
    (cArrReg offReg rReg nReg hcReg jcReg vReg wReg eHReg dst base M_arr : ℕ)
    (cArr : Fin M_arr → DyadicMat (2 ^ Round.bB q h))
    (off : ℕ) (hoff : off + (Round.shp q).R h * (Round.shp q).R h ≤ M_arr)
    (V W : DyadicMat ((Round.shp q).R h * 2 ^ Round.bB q h))
    (hV_u : V.toMat ∈ Matrix.unitaryGroup _ ℂ) (hW_u : W.toMat ∈ Matrix.unitaryGroup _ ℂ)
    (hV_e : ∀ r c, (V r c).e = 4 * Round.tW q * (Round.uB q h + Round.bB q h))
    (hW_e : ∀ r c, (W r c).e = 4 * Round.tW q * (Round.uB q h + Round.bB q h))
    (hc_e : ∀ k x y, (cArr k x y).e = botExp q h)
    (hc_n : ∀ k, ‖(cArr k).toMat‖ ≤ 1)
    (hc_out : OutBlock cArrReg base 66) (ho_out : OutBlock offReg base 66)
    (hr_out : OutBlock rReg base 66) (hn_out : OutBlock nReg base 66)
    (hhc_out : OutBlock hcReg base 66) (hjc_out : OutBlock jcReg base 66)
    (hv_out : OutBlock vReg base 66) (hw_out : OutBlock wReg base 66)
    (he_out : OutBlock eHReg base 66) :
    let R := (Round.shp q).R h
    let N := 2 ^ Round.bB q h
    let C : Fin R → Fin R → DyadicMat N := fun i j =>
      cArr ⟨off + i.val * R + j.val, by
        have hi : i.val + 1 ≤ R := i.isLt
        have hm : (i.val + 1) * R ≤ R * R := Nat.mul_le_mul_right R hi
        have hj : j.val < R := j.isLt
        nlinarith only [hm, hj, hoff]⟩
    let out := nodeBlkD ((Round.shp q).hR h) (Round.hcL q h) (Round.jcL q h) V W C (botExp q h)
    let hdim : R * N = 2 ^ Round.bB q (h + 1) := by rw [← bB_succ hq hh, pow_add]; rfl
    let out' : DyadicMat (2 ^ Round.bB q (h + 1)) := Matrix.reindex (finCongr hdim) (finCongr hdim) out
    let V' : DyadicMat (2 ^ Round.bB q (h + 1)) := Matrix.reindex (finCongr hdim) (finCongr hdim) V
    let W' : DyadicMat (2 ^ Round.bB q (h + 1)) := Matrix.reindex (finCongr hdim) (finCongr hdim) W
    let bC := botExp q h + 2
    let bV := 4 * Round.tW q * (Round.uB q h + Round.bB q h) + 2
    let bP := 2 ^ Round.hcL q h * (3 * (botExp q h + Round.jcL q h + 1) + 1) + 2
    DetSpec (progEvalNode4Scale cArrReg offReg rReg nReg hcReg jcReg vReg wReg eHReg dst base)
      (fun env => env cArrReg = valOfFinVec valOfDyadicMat cArr ∧ env offReg = valOfNat off ∧
        env rReg = valOfNat R ∧ env nReg = valOfNat N ∧ env hcReg = valOfNat (Round.hcL q h) ∧
        env jcReg = valOfNat (Round.jcL q h) ∧ env vReg = valOfDyadicMat V ∧
        env wReg = valOfDyadicMat W ∧ env eHReg = valOfNat (botExp q h))
      (fun _ env' => env' dst = valOfDyadicMat out ∧
        matToIx hq hh out'.toMat =
          (matToIx hq hh V'.toMat)ᴴ *
            Sec2.Gmap (Sec2.nodeCol (grpLC hq h))
              ((2 : ℂ) • ((Round.alS q h : ℂ) •
                Sec5.asm (fun c : Sec5.Cell (Round.shp q) h =>
                  matToIx hq (Nat.le_of_lt hh) (C c.1 c.2).toMat))) *
            matToIx hq hh W'.toMat ∧
        ‖out.toMat‖ ≤ 1 ∧
        (∀ r c, (out r c).e = botExp q (h + 1)) ∧
        out.maxBitLen ≤ botExp q (h + 1) + 2)
      (fun _ => costEvalNode4Scale M_arr R N (Round.hcL q h) (Round.jcL q h) (botExp q h)
        bC bV bV bP) := by
  intro R N C out hdim out' V' W' bC bV bP
  have hRNpos : 0 < R * N := Nat.mul_pos ((Round.shp q).hR h) (by positivity)
  haveI : Nonempty (Fin (R * N)) := ⟨⟨0, hRNpos⟩⟩
  have hV_norm : ‖V.toMat‖ ≤ (1 : ℕ) := by
    have h1 := Round.norm_conj_le (one_mem _) hV_u (1 : Matrix (Fin (R * N)) (Fin (R * N)) ℂ)
    rw [Matrix.conjTranspose_one, one_mul, one_mul] at h1
    exact h1.trans (by simpa using (opNorm_one_le (n := R * N)))
  have hW_norm : ‖W.toMat‖ ≤ (1 : ℕ) := by
    have h1 := Round.norm_conj_le (one_mem _) hW_u (1 : Matrix (Fin (R * N)) (Fin (R * N)) ℂ)
    rw [Matrix.conjTranspose_one, one_mul, one_mul] at h1
    exact h1.trans (by simpa using (opNorm_one_le (n := R * N)))
  have hVb : V.maxBitLen ≤ bV := by
    have := dyadicMat_maxBitLen_le_of_norm V (4 * Round.tW q * (Round.uB q h + Round.bB q h)) 1
      hV_e hV_norm
    rw [nat_size_one] at this; exact this
  have hWb : W.maxBitLen ≤ bV := by
    have := dyadicMat_maxBitLen_le_of_norm W (4 * Round.tW q * (Round.uB q h + Round.bB q h)) 1
      hW_e hW_norm
    rw [nat_size_one] at this; exact this
  have hc_b : ∀ k, (cArr k).maxBitLen ≤ bC := fun k => by
    have := dyadicMat_maxBitLen_le_of_norm (cArr k) (botExp q h) 1 (hc_e k) (by simpa using hc_n k)
    rw [nat_size_one] at this; exact this
  -- Derive `hP_bd` using `oProdPartialD_toMat_and_norm` + `dyadicMat_maxBitLen_le_of_norm`
  set B := asmScaledD ((Round.shp q).hR h) C (Round.jcL q h + 1)
  set E := botExp q h + Round.jcL q h + 1
  have hB_e : ∀ r c, (B r c).e = E := fun r c => by
    rw [asmScaledD_e _ C _ (botExp q h) (fun i j x y => hc_e _ x y) r c]; dsimp only [E]; omega
  set B' : DyadicMat (2 ^ Round.bB q (h + 1)) := Matrix.reindex (finCongr hdim) (finCongr hdim) B
  have hB'_toMat : matToIx hq hh B'.toMat =
      (2 : ℂ) • ((Round.alS q h : ℂ) •
        Sec5.asm (fun c : Sec5.Cell (Round.shp q) h =>
          matToIx hq (Nat.le_of_lt hh) (C c.1 c.2).toMat)) := by
    rw [asm_matToIx hq hh (fun c => (C c.1 c.2).toMat), ← matToIx_smul, ← matToIx_smul]
    congr 1; ext r s
    simp only [B', DyadicMat.toMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, B, asmScaledD_toComplex, finCongr_symm, finCongr_apply,
      Fin.val_cast]
    have hal : (2 : ℂ) * (Round.alS q h : ℂ) = ((1 / 2 : ℝ) ^ (Round.jcL q h + 1) : ℂ) := by
      rw [Round.alS_eq hq h]; push_cast; rw [pow_succ]; ring
    rw [← hal, mul_assoc]; rfl
  have hCpart : ∀ t : Sec2.Col (Round.hcL q h),
      ‖Sec2.cpart (Sec2.nodeCol (grpLC hq h)) t (matToIx hq hh B'.toMat)‖ ≤ 1 / 2 := fun t => by
    rw [hB'_toMat]
    exact norm_cpart_asmScaled_le hq hh (fun c => matToIx hq (Nat.le_of_lt hh) (C c.1 c.2).toMat)
      (fun c => by rw [norm_matToIx]; exact hc_n _) t
  have hP_bd : ∀ reS imS : ℤ, reS.natAbs + imS.natAbs ≤ 2 →
      ∀ t ≤ 2 ^ Round.hcL q h, (oProdPartialD (Round.hcL q h) (scaleGaussD B reS imS) E t).maxBitLen ≤ bP := by
    intro reS imS hsum t ht
    have hsc_norm : ‖(reS : ℂ) + (imS : ℂ) * Complex.I‖ ≤ 2 := by
      have h1 : ‖(reS : ℂ) + (imS : ℂ) * Complex.I‖ ≤ ‖(reS : ℂ)‖ + ‖(imS : ℂ) * Complex.I‖ :=
        norm_add_le _ _
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast] at h1
      have h2 : (|(reS : ℝ)| + |(imS : ℝ)|) = ((reS.natAbs + imS.natAbs : ℕ) : ℝ) := by
        simp [Nat.cast_add, Int.cast_abs]
      have h3 : ((reS.natAbs + imS.natAbs : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hsum
      linarith
    have hcp_s : ∀ col : Sec2.Col (Round.hcL q h),
        ‖Sec2.cpart (Sec2.nodeCol (grpLC hq h)) col
          (matToIx hq hh (scaleGaussD B' reS imS).toMat)‖ ≤ 1 := by
      intro col
      rw [scaleGaussD_toMat, matToIx_smul, Sec2.cpart_smul, norm_smul]
      calc ‖(reS : ℂ) + (imS : ℂ) * Complex.I‖ *
              ‖Sec2.cpart (Sec2.nodeCol (grpLC hq h)) col (matToIx hq hh B'.toMat)‖
          ≤ 2 * (1 / 2) := mul_le_mul hsc_norm (hCpart col) (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hnorm' : ‖(oProdPartialD (Round.hcL q h) (scaleGaussD B' reS imS) E t).toMat‖ ≤ 1 :=
      (oProdPartialD_toMat_and_norm hq hh (scaleGaussD B' reS imS) E
        (fun r c => hB_e _ _) hcp_s t ht).2
    have hre_op : ∀ {m n : ℕ} (hmn : m = n) (X : DyadicMat m) (hc E k : ℕ),
        Matrix.reindex (finCongr (congrArg (2 * ·) hmn)) (finCongr (congrArg (2 * ·) hmn))
          (oProdPartialD hc (scaleGaussD X reS imS) E k) =
        oProdPartialD hc (scaleGaussD (Matrix.reindex (finCongr hmn) (finCongr hmn) X) reS imS) E k := by
      intro m n hmn; subst hmn; intros; rfl
    have hnorm : ‖(oProdPartialD (Round.hcL q h) (scaleGaussD B reS imS) E t).toMat‖ ≤ (1 : ℕ) := by
      have heq := congrArg DyadicMat.toMat (hre_op hdim B (Round.hcL q h) E t)
      have hsame : ‖(oProdPartialD (Round.hcL q h) (scaleGaussD B reS imS) E t).toMat‖ =
          ‖(oProdPartialD (Round.hcL q h) (scaleGaussD B' reS imS) E t).toMat‖ := by
        rw [← heq]
        exact (Round.normB_reindex _ _).symm
      rw [hsame]; simpa using hnorm'
    have hbl := dyadicMat_maxBitLen_le_of_norm
      (oProdPartialD (Round.hcL q h) (scaleGaussD B reS imS) E t) (t * (3 * E + 1)) 1
      (oProdPartialD_e hRNpos (Round.hcL q h) (scaleGaussD B reS imS) E t) hnorm
    rw [nat_size_one] at hbl
    have hmul : t * (3 * E + 1) ≤ 2 ^ Round.hcL q h * (3 * E + 1) :=
      Nat.mul_le_mul_right _ ht
    dsimp only [bP, E] at hbl hmul ⊢; omega
  obtain ⟨hmat, hnorm, hexp⟩ :=
    nodeBlkD_spec hq hh V W C hV_u hW_u hV_e hW_e (fun i j x y => hc_e _ x y) (fun i j => hc_n _)
  have hout_b : out.maxBitLen ≤ botExp q (h + 1) + 2 := by
    have := dyadicMat_maxBitLen_le_of_norm out (botExp q (h + 1)) 1 hexp (by simpa using hnorm)
    rw [nat_size_one] at this; exact this
  exact detSpec_weaken (progEvalNode4Scale_spec_raw cArrReg offReg rReg nReg hcReg jcReg vReg wReg
      eHReg dst base M_arr R N (Round.hcL q h) (Round.jcL q h) (botExp q h) bC bV bV bP
      ((Round.shp q).hR h) cArr hc_b off hoff V W hVb hWb hP_bd
      hc_out ho_out hr_out hn_out hhc_out hjc_out hv_out hw_out he_out)
    (fun _ h => h)
    (fun _ _ _ hp _ => ⟨hp, hmat, hnorm, hexp, hout_b⟩)
    (fun _ _ => le_rfl)

end Node4ScalePrograms

end Graded.CompileV3
