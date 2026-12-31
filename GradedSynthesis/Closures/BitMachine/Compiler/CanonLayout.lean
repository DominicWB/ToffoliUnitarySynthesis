import GradedSynthesis.Closures.BitMachine.Language.BitWhile
import GradedSynthesis.Closures.BitMachine.Language.Codecs
import GradedSynthesis.Closures.BitMachine.Compiler.PolyWalsh
import GradedSynthesis.Closures.BitMachine.Compiler.BlockAndSine
import GradedSynthesis.Round.FinCore
import GradedSynthesis.Round.NodeWires
import GradedSynthesis.Round.Work
import GradedSynthesis.Precision.Upper

/-!
# Canonical computable wire layout and finite-coin leaf rounding foundations

Defines explicit computable wire bijections for the recursive synthesis schedule without
noncomputable `Fintype.equivOfCardEq` choices:

* `eUC`, `eDC`, `eWC`: canonical wire bijections for block wires `FW`, child data wires `DW`,
  and node wires `Fin (uB l h) ⊕ Fin (bB l h) ≃ DW ... (h + 1)`.
* `enc0LC`, `encBLC`, `grpLC`: LSB-first binary encodings of leaf and block indices, preserving
  the group colouring `grpLC hl h (encBLC hl h p) = Prog.grpB p`.
* `lamSqDenExpC`, `gridExpC`, `gridExpC_eq`: exact closed-form computable formula for
  `Round.gridExp l`.
* `concWorkC`, `eWorkC`, `eDataC`, `eBitsC`, `eIfaceC`: explicit computable interface wire
  bijections for `Fin l ⊕ Fin (Round.concWork l)` with `eIfaceC_clean` and
  `progBlock_liftIfaceC`.
* `ixFin` and `matToIx`: zero-permutation correspondence between `Fin (2 ^ bB l h)` matrices
  and `Sec5.Mat (Round.shp l) h` (cell extraction, block assembly, colouring, root block, and
  `CompilerMath.polyWalshWord`).
* `polyWalshFamC`, `decUC`, `reindexFDesc`, `finUnitC`, `decBlockC`: canonical computable-layout
  seed family, decoded program unitary, interface unitary, and transport of `SeedProbC`,
  `absLocalProbC_polyWalshFamC`, and `decBlockC_within`.
* Exact finite-coin unbiased dyadic leaf rounding (`roundIntOfCoins`) matching `Sec5.leafLaw`,
  dyadic matrix `maxBitLen` bounds from operator norm, injective `BitWhile.Val` codecs
  (`progInputVal`, `valOfFDesc`, `progOutputVal`), and `Prop21CompileStatement`.
-/

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded.CompileV3

open Prog Logical Sec5 Depth Precision

/-! ## Section 1: Schedule dimension arithmetic and canonical computable wire bijections -/

section CanonicalWires

variable {l : ℕ}

lemma bB_zero (l : ℕ) : Round.bB l 0 = Depth.bexp l := by
  simp [Round.bB, Depth.zexp_leaf]

lemma bB_root (l : ℕ) : Round.bB l (Depth.kk l + 1) = l := by
  simp [Round.bB, Depth.zexp_zero]

lemma bB_succ (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1) :
    Round.uB l h + Round.bB l h = Round.bB l (h + 1) := by
  have e1 : Depth.kk l + 1 - h = Depth.kk l - h + 1 := by omega
  have e2 : Depth.kk l + 1 - (h + 1) = Depth.kk l - h := by omega
  show Depth.uu l (Depth.kk l - h) + Depth.zexp l (Depth.kk l + 1 - h) =
    Depth.zexp l (Depth.kk l + 1 - (h + 1))
  rw [e1, e2, ← Depth.zexp_succ hl (by omega)]

lemma bB_le_l (hl : 4095 ≤ l) (h : ℕ) : Round.bB l h ≤ l :=
  Depth.zexp_le l _ hl

lemma uB_le_l (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1) : Round.uB l h ≤ l := by
  have h1 := bB_succ hl hh
  have h2 := bB_le_l hl (h + 1)
  omega

lemma uB_add_bB_le_l (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1) :
    Round.uB l h + Round.bB l h ≤ l := by
  rw [bB_succ hl hh]
  exact bB_le_l hl (h + 1)

lemma bexp_le_bB (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) :
    Depth.bexp l ≤ Round.bB l h := by
  show Depth.bexp l ≤ Depth.zexp l (Depth.kk l + 1 - h)
  unfold Depth.zexp
  split_ifs with hj
  · have h1 := Depth.bexp_lt hl
    have h2 : Depth.pre l (Depth.kk l + 1 - h) ≤ Depth.LL l := by
      rw [← Depth.pre_kk hl]
      exact Depth.pre_mono l hj
    omega
  · exact le_rfl

lemma kk_succ_le (l : ℕ) : Depth.kk l + 1 ≤ l + 1 := by
  have h1 := Depth.two_pow_kk_le l
  have h2 : Depth.kk l < 2 ^ Depth.kk l := Nat.lt_two_pow_self
  omega

lemma shp_dim_eq_pow_bB (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) :
    (Round.shp l).dim h = 2 ^ Round.bB l h :=
  Round.dim_shp hl h hh

/-- Canonical computable bijection `Fin (uB l h) ≃ FW (hcL l h) (jcL l h)`: indices `< hcL l h`
are the group bits (`Sum.inl`) and indices `≥ hcL l h` are the intra-group bits (`Sum.inr`). -/
def eUC (hl : 4095 ≤ l) (h : ℕ) : Fin (Round.uB l h) ≃ Prog.FW (Round.hcL l h) (Round.jcL l h) :=
  (finCongr (Round.hc_add_jc hl h).symm).trans finSumFinEquiv.symm

/-- Canonical computable bijection `Fin (bB l h) ≃ DW (bexp l) (hcL l) (jcL l) h`. -/
def eDC (hl : 4095 ≤ l) :
    ∀ h ≤ Depth.kk l + 1, Fin (Round.bB l h) ≃ Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) h
  | 0, _ => finCongr (bB_zero l)
  | h + 1, hh =>
    ((finCongr (bB_succ hl hh).symm).trans finSumFinEquiv.symm).trans
      (Equiv.sumCongr (eUC hl h) (eDC hl h (by omega)))

/-- Canonical computable node-wire bijection `Fin (uB l h) ⊕ Fin (bB l h) ≃ DW ... (h + 1)`. -/
def eWC (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) :
    Fin (Round.uB l h) ⊕ Fin (Round.bB l h) ≃
      Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1) :=
  Equiv.sumCongr (eUC hl h) (eDC hl h hh)

lemma eDC_succ_eq (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1) :
    eDC hl (h + 1) hh =
      ((finCongr (bB_succ hl hh).symm).trans finSumFinEquiv.symm).trans
        (eWC hl (Nat.le_of_lt hh)) := rfl

/-- Canonical LSB-first leaf index encoding `Bits (Fin (bexp l)) ≃ Fin (shp l).b`. -/
def enc0LC (l : ℕ) : Bits (Fin (Depth.bexp l)) ≃ Fin (Round.shp l).b :=
  (BitWhile.finBitsEquiv (Depth.bexp l)).symm

/-- Canonical LSB-first block index encoding `Bits (FW (hcL l h) (jcL l h)) ≃ Fin ((shp l).R h)`. -/
def encBLC (hl : 4095 ≤ l) (h : ℕ) :
    Bits (Prog.FW (Round.hcL l h) (Round.jcL l h)) ≃ Fin ((Round.shp l).R h) :=
  (Equiv.arrowCongr (eUC hl h).symm (Equiv.refl Bool)).trans
    (BitWhile.finBitsEquiv (Round.uB l h)).symm

/-- Canonical block group map: reads the group bits of the canonical block encoding. -/
def grpLC (hl : 4095 ≤ l) (h : ℕ) (i : Fin ((Round.shp l).R h)) : Sec2.Col (Round.hcL l h) :=
  Prog.grpB ((encBLC hl h).symm i)

lemma grpLC_encBLC (hl : 4095 ≤ l) (h : ℕ) (p : Bits (Prog.FW (Round.hcL l h) (Round.jcL l h))) :
    grpLC hl h (encBLC hl h p) = Prog.grpB p := by
  simp [grpLC]

lemma eUC_symm_inl_val (hl : 4095 ≤ l) (h : ℕ) (b : Fin (Round.hcL l h)) :
    ((eUC hl h).symm (Sum.inl b) : ℕ) = (b : ℕ) := by
  simp [eUC]

/-- The canonical group of block index `i` is simply the lowest `hcL l h` bits of `i.val`. -/
lemma grpLC_apply (hl : 4095 ≤ l) (h : ℕ) (i : Fin ((Round.shp l).R h))
    (b : Fin (Round.hcL l h)) :
    grpLC hl h i b = i.val.testBit b.val := by
  show BitWhile.finBitsEquiv (Round.uB l h) i ((eUC hl h).symm (Sum.inl b)) = i.val.testBit b.val
  simp [BitWhile.finBitsEquiv, Graded.binEnc, eUC_symm_inl_val]

lemma encBLC_symm_apply (hl : 4095 ≤ l) (h : ℕ) (i : Fin ((Round.shp l).R h))
    (w : Prog.FW (Round.hcL l h) (Round.jcL l h)) :
    (encBLC hl h).symm i w = i.val.testBit ((eUC hl h).symm w).val := rfl

lemma encBLC_apply_val (hl : 4095 ≤ l) (h : ℕ)
    (p : Bits (Prog.FW (Round.hcL l h) (Round.jcL l h))) :
    (encBLC hl h p).val = BitWhile.binDec (Round.uB l h) (p ∘ eUC hl h) := rfl

end CanonicalWires

/-! ## Section 3: Computable `gridExpC`, `concWorkC`, and interface wire equivalence `eIfaceC` -/

section GridAndWork

/-- Exact denominator exponent of `(Depth.lam u j)^2`: `lamSqDenExpC u 0 = 20`,
`lamSqDenExpC u (j + 1) = lamSqDenExpC u j + (2 * ff (u j) - u j - 4)`. -/
def lamSqDenExpC (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 20
  | j + 1 => lamSqDenExpC u j + (2 * Depth.ff (u j) - u j - 4)

lemma two_mul_ff_ge (u : ℕ) : u + 4 ≤ 2 * Depth.ff u := by
  have h := Depth.le_ff u
  omega

lemma lam_sq_eq_pow_lamSqDenExpC (u : ℕ → ℕ) :
    ∀ j : ℕ, (Depth.lam u j) ^ 2 = (2⁻¹ : ℝ) ^ (lamSqDenExpC u j)
  | 0 => by
    simp only [Depth.lam, lamSqDenExpC]
    rw [← pow_mul]
  | j + 1 => by
    have ih := lam_sq_eq_pow_lamSqDenExpC u j
    have hge := two_mul_ff_ge (u j)
    have hsg := Depth.sg_sq u j
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * Depth.ff (u j)) := by positivity
    have h2upos : (0 : ℝ) < (2 : ℝ) ^ (u j) := by positivity
    simp only [Depth.lam, lamSqDenExpC]
    rw [mul_pow, div_pow, hsg, ih, pow_add, inv_pow, inv_pow]
    have hpow : (2 : ℝ) ^ (2 * Depth.ff (u j)) =
        (2 : ℝ) ^ (2 * Depth.ff (u j) - u j - 4) * ((2 : ℝ) ^ (u j) * 4 ^ 2) := by
      rw [show (4 : ℝ) ^ 2 = (2 : ℝ) ^ 4 by norm_num, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [hpow]
    field_simp

/-- Computable closed-form formula for `Round.gridExp l`. -/
def gridExpC (l : ℕ) : ℕ :=
  (lamSqDenExpC (Depth.uu l) (Depth.kk l + 1) + 12 + Depth.bexp l + 1) / 2

lemma gridX_sq_eq (l : ℕ) :
    (Round.gridX l) ^ 2 =
      (2⁻¹ : ℝ) ^ (lamSqDenExpC (Depth.uu l) (Depth.kk l + 1) + 12 + Depth.bexp l) := by
  have hlam : Round.lamS l 0 = Depth.lam (Depth.uu l) (Depth.kk l + 1) := by
    simp [Round.lamS]
  have hb : ((Round.shp l).b : ℝ) = (2 : ℝ) ^ Depth.bexp l := by simp [Round.shp]
  have hb0 : (0 : ℝ) ≤ (2 : ℝ) ^ Depth.bexp l := by positivity
  unfold Round.gridX
  rw [hlam, hb, div_pow, mul_pow, Real.sq_sqrt hb0, lam_sq_eq_pow_lamSqDenExpC]
  rw [pow_add, pow_add, inv_pow, inv_pow, inv_pow]
  have h64 : (64 : ℝ) ^ 2 = (2 : ℝ) ^ 12 := by norm_num
  rw [h64]
  field_simp

/-- **`Round.gridExp l` equals the computable integer `gridExpC l`** for every `l`. -/
theorem gridExpC_eq (l : ℕ) : gridExpC l = Round.gridExp l := by
  set E := lamSqDenExpC (Depth.uu l) (Depth.kk l + 1) + 12 + Depth.bexp l with hE
  set m := gridExpC l with hm
  have hXpos : 0 < Round.gridX l := Round.gridX_pos l
  have hXsq : (Round.gridX l) ^ 2 = (2⁻¹ : ℝ) ^ E := gridX_sq_eq l
  have hm_spec : Round.gridX l / 2 < (2⁻¹ : ℝ) ^ m ∧ (2⁻¹ : ℝ) ^ m ≤ Round.gridX l := by
    have h2m_ge : E ≤ 2 * m := by simp only [hm, gridExpC, hE]; omega
    have h2m_le : 2 * m ≤ E + 1 := by simp only [hm, gridExpC, hE]; omega
    constructor
    · have hsq_lt : (Round.gridX l / 2) ^ 2 < ((2⁻¹ : ℝ) ^ m) ^ 2 := by
        rw [div_pow, hXsq, ← pow_mul, mul_comm m 2]
        have h1 : (2⁻¹ : ℝ) ^ E / 2 ^ 2 = (2⁻¹ : ℝ) ^ (E + 2) := by
          rw [pow_add]; norm_num; ring
        rw [h1]
        exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) m]
    · have hsq_le : ((2⁻¹ : ℝ) ^ m) ^ 2 ≤ (Round.gridX l) ^ 2 := by
        rw [hXsq, ← pow_mul, mul_comm m 2]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h2m_ge
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) m]
  have hspec := Round.grid_spec l
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (2⁻¹ : ℝ) ^ Round.gridExp l ≤ (2⁻¹ : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hhalf : (2⁻¹ : ℝ) ^ (m + 1) = (2⁻¹ : ℝ) ^ m / 2 := by rw [pow_succ]; ring
    linarith [hm_spec.2, hspec.1]
  · have hle : (2⁻¹ : ℝ) ^ m ≤ (2⁻¹ : ℝ) ^ (Round.gridExp l + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hhalf : (2⁻¹ : ℝ) ^ (Round.gridExp l + 1) = (2⁻¹ : ℝ) ^ Round.gridExp l / 2 := by
      rw [pow_succ]; ring
    linarith [hspec.2, hm_spec.1]

/-- Pure computable wire count of `Round.WW4 m hc jc k`. -/
def ww4Card (m : ℕ) (hc jc : ℕ → ℕ) : ℕ → ℕ
  | 0 => m + 1
  | k + 1 => 4 + (1 + ((hc k + 1) + ((2 + (1 + ((hc k + jc k) + ww4Card m hc jc k))) + 1)))

/-- Explicit computable equivalence `Unit ≃ Fin 1`. -/
def unitEquivFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv u := by cases u; rfl
  right_inv i := by fin_cases i; rfl

/-- Explicit computable bijection `Round.WW4 m hc jc k ≃ Fin (ww4Card m hc jc k)`. -/
def eWW4 (m : ℕ) (hc jc : ℕ → ℕ) : ∀ k : ℕ, Round.WW4 m hc jc k ≃ Fin (ww4Card m hc jc k)
  | 0 => (Equiv.sumCongr (Equiv.refl (Fin m)) unitEquivFinOne).trans finSumFinEquiv
  | k + 1 =>
    let eFW : Prog.FW (hc k) (jc k) ≃ Fin (hc k + jc k) := finSumFinEquiv
    let eWQ : Prog.WQ (hc k) (jc k) (Round.WW4 m hc jc k) ≃ Fin ((hc k + jc k) + ww4Card m hc jc k) :=
      (Equiv.sumCongr eFW (eWW4 m hc jc k)).trans finSumFinEquiv
    let eWN : Prog.WN (hc k) (jc k) (Round.WW4 m hc jc k) ≃
        Fin (2 + (1 + ((hc k + jc k) + ww4Card m hc jc k))) :=
      (Equiv.sumCongr (Equiv.refl (Fin 2))
        ((Equiv.sumCongr unitEquivFinOne eWQ).trans finSumFinEquiv)).trans finSumFinEquiv
    let eInner := (Equiv.sumCongr eWN unitEquivFinOne).trans finSumFinEquiv
    let eMid := (Equiv.sumCongr (Equiv.refl (Fin (hc k + 1))) eInner).trans finSumFinEquiv
    let eR := (Equiv.sumCongr unitEquivFinOne eMid).trans finSumFinEquiv
    (Equiv.sumCongr (Equiv.refl (Fin 4)) eR).trans finSumFinEquiv

lemma card_WW4_eq_ww4Card (m : ℕ) (hc jc : ℕ → ℕ) (k : ℕ) :
    Fintype.card (Round.WW4 m hc jc k) = ww4Card m hc jc k := by
  simpa using Fintype.card_congr (eWW4 m hc jc k)

/-- Pure computable persistent work register count (equals `Round.concWork l`). -/
def concWorkC (l : ℕ) : ℕ :=
  if 4095 ≤ l then ww4Card (gridExpC l) (Round.hcL l) (Round.jcL l) (Depth.kk l + 1) else 0

theorem concWorkC_eq (l : ℕ) : concWorkC l = Round.concWork l := by
  unfold concWorkC Round.concWork
  split_ifs with hl
  · rw [gridExpC_eq l]
    exact (card_WW4_eq_ww4Card (Round.gridExp l) (Round.hcL l) (Round.jcL l) (Depth.kk l + 1)).symm
  · rfl

/-- Canonical computable bijection `Round.DWL l ≃ Fin l`. -/
def eDataC {l : ℕ} (hl : 4095 ≤ l) : Round.DWL l ≃ Fin l :=
  (eDC hl (Depth.kk l + 1) le_rfl).symm.trans (finCongr (bB_root l))

/-- Canonical computable bijection `Bits (Round.DWL l) ≃ Bits (Fin l)`. -/
def eBitsC {l : ℕ} (hl : 4095 ≤ l) : Bits (Round.DWL l) ≃ Bits (Fin l) :=
  Equiv.arrowCongr (eDataC hl) (Equiv.refl Bool)

/-- Canonical computable bijection `Round.WWL l ≃ Fin (Round.concWork l)`. -/
noncomputable def eWorkC {l : ℕ} (hl : 4095 ≤ l) : Round.WWL l ≃ Fin (Round.concWork l) :=
  (eWW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) (Depth.kk l + 1)).trans
    (finCongr (by
      rw [← gridExpC_eq l, ← concWorkC_eq l]
      simp [concWorkC, hl]))

/-- Canonical computable interface bijection `WWL l ⊕ DWL l ≃ Fin l ⊕ Fin (concWork l)`. -/
noncomputable def eIfaceC {l : ℕ} (hl : 4095 ≤ l) :
    Round.WWL l ⊕ Round.DWL l ≃ Fin l ⊕ Fin (Round.concWork l) :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr (eDataC hl) (eWorkC hl))

lemma eIfaceC_inr {l : ℕ} (hl : 4095 ≤ l) (v : Round.DWL l) :
    eIfaceC hl (.inr v) = .inl (eDataC hl v) := rfl

lemma eIfaceC_clean {l : ℕ} (hl : 4095 ≤ l) :
    bemb (zeroExt (eIfaceC hl)) *
        (Jw (Round.WWL l) (Round.DWL l) * bemb (eBitsC hl).symm) =
      cleanEmb (Fin l) (Fin (Round.concWork l)) := by
  unfold Jw cleanEmb
  rw [bemb_mul_bemb, bemb_mul_bemb]
  congr 1
  funext y
  simp only [Function.comp_apply]
  rw [zeroExt_equiv]
  funext v
  rcases v with d | i
  · have e1 : (eIfaceC hl).symm (.inl d) = .inr ((eDataC hl).symm d) := by
      rw [Equiv.symm_apply_eq, eIfaceC_inr, Equiv.apply_symm_apply]
    have e3 : ∀ w, (eBitsC hl).symm y w = y (eDataC hl w) := fun _ => rfl
    simp only [Function.comp_apply, e1, Sum.elim_inr, e3, Equiv.apply_symm_apply]
    rfl
  · have e2 : ∃ w, (eIfaceC hl).symm (.inr i) = .inl w := by
      rcases h : (eIfaceC hl).symm (.inr i) with w | w
      · exact ⟨w, rfl⟩
      · exfalso
        have := congrArg (eIfaceC hl) h
        rw [Equiv.apply_symm_apply, eIfaceC_inr] at this
        cases this
    obtain ⟨w, hw⟩ := e2
    simp only [Function.comp_apply, hw, Sum.elim_inl, Sum.elim_inr]
    rfl

/-- Clean block of an operator relabelled via `eIfaceC`. -/
theorem progBlock_liftIfaceC {l : ℕ} (hl : 4095 ≤ l) (U : Op (Round.WWL l ⊕ Round.DWL l)) :
    Precision.progBlock (liftOp (eIfaceC hl) U) =
      Matrix.reindex (eBitsC hl) (eBitsC hl)
        ((Jw (Round.WWL l) (Round.DWL l))ᴴ * U * Jw (Round.WWL l) (Round.DWL l)) := by
  unfold Precision.progBlock
  rw [compress_liftOp (eIfaceC hl).injective _ _ _ (eIfaceC_clean hl), Round.reindexB_eq_conj]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

end GridAndWork

/-! ## Section 4: Zero-permutation index equivalence `ixFin` and matrix correspondences -/

section IndexBridge

variable {l : ℕ}

/-- Canonical transport of qubit operators on `DW h` to `Sec5.Mat (Round.shp l) h`. -/
noncomputable def toIxC (hl : 4095 ≤ l) (h : ℕ) :
    Matrix (Bits (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) h))
      (Bits (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) h)) ℂ ≃ₐ[ℂ]
    Sec5.Mat (Round.shp l) h :=
  Prog.toIx (enc0LC l) (encBLC hl) h

/-- Canonical computable bijection `Fin (2 ^ bB l h) ≃ Sec5.Ix (Round.shp l) h`. -/
def ixFin (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ Depth.kk l + 1) :
    Fin (2 ^ Round.bB l h) ≃ Sec5.Ix (Round.shp l) h :=
  (BitWhile.finBitsEquiv (Round.bB l h)).trans
    ((Equiv.arrowCongr (eDC hl h hh) (Equiv.refl Bool)).trans
      (Prog.encI (enc0LC l) (encBLC hl) h))

private lemma finBitsEquiv_arrowCongr_finCongr {m n : ℕ} (h : m = n) (k : Fin (2 ^ m)) :
    Equiv.arrowCongr (finCongr h) (Equiv.refl Bool) (BitWhile.finBitsEquiv m k) =
      BitWhile.finBitsEquiv n (finCongr (congrArg (2 ^ ·) h) k) := by
  subst h
  rfl

lemma ixFin_zero (hl : 4095 ≤ l) (k : Fin (2 ^ Round.bB l 0)) :
    (ixFin hl 0 (Nat.zero_le _) k).val = k.val := by
  have heq : (Equiv.arrowCongr (eDC hl 0 (Nat.zero_le _)) (Equiv.refl Bool))
      (BitWhile.finBitsEquiv (Round.bB l 0) k) =
      BitWhile.finBitsEquiv (Depth.bexp l) (finCongr (congrArg (2 ^ ·) (bB_zero l)) k) :=
    finBitsEquiv_arrowCongr_finCongr (bB_zero l) k
  show (enc0LC l ((Equiv.arrowCongr (eDC hl 0 (Nat.zero_le _)) (Equiv.refl Bool))
    (BitWhile.finBitsEquiv (Round.bB l 0) k))).val = k.val
  rw [heq]
  change ((BitWhile.finBitsEquiv (Depth.bexp l)).symm
    (BitWhile.finBitsEquiv (Depth.bexp l) (finCongr (congrArg (2 ^ ·) (bB_zero l)) k))).val = k.val
  rw [Equiv.symm_apply_apply]
  rfl

private lemma div_two_pow_uB_lt (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (k : Fin (2 ^ Round.bB l (h + 1))) : k.val / 2 ^ Round.uB l h < 2 ^ Round.bB l h := by
  have hk : k.val < 2 ^ Round.bB l (h + 1) := k.isLt
  have heq : 2 ^ Round.bB l (h + 1) = 2 ^ Round.uB l h * 2 ^ Round.bB l h := by
    rw [← bB_succ hl hh, pow_add]
  exact Nat.div_lt_of_lt_mul (heq ▸ hk)

lemma ixFin_symm_zero_val (hl : 4095 ≤ l) (a : Sec5.Ix (Round.shp l) 0) :
    ((ixFin hl 0 (Nat.zero_le _)).symm a).val = a.val := by
  have h := ixFin_zero hl ((ixFin hl 0 (Nat.zero_le _)).symm a)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

lemma ixFin_succ (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (k : Fin (2 ^ Round.bB l (h + 1))) :
    ixFin hl (h + 1) hh k =
      (⟨k.val % 2 ^ Round.uB l h, Nat.mod_lt _ (by positivity)⟩,
        ixFin hl h (Nat.le_of_lt hh)
          ⟨k.val / 2 ^ Round.uB l h, div_two_pow_uB_lt hl hh k⟩) := by
  have hu : 0 < 2 ^ Round.uB l h := by positivity
  have hL : (ixFin hl (h + 1) hh k).1 =
      ⟨k.val % 2 ^ Round.uB l h, Nat.mod_lt _ hu⟩ := by
    apply (BitWhile.finBitsEquiv (Round.uB l h)).injective
    funext r
    have hcomp : BitWhile.finBitsEquiv (Round.uB l h) (ixFin hl (h + 1) hh k).1 r =
        BitWhile.finBitsEquiv (Round.bB l (h + 1)) k
          ((eDC hl (h + 1) hh).symm (Sum.inl (eUC hl h r))) := by
      change (BitWhile.finBitsEquiv (Round.uB l h))
          ((BitWhile.finBitsEquiv (Round.uB l h)).symm
            (fun r' => BitWhile.finBitsEquiv (Round.bB l (h + 1)) k
              ((eDC hl (h + 1) hh).symm (Sum.inl (eUC hl h r'))))) r = _
      rw [Equiv.apply_symm_apply]
    rw [hcomp]
    have hval : ((eDC hl (h + 1) hh).symm (Sum.inl (eUC hl h r)) : ℕ) = r.val := by
      simp [eDC, eUC]
    simp only [BitWhile.finBitsEquiv, Equiv.coe_fn_mk, Graded.binEnc, hval,
      Nat.testBit_mod_two_pow, r.isLt, decide_true, Bool.true_and]
  have hR : (ixFin hl (h + 1) hh k).2 =
      ixFin hl h (Nat.le_of_lt hh)
        ⟨k.val / 2 ^ Round.uB l h, div_two_pow_uB_lt hl hh k⟩ := by
    show Prog.encI (enc0LC l) (encBLC hl) h
        (fun w => BitWhile.finBitsEquiv (Round.bB l (h + 1)) k
          ((eDC hl (h + 1) hh).symm (Sum.inr w))) =
      Prog.encI (enc0LC l) (encBLC hl) h
        (fun w => BitWhile.finBitsEquiv (Round.bB l h)
          ⟨k.val / 2 ^ Round.uB l h, div_two_pow_uB_lt hl hh k⟩
          ((eDC hl h (Nat.le_of_lt hh)).symm w))
    congr 1
    funext w
    have hval : ((eDC hl (h + 1) hh).symm (Sum.inr w) : ℕ) =
        Round.uB l h + ((eDC hl h (Nat.le_of_lt hh)).symm w : ℕ) := by
      simp [eDC]
    simp only [BitWhile.finBitsEquiv, Equiv.coe_fn_mk, Graded.binEnc, hval,
      Nat.testBit_div_two_pow, Nat.add_comm]
  exact Prod.ext hL hR

lemma ixFin_symm_succ_val (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (i : Fin ((Round.shp l).R h)) (x : Sec5.Ix (Round.shp l) h) :
    ((ixFin hl (h + 1) hh).symm (i, x)).val =
      i.val + ((ixFin hl h (Nat.le_of_lt hh)).symm x).val * 2 ^ Round.uB l h := by
  set k := (ixFin hl (h + 1) hh).symm (i, x) with hk
  have h1 := ixFin_succ hl hh k
  rw [hk, Equiv.apply_symm_apply] at h1
  have hi : i.val = k.val % 2 ^ Round.uB l h := by
    have := congrArg (fun p => p.1.val) h1
    simpa using this
  have hx : ((ixFin hl h (Nat.le_of_lt hh)).symm x).val = k.val / 2 ^ Round.uB l h := by
    have h2 : x = ixFin hl h (Nat.le_of_lt hh) ⟨k.val / 2 ^ Round.uB l h, _⟩ :=
      congrArg Prod.snd h1
    have h3 := congrArg (fun y => ((ixFin hl h (Nat.le_of_lt hh)).symm y).val) h2
    simpa using h3
  rw [hi, hx, mul_comm (k.val / 2 ^ Round.uB l h)]
  exact (Nat.mod_add_div k.val (2 ^ Round.uB l h)).symm

/-- Transport a `2^(bB l h) × 2^(bB l h)` complex matrix to `Sec5.Mat (Round.shp l) h` along
`ixFin`. -/
noncomputable def matToIx (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1)
    (M : Matrix (Fin (2 ^ Round.bB l h)) (Fin (2 ^ Round.bB l h)) ℂ) :
    Sec5.Mat (Round.shp l) h :=
  Matrix.reindex (ixFin hl h hh) (ixFin hl h hh) M

lemma matToIx_apply (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1)
    (M : Matrix (Fin (2 ^ Round.bB l h)) (Fin (2 ^ Round.bB l h)) ℂ)
    (a b : Sec5.Ix (Round.shp l) h) :
    matToIx hl hh M a b = M ((ixFin hl h hh).symm a) ((ixFin hl h hh).symm b) := rfl

lemma matToIx_add (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) (M N) :
    matToIx hl hh (M + N) = matToIx hl hh M + matToIx hl hh N := by
  ext a b; rfl

lemma matToIx_sub (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) (M N) :
    matToIx hl hh (M - N) = matToIx hl hh M - matToIx hl hh N := by
  ext a b; rfl

lemma matToIx_smul (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) (c : ℂ) (M) :
    matToIx hl hh (c • M) = c • matToIx hl hh M := by
  ext a b; rfl

lemma matToIx_mul (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) (M N) :
    matToIx hl hh (M * N) = matToIx hl hh M * matToIx hl hh N := by
  unfold matToIx
  rw [← Matrix.coe_reindexRingEquiv ℂ (ixFin hl h hh), map_mul]

lemma matToIx_conjTranspose (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) (M) :
    matToIx hl hh Mᴴ = (matToIx hl hh M)ᴴ := by
  ext a b; rfl

lemma matToIx_one (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) :
    matToIx hl hh 1 = 1 := by
  unfold matToIx
  rw [← Matrix.coe_reindexRingEquiv ℂ (ixFin hl h hh), map_one]

lemma norm_matToIx (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) (M) :
    ‖matToIx hl hh M‖ = ‖M‖ :=
  Round.normB_reindex (ixFin hl h hh) M

lemma fnorm_matToIx (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) (M) :
    fnorm (matToIx hl hh M) = fnorm M :=
  Round.fnorm_reindex (ixFin hl h hh) M

lemma tau_matToIx (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) (M) :
    Round.tau ((Round.shp l).dim h) (matToIx hl hh M) =
      Round.tau (2 ^ Round.bB l h) M := by
  unfold Round.tau
  rw [fnorm_matToIx, shp_dim_eq_pow_bB hl hh]

lemma matToIx_injective (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) :
    Function.Injective (matToIx hl hh) := by
  intro M N hMN
  ext a b
  have := congrArg (fun X => X (ixFin hl h hh a) (ixFin hl h hh b)) hMN
  simpa [matToIx_apply] using this

/-- Zero-permutation cell extraction: cell `(i, j)` of `matToIx M` has `(x, y)` entry
`M (i + x * 2^u, j + y * 2^u)`. -/
lemma blkOf_matToIx (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (M : Matrix (Fin (2 ^ Round.bB l (h + 1))) (Fin (2 ^ Round.bB l (h + 1))) ℂ)
    (c : Sec5.Cell (Round.shp l) h) :
    Sec5.blkOf (matToIx hl hh M) c =
      matToIx hl (Nat.le_of_lt hh) (Matrix.of fun x y =>
        M ⟨c.1.val + x.val * 2 ^ Round.uB l h, by
            have hx := x.isLt; have hc1 := c.1.isLt
            show c.1.val + x.val * 2 ^ Round.uB l h < 2 ^ Round.bB l (h + 1)
            rw [← bB_succ hl hh, pow_add]
            have h1 : x.val + 1 ≤ 2 ^ Round.bB l h := hx
            have h2 : (x.val + 1) * 2 ^ Round.uB l h ≤ 2 ^ Round.bB l h * 2 ^ Round.uB l h :=
              Nat.mul_le_mul_right _ h1
            have h3 : c.1.val < 2 ^ Round.uB l h := hc1
            nlinarith⟩
          ⟨c.2.val + y.val * 2 ^ Round.uB l h, by
            have hy := y.isLt; have hc2 := c.2.isLt
            show c.2.val + y.val * 2 ^ Round.uB l h < 2 ^ Round.bB l (h + 1)
            rw [← bB_succ hl hh, pow_add]
            have h1 : y.val + 1 ≤ 2 ^ Round.bB l h := hy
            have h2 : (y.val + 1) * 2 ^ Round.uB l h ≤ 2 ^ Round.bB l h * 2 ^ Round.uB l h :=
              Nat.mul_le_mul_right _ h1
            have h3 : c.2.val < 2 ^ Round.uB l h := hc2
            nlinarith⟩) := by
  ext a b
  simp only [Sec5.blkOf_apply, matToIx_apply, Matrix.of_apply]
  congr 1 <;> apply Fin.ext <;> exact ixFin_symm_succ_val hl hh _ _

/-- Zero-permutation block assembly: `asm` of child matrices `C` has `(r, c)` entry
`C (r % 2^u, c % 2^u) (r / 2^u) (c / 2^u)`. -/
lemma asm_matToIx (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (C : Sec5.Cell (Round.shp l) h →
      Matrix (Fin (2 ^ Round.bB l h)) (Fin (2 ^ Round.bB l h)) ℂ) :
    Sec5.asm (fun c => matToIx hl (Nat.le_of_lt hh) (C c)) =
      matToIx hl hh (Matrix.of fun r s =>
        C (⟨r.val % 2 ^ Round.uB l h, Nat.mod_lt _ (by positivity)⟩,
           ⟨s.val % 2 ^ Round.uB l h, Nat.mod_lt _ (by positivity)⟩)
          ⟨r.val / 2 ^ Round.uB l h, div_two_pow_uB_lt hl hh r⟩
          ⟨s.val / 2 ^ Round.uB l h, div_two_pow_uB_lt hl hh s⟩) := by
  ext a b
  set r := (ixFin hl (h + 1) hh).symm a with hr
  set s := (ixFin hl (h + 1) hh).symm b with hs
  have ha : a = ixFin hl (h + 1) hh r := by rw [hr, Equiv.apply_symm_apply]
  have hb : b = ixFin hl (h + 1) hh s := by rw [hs, Equiv.apply_symm_apply]
  rw [ha, hb]
  simp only [matToIx_apply, Equiv.symm_apply_apply, Matrix.of_apply]
  rw [ixFin_succ hl hh r, ixFin_succ hl hh s]
  simp only [Sec5.asm_apply, matToIx_apply, Equiv.symm_apply_apply]

/-- Canonical colour of index `ixFin r` equals the low `hcL l h` bits of `r.val`. -/
lemma nodeColC_ixFin (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (r : Fin (2 ^ Round.bB l (h + 1))) (b : Fin (Round.hcL l h)) :
    Sec2.nodeCol (grpLC hl h) (ixFin hl (h + 1) hh r) b = r.val.testBit b.val := by
  rw [ixFin_succ hl hh r]
  show grpLC hl h ⟨r.val % 2 ^ Round.uB l h, _⟩ b = r.val.testBit b.val
  rw [grpLC_apply, Nat.testBit_mod_two_pow]
  have hle : Round.hcL l h ≤ Round.uB l h := by
    have hsum : Round.hcL l h + Round.jcL l h = Round.uB l h := Round.hc_add_jc hl h
    omega
  have hlt : b.val < Round.uB l h := lt_of_lt_of_le b.isLt hle
  simp [hlt]

/-- Colour predicate in `Fin (2 ^ bB l (h + 1))` coordinates:
`cxor (γ (ixFin r)) (γ (ixFin s)) = t ↔ ((r % 2^hc) ^^^ (s % 2^hc)) = cval t`. -/
lemma nodeColC_cxor_eq_iff (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (r s : Fin (2 ^ Round.bB l (h + 1))) (t : Sec2.Col (Round.hcL l h)) :
    Sec2.cxor (Sec2.nodeCol (grpLC hl h) (ixFin hl (h + 1) hh r))
        (Sec2.nodeCol (grpLC hl h) (ixFin hl (h + 1) hh s)) = t ↔
      (r.val % 2 ^ Round.hcL l h) ^^^ (s.val % 2 ^ Round.hcL l h) = Sec2.cval t := by
  have hlt_lhs : (r.val % 2 ^ Round.hcL l h) ^^^ (s.val % 2 ^ Round.hcL l h) <
      2 ^ Round.hcL l h :=
    CompilerMath.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  have hcval : Sec2.cval t = CompilerMath.maskOfBits t := rfl
  have hlt_rhs : Sec2.cval t < 2 ^ Round.hcL l h := by
    rw [hcval]; exact CompilerMath.maskOfBits_lt t
  constructor
  · intro heq
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < Round.hcL l h
    · rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      simp only [hj, decide_true, Bool.true_and]
      rw [hcval, CompilerMath.testBit_maskOfBits, dif_pos hj]
      have hjb := congrFun heq ⟨j, hj⟩
      simpa only [Sec2.cxor_apply, nodeColC_ixFin hl hh] using hjb
    · have h1 := CompilerMath.testBit_eq_false_of_lt_two_pow
        (lt_of_lt_of_le hlt_lhs (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)))
      have h2 := CompilerMath.testBit_eq_false_of_lt_two_pow
        (lt_of_lt_of_le hlt_rhs (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)))
      rw [h1, h2]
  · intro hxor
    funext b
    simp only [Sec2.cxor_apply, nodeColC_ixFin hl hh]
    have hbit := congrArg (fun n => n.testBit b.val) hxor
    rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      hcval, CompilerMath.testBit_maskOfBits] at hbit
    simpa [b.isLt] using hbit

/-- Exact `cpart` transport through `matToIx`. -/
lemma cpart_matToIx (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (t : Sec2.Col (Round.hcL l h))
    (M : Matrix (Fin (2 ^ Round.bB l (h + 1))) (Fin (2 ^ Round.bB l (h + 1))) ℂ) :
    Sec2.cpart (Sec2.nodeCol (grpLC hl h)) t (matToIx hl hh M) =
      matToIx hl hh (Matrix.of fun r s =>
        if (r.val % 2 ^ Round.hcL l h) ^^^ (s.val % 2 ^ Round.hcL l h) = Sec2.cval t then
          M r s
        else 0) := by
  ext a b
  set r := (ixFin hl (h + 1) hh).symm a with hr
  set s := (ixFin hl (h + 1) hh).symm b with hs
  have ha : a = ixFin hl (h + 1) hh r := by rw [hr, Equiv.apply_symm_apply]
  have hb : b = ixFin hl (h + 1) hh s := by rw [hs, Equiv.apply_symm_apply]
  rw [ha, hb]
  simp only [Sec2.cpart_apply, matToIx_apply, Equiv.symm_apply_apply, Matrix.of_apply,
    nodeColC_cxor_eq_iff hl hh]

/-- Transport of the root `Fin (2 ^ l)` matrix through `toOpFin` and `toIxC`. -/
lemma toIxC_root_toOpFin (hl : 4095 ≤ l) (M : BitWhile.DyadicMat (2 ^ l)) :
    toIxC hl (Depth.kk l + 1)
        (Matrix.reindex (eBitsC hl).symm (eBitsC hl).symm (M.toOpFin l)) =
      matToIx hl le_rfl
        (Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root l).symm))
          (finCongr (congrArg (2 ^ ·) (bB_root l).symm)) M.toMat) := by
  ext a b
  rw [toIxC, Prog.toIx_apply, matToIx_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, BitWhile.DyadicMat.toOpFin,
    Equiv.symm_symm]
  have hEq : ∀ x : Sec5.Ix (Round.shp l) (Depth.kk l + 1),
      ((BitWhile.finBitsEquiv l).symm
        ((eBitsC hl) ((Prog.encI (enc0LC l) (encBLC hl) (Depth.kk l + 1)).symm x))).val =
      ((finCongr (congrArg (2 ^ ·) (bB_root l))) ((ixFin hl (Depth.kk l + 1) le_rfl).symm x)).val := by
    intro x
    set k := (ixFin hl (Depth.kk l + 1) le_rfl).symm x with hk
    have hx : x = ixFin hl (Depth.kk l + 1) le_rfl k := by rw [hk, Equiv.apply_symm_apply]
    rw [hx]
    have hstep : eBitsC hl
        ((Prog.encI (enc0LC l) (encBLC hl) (Depth.kk l + 1)).symm
          (ixFin hl (Depth.kk l + 1) le_rfl k)) =
        BitWhile.finBitsEquiv l (finCongr (congrArg (2 ^ ·) (bB_root l)) k) := by
      unfold ixFin eBitsC eDataC
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      funext j
      simp [Equiv.arrowCongr, BitWhile.finBitsEquiv, Graded.binEnc]
    rw [hstep, Equiv.symm_apply_apply]
  congr 1 <;> apply Fin.ext <;> exact hEq _

end IndexBridge

/-! ## Section 5: Canonical seed family `polyWalshFamC`, `decUC`, `finUnitC`, and probability bounds -/

section CanonicalFamily

variable {l : ℕ}

/-- Canonical computable-layout Walsh seed family for `l ≥ 4095`, using `eWC` in place of
`Round.eW`. -/
noncomputable def polyWalshFamilyC (hl : 4095 ≤ l) : Round.SeedFamily l where
  r h := Walsh.seedLen (8 * Round.tW l) (2 * Round.tW l) (Round.uB l h + Round.bB l h)
  V h s := if hh : h < Depth.kk l + 1 then
      liftOp (eWC hl hh.le)
        (CompilerMath.polyWalshUB (Round.uB l h) (Round.bB l h) (Round.qW_ne_zero hl hh)
          (Round.tW l) s)
    else 1
  V_mem h s := by
    split_ifs with hh
    · exact liftOp_mem_unitaryGroup (eWC hl hh.le).injective
        (CompilerMath.polyWalshUB_mem_unitary _ _ s)
    · exact Submonoid.one_mem _

/-- **Canonical computable-layout Walsh seed family** at every `l : ℕ`. -/
noncomputable def polyWalshFamC (l : ℕ) : Round.SeedFamily l :=
  if hl : 4095 ≤ l then polyWalshFamilyC hl else Round.unitFamily l

lemma polyWalshFamC_eq (hl : 4095 ≤ l) : polyWalshFamC l = polyWalshFamilyC hl := by
  rw [polyWalshFamC, dif_pos hl]

lemma polyWalshFamC_r (hl : 4095 ≤ l) (h : ℕ) :
    (polyWalshFamC l).r h =
      Walsh.seedLen (8 * Round.tW l) (2 * Round.tW l) (Round.uB l h + Round.bB l h) := by
  rw [polyWalshFamC_eq hl]; rfl

lemma polyWalshFamC_r_le (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1) :
    (polyWalshFamC l).r h ≤ 68 * (l + 1) ^ 3 := by
  rw [polyWalshFamC_r hl h]
  have hle : Round.uB l h + Round.bB l h ≤ l + 1 := by
    have := uB_add_bB_le_l hl hh; omega
  exact Walsh.seedLen_le hle

private lemma toIxC_polyWalshFamilyC_eq (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (s : Bits (Fin ((polyWalshFamilyC hl).r h))) :
    toIxC hl (h + 1) ((polyWalshFamilyC hl).V h s) =
      matToIx hl hh
        (Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_succ hl hh)))
          (finCongr (congrArg (2 ^ ·) (bB_succ hl hh)))
          (Matrix.reindex (BitWhile.finBitsEquiv (Round.uB l h + Round.bB l h)).symm
            (BitWhile.finBitsEquiv (Round.uB l h + Round.bB l h)).symm
            (CompilerMath.polyWalshWord (Round.uB l h + Round.bB l h) (Round.qW_ne_zero hl hh)
              (Round.tW l) s))) := by
  have hV : (polyWalshFamilyC hl).V h s =
      liftOp (eWC hl hh.le)
        (CompilerMath.polyWalshUB (Round.uB l h) (Round.bB l h) (Round.qW_ne_zero hl hh)
          (Round.tW l) s) := by
    simp only [polyWalshFamilyC, dif_pos hh]
  rw [hV]
  ext a b
  rw [toIxC, Prog.toIx_apply, liftOp_equiv_apply, matToIx_apply]
  simp only [CompilerMath.polyWalshUB, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  have hbit : ∀ x : Sec5.Ix (Round.shp l) (h + 1),
      Walsh.wireBits (Round.uB l h) (Round.bB l h)
        ((Prog.encI (enc0LC l) (encBLC hl) (h + 1)).symm x ∘ eWC hl hh.le) =
      BitWhile.finBitsEquiv (Round.uB l h + Round.bB l h)
        ((finCongr (congrArg (2 ^ ·) (bB_succ hl hh))).symm ((ixFin hl (h + 1) hh).symm x)) := by
    intro x
    set k := (ixFin hl (h + 1) hh).symm x with hk
    have hx : x = ixFin hl (h + 1) hh k := by rw [hk, Equiv.apply_symm_apply]
    rw [hx]
    have henc : (Prog.encI (enc0LC l) (encBLC hl) (h + 1)).symm (ixFin hl (h + 1) hh k) =
        Equiv.arrowCongr (eDC hl (h + 1) hh) (Equiv.refl Bool)
          (BitWhile.finBitsEquiv (Round.bB l (h + 1)) k) := by
      unfold ixFin
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [henc]
    funext j
    show BitWhile.finBitsEquiv (Round.bB l (h + 1)) k
        ((eDC hl (h + 1) hh).symm (eWC hl hh.le (finSumFinEquiv.symm j))) =
      BitWhile.finBitsEquiv (Round.uB l h + Round.bB l h)
        ((finCongr (congrArg (2 ^ ·) (bB_succ hl hh))).symm k) j
    have hidx : ((eDC hl (h + 1) hh).symm (eWC hl hh.le (finSumFinEquiv.symm j)) : ℕ) = j.val := by
      rw [eDC_succ_eq hl hh]
      simp
    simp only [BitWhile.finBitsEquiv, Equiv.coe_fn_mk, Graded.binEnc, hidx, finCongr_symm,
      finCongr_apply, Fin.val_cast]
  rw [hbit a, hbit b]

/-- Zero-permutation equality: `toIxC` of `(polyWalshFamC l).V h s` is literally `matToIx` of
`polyWalshWord` reindexed by `finBitsEquiv.symm`. -/
theorem toIxC_polyWalshFamC_eq (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (s : Bits (Fin ((polyWalshFamC l).r h))) :
    toIxC hl (h + 1) ((polyWalshFamC l).V h s) =
      matToIx hl hh
        (Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_succ hl hh)))
          (finCongr (congrArg (2 ^ ·) (bB_succ hl hh)))
          (Matrix.reindex (BitWhile.finBitsEquiv (Round.uB l h + Round.bB l h)).symm
            (BitWhile.finBitsEquiv (Round.uB l h + Round.bB l h)).symm
            (CompilerMath.polyWalshWord (Round.uB l h + Round.bB l h) (Round.qW_ne_zero hl hh)
              (Round.tW l) (cast (by rw [polyWalshFamC_r hl h]) s)))) := by
  have key : ∀ (F : Round.SeedFamily l) (hF : F = polyWalshFamilyC hl) (s : Bits (Fin (F.r h))),
      toIxC hl (h + 1) (F.V h s) =
        matToIx hl hh
          (Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_succ hl hh)))
            (finCongr (congrArg (2 ^ ·) (bB_succ hl hh)))
            (Matrix.reindex (BitWhile.finBitsEquiv (Round.uB l h + Round.bB l h)).symm
              (BitWhile.finBitsEquiv (Round.uB l h + Round.bB l h)).symm
              (CompilerMath.polyWalshWord (Round.uB l h + Round.bB l h) (Round.qW_ne_zero hl hh)
                (Round.tW l) (cast (by subst hF; rfl) s)))) := by
    intro F hF s
    subst hF
    exact toIxC_polyWalshFamilyC_eq hl hh s
  exact key (polyWalshFamC l) (polyWalshFamC_eq hl) s

/-- Canonical node of a seed pair, using `toIxC` and `grpLC`. -/
noncomputable def nodeTC {F : Round.SeedFamily l} (hl : 4095 ≤ l) {h : ℕ}
    (sd : Round.SeedPair F h) : Round.Node (Round.shp l) (Round.cbS l) h :=
  ⟨toIxC hl (h + 1) (F.V h sd.1), toIxC hl (h + 1) (F.V h sd.2), Sec2.nodeCol (grpLC hl h)⟩

lemma toIxC_symm_nodeTC {F : Round.SeedFamily l} (hl : 4095 ≤ l) {h : ℕ}
    (sd : Round.SeedPair F h) :
    (toIxC hl (h + 1)).symm (nodeTC hl sd).V = F.V h sd.1 ∧
      (toIxC hl (h + 1)).symm (nodeTC hl sd).W = F.V h sd.2 := by
  simp [nodeTC]

/-- Canonical bases tree of a description. -/
noncomputable def basesTC {F : Round.SeedFamily l} {Lf : Type} (hl : 4095 ≤ l) :
    (h : ℕ) → Round.Tr F Lf h → Round.Bases (Round.shp l) (Round.cbS l) h
  | 0, _ => ()
  | h + 1, x => (nodeTC hl x.1, fun c => basesTC hl h (x.2 c))

lemma toIxC_unitary (hl : 4095 ≤ l) {k : ℕ}
    {M : Op (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) k)}
    (hM : M ∈ Matrix.unitaryGroup _ ℂ) :
    toIxC hl k M ∈ Matrix.unitaryGroup (Sec5.Ix (Round.shp l) k) ℂ :=
  Round.reindex_unitary _ hM

lemma uni_basesTC {F : Round.SeedFamily l} {Lf : Type} (hl : 4095 ≤ l) :
    ∀ (h : ℕ) (x : Round.Tr F Lf h), Round.Uni h (basesTC hl h x)
  | 0, _ => trivial
  | h + 1, x => ⟨toIxC_unitary hl (F.V_mem h x.1.1), toIxC_unitary hl (F.V_mem h x.1.2),
      fun c => uni_basesTC hl h (x.2 c)⟩

lemma colOK_basesTC {F : Round.SeedFamily l} {Lf : Type} (hl : 4095 ≤ l) :
    ∀ (h : ℕ) (x : Round.Tr F Lf h), Round.ColOK (grpLC hl) h (basesTC hl h x)
  | 0, _ => trivial
  | h + 1, x => ⟨rfl, fun c => colOK_basesTC hl h (x.2 c)⟩

/-- Canonical description generated from a seed tree, target, and leaf draw. -/
noncomputable def genDC {F : Round.SeedFamily l} (hl : 4095 ≤ l) (g : ℝ) :
    (h : ℕ) → Round.STree F h → Sec5.Mat (Round.shp l) h → Round.Om (Round.shp l) h →
      Round.FDesc F h
  | 0, _, A, ω => Micro.encLB 7 (Depth.bexp l) (Round.KL l) (Round.nqG (enc0LC l) g A ω)
  | h + 1, S, A, ω =>
    (S.1, fun c => genDC hl g h (S.2 c) (Round.tgt (Round.alS l) (nodeTC hl S.1) A c) (ω c))

/-- Leaf code-length bound predicate for the canonical layout. -/
def LenOKC {F : Round.SeedFamily l} (hl : 4095 ≤ l) (g : ℝ) :
    (h : ℕ) → Round.STree F h → Sec5.Mat (Round.shp l) h → Round.Om (Round.shp l) h → Prop
  | 0, _, A, ω =>
    (Micro.encListB 7 (Depth.bexp l) (Round.nqG (enc0LC l) g A ω)).length ≤ Round.KL l
  | h + 1, S, A, ω =>
    ∀ c, LenOKC hl g h (S.2 c) (Round.tgt (Round.alS l) (nodeTC hl S.1) A c) (ω c)

/-- **Canonical decoded unitary** of a finite description, using `encBLC` directly (zero
dependence on `Round.encBL`). -/
noncomputable def decUC {F : Round.SeedFamily l} (hl : 4095 ≤ l) :
    (h : ℕ) → Round.FDesc F h →
      Op (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h ⊕
        Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) h)
  | 0, x => Micro.csemLB 7 (Depth.bexp l) (Round.gridExp l) (Round.KL l) x
  | h + 1, x => liftOp (Round.eN4 h) (Prog.nodeG4
      (fun p r => decUC hl h (x.2 (encBLC hl h p, encBLC hl h r))) (F.V h x.1.1) (F.V h x.1.2))

theorem decUC_mem_unitaryGroup {F : Round.SeedFamily l} (hl : 4095 ≤ l) :
    ∀ (h : ℕ) (x : Round.FDesc F h), decUC hl h x ∈ Matrix.unitaryGroup _ ℂ
  | 0, x => Micro.csemLB_mem_unitaryGroup 7 (Depth.bexp l) (Round.gridExp l) (Round.KL l) x
  | h + 1, x => by
    unfold decUC
    apply liftOp_mem_unitaryGroup (Round.eN4 h).injective
    exact Prog.nodeG4_mem_unitaryGroup (fun p r => decUC_mem_unitaryGroup hl h _)
      (F.V_mem h _) (F.V_mem h _)

/-- Child-index reindexing bijection bridging `decUC` and `Round.decU` for coherent selection. -/
noncomputable def reindexFDesc {F : Round.SeedFamily l} (hl : 4095 ≤ l) :
    (h : ℕ) → Round.FDesc F h ≃ Round.FDesc F h
  | 0 => Equiv.refl _
  | h + 1 =>
    let perm := (encBLC hl h).symm.trans (Round.encBL hl h)
    Equiv.prodCongr (Equiv.refl _)
      (Equiv.arrowCongr (Equiv.prodCongr perm perm) (reindexFDesc hl h))

/-- `decUC hl h x` equals `Round.decU hl h (reindexFDesc hl h x)`. -/
theorem decUC_eq_decU_reindex {F : Round.SeedFamily l} (hl : 4095 ≤ l) :
    ∀ (h : ℕ) (x : Round.FDesc F h),
      decUC hl h x = Round.decU hl h (reindexFDesc (F := F) hl h x)
  | 0, _ => rfl
  | h + 1, x => by
    show liftOp (Round.eN4 h) (Prog.nodeG4
        (fun p r => decUC hl h (x.2 (encBLC hl h p, encBLC hl h r))) (F.V h x.1.1) (F.V h x.1.2)) =
      liftOp (Round.eN4 h) (Prog.nodeG4
        (fun p r => Round.decU hl h
          ((reindexFDesc (F := F) hl (h + 1) x).2 (Round.encBL hl h p, Round.encBL hl h r)))
        (F.V h x.1.1) (F.V h x.1.2))
    congr 2
    funext p r
    have hchild : (reindexFDesc (F := F) hl (h + 1) x).2 (Round.encBL hl h p, Round.encBL hl h r) =
        reindexFDesc (F := F) hl h (x.2 (encBLC hl h p, encBLC hl h r)) := by
      change reindexFDesc (F := F) hl h
        (x.2 ((encBLC hl h ((Round.encBL hl h).symm (Round.encBL hl h p))),
              (encBLC hl h ((Round.encBL hl h).symm (Round.encBL hl h r))))) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hchild, decUC_eq_decU_reindex hl h]

theorem decUC_genDC {F : Round.SeedFamily l} (hl : 4095 ≤ l) (g : ℝ) :
    ∀ (h : ℕ) (S : Round.STree F h) (A : Sec5.Mat (Round.shp l) h) (ω : Round.Om (Round.shp l) h),
      LenOKC hl g h S A ω →
      decUC hl h (genDC hl g h S A ω) =
        Round.progU4 (m := Round.gridExp l) (enc0LC l) (encBLC hl) g (Round.alS l) h
          (basesTC hl h S) A ω
  | 0, _, A, ω, hL => Micro.csemLB_encLB 7 (Depth.bexp l) (Round.gridExp l) (Round.KL l) _ hL
  | h + 1, S, A, ω, hL => by
    show liftOp (Round.eN4 h) (Prog.nodeG4
        (fun p r => decUC hl h (genDC hl g h (S.2 (encBLC hl h p, encBLC hl h r))
          (Round.tgt (Round.alS l) (nodeTC hl S.1) A (encBLC hl h p, encBLC hl h r))
          (ω (encBLC hl h p, encBLC hl h r)))) (F.V h S.1.1) (F.V h S.1.2)) =
      liftOp (Round.eN4 h) (Prog.nodeG4
        (fun p r => Round.progU4 (m := Round.gridExp l) (enc0LC l) (encBLC hl) g (Round.alS l) h
          (basesTC hl h (S.2 (encBLC hl h p, encBLC hl h r)))
          (Round.tgt (Round.alS l) (nodeTC hl S.1) A (encBLC hl h p, encBLC hl h r))
          (ω (encBLC hl h p, encBLC hl h r)))
        ((toIxC hl (h + 1)).symm (nodeTC hl S.1).V)
        ((toIxC hl (h + 1)).symm (nodeTC hl S.1).W))
    rw [(toIxC_symm_nodeTC hl S.1).1, (toIxC_symm_nodeTC hl S.1).2]
    congr 2
    funext p r
    exact decUC_genDC hl g h _ _ _ (hL _)

/-- **Canonical interface unitary** of a finite description on `Fin q ⊕ Fin (Round.concWork q)`,
using strictly canonical computable bijections (`eUC`, `eDC`, `eWC`, `encBLC`, `eDataC`,
`eWorkC`). -/
noncomputable def finUnitC {q : ℕ} (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    Op (Fin q ⊕ Fin (Round.concWork q)) :=
  if hq : 4095 ≤ q then liftOp (eIfaceC hq) (decUC hq (Depth.kk q + 1) x) else 1

theorem finUnitC_mem {q : ℕ} (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    finUnitC x ∈ Matrix.unitaryGroup (Bits (Fin q ⊕ Fin (Round.concWork q))) ℂ := by
  unfold finUnitC
  split_ifs with hq
  · exact liftOp_mem_unitaryGroup (eIfaceC hq).injective (decUC_mem_unitaryGroup hq _ x)
  · exact one_mem _

/-- Decoded root clean block transported to `Sec5.Mat (Round.shp l) (kk l + 1)` via `toIxC`. -/
noncomputable def decBlockC {F : Round.SeedFamily l} (hl : 4095 ≤ l)
    (x : Round.FDesc F (Depth.kk l + 1)) : Sec5.Mat (Round.shp l) (Depth.kk l + 1) :=
  toIxC hl (Depth.kk l + 1)
    ((Jw (Round.WWL l) (Round.DWL l))ᴴ * decUC hl (Depth.kk l + 1) x *
      Jw (Round.WWL l) (Round.DWL l))

private lemma reindex_eq_iff {α β : Type*} (e : α ≃ β) (X : Matrix β β ℂ) (Y : Matrix α α ℂ) :
    X = Matrix.reindex e e Y ↔ Matrix.reindex e.symm e.symm X = Y := by
  constructor
  · rintro rfl; ext a b; simp [Matrix.reindex_apply]
  · rintro rfl; ext a b; simp [Matrix.reindex_apply]

theorem progBlock_finUnitC_eq_iff {q : ℕ} (hq : 4095 ≤ q)
    (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (B : BitWhile.DyadicMat (2 ^ q)) :
    B.toOpFin q = Precision.progBlock (finUnitC x) ↔
      matToIx hq le_rfl
        (Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
          (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) B.toMat) =
      decBlockC hq x := by
  have hu : finUnitC x = liftOp (eIfaceC hq) (decUC hq (Depth.kk q + 1) x) := by
    unfold finUnitC; rw [dif_pos hq]
  rw [hu, progBlock_liftIfaceC hq, ← toIxC_root_toOpFin hq B, decBlockC,
    reindex_eq_iff (eBitsC hq)]
  exact ⟨fun h => congrArg (toIxC hq (Depth.kk q + 1)) h,
    fun h => (toIxC hq (Depth.kk q + 1)).injective h⟩

/-! ### Leaf mass, code length, and `decBlockC_within` on the canonical layout -/

lemma tot_le_384_C {l : ℕ} (A : Sec5.Mat (Round.shp l) 0)
    (hA : Round.tau (Round.shp l).b A ≤ 2 * Round.lamS l 0) (ω : Sec5.LQ (Round.shp l) → Bool) :
    Prog.tot (Round.nqG (bexp := Depth.bexp l) (enc0LC l) ((1 / 2 : ℝ) ^ Round.gridExp l) A ω) ≤
      384 * (2 ^ Depth.bexp l) ^ 2 := by
  set g : ℝ := (1 / 2 : ℝ) ^ Round.gridExp l with hgdef
  have hg : 0 < g := by positivity
  have hb : ((Round.shp l).b : ℝ) = 2 ^ Depth.bexp l := by simp [Round.shp]
  have hb0 : (0 : ℝ) < (Round.shp l).b := by exact_mod_cast (Round.shp l).hb
  have hsb : 0 < Real.sqrt (Round.shp l).b := Real.sqrt_pos.2 hb0
  have hsb2 : Real.sqrt (Round.shp l).b * Real.sqrt (Round.shp l).b = (Round.shp l).b :=
    Real.mul_self_sqrt hb0.le
  have hgw : Round.lamS l 0 < 128 * Real.sqrt (Round.shp l).b * g := by
    have h1 := (Round.grid_spec l).1
    rw [← one_div] at h1
    have h2 : Round.gridX l = Round.lamS l 0 / (64 * Real.sqrt (Round.shp l).b) := rfl
    rw [h2] at h1
    have h3 : Round.lamS l 0 / (64 * Real.sqrt (Round.shp l).b) < 2 * g := by
      rw [hgdef]; linarith
    rw [div_lt_iff₀ (by positivity)] at h3
    linarith
  have hF : fnorm A ≤ 2 * Round.lamS l 0 * Real.sqrt (Round.shp l).b := by
    unfold Round.tau at hA
    rwa [div_le_iff₀ hsb] at hA
  have hest := Round.tot_le_est (enc0LC l) hg A ω
  rw [Round.card_LQ] at hest
  push_cast at hest
  have hsq : Real.sqrt (2 * ((Round.shp l).b : ℝ) ^ 2) = Real.sqrt 2 * (Round.shp l).b := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hb0.le]
  rw [hsq] at hest
  have hs2 : Real.sqrt 2 ≤ 1.42 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hmain : Real.sqrt 2 * (Round.shp l).b * fnorm A / g ≤
      256 * Real.sqrt 2 * ((Round.shp l).b) ^ 2 := by
    rw [div_le_iff₀ hg]
    calc Real.sqrt 2 * (Round.shp l).b * fnorm A
        ≤ Real.sqrt 2 * (Round.shp l).b * (2 * Round.lamS l 0 * Real.sqrt (Round.shp l).b) := by
          gcongr
      _ ≤ Real.sqrt 2 * (Round.shp l).b *
            (2 * (128 * Real.sqrt (Round.shp l).b * g) * Real.sqrt (Round.shp l).b) := by gcongr
      _ = 256 * Real.sqrt 2 * ((Round.shp l).b) ^ 2 * g := by
          rw [show 2 * (128 * Real.sqrt (Round.shp l).b * g) * Real.sqrt (Round.shp l).b =
            256 * (Real.sqrt (Round.shp l).b * Real.sqrt (Round.shp l).b) * g by ring, hsb2]
          ring
  have htot :
      (Prog.tot (Round.nqG (bexp := Depth.bexp l) (enc0LC l) g A ω) : ℝ) ≤
        384 * ((Round.shp l).b) ^ 2 := by
    have hb2 : 0 ≤ ((Round.shp l).b : ℝ) ^ 2 := by positivity
    nlinarith
  rw [hb] at htot
  exact_mod_cast htot

theorem lenOKC_of_leafTau {F : Round.SeedFamily l} (hl : 4095 ≤ l) :
    ∀ (h : ℕ) (S : Round.STree F h) (A : Sec5.Mat (Round.shp l) h),
      Round.LeafTau (Round.alS l) (2 * Round.lamS l 0) h (basesTC hl h S) A →
      ∀ ω, LenOKC hl ((1 / 2 : ℝ) ^ Round.gridExp l) h S A ω
  | 0, _, _, hA, ω => Micro.length_encListB_le _ _ (tot_le_384_C _ hA ω)
  | h + 1, S, _, hA, ω => fun c => lenOKC_of_leafTau hl h (S.2 c) _ (hA c) (ω c)

theorem massOKC_of_leafTau (hl : 4095 ≤ l) {m : ℕ} {g : ℝ} (hg : g = (1 / 2 : ℝ) ^ m)
    (hgl : g ≤ Round.lamS l 0 / (64 * Real.sqrt (Round.shp l).b)) :
    ∀ (h : ℕ) (B : Round.Bases (Round.shp l) (Round.cbS l) h) (A : Sec5.Mat (Round.shp l) h),
      Round.LeafTau (Round.alS l) (2 * Round.lamS l 0) h B A →
      ∀ ω, Round.MassOK4 (m := m) (enc0LC l) g (Round.alS l) h B A ω
  | 0, _, A, hA, ω => by
    refine Round.leaf_fits (enc0LC l) hg hgl ?_ A hA ω
    have := Depth.mass_small hl
    simp only [Round.shp]
    push_cast
    simp only [Round.lamS, Nat.sub_zero] at this ⊢
    linarith
  | h + 1, B, A, hA, ω => fun c => massOKC_of_leafTau hl hg hgl h (B.2 c) _ (hA c) (ω c)

theorem decBlockC_genDC {F : Round.SeedFamily l} (hl : 4095 ≤ l)
    (S : Round.STree F (Depth.kk l + 1)) (A : Sec5.Mat (Round.shp l) (Depth.kk l + 1))
    (hτ : Round.LeafTau (Round.alS l) (2 * Round.lamS l 0) (Depth.kk l + 1) (basesTC hl _ S) A)
    (ω : Round.Om (Round.shp l) (Depth.kk l + 1)) :
    decBlockC hl (genDC hl (Round.gS l) (Depth.kk l + 1) S A ω) =
      Round.blk (Round.gS l) (Round.alS l) (Depth.kk l + 1) (basesTC hl _ S) A ω := by
  unfold decBlockC
  rw [decUC_genDC hl (Round.gS l) (Depth.kk l + 1) S A ω (lenOKC_of_leafTau hl _ S A hτ ω)]
  exact Round.progU4_block (enc0LC l) (encBLC hl) (Depth.kk l + 1) (grpLC hl)
    (fun k _ p => grpLC_encBLC hl k p) rfl (fun k _ => Round.alS_eq hl k) (Depth.kk l + 1) le_rfl
    _ A ω (uni_basesTC hl _ S) (colOK_basesTC hl _ S)
    (massOKC_of_leafTau hl rfl (Round.gS_le l) _ _ A hτ ω)

/-- This result holds under the hypotheses of `Graded.CompileV3.decBlockC_within`. **Canonical leaf-rounding success bound**: for any fixed seed tree passing the compiler's
absolute envelopes, a fresh draw from `Round.law` yields `‖decBlockC - A‖ ≤ 2⁻¹⁰ / 4` with
probability at least `1/2`. -/
theorem decBlockC_within {F : Round.SeedFamily l} (hl : 4095 ≤ l)
    (S : Round.STree F (Depth.kk l + 1)) (A : Sec5.Mat (Round.shp l) (Depth.kk l + 1))
    (hF : Round.Fixed (Round.alS l) (Round.aS l) (Depth.kk l + 1) (basesTC hl _ S) A)
    (hτ : Round.LeafTau (Round.alS l) (2 * Round.lamS l 0) (Depth.kk l + 1) (basesTC hl _ S) A) :
    1 / 2 ≤ (Round.law (Round.gS l) (Round.alS l) (Depth.kk l + 1) (basesTC hl _ S) A).P
      {ω | ‖decBlockC hl (genDC hl (Round.gS l) (Depth.kk l + 1) S A ω) - A‖ ≤ 2⁻¹ ^ 10 / 4} := by
  have hgpos : 0 < Round.gS l := by unfold Round.gS; positivity
  have h1 := Round.root_within (Round.scales hl) hgpos (Round.gS_le l) le_rfl _ A hF
  have h2 := Round.fl_schedule hl
  rw [Round.lamS_root] at h1
  have e : {ω | ‖decBlockC hl (genDC hl (Round.gS l) (Depth.kk l + 1) S A ω) - A‖ ≤ 2⁻¹ ^ 10 / 4} =
      {ω | ‖Round.blk (Round.gS l) (Round.alS l) (Depth.kk l + 1) (basesTC hl _ S) A ω - A‖ ≤
        2⁻¹ ^ 10 / 4} := by
    ext ω
    simp only [Set.mem_setOf_eq, decBlockC_genDC hl S A hτ ω]
  rw [e]
  linarith

/-! ### Canonical balancing probability `absLocalProbC_polyWalshFamC` -/

/-- Canonical relative tests (Eqs. (92)–(93)) on the node wires using `toIxC`. -/
def RelOKC (hl : 4095 ≤ l) {h : ℕ}
    (V W : Op (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1)))
    (A : Sec5.Mat (Round.shp l) (h + 1)) : Prop :=
  (∀ c, ‖Sec5.blkOf (toIxC hl (h + 1) V * A * (toIxC hl (h + 1) W)ᴴ) c‖ ≤
      16 / Real.sqrt ((Round.shp l).R h) * ‖A‖) ∧
  (∀ c, Round.tau ((Round.shp l).dim h)
      (Sec5.blkOf (toIxC hl (h + 1) V * A * (toIxC hl (h + 1) W)ᴴ) c) ≤
      (1 + 1 / ((l + 1 : ℕ) : ℝ)) / Real.sqrt ((Round.shp l).R h) *
        Round.tau ((Round.shp l).dim (h + 1)) A)

private def phiCC (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) :
    Sec5.Ix (Round.shp l) h ≃ Bits (Fin (Round.bB l h)) :=
  (Prog.encI (enc0LC l) (encBLC hl) h).symm.trans
    (Equiv.arrowCongr (eDC hl h hh).symm (Equiv.refl Bool))

private def phiWC (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) :
    Sec5.Ix (Round.shp l) (h + 1) ≃ Bits (Fin (Round.uB l h) ⊕ Fin (Round.bB l h)) :=
  (Prog.encI (enc0LC l) (encBLC hl) (h + 1)).symm.trans
    (Equiv.arrowCongr (eWC hl hh).symm (Equiv.refl Bool))

private def iotaBC (hl : 4095 ≤ l) (h : ℕ) (i : Fin ((Round.shp l).R h)) :
    Bits (Fin (Round.uB l h)) :=
  (encBLC hl h).symm i ∘ eUC hl h

private lemma phiWC_apply (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1)
    (i : Fin ((Round.shp l).R h)) (x : Sec5.Ix (Round.shp l) h) :
    phiWC hl hh (i, x) = Sum.elim (iotaBC hl h i) (phiCC hl hh x) := by
  funext w
  cases w <;> rfl

private lemma toIxC_liftOp_eWC (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1)
    (M : Op (Fin (Round.uB l h) ⊕ Fin (Round.bB l h))) :
    toIxC hl (h + 1) (liftOp (eWC hl hh) M) =
      Matrix.reindex (phiWC hl hh).symm (phiWC hl hh).symm M := by
  ext a b
  rw [toIxC, Prog.toIx_apply, liftOp_equiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rfl

private lemma blkOf_reindex_phiWC (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1)
    (M : Op (Fin (Round.uB l h) ⊕ Fin (Round.bB l h))) (c : Sec5.Cell (Round.shp l) h) :
    Sec5.blkOf (Matrix.reindex (phiWC hl hh).symm (phiWC hl hh).symm M) c =
      Matrix.reindex (phiCC hl hh).symm (phiCC hl hh).symm
        (cell M (iotaBC hl h c.1) (iotaBC hl h c.2)) := by
  ext x y
  simp only [Sec5.blkOf_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    cell, Matrix.of_apply]
  rw [phiWC_apply, phiWC_apply]

theorem relOKC_prob (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l + 1) {r : ℕ}
    (V : Bits (Fin r) → Op (Fin (Round.uB l h) ⊕ Fin (Round.bB l h)))
    (hP : ∀ A : Op (Fin (Round.uB l h) ⊕ Fin (Round.bB l h)),
      (1 / 2 : ℝ) ≤ ((bitsLaw r).prod (bitsLaw r)).P
        {ω | ∀ i j : Bits (Fin (Round.uB l h)),
          ‖cell (V ω.1 * A * (V ω.2)ᴴ) i j‖ ≤ 16 / Real.sqrt (2 ^ Round.uB l h) * ‖A‖ ∧
          tauNorm (cell (V ω.1 * A * (V ω.2)ᴴ) i j) ≤
            (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ Round.uB l h) * tauNorm A})
    (A : Sec5.Mat (Round.shp l) (h + 1)) :
    (1 / 2 : ℝ) ≤ ((bitsLaw r).prod (bitsLaw r)).P
      {ω | RelOKC hl (liftOp (eWC hl hh) (V ω.1)) (liftOp (eWC hl hh) (V ω.2)) A} := by
  obtain ⟨A', hA'⟩ : ∃ A' : Op (Fin (Round.uB l h) ⊕ Fin (Round.bB l h)),
      A' = Matrix.reindex (phiWC hl hh) (phiWC hl hh) A := ⟨_, rfl⟩
  refine (hP A').trans (FinLaw.P_mono _ ?_)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have hA : Matrix.reindex (phiWC hl hh).symm (phiWC hl hh).symm A' = A := by
    rw [hA']; ext i j; simp [Matrix.reindex_apply]
  have hprod : toIxC hl (h + 1) (liftOp (eWC hl hh) (V ω.1)) * A *
      (toIxC hl (h + 1) (liftOp (eWC hl hh) (V ω.2)))ᴴ =
      Matrix.reindex (phiWC hl hh).symm (phiWC hl hh).symm (V ω.1 * A' * (V ω.2)ᴴ) := by
    rw [toIxC_liftOp_eWC, toIxC_liftOp_eWC, ← hA, conjTranspose_reindex,
      ← Matrix.coe_reindexRingEquiv ℂ (phiWC hl hh).symm, ← map_mul, ← map_mul]
  have hRu : ((Round.shp l).R h : ℝ) = 2 ^ Round.uB l h := by simp [Round.shp]
  have hnA : ‖A'‖ = ‖A‖ := by rw [hA']; exact Round.normB_reindex _ _
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [hprod, blkOf_reindex_phiWC, Round.normB_reindex, hRu, ← hnA]
    exact (hω (iotaBC hl h c.1) (iotaBC hl h c.2)).1
  · have hdh : ((Round.shp l).dim h : ℝ) = (Fintype.card (Bits (Fin (Round.bB l h))) : ℝ) := by
      rw [← Round.card_Ix_bits hl hh, card_Ix]
    have hdh1 : ((Round.shp l).dim (h + 1) : ℝ) =
        (Fintype.card (Bits (Fin (Round.uB l h) ⊕ Fin (Round.bB l h))) : ℝ) := by
      rw [← card_Ix (Round.shp l) (h + 1)]
      exact_mod_cast Fintype.card_congr (phiWC hl hh)
    rw [hprod, blkOf_reindex_phiWC, hRu]
    have := (hω (iotaBC hl h c.1) (iotaBC hl h c.2)).2
    unfold tauNorm at this
    unfold Round.tau
    rw [Round.fnorm_reindex, hdh, hdh1,
      show fnorm A = fnorm A' by rw [hA']; exact (Round.fnorm_reindex _ _).symm]
    push_cast
    exact this

theorem seedProbC_polyWalshFamC (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (A : Sec5.Mat (Round.shp l) (h + 1)) :
    (1 / 2 : ℝ) ≤
      ((bitsLaw ((polyWalshFamC l).r h)).prod (bitsLaw ((polyWalshFamC l).r h))).P
        {sd | RelOKC hl ((polyWalshFamC l).V h sd.1) ((polyWalshFamC l).V h sd.2) A} := by
  rw [polyWalshFamC_eq hl]
  simp only [polyWalshFamilyC, dif_pos hh]
  apply relOKC_prob hl hh.le
    (CompilerMath.polyWalshUB (Round.uB l h) (Round.bB l h) (Round.qW_ne_zero hl hh) (Round.tW l))
  intro B
  have hc := Round.bal_conds hl hh
  have hb : ((l + 1 : ℕ) : ℝ) ^ 5 ≤ (2 : ℝ) ^ Round.bB l h := by exact_mod_cast hc.1
  have hP := CompilerMath.polyWalshUB_cells_prob (u := Round.uB l h) (β := Round.bB l h)
    (Round.qW_ne_zero hl hh) (n := l + 1) (by omega) (Round.walsh_numeric hl hh) hb (by omega) B
  have e : (1 + 1 / ((l : ℝ) + 1)) = 1 + 1 / ((l + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  exact hP

/-- This result holds under the hypotheses of `Graded.CompileV3.absLocalProbC_polyWalshFamC`. **Canonical local acceptance probability**: at any node within the envelopes, two independent
uniform seeds from `polyWalshFamC l` pass the absolute child-envelope tests with probability at
least `1/2`. -/
theorem absLocalProbC_polyWalshFamC (hl : 4095 ≤ l) {h : ℕ} (hh : h < Depth.kk l + 1)
    (A : Sec5.Mat (Round.shp l) (h + 1))
    (hA : ‖A‖ ≤ Round.aS l (h + 1))
    (hτ : Round.tau ((Round.shp l).dim (h + 1)) A ≤ Round.tauS l (h + 1)) :
    (1 / 2 : ℝ) ≤
      ((bitsLaw ((polyWalshFamC l).r h)).prod (bitsLaw ((polyWalshFamC l).r h))).P
        {sd : Round.SeedPair (polyWalshFamC l) h |
          ∀ c, ‖Round.tgt (Round.alS l) (nodeTC hl sd) A c‖ ≤ Round.aS l h ∧
            Round.tau ((Round.shp l).dim h) (Round.tgt (Round.alS l) (nodeTC hl sd) A c) ≤
              Round.tauS l h} := by
  refine (seedProbC_polyWalshFamC hl hh A).trans (FinLaw.P_mono _ ?_)
  intro sd ⟨h1, h2⟩
  have hn : (0 : ℝ) ≤ 1 + 1 / ((l + 1 : ℕ) : ℝ) := by positivity
  exact fun c => ⟨Round.tgt_norm_le hh (nodeTC hl sd) A c (h1 c) hA,
    Round.tau_tgt_le (Depth.al_pos _ _) (Round.tauS_rel hl hh) hn (nodeTC hl sd) A c (h2 c) hτ⟩

end CanonicalFamily

/-! ## Section 6: Finite-coin unbiased dyadic leaf rounding and dyadic contraction bounds -/

section LeafRoundingAndBounds

/-- Exact floor of a dyadic number `a / 2^e` divided by `g = 2^{-m}`:
* if `e ≤ m`: `a * 2^(m - e)` with fractional part `0`;
* if `m < e`: Euclidean quotient `a / 2^(e - m)` with fractional part `(a % 2^(e - m)) / 2^(e - m)`. -/
def dyadicFloorOnGrid (a : ℤ) (e m : ℕ) : ℤ :=
  if e ≤ m then a * (2 : ℤ) ^ (m - e) else a / (2 : ℤ) ^ (e - m)

/-- Exact numerator of the fractional part of `(a / 2^e) / 2^{-m}` over denominator
`2 ^ (e - m)` (equals `0` when `e ≤ m`). -/
def dyadicRemOnGrid (a : ℤ) (e m : ℕ) : ℕ :=
  if e ≤ m then 0 else (a % (2 : ℤ) ^ (e - m)).toNat

lemma dyadicRemOnGrid_lt (a : ℤ) (e m : ℕ) :
    dyadicRemOnGrid a e m < 2 ^ (e - m) := by
  unfold dyadicRemOnGrid
  split_ifs with h
  · positivity
  · have hpos : (0 : ℤ) < (2 : ℤ) ^ (e - m) := by positivity
    have hnn : 0 ≤ a % (2 : ℤ) ^ (e - m) := Int.emod_nonneg a (ne_of_gt hpos)
    have hlt : a % (2 : ℤ) ^ (e - m) < (2 : ℤ) ^ (e - m) := Int.emod_lt_of_pos a hpos
    have h1 : (((a % (2 : ℤ) ^ (e - m)).toNat : ℕ) : ℤ) < ((2 ^ (e - m) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]
      simpa using hlt
    exact Int.ofNat_lt.mp h1

lemma dyadicFloorOnGrid_eq_floor (a : ℤ) (e m : ℕ) :
    dyadicFloorOnGrid a e m = ⌊((a : ℝ) / (2 : ℝ) ^ e) / ((1 / 2 : ℝ) ^ m)⌋ ∧
      ((dyadicRemOnGrid a e m : ℝ) / (2 : ℝ) ^ (e - m)) =
        Int.fract (((a : ℝ) / (2 : ℝ) ^ e) / ((1 / 2 : ℝ) ^ m)) := by
  have hx_eq : ((a : ℝ) / (2 : ℝ) ^ e) / ((1 / 2 : ℝ) ^ m) =
      (a : ℝ) * (2 : ℝ) ^ m / (2 : ℝ) ^ e := by
    have h2e : (2 : ℝ) ^ e ≠ 0 := by positivity
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [_root_.one_div_pow]
    field_simp [h2e, h2m]
  rw [hx_eq]
  unfold dyadicFloorOnGrid dyadicRemOnGrid
  split_ifs with h
  · have hmul : (a : ℝ) * (2 : ℝ) ^ m / (2 : ℝ) ^ e = ((a * (2 : ℤ) ^ (m - e) : ℤ) : ℝ) := by
      have hm : m = e + (m - e) := by omega
      conv_lhs => rw [hm, pow_add]
      push_cast
      have hne : (2 : ℝ) ^ e ≠ 0 := by positivity
      field_simp [hne]
    rw [hmul, Int.floor_intCast, Int.fract_intCast]
    simp
  · set r := e - m
    have hr_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hD_pos : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
    have hdecomp : a = (2 : ℤ) ^ r * (a / (2 : ℤ) ^ r) + a % (2 : ℤ) ^ r :=
      (Int.mul_ediv_add_emod a ((2 : ℤ) ^ r)).symm
    have hrem_nn : 0 ≤ a % (2 : ℤ) ^ r := Int.emod_nonneg a (ne_of_gt hD_pos)
    have hrem_lt : a % (2 : ℤ) ^ r < (2 : ℤ) ^ r := Int.emod_lt_of_pos a hD_pos
    have hrem_cast : (((a % (2 : ℤ) ^ r).toNat : ℕ) : ℝ) = ((a % (2 : ℤ) ^ r : ℤ) : ℝ) := by
      have h1 : (((a % (2 : ℤ) ^ r).toNat : ℕ) : ℤ) = a % (2 : ℤ) ^ r :=
        Int.toNat_of_nonneg hrem_nn
      exact_mod_cast h1
    have hratio : (a : ℝ) * (2 : ℝ) ^ m / (2 : ℝ) ^ e =
        ((a / (2 : ℤ) ^ r : ℤ) : ℝ) + ((a % (2 : ℤ) ^ r).toNat : ℝ) / (2 : ℝ) ^ r := by
      have he : e = m + r := by omega
      conv_lhs => rw [he, pow_add]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
      have hcast : (a : ℝ) = (2 : ℝ) ^ r * ((a / (2 : ℤ) ^ r : ℤ) : ℝ) +
          ((a % (2 : ℤ) ^ r).toNat : ℝ) := by
        rw [hrem_cast]
        have h2 := congrArg (Int.cast : ℤ → ℝ) hdecomp
        simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h2
      rw [hcast]
      field_simp [h2m, h2r]
    rw [hratio]
    have hf0 : 0 ≤ ((a % (2 : ℤ) ^ r).toNat : ℝ) / (2 : ℝ) ^ r := by positivity
    have hf1 : ((a % (2 : ℤ) ^ r).toNat : ℝ) / (2 : ℝ) ^ r < 1 := by
      rw [div_lt_one hr_pos, hrem_cast]
      have h2 : ((a % (2 : ℤ) ^ r : ℤ) : ℝ) < (((2 : ℤ) ^ r : ℤ) : ℝ) := by exact_mod_cast hrem_lt
      simpa using h2
    have hfl : ⌊((a / (2 : ℤ) ^ r : ℤ) : ℝ) + ((a % (2 : ℤ) ^ r).toNat : ℝ) / (2 : ℝ) ^ r⌋ =
        a / (2 : ℤ) ^ r := by
      rw [Int.floor_eq_iff]
      exact ⟨by linarith, by linarith⟩
    refine ⟨hfl.symm, ?_⟩
    rw [Int.fract, hfl]
    ring

/-- Under `bitsLaw r`, the event `binDec r b < rem` has exact probability `rem / 2^r`. -/
theorem bitsLaw_prob_binDec_lt (r rem : ℕ) (hrem : rem ≤ 2 ^ r) :
    (bitsLaw r).P {b | BitWhile.binDec r b < rem} = (rem : ℝ) / (2 : ℝ) ^ r := by
  classical
  unfold FinLaw.P
  simp only [bitsLaw, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun b : Bits (Fin r) => BitWhile.binDec r b < rem)).card =
      rem := by
    have hbij : (Finset.univ.filter (fun b : Bits (Fin r) => BitWhile.binDec r b < rem)).card =
        (Finset.univ.filter (fun i : Fin (2 ^ r) => i.val < rem)).card := by
      refine Finset.card_bij (fun b _ => (BitWhile.finBitsEquiv r).symm b) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb
      · intro b₁ _ b₂ _ h; exact (BitWhile.finBitsEquiv r).symm.injective h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨BitWhile.finBitsEquiv r i, ?_, Equiv.symm_apply_apply _ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitWhile.finBitsEquiv,
          Equiv.coe_fn_mk]
        rw [BitWhile.binDec_binEnc r i]
        exact hi
    rw [hbij]
    have hrange : (Finset.univ.filter (fun i : Fin (2 ^ r) => i.val < rem)).card =
        (Finset.range rem).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.2 hi
      · intro i _ j _ h; exact Fin.ext h
      · intro n hn
        have hn' : n < rem := Finset.mem_range.1 hn
        exact ⟨⟨n, lt_of_lt_of_le hn' hrem⟩, by simp [hn'], rfl⟩
    rw [hrange, Finset.card_range]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.univ.filter (fun b : Bits (Fin r) =>
      b ∈ {b : Bits (Fin r) | BitWhile.binDec r b < rem})).card = rem := by
    simpa only [Set.mem_setOf_eq] using hcard
  rw [hfilt]
  ring

/-- Exact entry magnitude and `maxBitLen` bound for any `DyadicMat` with common exponent `E`
and operator norm bounded by `K`. -/
lemma dyadicMat_abs_le_of_norm {N : ℕ} (M : BitWhile.DyadicMat N) (E K : ℕ)
    (hE : ∀ i j, (M i j).e = E) (hN : ‖M.toMat‖ ≤ (K : ℝ)) (i j : Fin N) :
    (M i j).re.natAbs ≤ K * 2 ^ E ∧ (M i j).im.natAbs ≤ K * 2 ^ E := by
  have hentry : ‖M.toMat i j‖ ≤ ‖M.toMat‖ := by
    let e_j : Fin N → ℂ := fun k => if k = j then 1 else 0
    have hmul : (M.toMat *ᵥ e_j) i = M.toMat i j := by
      simp [Matrix.mulVec, dotProduct, e_j]
    have hnorm_ej : ∑ k : Fin N, ‖e_j k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [e_j]
      · intro k _ hk; simp [e_j, hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hle_sum : ‖M.toMat i j‖ ^ 2 ≤ ∑ k : Fin N, ‖(M.toMat *ᵥ e_j) k‖ ^ 2 := by
      rw [← hmul]
      exact Finset.single_le_sum (f := fun k : Fin N => ‖(M.toMat *ᵥ e_j) k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hsum_le := Graded.sum_norm_sq_mulVec_le M.toMat e_j
    rw [hnorm_ej, mul_one] at hsum_le
    nlinarith [norm_nonneg (M.toMat i j), norm_nonneg M.toMat]
  have hbound : ‖(M i j).toComplex‖ ≤ (K : ℝ) := hentry.trans hN
  have h2E : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
  have hre_le : |(M i j).toComplex.re| ≤ (K : ℝ) :=
    (Complex.abs_re_le_norm _).trans hbound
  have him_le : |(M i j).toComplex.im| ≤ (K : ℝ) :=
    (Complex.abs_im_le_norm _).trans hbound
  have hre_val : (M i j).toComplex.re = ((M i j).re : ℝ) / (2 : ℝ) ^ E := by
    simp only [BitWhile.DyadicC.toComplex, hE i j]
    have hcast : ((2 : ℂ) ^ E) = (((2 : ℝ) ^ E : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.div_ofReal_re, Complex.add_re, Complex.intCast_re,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
    ring
  have him_val : (M i j).toComplex.im = ((M i j).im : ℝ) / (2 : ℝ) ^ E := by
    simp only [BitWhile.DyadicC.toComplex, hE i j]
    have hcast : ((2 : ℂ) ^ E) = (((2 : ℝ) ^ E : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.div_ofReal_im, Complex.add_im, Complex.intCast_im,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre_val, abs_div, abs_of_pos h2E, div_le_iff₀ h2E] at hre_le
  rw [him_val, abs_div, abs_of_pos h2E, div_le_iff₀ h2E] at him_le
  have hcast_re : ((M i j).re.natAbs : ℝ) ≤ ((K * 2 ^ E : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_pow, Int.cast_abs] using hre_le
  have hcast_im : ((M i j).im.natAbs : ℝ) ≤ ((K * 2 ^ E : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_pow, Int.cast_abs] using him_le
  exact ⟨by exact_mod_cast hcast_re, by exact_mod_cast hcast_im⟩

/-- Uniform `maxBitLen` bound for a common-exponent dyadic matrix with operator norm `≤ K`. -/
theorem dyadicMat_maxBitLen_le_of_norm {N : ℕ} (M : BitWhile.DyadicMat N) (E K : ℕ)
    (hE : ∀ i j, (M i j).e = E) (hN : ‖M.toMat‖ ≤ (K : ℝ)) :
    M.maxBitLen ≤ E + K.size + 1 := by
  unfold BitWhile.DyadicMat.maxBitLen
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨hre, him⟩ := dyadicMat_abs_le_of_norm M E K hE hN p.1 p.2
  have hsize : ∀ m : ℕ, m ≤ K * 2 ^ E → m.size ≤ E + K.size := fun m hm => by
    apply Nat.size_le.mpr
    have hK : K < 2 ^ K.size := Nat.size_le.mp le_rfl
    calc m ≤ K * 2 ^ E := hm
      _ < 2 ^ K.size * 2 ^ E := Nat.mul_lt_mul_of_pos_right hK (by positivity)
      _ = 2 ^ (E + K.size) := by rw [← pow_add, add_comm]
  unfold BitWhile.DyadicC.coordBitLen
  rw [hE p.1 p.2]
  have h1 := hsize _ hre
  have h2 := hsize _ him
  omega

/-- Auxiliary exponential dominance: `(q + 1) ^ 16 ≤ 2 ^ q` for `4095 ≤ q`. -/
lemma pow16_le_two_pow {q : ℕ} (hq : 4095 ≤ q) : (q + 1) ^ 16 ≤ 2 ^ q := by
  have hstep : ∀ m : ℕ, 12 ≤ m → 16 * (m + 1) ≤ 2 ^ m - 1 := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = 12 + k := ⟨m - 12, by omega⟩
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 12 + (k + 1) = (12 + k) + 1 by omega, pow_succ]
      have hge : 1 ≤ 2 ^ (12 + k) := Nat.one_le_two_pow
      omega
  set m := Nat.log 2 (q + 1)
  have hm1 : 2 ^ m ≤ q + 1 := Nat.pow_log_le_self 2 (by omega)
  have hm2 : q + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (q + 1)
  have hm12 : 12 ≤ m := by
    by_contra hlt
    have : 2 ^ (m + 1) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdom := hstep m hm12
  calc (q + 1) ^ 16 ≤ (2 ^ (m + 1)) ^ 16 := Nat.pow_le_pow_left hm2.le 16
    _ = 2 ^ (16 * (m + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- For `q ≥ 4095`, a uniform Section 8.2 root bit-length bound independent of input precision `A.maxBitLen`. -/
theorem root_bBot_le_sq {q : ℕ} (hq : 4095 ≤ q) :
    CompilerMath.bBot 2 20 q (Depth.kk q + 1) + 4 ≤ 227329 * (2 ^ q + 1) ^ 2 := by
  have h1 := CompilerMath.bBot_le_nat (C₁ := 2) (C₂ := 20) hq
  have h2 := pow16_le_two_pow hq
  have h3 : 1536 * (126 + 2 + 20) * 2 ^ q * (q + 1) ^ 16 ≤ 227328 * (2 ^ q * 2 ^ q) := by
    calc 1536 * (126 + 2 + 20) * 2 ^ q * (q + 1) ^ 16
        = 227328 * (2 ^ q * (q + 1) ^ 16) := by ring
      _ ≤ 227328 * (2 ^ q * 2 ^ q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
  have h4 : 2 ^ q * 2 ^ q + 4 ≤ (2 ^ q + 1) ^ 2 := by
    have : 4 ≤ 2 ^ q := le_trans (by norm_num : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    nlinarith
  nlinarith

end LeafRoundingAndBounds

/-! ## Section 7: Injective `BitWhile.Val` codecs and `Prop21CompileStatement` -/

section CodecsAndStatement

/-- Injective encoding of the single-program compiler input `(q, A)`. -/
def progInputVal (q : ℕ) (A : BitWhile.DyadicMat (2 ^ q)) : BitWhile.Val :=
  BitWhile.valOfPair (BitWhile.valOfNat q) (BitWhile.valOfDyadicMat A)

theorem progInputVal_inj {q₁ q₂ : ℕ} {A₁ : BitWhile.DyadicMat (2 ^ q₁)}
    {A₂ : BitWhile.DyadicMat (2 ^ q₂)}
    (h : progInputVal q₁ A₁ = progInputVal q₂ A₂) :
    ∃ hq : q₁ = q₂, HEq A₁ A₂ := by
  obtain ⟨hqv, hAv⟩ := BitWhile.valOfPair_inj' h
  have hq : q₁ = q₂ := BitWhile.valOfNat_inj hqv
  subst hq
  exact ⟨rfl, heq_of_eq (BitWhile.valOfDyadicMat_inj hAv)⟩

/-- Injective encoding of a finite program description `Round.FDesc (polyWalshFamC q) h`:
* height `0`: `valOfBits x` (`21 b²` bits);
* height `h + 1`: `valOfTriple (valOfBits s₁) (valOfBits s₂) grid`, where `grid` is an `R × R`
  array of child description encodings. -/
noncomputable def valOfFDesc {q : ℕ} : (h : ℕ) → Round.FDesc (polyWalshFamC q) h → BitWhile.Val
  | 0, x => BitWhile.valOfBits x
  | h + 1, x =>
    BitWhile.valOfTriple
      (BitWhile.valOfBits x.1.1)
      (BitWhile.valOfBits x.1.2)
      (BitWhile.valOfFinVec id
        (fun i : Fin ((Round.shp q).R h) =>
          BitWhile.valOfFinVec (valOfFDesc h) (fun j : Fin ((Round.shp q).R h) => x.2 (i, j))))

theorem valOfFDesc_inj {q : ℕ} :
    ∀ (h : ℕ), Function.Injective (valOfFDesc (q := q) h)
  | 0, x, y, hxy => BitWhile.valOfBits_inj hxy
  | h + 1, x, y, hxy => by
    have ht := @BitWhile.valOfTriple_inj
      (BitWhile.valOfBits x.1.1, BitWhile.valOfBits x.1.2,
        BitWhile.valOfFinVec id
          (fun i : Fin ((Round.shp q).R h) =>
            BitWhile.valOfFinVec (valOfFDesc h) (fun j : Fin ((Round.shp q).R h) => x.2 (i, j))))
      (BitWhile.valOfBits y.1.1, BitWhile.valOfBits y.1.2,
        BitWhile.valOfFinVec id
          (fun i : Fin ((Round.shp q).R h) =>
            BitWhile.valOfFinVec (valOfFDesc h) (fun j : Fin ((Round.shp q).R h) => y.2 (i, j))))
      hxy
    have hs1 : x.1.1 = y.1.1 := BitWhile.valOfBits_inj (congrArg Prod.fst ht)
    have hs2 : x.1.2 = y.1.2 := BitWhile.valOfBits_inj (congrArg (fun p => p.2.1) ht)
    have hgrid :
        (fun i : Fin ((Round.shp q).R h) =>
          BitWhile.valOfFinVec (valOfFDesc h) (fun j : Fin ((Round.shp q).R h) => x.2 (i, j))) =
        (fun i : Fin ((Round.shp q).R h) =>
          BitWhile.valOfFinVec (valOfFDesc h) (fun j : Fin ((Round.shp q).R h) => y.2 (i, j))) :=
      BitWhile.valOfFinVec_inj (fun _ _ e => e) (congrArg (fun p => p.2.2) ht)
    apply Prod.ext
    · exact Prod.ext hs1 hs2
    · funext c
      have hi := congrFun hgrid c.1
      have hj := BitWhile.valOfFinVec_inj (valOfFDesc_inj h) hi
      exact congrFun hj c.2

lemma bitLen_valOfFDesc_le {q : ℕ} (hq : 4095 ≤ q) :
    ∀ (h : ℕ), h ≤ Depth.kk q + 1 → ∀ (x : Round.FDesc (polyWalshFamC q) h),
      (valOfFDesc h x).bitLen ≤ (85 + 5 * h) * (2 ^ Round.bB q h) ^ 2
  | 0, _, x => by
    have h1 : (valOfFDesc 0 x).bitLen ≤ 1 + 4 * Round.KL q := BitWhile.bitLen_valOfBits_le x
    have h2 : 1 ≤ (2 ^ Depth.bexp q) ^ 2 :=
      Nat.one_le_pow _ _ (Nat.one_le_two_pow)
    rw [bB_zero]
    unfold Round.KL at h1
    omega
  | h + 1, hh, x => by
    have ih : ∀ c : Sec5.Cell (Round.shp q) h,
        (valOfFDesc h (x.2 c)).bitLen ≤ (85 + 5 * h) * (2 ^ Round.bB q h) ^ 2 :=
      fun c => bitLen_valOfFDesc_le hq h (by omega) (x.2 c)
    set R := (Round.shp q).R h with hRdef
    set N := 2 ^ Round.bB q h with hNdef
    set N' := 2 ^ Round.bB q (h + 1) with hN'def
    have hR_eq : R = 2 ^ Round.uB q h := rfl
    have hRN : R * N = N' := by
      rw [hR_eq, hNdef, hN'def, ← pow_add, bB_succ hq hh]
    have hRN2 : R ^ 2 * N ^ 2 = N' ^ 2 := by
      rw [← mul_pow, hRN]
    have hr_bd := polyWalshFamC_r_le hq hh
    have hs1 := BitWhile.bitLen_valOfBits_le x.1.1
    have hs2 := BitWhile.bitLen_valOfBits_le x.1.2
    have hseeds : (BitWhile.valOfBits x.1.1).bitLen + (BitWhile.valOfBits x.1.2).bitLen + 4 ≤
        N' ^ 2 := by
      have hb1 : (q + 1) ^ 5 ≤ 2 ^ Depth.bexp q := Depth.pow_five_le q
      have hb2 : 2 ^ Depth.bexp q ≤ N' :=
        Nat.pow_le_pow_right (by norm_num) (bexp_le_bB hq hh)
      have hb3 : (q + 1) ^ 5 ≤ N' := hb1.trans hb2
      have hq3 : 544 * (q + 1) ^ 3 + 6 ≤ (q + 1) ^ 5 := by
        have hq4096 : 4096 ≤ q + 1 := by omega
        have hsq : 545 ≤ (q + 1) ^ 2 := by nlinarith
        have hmul : 545 * (q + 1) ^ 3 ≤ (q + 1) ^ 2 * (q + 1) ^ 3 :=
          Nat.mul_le_mul_right _ hsq
        have hpow : (q + 1) ^ 2 * (q + 1) ^ 3 = (q + 1) ^ 5 := by ring
        have h6 : 6 ≤ (q + 1) ^ 3 := by nlinarith
        omega
      have hN1 : 1 ≤ N' := Nat.one_le_two_pow
      have hNsq : N' ≤ N' ^ 2 := by nlinarith
      omega
    have hrow : ∀ i : Fin R,
        (BitWhile.valOfFinVec (valOfFDesc h) (fun j : Fin R => x.2 (i, j))).bitLen ≤
          1 + R * (1 + (85 + 5 * h) * N ^ 2) := fun i =>
      BitWhile.bitLen_valOfFinVec_le (fun j => ih (i, j))
    have hgrid :
        (BitWhile.valOfFinVec id
          (fun i : Fin R =>
            BitWhile.valOfFinVec (valOfFDesc h) (fun j : Fin R => x.2 (i, j)))).bitLen ≤
          1 + R * (1 + (1 + R * (1 + (85 + 5 * h) * N ^ 2))) :=
      BitWhile.bitLen_valOfFinVec_le (enc := id) hrow
    have hgrid_simp :
        1 + R * (1 + (1 + R * (1 + (85 + 5 * h) * N ^ 2))) ≤
          4 * N' ^ 2 + (85 + 5 * h) * N' ^ 2 := by
      have hRpos : 1 ≤ R := by rw [hR_eq]; exact Nat.one_le_two_pow
      have hNpos : 1 ≤ N := Nat.one_le_two_pow
      have hR_le_N' : R ≤ N' := by rw [← hRN]; exact Nat.le_mul_of_pos_right R hNpos
      have hR2_le : R ^ 2 ≤ N' ^ 2 := Nat.pow_le_pow_left hR_le_N' 2
      have hexp : 1 + R * (1 + (1 + R * (1 + (85 + 5 * h) * N ^ 2))) =
          1 + 2 * R + R ^ 2 + (85 + 5 * h) * (R ^ 2 * N ^ 2) := by ring
      rw [hexp, hRN2]
      nlinarith
    simp only [valOfFDesc, BitWhile.bitLen_valOfTriple]
    linarith

/-- Injective encoding of the single-program compiler output `(x, B)`. -/
noncomputable def progOutputVal {q : ℕ} (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (B : BitWhile.DyadicMat (2 ^ q)) : BitWhile.Val :=
  BitWhile.valOfPair (valOfFDesc (Depth.kk q + 1) x) (BitWhile.valOfDyadicMat B)

theorem progOutputVal_inj {q : ℕ} :
    Function.Injective
      (fun p : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1) × BitWhile.DyadicMat (2 ^ q) =>
        progOutputVal p.1 p.2) := by
  rintro ⟨x₁, B₁⟩ ⟨x₂, B₂⟩ h
  obtain ⟨hx, hB⟩ := BitWhile.valOfPair_inj' h
  exact Prod.ext (valOfFDesc_inj (Depth.kk q + 1) hx) (BitWhile.valOfDyadicMat_inj hB)

/-- **Proposition 3.1(iii), first sentence, for `q ≥ 4095` and dyadic `‖A‖ ≤ 2⁻¹⁰`. Single-program Las Vegas compiler specification**: one finite randomized
`BitWhile` program halts with probability `1` in expected polynomial bit time and outputs a
certified pair `(x, B)` whose exact dyadic block `B` equals the clean block of `finUnitC x` and
lies within `c / 4 = 2⁻¹⁰ / 4` of the input target `A`. -/
def Prop21CompileStatement : Prop :=
  ∃ (a : BitWhile.RandomProg) (k : ℕ),
    ∀ (q : ℕ) (hq : 4095 ≤ q) (A : BitWhile.DyadicMat (2 ^ q)),
      ‖A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 →
      let inp := progInputVal q A
      BitWhile.termProb a inp = 1 ∧
      BitWhile.expectedCost a inp ≤ (BitWhile.polyBd k (2 ^ q + A.maxBitLen) : ENNReal) ∧
      ∀ y : BitWhile.Val, 0 < BitWhile.haltProb a inp y →
        ∃ (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
          (B : BitWhile.DyadicMat (2 ^ q)),
          y = progOutputVal x B ∧
          B.toOpFin q = Precision.progBlock (finUnitC x) ∧
          ‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4

end CodecsAndStatement

end Graded.CompileV3
