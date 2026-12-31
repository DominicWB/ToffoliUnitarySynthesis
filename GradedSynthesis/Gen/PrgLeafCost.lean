import GradedSynthesis.Gen.PrgLeaf

/-!
# The cost, size and work of the description of a leaf-level call (Theorem 2.2)

Explicit bounds for the generator `leafCR` of `Gen/PrgLeaf.lean`, the description of the
leaf-level call `Lf.circ (Micro.decPB B bexp m K) D` (Section 7.1), with a numbering `wR` of the
canonical wires costing at most `cw` on their ranks with numbers below `2^Z`, the bits `dR` of
the leaf strings costing at most `cd` on their ranks, and every operand below `2^Z` (`LfZ`):

* `peel`, `peel_addN`, `peel_mulC`, `peel_subC`, `peel_pure`: the cost of a counted computation
  bounded step by step;
* `lfBaseR_cost_le`, `lfRestR_cost_le`, `lfOffR_cost_le` (the offsets), `placeR_cost_le` (the
  placement on ranks), `entR_cost_le`, `tabR_cost_le` (the table of a rule), `offListR_cost_le`,
  `lfRuleR_cost_le` (a rule, bound `ruleCost`), `leafCallR_cost_le` (the selected leaf call,
  bound `callCost`) and **`leafCR_cost_le`**;
* `lfRuleR_size_le` (the size of a rule, bound `ruleSize`), **`leafCR_size_le`** (the size
  `Prg.size` of the description, bound `leafSize`) and **`leafCR_work_le`** (the work `Prg.work`
  of the controller on it, bound `leafWork` with the cost bound `CRule.cbound` of the
  corrections, monotone by `cbound_mono`).
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Gen

open Exec

namespace PrgLeaf

open _root_.Graded.LeafCall (wd)
open _root_.Graded.Micro.SLP (stepLen)

/-! ### Bounding a counted computation step by step -/

/-- One step of a counted computation: its cost and value. -/
lemma peel {α β : Type} {x : Cnt α} {k : α → Cnt β} {v : α} {c R cx : ℕ} (hv : x.val = v)
    (hx : x.cost ≤ cx) (h : (k v).cost + (c + cx) ≤ R) : (x >>= k).cost + c ≤ R := by
  rw [cost_bind, hv]; omega

/-- A counted sum of operands below `2^Z`. -/
lemma peel_addN (Z : ℕ) {β : Type} {k : ℕ → Cnt β} {a b c R : ℕ} (ha : a < 2 ^ Z)
    (hb : b < 2 ^ Z) (h : (k (a + b)).cost + (c + cB Z) ≤ R) : (addN a b >>= k).cost + c ≤ R :=
  peel rfl (cN_le_cB ha hb) h

/-- A counted product of operands below `2^Z`. -/
lemma peel_mulC (Z : ℕ) {β : Type} {k : ℕ → Cnt β} {a b c R : ℕ} (ha : a < 2 ^ Z)
    (hb : b < 2 ^ Z) (h : (k (a * b)).cost + (c + cB Z) ≤ R) : (mulC a b >>= k).cost + c ≤ R :=
  peel rfl (cN_le_cB ha hb) h

/-- A counted difference of operands below `2^Z`. -/
lemma peel_subC (Z : ℕ) {β : Type} {k : ℕ → Cnt β} {a b c R : ℕ} (ha : a < 2 ^ Z)
    (hb : b < 2 ^ Z) (h : (k (a - b)).cost + (c + cB Z) ≤ R) : (subC a b >>= k).cost + c ≤ R :=
  peel rfl (cN_le_cB ha hb) h

/-- The end of a counted computation. -/
lemma peel_pure {α : Type} {a : α} {c R : ℕ} (h : c ≤ R) : (pure a : Cnt α).cost + c ≤ R := by
  rw [cost_pure]; omega

/-! ### Operand bounds -/

section Bounds

variable (B bexp m K Lr Lc Li ah al : ℕ)

/-- The number of the interpreter's temporaries. -/
local notation "TL" => _root_.Graded.Micro.tL bexp m K

/-- The number of wires of the read-only workspace. -/
local notation "RX" =>
  Rk.card (_root_.Graded.Level.Lf.RoX Lr Lc Li (_root_.Graded.Level.Lf.kw ah al K))

/-- The number of wires of the selected leaf call. -/
local notation "NS" => Rk.card (_root_.Graded.Level.Lf.LfW bexp m K Lr Lc Li ah al)

/-- The number of wires of the selected leaf call: interpreter, workspace, label, address, ports,
low indicators and the two resources. -/
lemma card_LfW : NS = 2 + (K + (m + 1 + bexp)) + TL + RX + (Lr + Lc + Li + (ah + (al +
    (wd ah al K + (wd ah al K + (2 ^ al + (wd ah al K + wd ah al K +
      (wd ah al K + wd ah al K)))))))) := rfl

/-- The canonical wires of a leaf-level call are as many as the wires of its selected leaf call. -/
lemma card_LfCW : Rk.card (_root_.Graded.Level.Lf.LfCW bexp m K Lr Lc Li ah al) = NS := by
  have e : Rk.card (_root_.Graded.Level.Lf.LfCW bexp m K Lr Lc Li ah al) =
      Lr + (Lc + Li) + RX + (ah + al) + (2 + (m + 1 + bexp + (2 * (wd ah al K + wd ah al K) +
        (K + TL + (wd ah al K + (wd ah al K + 2 ^ al)))))) := rfl
  rw [e, card_LfW]
  omega

/-- **The operand bound of a leaf-level call**: six times the number of wires of the selected
leaf call plus `6 K + 2` below `2^Z`, the operand bounds of the lookups (`XorLk.LkZ`) and of the
leaf circuit (`Micro.LeafZ`), and addresses of `ah + al < Z` bits. -/
def LfZ (Z : ℕ) : Prop :=
  6 * NS + 6 * K + 2 < 2 ^ Z ∧ XorLk.LkZ (Lr + Lc + Li) ah al K Z ∧
    Micro.LeafZ B bexp m K Z ∧ ah + al < Z

/-- An exponent whose power of two is below `2^Z` is below `Z`. -/
lemma lt_of_two_pow_lt {a Z : ℕ} (h : 2 ^ a < 2 ^ Z) : a < Z :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).1 h

/-- A counted power of two with exponent below `Z`. -/
lemma pow2C_le {Z : ℕ} (k : ℕ) (hk : k < Z) : (pow2C k).cost ≤ k * cB Z :=
  (pow2C_cost_le k).trans (Nat.mul_le_mul_left _ (cB_mono hk))

end Bounds

/-! ### The offsets and the placement -/

section Offsets

variable {B bexp m K Lr Lc Li ah al : ℕ}

/-- **The cost of the widths and sizes**: at most `Lr + Lc + Li + 2 ah + 2 al + 40`
operations. -/
theorem lfBaseR_cost_le {Z : ℕ} (hZ : LfZ B bexp m K Lr Lc Li ah al Z) :
    (lfBaseR bexp m K Lr Lc Li ah al).cost ≤ (Lr + Lc + Li + 2 * ah + 2 * al + 40) * cB Z := by
  obtain ⟨hN, ⟨-, hL2, hL3⟩, ⟨-, hLf⟩, -⟩ := hZ
  have hNS := card_LfW bexp m K Lr Lc Li ah al
  have hRX := card_RoX K Lr Lc Li ah al
  have hnp := np_eq bexp m K
  have hw1 := XorLk.two_pow_le_wd ah al K
  have hw2 := XorLk.two_pow_mul_le_wd ah al K
  have hnD := Micro.nD_eq_stepLen bexp m K
  have hk2 : Prog.k2 bexp = 2 * bexp + 1 := rfl
  have hsl : stepLen (Prog.k2 bexp) m = 13 + 7 * m + 4 * Prog.k2 bexp := rfl
  have p1 := Nat.two_pow_pos Lr
  have p2 := Nat.two_pow_pos Lc
  have p3 := Nat.two_pow_pos Li
  have p4 := Nat.two_pow_pos ah
  have p5 := Nat.two_pow_pos al
  have hLi : 2 ^ Li ≤ 2 ^ Lr * 2 ^ Li := Nat.le_mul_of_pos_left _ p1
  have hb : Lr + Lc + Li + ah + al + wd ah al K + wd ah al K + 2 ^ Lr + 2 ^ Lc + 2 ^ Li +
      2 ^ al + 2 ^ Lr * 2 ^ Li + 2 ^ Lc * (wd ah al K + wd ah al K + 1) + K + m + bexp +
      (Micro.iwOff bexp m K).card + 5 < 2 ^ Z := by omega
  have eLr : Lr < Z := lt_of_two_pow_lt (by omega)
  have eLc : Lc < Z := lt_of_two_pow_lt (by omega)
  have eLi : Li < Z := lt_of_two_pow_lt (by omega)
  have hwZ : 2 ^ ah + 2 ^ al * K < 2 ^ Z := by omega
  have hsZ : stepLen (Prog.k2 bexp) m * K + stepLen (Prog.k2 bexp) m + 4 < 2 ^ Z := by omega
  have hiZ : K + m + _root_.Graded.Micro.nD bexp m K + 5 * bexp + 4 < 2 ^ Z := by omega
  clear hN hNS hRX hnp hw1 hw2 hnD hk2 hsl hLi hLf
  rw [← Nat.add_zero (lfBaseR bexp m K Lr Lc Li ah al).cost]
  unfold lfBaseR
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel (LeafCall.wdR_val ah al K) (LeafCall.wdR_cost_le ah al K hwZ hL2 hL3) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel (pow2C_val Lr) (pow2C_le Lr eLr) ?_
  refine peel (pow2C_val Lc) (pow2C_le Lc eLc) ?_
  refine peel (pow2C_val Li) (pow2C_le Li eLi) ?_
  refine peel (pow2C_val ah) (pow2C_le (Z := Z) ah (by omega)) ?_
  refine peel (pow2C_val al) (pow2C_le (Z := Z) al (by omega)) ?_
  refine peel_mulC Z (by omega) (by omega) ?_
  refine peel_mulC Z (by omega) (by omega) ?_
  refine peel_mulC Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel (Micro.nDR_val bexp m K) (Micro.nDR_cost_le (Z := Z) bexp m K hsZ) ?_
  refine peel (Micro.iwOffR_val bexp m K) (Micro.iwOffR_cost_le (Z := Z) bexp m K _ hiZ) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_pure ?_
  have e1 : (Lr + Lc + Li + 2 * ah + 2 * al + 40) * cB Z = Lr * cB Z + Lc * cB Z + Li * cB Z +
      2 * (ah * cB Z) + 2 * (al * cB Z) + 40 * cB Z := by ring
  have e2 : (ah + al + 2) * cB Z = ah * cB Z + al * cB Z + 2 * cB Z := by ring
  omega

/-- The operand bound of the offsets from the widths and sizes. -/
def restT (K : ℕ) (b : LfBase) : ℕ :=
  2 * (b.np + b.pr + b.pc + b.nG + b.nW + b.ww + b.L + b.li + b.w + b.w + b.pl + b.qL + b.ww +
    b.ww + K + 4)

/-- **The cost of the offsets from the widths and sizes**: `24` operations. -/
theorem lfRestR_cost_le {Z : ℕ} (K : ℕ) (b : LfBase) (hb : restT K b < 2 ^ Z) :
    (lfRestR K b).cost ≤ 24 * cB Z := by
  unfold restT at hb
  rw [← Nat.add_zero (lfRestR K b).cost]
  unfold lfRestR
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_subC Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_subC Z (by omega) (by omega) ?_
  refine peel_addN Z (by omega) (by omega) ?_
  refine peel_pure ?_
  omega

/-- **The cost of the offsets**: at most `Lr + Lc + Li + 2 ah + 2 al + 64` operations. -/
theorem lfOffR_cost_le {Z : ℕ} (hZ : LfZ B bexp m K Lr Lc Li ah al Z) :
    (lfOffR bexp m K Lr Lc Li ah al).cost ≤ (Lr + Lc + Li + 2 * ah + 2 * al + 64) * cB Z := by
  have h1 := lfBaseR_cost_le hZ
  obtain ⟨hN, -, -, -⟩ := hZ
  have hNS := card_LfW bexp m K Lr Lc Li ah al
  have hRX := card_RoX K Lr Lc Li ah al
  have hnp := np_eq bexp m K
  have p1 := Nat.two_pow_pos Lr
  have p2 := Nat.two_pow_pos Lc
  have p3 := Nat.two_pow_pos Li
  have p5 := Nat.two_pow_pos al
  have hLi : 2 ^ Li ≤ 2 ^ Lr * 2 ^ Li := Nat.le_mul_of_pos_left _ p1
  have hb : restT K (lfBaseR bexp m K Lr Lc Li ah al).val < 2 ^ Z := by
    simp only [restT, lfBaseR, val_bind, addN_val, mulC_val, pow2C_val, val_pure,
      LeafCall.wdR_val, Micro.nDR_val, Micro.iwOffR_val]
    omega
  have h2 := lfRestR_cost_le K _ hb
  simp only [lfOffR, cost_bind]
  have e : (Lr + Lc + Li + 2 * ah + 2 * al + 64) * cB Z =
      (Lr + Lc + Li + 2 * ah + 2 * al + 40) * cB Z + 24 * cB Z := by ring
  omega


/-- **The cost of the placement on ranks**: at most seven operations on numbers below `2^Z`. -/
theorem placeR_cost_le {Z : ℕ} (o : LfOff) (r : ℕ) (hr : r < 2 ^ Z) (h2 : 2 < 2 ^ Z)
    (ho : o.np < 2 ^ Z ∧ o.sPer < 2 ^ Z ∧ o.sTmp < 2 ^ Z ∧ o.s0 < 2 ^ Z ∧ o.sLi < 2 ^ Z ∧
      o.sLk < 2 ^ Z ∧ o.sRes < 2 ^ Z ∧ o.L < 2 ^ Z ∧ o.R < 2 ^ Z ∧ o.bMd < 2 ^ Z ∧
      o.bPer < 2 ^ Z ∧ o.bRes < 2 ^ Z ∧ o.bSc < 2 ^ Z ∧ o.bTmp < 2 ^ Z ∧ o.bLk < 2 ^ Z) :
    (placeR o r).cost ≤ 7 * cB Z := by
  obtain ⟨h1, h3, h4, h5, h6, h7, h8, g1, g2, g3, g4, g5, g6, g7, g8⟩ := ho
  have e1 : cN r o.np ≤ cB Z := cN_le_cB hr h1
  have e2 : cN r 2 ≤ cB Z := cN_le_cB hr h2
  have e3 : cN r o.sPer ≤ cB Z := cN_le_cB hr h3
  have e4 : cN r o.sTmp ≤ cB Z := cN_le_cB hr h4
  have e5 : cN r o.s0 ≤ cB Z := cN_le_cB hr h5
  have e6 : cN r o.sLi ≤ cB Z := cN_le_cB hr h6
  have e7 : cN r o.sLk ≤ cB Z := cN_le_cB hr h7
  have e8 : cN r o.sRes ≤ cB Z := cN_le_cB hr h8
  have f1 : cN o.bMd r ≤ cB Z := cN_le_cB g3 hr
  have f2 : cN o.bSc (r - 2) ≤ cB Z := cN_le_cB g6 (by omega)
  have f3 : cN o.bPer (r - o.sPer) ≤ cB Z := cN_le_cB g4 (by omega)
  have f4 : cN o.bTmp (r - o.sTmp) ≤ cB Z := cN_le_cB g7 (by omega)
  have f5 : cN o.L (r - o.np) ≤ cB Z := cN_le_cB g1 (by omega)
  have f6 : cN o.R (r - o.sLi) ≤ cB Z := cN_le_cB g2 (by omega)
  have f7 : cN o.bLk (r - o.sLk) ≤ cB Z := cN_le_cB g8 (by omega)
  have f8 : cN o.bRes (r - o.sRes) ≤ cB Z := cN_le_cB g5 (by omega)
  unfold placeR
  by_cases c1 : r < o.np
  · by_cases c2 : r < 2
    · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true c1, decide_eq_true c2, ↓reduceIte,
        addN_cost]
      omega
    · by_cases c3 : r < o.sPer
      · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true c1, decide_eq_false c2,
          decide_eq_true c3, ↓reduceIte, Bool.false_eq_true, subC_cost, subC_val, addN_cost]
        omega
      · by_cases c4 : r < o.sTmp
        · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true c1, decide_eq_false c2,
            decide_eq_false c3, decide_eq_true c4, ↓reduceIte, Bool.false_eq_true, subC_cost,
            subC_val, addN_cost]
          omega
        · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true c1, decide_eq_false c2,
            decide_eq_false c3, decide_eq_false c4, ↓reduceIte, Bool.false_eq_true, subC_cost,
            subC_val, addN_cost]
          omega
  · by_cases c5 : r < o.s0
    · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_false c1, decide_eq_true c5,
        ↓reduceIte, Bool.false_eq_true, subC_cost, subC_val, addN_cost]
      omega
    · by_cases c6 : r < o.sLi
      · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_false c1, decide_eq_false c5,
          decide_eq_true c6, ↓reduceIte, Bool.false_eq_true, subC_cost]
        omega
      · by_cases c7 : r < o.sLk
        · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_false c1, decide_eq_false c5,
            decide_eq_false c6, decide_eq_true c7, ↓reduceIte, Bool.false_eq_true, subC_cost,
            subC_val, addN_cost]
          omega
        · by_cases c8 : r < o.sRes
          · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_false c1, decide_eq_false c5,
              decide_eq_false c6, decide_eq_false c7, decide_eq_true c8, ↓reduceIte,
              Bool.false_eq_true, subC_cost, subC_val, addN_cost]
            omega
          · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_false c1, decide_eq_false c5,
              decide_eq_false c6, decide_eq_false c7, decide_eq_false c8, ↓reduceIte,
              Bool.false_eq_true, subC_cost, subC_val, addN_cost]
            omega

section Lf

/-- The wires of the selected leaf call of a leaf-level call. -/
local notation "LW" => _root_.Graded.Level.Lf.LfW bexp m K Lr Lc Li ah al

/-- The canonical wires of a leaf-level call. -/
local notation "LC" => _root_.Graded.Level.Lf.LfCW bexp m K Lr Lc Li ah al

/-- The offsets. -/
local notation "𝒪" => lfOff bexp m K Lr Lc Li ah al

/-- **The offsets of a leaf-level call are below `2^Z`.** -/
lemma lfOff_lt {Z : ℕ} (hZ : LfZ B bexp m K Lr Lc Li ah al Z) :
    (𝒪).np < 2 ^ Z ∧ (𝒪).sPer < 2 ^ Z ∧ (𝒪).sTmp < 2 ^ Z ∧ (𝒪).s0 < 2 ^ Z ∧
      (𝒪).sLi < 2 ^ Z ∧ (𝒪).sLk < 2 ^ Z ∧ (𝒪).sRes < 2 ^ Z ∧ (𝒪).L < 2 ^ Z ∧
      (𝒪).R < 2 ^ Z ∧ (𝒪).bMd < 2 ^ Z ∧ (𝒪).bPer < 2 ^ Z ∧ (𝒪).bRes < 2 ^ Z ∧
      (𝒪).bSc < 2 ^ Z ∧ (𝒪).bTmp < 2 ^ Z ∧ (𝒪).bLk < 2 ^ Z := by
  obtain ⟨hN, -, -, -⟩ := hZ
  have hNS := card_LfW bexp m K Lr Lc Li ah al
  have p5 := Nat.two_pow_pos al
  rw [lfOff_np', lfOff_sPer, lfOff_sTmp, lfOff_s0', lfOff_sLi, lfOff_sLk, lfOff_sRes, lfOff_L,
    lfOff_R, lfOff_bMd, lfOff_bPer, lfOff_bRes, lfOff_bSc, lfOff_bTmp, lfOff_bLk]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The placement on ranks maps the ranks of the wires of the selected leaf call to ranks of
canonical wires. -/
lemma placeR_lt (r : ℕ) (hr : r < Rk.card LW) : (placeR 𝒪 r).val < Rk.card LC := by
  have h := placeR_val (bexp := bexp) (m := m) (K := K) (Lr := Lr) (Lc := Lc) (Li := Li)
    (ah := ah) (al := al) (Rk.unrk ⟨r, hr⟩ : LW)
  rw [Rk.rk_unrk] at h
  rw [show r = ((⟨r, hr⟩ : Fin (Rk.card LW)) : ℕ) from rfl, h]
  exact (Rk.rk _).isLt

/-- **The numbering of the wires of the selected leaf call through the placement** costs at most
`7 cB Z + cw` on their ranks. -/
lemma thenR_placeR_cost_le {Z : ℕ} (hZ : LfZ B bexp m K Lr Lc Li ah al Z) (wR : ℕ → Cnt ℕ)
    (cw : ℕ) (hw : ∀ r, r < Rk.card LC → (wR r).cost ≤ cw) (r : ℕ) (hr : r < Rk.card LW) :
    (Micro.thenR (placeR 𝒪) wR r).cost ≤ 7 * cB Z + cw := by
  have hN := hZ.1
  rw [Micro.thenR_cost]
  have h1 := placeR_cost_le 𝒪 r (by omega) (by omega) (lfOff_lt hZ)
  have h2 := hw _ (placeR_lt r hr)
  omega

/-- The numbering of the wires of the selected leaf call through the placement takes values
below `2^Z` on their ranks. -/
lemma thenR_placeR_lt {Z : ℕ} (wR : ℕ → Cnt ℕ)
    (hwv : ∀ r, r < Rk.card LC → (wR r).val < 2 ^ Z) (r : ℕ) (hr : r < Rk.card LW) :
    (Micro.thenR (placeR 𝒪) wR r).val < 2 ^ Z := by
  rw [Micro.thenR_val]
  exact hwv _ (placeR_lt r hr)

end Lf

end Offsets

/-! ### The rule -/

section Table

/-- **The cost of an entry of the table**: at most nine operations and one bit of a leaf
string. -/
theorem entR_cost_le {Z : ℕ} (o : LfOff) (K : ℕ) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (a l b i j cd : ℕ) (hplK : o.plK = o.pl * K) (hZ : i + j + o.w + o.ph + o.plK + K < 2 ^ Z)
    (hZ' : o.ph * o.pl < 2 ^ Z)
    (hd : ∀ ad k, ad < o.ph * o.pl → k < K → (dR a l b ad k).cost ≤ cd) :
    (entR o K dR a l b i j).cost ≤ 9 * cB Z + cd := by
  have e1 : cN i o.w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN j o.w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN i o.ph ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e4 : cN (j - o.w) o.plK ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e5 : cN (j - o.w) K ≤ cB Z := cN_le_cB (by omega) (by omega)
  unfold entR XorLk.lkQR XorLk.lkFR LeafCall.tableMatFR
  by_cases h1 : i < o.w
  · by_cases h2 : j < o.w
    · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true h1, decide_eq_true h2, ↓reduceIte,
        cost_pure]
      omega
    · by_cases h3 : i < o.ph
      · by_cases h4 : j - o.w < o.plK
        · have hK0 : 0 < K := by
            rcases Nat.eq_zero_or_pos K with h | h
            · rw [h, Nat.mul_zero] at hplK; omega
            · exact h
          have hq : (j - o.w) / K < o.pl := by
            rw [Nat.div_lt_iff_lt_mul hK0]; rw [hplK] at h4; exact h4
          have hq' : (j - o.w) / K ≤ j - o.w := Nat.div_le_self _ _
          have hm : (j - o.w) % K < K := Nat.mod_lt _ hK0
          have hph : o.ph * ((j - o.w) / K) + o.ph ≤ o.ph * o.pl := by
            have := Nat.mul_le_mul_left o.ph (show (j - o.w) / K + 1 ≤ o.pl by omega)
            rw [Nat.mul_add, Nat.mul_one] at this; exact this
          have had : i + o.ph * ((j - o.w) / K) < o.ph * o.pl := by omega
          have e6 : cN o.ph ((j - o.w) / K) ≤ cB Z := cN_le_cB (by omega) (by omega)
          have e7 : cN i (o.ph * ((j - o.w) / K)) ≤ cB Z := cN_le_cB (by omega) (by omega)
          have e8 := hd _ _ had hm
          simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true h1, decide_eq_false h2,
            decide_eq_true h3, decide_eq_true h4, ↓reduceIte, Bool.false_eq_true, subC_cost,
            subC_val, LeafCall.rIdxR, divC_cost, divC_val, modC_cost, modC_val, val_bind,
            val_pure, cost_pure, XorLk.tabZR, adR, mulC_cost, mulC_val, addN_cost, addN_val]
          omega
        · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true h1, decide_eq_false h2,
            decide_eq_true h3, decide_eq_false h4, ↓reduceIte, Bool.false_eq_true, subC_cost,
            subC_val, cost_pure]
          omega
      · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true h1, decide_eq_false h2,
          decide_eq_false h3, ↓reduceIte, Bool.false_eq_true, subC_cost, subC_val, cost_pure]
        omega
  · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_false h1, ↓reduceIte, Bool.false_eq_true,
      cost_pure]
    omega

/-- **The cost of the table of a rule**: the four ranges and, for every entry, at most nine
operations, one bit of a leaf string and one cell. -/
theorem tabR_cost_le {Z : ℕ} (o : LfOff) (K : ℕ) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cd : ℕ)
    (hplK : o.plK = o.pl * K)
    (hZ : o.pr + o.pc + o.pi + 2 * o.ww + o.w + o.ph + o.plK + K < 2 ^ Z)
    (hZ' : o.ph * o.pl < 2 ^ Z)
    (hd : ∀ a l b ad k, a < o.pr → l < o.pc → b < o.pi → ad < o.ph * o.pl → k < K →
      (dR a l b ad k).cost ≤ cd) :
    (tabR o K dR).cost ≤ o.pr * cB Z + o.pc * cB Z + o.pi * cB Z + o.ww * cB Z +
      o.pr * (o.pc * (o.pi * (o.ww * (o.ww * (9 * cB Z + cd + 1) + 1) + 1) + 1) + 1) := by
  have r1 := rangeC_cost_le' (n := o.pr) (Z := Z) (by omega)
  have r2 := rangeC_cost_le' (n := o.pc) (Z := Z) (by omega)
  have r3 := rangeC_cost_le' (n := o.pi) (Z := Z) (by omega)
  have r4 := rangeC_cost_le' (n := o.ww) (Z := Z) (by omega)
  have hJ : ∀ a, a < o.pr → ∀ l, l < o.pc → ∀ b, b < o.pi → ∀ i, i < o.ww →
      (mapC (fun j => entR o K dR a l b i j) (List.range o.ww)).cost ≤
        o.ww * (9 * cB Z + cd + 1) := by
    intro a ha l hl b hb i hi
    have h := mapC_cost_le (fun j => entR o K dR a l b i j) (List.range o.ww)
      (B := 9 * cB Z + cd) (fun j hj => entR_cost_le o K dR a l b i j cd hplK
        (by rw [List.mem_range] at hj; omega) hZ'
        (fun ad k had hk => hd a l b ad k ha hl hb had hk))
    rwa [List.length_range] at h
  have hI : ∀ a, a < o.pr → ∀ l, l < o.pc → ∀ b, b < o.pi →
      (mapC (fun i => mapC (fun j => entR o K dR a l b i j) (List.range o.ww))
        (List.range o.ww)).cost ≤ o.ww * (o.ww * (9 * cB Z + cd + 1) + 1) := by
    intro a ha l hl b hb
    have h := mapC_cost_le _ (List.range o.ww) (B := o.ww * (9 * cB Z + cd + 1))
      (fun i hi => hJ a ha l hl b hb i (List.mem_range.1 hi))
    rwa [List.length_range] at h
  have hB : ∀ a, a < o.pr → ∀ l, l < o.pc →
      (mapC (fun b => mapC (fun i => mapC (fun j => entR o K dR a l b i j) (List.range o.ww))
        (List.range o.ww)) (List.range o.pi)).cost ≤
        o.pi * (o.ww * (o.ww * (9 * cB Z + cd + 1) + 1) + 1) := by
    intro a ha l hl
    have h := mapC_cost_le _ (List.range o.pi) (B := o.ww * (o.ww * (9 * cB Z + cd + 1) + 1))
      (fun b hb => hI a ha l hl b (List.mem_range.1 hb))
    rwa [List.length_range] at h
  have hL : ∀ a, a < o.pr →
      (mapC (fun l => mapC (fun b => mapC (fun i => mapC (fun j => entR o K dR a l b i j)
        (List.range o.ww)) (List.range o.ww)) (List.range o.pi)) (List.range o.pc)).cost ≤
        o.pc * (o.pi * (o.ww * (o.ww * (9 * cB Z + cd + 1) + 1) + 1) + 1) := by
    intro a ha
    have h := mapC_cost_le _ (List.range o.pc)
      (B := o.pi * (o.ww * (o.ww * (9 * cB Z + cd + 1) + 1) + 1))
      (fun l hl => hB a ha l (List.mem_range.1 hl))
    rwa [List.length_range] at h
  have hA := mapC_cost_le _ (List.range o.pr)
    (B := o.pc * (o.pi * (o.ww * (o.ww * (9 * cB Z + cd + 1) + 1) + 1) + 1))
    (fun a ha => hL a (List.mem_range.1 ha))
  rw [List.length_range] at hA
  simp only [tabR, cost_bind, rangeC_val']
  omega

/-- **The cost of the wires of consecutive ranks**: one range, one addition and the numbering
per wire. -/
lemma offListR_cost_le {Z : ℕ} (sR : ℕ → Cnt ℕ) (off n cs : ℕ) (hZ : off + n < 2 ^ Z)
    (hs : ∀ r, r < n → (sR (off + r)).cost ≤ cs) :
    (offListR sR off n).cost ≤ n * (2 * cB Z + cs + 1) := by
  have r1 := rangeC_cost_le' (n := n) (Z := Z) (by omega)
  have r2 := mapC_cost_le (fun r => do
      let t ← addN off r
      sR t : ℕ → Cnt ℕ) (List.range n) (B := cB Z + cs) (fun r hr => by
    rw [List.mem_range] at hr
    have e1 : cN off r ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e2 := hs r hr
    simp only [cost_bind, addN_cost, addN_val]
    omega)
  rw [List.length_range] at r2
  simp only [offListR, cost_bind, rangeC_val']
  have e : n * (2 * cB Z + cs + 1) = n * cB Z + n * (cB Z + cs + 1) := by ring
  omega

end Table

/-- **The cost bound of the rule of a leaf-level call** (`lfRuleR_cost_le`): the table, the wire
lists, the auxiliary and scalar wires, the offsets of a lookup and its port. -/
def ruleCost (Z Lr Lc Li ah al w cs cd : ℕ) : ℕ :=
  2 ^ Lr * cB Z + 2 ^ Lc * cB Z + 2 ^ Li * cB Z + (w + w) * cB Z +
    2 ^ Lr * (2 ^ Lc * (2 ^ Li * ((w + w) * ((w + w) * (9 * cB Z + cd + 1) + 1) + 1) + 1) + 1) +
    2 ^ Lr * 2 ^ Li * (2 * cB Z + cs + 1) + 2 ^ Lc * (2 * cB Z + cs + 1) +
    2 ^ Lc * (w + w + 1) * (2 * cB Z + cs + 1) + (w + w) * (2 * cB Z + cs + 1) + 2 * cs +
    (ah + 2 * al + 10) * cB Z + (w + w) * (2 * cB Z + (6 * cB Z + cs) + 1)

section RuleCost

variable {B bexp m K Lr Lc Li ah al : ℕ}

/-- The wires of the selected leaf call of a leaf-level call. -/
local notation "LW" => _root_.Graded.Level.Lf.LfW bexp m K Lr Lc Li ah al

/-- The offsets. -/
local notation "𝒪" => lfOff bexp m K Lr Lc Li ah al

/-- The number of the interpreter's wires. -/
local notation "NP" =>
  Rk.card (_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K))

/-- **The cost of the rule of a leaf-level call**: with the numbering `sR` of the wires of the
selected leaf call costing at most `cs` on their ranks and the bits `dR` of the leaf strings at
most `cd`, at most `ruleCost`. -/
theorem lfRuleR_cost_le {Z : ℕ} (b : Bool) (hZ : LfZ B bexp m K Lr Lc Li ah al Z)
    (sR : ℕ → Cnt ℕ) (cs : ℕ) (hs : ∀ r, r < Rk.card LW → (sR r).cost ≤ cs)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cd : ℕ)
    (hd : ∀ a l c ad k, a < 2 ^ Lr → l < 2 ^ Lc → c < 2 ^ Li → ad < 2 ^ (ah + al) → k < K →
      (dR a l c ad k).cost ≤ cd) :
    (lfRuleR b Lr Lc Li ah al K 𝒪 dR sR).cost ≤ ruleCost Z Lr Lc Li ah al (wd ah al K) cs cd := by
  obtain ⟨hN, hL, -, hA⟩ := hZ
  have hNS := card_LfW bexp m K Lr Lc Li ah al
  have hRX := card_RoX K Lr Lc Li ah al
  have hNP : NP = 2 + (K + (m + 1 + bexp)) + _root_.Graded.Micro.tL bexp m K := rfl
  have hw1 := XorLk.two_pow_le_wd ah al K
  have hw2 := XorLk.two_pow_mul_le_wd ah al K
  have p1 := Nat.two_pow_pos Lr
  have p2 := Nat.two_pow_pos Lc
  have p3 := Nat.two_pow_pos Li
  have p4 := Nat.two_pow_pos ah
  have p5 := Nat.two_pow_pos al
  have hLi : 2 ^ Li ≤ 2 ^ Lr * 2 ^ Li := Nat.le_mul_of_pos_left _ p1
  have hAZ : 2 ^ ah * 2 ^ al < 2 ^ Z := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) hA
  rw [← Nat.add_zero (lfRuleR b Lr Lc Li ah al K 𝒪 dR sR).cost]
  unfold lfRuleR
  rw [lfOff_L, lfOff_s0]
  refine peel rfl (tabR_cost_le (Z := Z) 𝒪 K dR cd (by rw [lfOff_plK, lfOff_pl])
    (by rw [lfOff_pr, lfOff_pc, lfOff_pi, lfOff_ww, lfOff_w, lfOff_ph, lfOff_plK]; omega)
    (by rw [lfOff_ph, lfOff_pl]; exact hAZ)
    (fun a l c ad k ha hl hc had hk => hd a l c ad k (by rwa [lfOff_pr] at ha)
      (by rwa [lfOff_pc] at hl) (by rwa [lfOff_pi] at hc)
      (by rw [lfOff_ph, lfOff_pl, ← pow_add] at had; exact had) hk)) ?_
  refine peel rfl (offListR_cost_le (Z := Z) sR _ _ cs (by rw [lfOff_oG, lfOff_nG]; omega)
    (fun r hr => hs _ (by rw [lfOff_nG] at hr; rw [lfOff_oG]; omega))) ?_
  refine peel rfl (offListR_cost_le (Z := Z) sR _ _ cs (by rw [lfOff_oC, lfOff_pc]; omega)
    (fun r hr => hs _ (by rw [lfOff_pc] at hr; rw [lfOff_oC]; omega))) ?_
  refine peel rfl (offListR_cost_le (Z := Z) sR _ _ cs (by rw [lfOff_oW, lfOff_nW]; omega)
    (fun r hr => hs _ (by rw [lfOff_nW] at hr; rw [lfOff_oW]; omega))) ?_
  refine peel rfl (hs _ (by rw [lfOff_oA]; omega)) ?_
  refine peel rfl (offListR_cost_le (Z := Z) sR _ _ cs (by rw [lfOff_oT, lfOff_ww]; omega)
    (fun r hr => hs _ (by rw [lfOff_ww] at hr; rw [lfOff_oT]; omega))) ?_
  refine peel rfl (hs _ (by rw [lfOff_oT0]; omega)) ?_
  refine peel (XorLk.regOffR_val _ ah al K) (XorLk.regOffR_cost_le _ ah al K hL) ?_
  refine peel rfl (XorLk.portListR_cost_le _ _ hL (SelLeaf.heLk_cost (bexp := bexp) (m := m)
    (C := _root_.Graded.Level.Lf.RoX Lr Lc Li (_root_.Graded.Level.Lf.kw ah al K)) b sR cs hN
    hs)) ?_
  refine peel_pure ?_
  simp only [lfOff_pr, lfOff_pc, lfOff_pi, lfOff_ww, lfOff_nG, lfOff_nW, XorLk.regOff]
  unfold ruleCost
  omega

end RuleCost

/-! ### The selected leaf call and the leaf-level call -/

/-- **The cost bound of the selected leaf call without its rules** (`leafCallR_cost_le`): the
gates before the first consumption, the registers of the two consumptions, the gates between
them (with the interpreter) and the gates after the second. -/
def callCost (B bexp m K L ah al Z cs : ℕ) : ℕ :=
  ((ah + 2 * al + 10) * cB Z + (K * (2 * cB Z + (6 * cB Z + cs) + 1) +
      XorLk.prepBound ah al K Z (6 * cB Z + cs) + (K + 1))) +
  2 * ((ah + 2 * al + 10) * cB Z +
      2 * ((XorLk.regOff L ah al K).ww * (2 * cB Z + (6 * cB Z + cs) + 1))) +
  ((ah + 2 * al + 10) * cB Z +
      (XorLk.prepBound ah al K Z (6 * cB Z + cs) + (XorLk.prepLen ah al K + 1) +
        K * (2 * cB Z + (6 * cB Z + cs) + 1) + (XorLk.prepLen ah al K + 1)) +
      (Micro.decBound B bexp m K Z (3 * cB Z + cs) +
        1000 * (_root_.Graded.Micro.nD bexp m K + m + bexp + 1) * (cs + cB Z + 1) +
        (20 * _root_.Graded.Micro.nD bexp m K + 2 * m + 200 * bexp + 200) * (3 * cB Z + 4)) +
      (K * (2 * cB Z + (6 * cB Z + cs) + 1) + XorLk.prepBound ah al K Z (6 * cB Z + cs) +
        (K + 1)) +
      (XorLk.prepLen ah al K + K + 1) +
      (XorLk.prepLen ah al K + K + 3 * (20 * _root_.Graded.Micro.nD bexp m K + 2 * m +
        200 * bexp + 200) + 1)) +
  ((ah + 2 * al + 10) * cB Z +
      (XorLk.prepBound ah al K Z (6 * cB Z + cs) + (XorLk.prepLen ah al K + 1) +
        K * (2 * cB Z + (6 * cB Z + cs) + 1) + (XorLk.prepLen ah al K + 1)))

/-- **The size bound of the rule of a leaf-level call** (`lfRuleR_size_le`): its nominal table
size, its operand size, its table and its wire lists of numbers below `2^Z`. -/
def ruleSize (Lr Lc Li w Z : ℕ) : ℕ :=
  2 ^ Lr * 2 ^ Li * (2 ^ Lc * (w + w + 1)) * (w + w + 1) + (Lr + Lc + Li + 2 * (w + w) + 4) +
    2 ^ Lr * (2 ^ Lc * (2 ^ Li * ((w + w) * (w + w)))) +
    (2 ^ Lr * 2 ^ Li * (Z + 1) + 2 ^ Lc * (Z + 1) + 2 ^ Lc * (w + w + 1) * (Z + 1) +
      (w + w) * (Z + 1) + (w + w) * (Z + 1)) + Z + Z

/-- **The size bound of the description of a leaf-level call** (`leafCR_size_le`): the gate
lists of the two lookups and of the interpreter, the registers of the two consumptions, and the
two rules. -/
def leafSize (bexp m K Lr Lc Li ah al Z : ℕ) : ℕ :=
  4 * (XorLk.prepLen ah al K + K) +
    3 * (20 * _root_.Graded.Micro.nD bexp m K + 2 * m + 200 * bexp + 200) +
    4 * (wd ah al K + wd ah al K) + 2 * ruleSize Lr Lc Li (wd ah al K) Z + 9

/-- **The work bound of the controller on the description of a leaf-level call**
(`leafCR_work_le`): `wc` per gate and register operation, and the cost bound `CRule.cbound` of
the corrections of the two rules. -/
def leafWork (wc bexp m K Lr Lc Li ah al Z : ℕ) : ℕ :=
  wc * (4 * (XorLk.prepLen ah al K + K) +
    3 * (20 * _root_.Graded.Micro.nD bexp m K + 2 * m + 200 * bexp + 200) +
    6 * (wd ah al K + wd ah al K)) + 2 * CRule.cbound (ruleSize Lr Lc Li (wd ah al K) Z) + 9

/-- The table of a rule has `2^Lr 2^Lc 2^Li (2 w)²` entries. -/
lemma tabR_sum (o : LfOff) (K : ℕ) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    ((tabR o K dR).val.map fun q => (q.map fun q => (q.map fun q =>
      (q.map List.length).sum).sum).sum).sum = o.pr * (o.pc * (o.pi * (o.ww * o.ww))) := by
  simp only [tabR, val_bind, rangeC_val', mapC_val, List.map_map, Function.comp_def,
    List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]

/-- The data length of a list of numbers below `2^Z`. -/
lemma wlen_le {Z : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ Z) :
    CRule.wlen l ≤ l.length * (Z + 1) := by
  unfold CRule.wlen
  calc (l.map fun w => Nat.size w + 1).sum ≤ (l.map fun _ => Z + 1).sum :=
        List.sum_le_sum fun x hx => by have := Nat.size_le.2 (h x hx); omega
    _ = l.length * (Z + 1) := by rw [List.map_const', List.sum_replicate, smul_eq_mul]

/-- **The cost bound of the corrections is monotone** in the size of the rule. -/
lemma cbound_mono {n n' : ℕ} (h : n ≤ n') : CRule.cbound n ≤ CRule.cbound n' := by
  unfold CRule.cbound
  have e := CRule.eLoad_mono h h h h h (Nat.mul_le_mul_left 5 h) (le_refl 1) h h h h
  have hc := cB_mono h
  have h1 : n * n ≤ n' * n' := Nat.mul_le_mul h h
  have h2 : n * (cB n + n + n + 3) ≤ n' * (cB n' + n' + n' + 3) := Nat.mul_le_mul h (by omega)
  omega

/-- The port of a lookup as a list of numbers. -/
lemma portListR_val' (o : XorLk.RegOff) (eR : ℕ → Cnt ℕ) :
    (XorLk.portListR o eR).val = (List.range o.ww).map fun t => (eR (o.pa + t)).val := by
  simp only [XorLk.portListR, XorLk.paR, val_bind, rangeC_val', mapC_val, addN_val]

/-- The data length of the wires of consecutive ranks. -/
lemma wlen_offListR_le {Z : ℕ} (sR : ℕ → Cnt ℕ) (off n : ℕ)
    (h : ∀ r, r < n → (sR (off + r)).val < 2 ^ Z) :
    CRule.wlen (offListR sR off n).val ≤ n * (Z + 1) := by
  have := wlen_le (Z := Z) (offListR sR off n).val (fun x hx => by
    rw [offListR_val, List.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact h r (List.mem_range.1 hr))
  have hl : (offListR sR off n).val.length = n := by
    rw [offListR_val, List.length_map, List.length_range]
  rwa [hl] at this

/-- The data length of the port of a lookup. -/
lemma wlen_portListR_le {Z : ℕ} (o : XorLk.RegOff) (eR : ℕ → Cnt ℕ)
    (h : ∀ t, t < o.ww → (eR (o.pa + t)).val < 2 ^ Z) :
    CRule.wlen (XorLk.portListR o eR).val ≤ o.ww * (Z + 1) := by
  have := wlen_le (Z := Z) (XorLk.portListR o eR).val (fun x hx => by
    rw [portListR_val', List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact h t (List.mem_range.1 ht))
  have hl : (XorLk.portListR o eR).val.length = o.ww := by
    rw [portListR_val', List.length_map, List.length_range]
  rwa [hl] at this

lemma length_preR (o : XorLk.RegOff) (ah al K : ℕ) (eR : ℕ → Cnt ℕ) :
    (XorLk.preR o ah al K eR).val.length = K + XorLk.prepLen ah al K := by
  simp only [XorLk.preR, val_bind, appendC_val, List.length_append, XorLk.hDstR, rangeC_val',
    mapC_val, List.length_map, List.length_range, XorLk.length_prepRR]

lemma length_postR (o : XorLk.RegOff) (ah al K : ℕ) (eR : ℕ → Cnt ℕ) :
    (XorLk.postR o ah al K eR).val.length = XorLk.prepLen ah al K + K := by
  simp only [XorLk.postR, val_bind, appendC_val, List.length_append, Leaf.reverseC_val,
    List.length_reverse, XorLk.length_prepRR, XorLk.hDstR, rangeC_val', mapC_val,
    List.length_map, List.length_range]

lemma length_callPreR (L ah al K S0 : ℕ) (sR : ℕ → Cnt ℕ) :
    (SelLeaf.callPreR L ah al K S0 sR).val.length = K + XorLk.prepLen ah al K := by
  simp only [SelLeaf.callPreR, val_bind, length_preR]

lemma length_callPostR (L ah al K S0 : ℕ) (sR : ℕ → Cnt ℕ) :
    (SelLeaf.callPostR L ah al K S0 sR).val.length = XorLk.prepLen ah al K + K := by
  simp only [SelLeaf.callPostR, val_bind, length_postR]

lemma length_callRegsR (b : Bool) (L ah al K S0 : ℕ) (sR : ℕ → Cnt ℕ) :
    (SelLeaf.callRegsR b L ah al K S0 sR).val.1.length = wd ah al K + wd ah al K ∧
      (SelLeaf.callRegsR b L ah al K S0 sR).val.2.length = wd ah al K + wd ah al K := by
  constructor <;>
  simp only [SelLeaf.callRegsR, val_bind, val_pure, XorLk.regOffR_val, XorLk.resListR,
    XorLk.portListR, rangeC_val', mapC_val, List.length_map, List.length_range, XorLk.regOff]

lemma length_callMidR_le (B bexp m K L ah al S0 : ℕ) (sR : ℕ → Cnt ℕ) :
    (SelLeaf.callMidR B bexp m K L ah al S0 sR).val.length ≤
      XorLk.prepLen ah al K + K + 3 * (20 * _root_.Graded.Micro.nD bexp m K + 2 * m +
        200 * bexp + 200) + (K + XorLk.prepLen ah al K) := by
  have lc := SelLeaf.length_legalListR_le (Micro.leafGR B bexp m K sR).val
  have lg := Micro.length_leafGR_le B bexp m K sR
  have : (SelLeaf.cIR B bexp m K sR).val.length ≤ 3 * (20 * _root_.Graded.Micro.nD bexp m K +
      2 * m + 200 * bexp + 200) := by
    show (Leaf.legalListR (Micro.leafGR B bexp m K sR).val).val.length ≤ _
    omega
  simp only [SelLeaf.callMidR, val_bind, appendC_val, List.length_append, length_preR,
    length_postR]
  omega

section Call

variable {B bexp m K Lr Lc Li ah al : ℕ}

/-- The wires of the selected leaf call of a leaf-level call. -/
local notation "LW" => _root_.Graded.Level.Lf.LfW bexp m K Lr Lc Li ah al

/-- The canonical wires of a leaf-level call. -/
local notation "LC" => _root_.Graded.Level.Lf.LfCW bexp m K Lr Lc Li ah al

/-- The offsets. -/
local notation "𝒪" => lfOff bexp m K Lr Lc Li ah al

/-- The read-only workspace. -/
local notation "RoX" => _root_.Graded.Level.Lf.RoX Lr Lc Li (_root_.Graded.Level.Lf.kw ah al K)

/-- The number of the interpreter's wires. -/
local notation "NP" =>
  Rk.card (_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K))

/-- **The cost of the selected leaf call**: with the numbering `sR` of its wires costing at most
`cs` on their ranks with values below `2^Z`, and the bits `dR` of the leaf strings at most
`cd`, at most `callCost` and two rules. -/
theorem leafCallR_cost_le {Z : ℕ} (hZ : LfZ B bexp m K Lr Lc Li ah al Z) (sR : ℕ → Cnt ℕ)
    (cs : ℕ) (hs : ∀ r, r < Rk.card LW → (sR r).cost ≤ cs)
    (hsv : ∀ r, r < Rk.card LW → (sR r).val < 2 ^ Z)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cd : ℕ)
    (hd : ∀ a l c ad k, a < 2 ^ Lr → l < 2 ^ Lc → c < 2 ^ Li → ad < 2 ^ (ah + al) → k < K →
      (dR a l c ad k).cost ≤ cd) :
    (leafCallR B bexp m K Lr Lc Li ah al 𝒪 dR sR).cost ≤
      callCost B bexp m K (Lr + Lc + Li) ah al Z cs +
        2 * ruleCost Z Lr Lc Li ah al (wd ah al K) cs cd := by
  have hr1 := lfRuleR_cost_le false hZ sR cs hs dR cd hd
  have hr2 := lfRuleR_cost_le true hZ sR cs hs dR cd hd
  obtain ⟨hN, hL, hLf, -⟩ := hZ
  rw [← Nat.add_zero (leafCallR B bexp m K Lr Lc Li ah al 𝒪 dR sR).cost]
  unfold leafCallR
  rw [lfOff_L, lfOff_s0]
  refine peel rfl (SelLeaf.callPreR_cost_le (bexp := bexp) (m := m) (C := RoX) sR cs hN hL
    hs) ?_
  refine peel rfl (SelLeaf.callRegsR_cost_le (bexp := bexp) (m := m) (C := RoX) false sR cs hN
    hL hs) ?_
  refine peel rfl hr1 ?_
  refine peel rfl (SelLeaf.callMidR_cost_le (bexp := bexp) (m := m) (C := RoX) B sR cs hN hL hLf
    hs hsv) ?_
  refine peel rfl (SelLeaf.callRegsR_cost_le (bexp := bexp) (m := m) (C := RoX) true sR cs hN
    hL hs) ?_
  refine peel rfl hr2 ?_
  refine peel rfl (SelLeaf.callPostR_cost_le (bexp := bexp) (m := m) (C := RoX) sR cs hN hL
    hs) ?_
  refine peel_pure ?_
  unfold callCost
  omega

/-- **The cost of the description of a leaf-level call** (Theorem 2.2): with the numbering `wR`
of the canonical wires costing at most `cw` on their ranks with values below `2^Z`, the bits
`dR` of the leaf strings costing at most `cd` on their ranks, and the operand bound `LfZ`: the
offsets, and the selected leaf call numbered through the placement (`7 cB Z + cw` per wire). -/
theorem leafCR_cost_le {Z : ℕ} (hZ : LfZ B bexp m K Lr Lc Li ah al Z) (wR : ℕ → Cnt ℕ)
    (cw : ℕ) (hw : ∀ r, r < Rk.card LC → (wR r).cost ≤ cw)
    (hwv : ∀ r, r < Rk.card LC → (wR r).val < 2 ^ Z)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cd : ℕ)
    (hd : ∀ a l c ad k, a < 2 ^ Lr → l < 2 ^ Lc → c < 2 ^ Li → ad < 2 ^ (ah + al) → k < K →
      (dR a l c ad k).cost ≤ cd) :
    (leafCR B bexp m K Lr Lc Li ah al dR wR).cost ≤
      (Lr + Lc + Li + 2 * ah + 2 * al + 64) * cB Z +
        callCost B bexp m K (Lr + Lc + Li) ah al Z (7 * cB Z + cw) +
        2 * ruleCost Z Lr Lc Li ah al (wd ah al K) (7 * cB Z + cw) cd := by
  have h1 := lfOffR_cost_le hZ
  have h2 := leafCallR_cost_le hZ (Micro.thenR (placeR 𝒪) wR) (7 * cB Z + cw)
    (fun r hr => thenR_placeR_cost_le hZ wR cw hw r hr) (fun r hr => thenR_placeR_lt wR hwv r hr)
    dR cd hd
  show (lfOffR bexp m K Lr Lc Li ah al).cost +
    (leafCallR B bexp m K Lr Lc Li ah al 𝒪 dR (Micro.thenR (placeR 𝒪) wR)).cost ≤ _
  omega

/-- **The size of the rule of a leaf-level call**: with the numbering `sR` taking values below
`2^Z` on the ranks of the wires, at most `ruleSize`. -/
theorem lfRuleR_size_le {Z : ℕ} (b : Bool) (hZ : LfZ B bexp m K Lr Lc Li ah al Z)
    (sR : ℕ → Cnt ℕ) (hsv : ∀ r, r < Rk.card LW → (sR r).val < 2 ^ Z)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    CRule.size (lfRuleR b Lr Lc Li ah al K 𝒪 dR sR).val ≤ ruleSize Lr Lc Li (wd ah al K) Z := by
  obtain ⟨hN, -, -, -⟩ := hZ
  have hNS := card_LfW bexp m K Lr Lc Li ah al
  have hRX := card_RoX K Lr Lc Li ah al
  have hNP : NP = 2 + (K + (m + 1 + bexp)) + _root_.Graded.Micro.tL bexp m K := rfl
  have p5 := Nat.two_pow_pos al
  have hg := wlen_offListR_le (Z := Z) sR (𝒪).oG (𝒪).nG
    (fun r hr => hsv _ (by rw [lfOff_nG] at hr; rw [lfOff_oG]; omega))
  have hC := wlen_offListR_le (Z := Z) sR (𝒪).oC (𝒪).pc
    (fun r hr => hsv _ (by rw [lfOff_pc] at hr; rw [lfOff_oC]; omega))
  have hW := wlen_offListR_le (Z := Z) sR (𝒪).oW (𝒪).nW
    (fun r hr => hsv _ (by rw [lfOff_nW] at hr; rw [lfOff_oW]; omega))
  have hc := wlen_offListR_le (Z := Z) sR (𝒪).oT (𝒪).ww
    (fun r hr => hsv _ (by rw [lfOff_ww] at hr; rw [lfOff_oT]; omega))
  have ha : Nat.size (sR (𝒪).oA).val ≤ Z := Nat.size_le.2 (hsv _ (by rw [lfOff_oA]; omega))
  have hc0 : Nat.size (sR (𝒪).oT0).val ≤ Z := Nat.size_le.2 (hsv _ (by rw [lfOff_oT0]; omega))
  have hcr := XorLk.card_reg (Lr + Lc + Li) ah al K
  have ho := wlen_portListR_le (Z := Z) (XorLk.regOff (Lr + Lc + Li) ah al K)
    (Micro.thenR (SelLeaf.eLkR b (XorLk.regOff (Lr + Lc + Li) ah al K) K
      (Rk.card ((_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) ⊕
        RoX))) sR) (fun t ht => by
      rw [Micro.thenR_val]
      exact hsv _ (SelLeaf.eLkR_lt (bexp := bexp) (m := m) (C := RoX) b _
        (by rw [hcr]; simp only [XorLk.regOff] at ht ⊢; omega)))
  rw [show (XorLk.regOff (Lr + Lc + Li) ah al K).ww = wd ah al K + wd ah al K from rfl] at ho
  simp only [lfRuleR, val_bind, val_pure, lfOff_L, lfOff_s0, XorLk.regOffR_val, CRule.size,
    CRule.tN, CRule.zR]
  rw [tabR_sum]
  simp only [lfOff_pr, lfOff_pc, lfOff_pi, lfOff_ww, lfOff_nG, lfOff_nW] at hg hC hW hc ⊢
  unfold ruleSize
  omega

/-- **The size of the description of the selected leaf call**: with the numbering `sR` taking
values below `2^Z` on the ranks of the wires, at most `leafSize`. -/
theorem leafCallR_size_le {Z : ℕ} (hZ : LfZ B bexp m K Lr Lc Li ah al Z) (sR : ℕ → Cnt ℕ)
    (hsv : ∀ r, r < Rk.card LW → (sR r).val < 2 ^ Z) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    Prg.size CRule.sem (leafCallR B bexp m K Lr Lc Li ah al 𝒪 dR sR).val ≤
      leafSize bexp m K Lr Lc Li ah al Z := by
  have s1 := lfRuleR_size_le false hZ sR hsv dR
  have s2 := lfRuleR_size_le true hZ sR hsv dR
  have l1 := length_callPreR (𝒪).L ah al K (𝒪).s0 sR
  have l2 := length_callRegsR false (𝒪).L ah al K (𝒪).s0 sR
  have l3 := length_callMidR_le B bexp m K (𝒪).L ah al (𝒪).s0 sR
  have l4 := length_callRegsR true (𝒪).L ah al K (𝒪).s0 sR
  have l5 := length_callPostR (𝒪).L ah al K (𝒪).s0 sR
  simp only [leafCallR, val_bind, val_pure, Prg.size, CRule.sem]
  unfold leafSize
  omega

/-- **The size of the description of a leaf-level call** (Theorem 2.2): with the numbering `wR`
of the canonical wires taking values below `2^Z` on their ranks, at most `leafSize`, an explicit
polynomial in the widths, `2^Lr`, `2^Lc`, `2^Li`, the table width and `Z`. -/
theorem leafCR_size_le {Z : ℕ} (hZ : LfZ B bexp m K Lr Lc Li ah al Z) (wR : ℕ → Cnt ℕ)
    (hwv : ∀ r, r < Rk.card LC → (wR r).val < 2 ^ Z) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    Prg.size CRule.sem (leafCR B bexp m K Lr Lc Li ah al dR wR).val ≤
      leafSize bexp m K Lr Lc Li ah al Z := by
  show Prg.size CRule.sem (leafCallR B bexp m K Lr Lc Li ah al 𝒪 dR
    (Micro.thenR (placeR 𝒪) wR)).val ≤ _
  exact leafCallR_size_le hZ _ (fun r hr => thenR_placeR_lt wR hwv r hr) dR

/-- **The work of the controller on the description of the selected leaf call**: at most
`leafWork`. -/
theorem leafCallR_work_le {Z : ℕ} (wc : ℕ) (hZ : LfZ B bexp m K Lr Lc Li ah al Z)
    (sR : ℕ → Cnt ℕ) (hsv : ∀ r, r < Rk.card LW → (sR r).val < 2 ^ Z)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    Prg.work CRule.sem wc (leafCallR B bexp m K Lr Lc Li ah al 𝒪 dR sR).val ≤
      leafWork wc bexp m K Lr Lc Li ah al Z := by
  have s1 := cbound_mono (lfRuleR_size_le false hZ sR hsv dR)
  have s2 := cbound_mono (lfRuleR_size_le true hZ sR hsv dR)
  have l1 := length_callPreR (𝒪).L ah al K (𝒪).s0 sR
  have l2 := length_callRegsR false (𝒪).L ah al K (𝒪).s0 sR
  have l3 := Nat.mul_le_mul_left wc (length_callMidR_le B bexp m K (𝒪).L ah al (𝒪).s0 sR)
  have l4 := length_callRegsR true (𝒪).L ah al K (𝒪).s0 sR
  have l5 := length_callPostR (𝒪).L ah al K (𝒪).s0 sR
  simp only [leafCallR, val_bind, val_pure, Prg.work, CRule.sem]
  rw [l1, l2.1, l4.1, l5]
  unfold leafWork
  have e : wc * (4 * (XorLk.prepLen ah al K + K) +
      3 * (20 * _root_.Graded.Micro.nD bexp m K + 2 * m + 200 * bexp + 200) +
      6 * (wd ah al K + wd ah al K)) =
      wc * (K + XorLk.prepLen ah al K) + wc * (3 * (wd ah al K + wd ah al K)) +
        wc * (XorLk.prepLen ah al K + K + 3 * (20 * _root_.Graded.Micro.nD bexp m K + 2 * m +
          200 * bexp + 200) + (K + XorLk.prepLen ah al K)) +
        wc * (3 * (wd ah al K + wd ah al K)) + wc * (XorLk.prepLen ah al K + K) := by ring
  omega

/-- **The work of the controller on the description of a leaf-level call** (Theorem 2.2): with
the numbering `wR` of the canonical wires taking values below `2^Z` on their ranks, at most
`leafWork`. -/
theorem leafCR_work_le {Z : ℕ} (wc : ℕ) (hZ : LfZ B bexp m K Lr Lc Li ah al Z)
    (wR : ℕ → Cnt ℕ) (hwv : ∀ r, r < Rk.card LC → (wR r).val < 2 ^ Z)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    Prg.work CRule.sem wc (leafCR B bexp m K Lr Lc Li ah al dR wR).val ≤
      leafWork wc bexp m K Lr Lc Li ah al Z := by
  show Prg.work CRule.sem wc (leafCallR B bexp m K Lr Lc Li ah al 𝒪 dR
    (Micro.thenR (placeR 𝒪) wR)).val ≤ _
  exact leafCallR_work_le wc hZ _ (fun r hr => thenR_placeR_lt wR hwv r hr) dR

end Call

end PrgLeaf

end Gen

end Graded
