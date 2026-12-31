import GradedSynthesis.Level.AsymLoc
import GradedSynthesis.Algo.Poly

/-!
# Polynomial local terms (Section 7.4)

"The remaining local instructions, including basis seeds, sign evaluations, comparisons, timestamp
operations and leaf scans, require only `poly(n)` bits and gates per slot." For `l ≥ 4095`,
`n = l + 1`, this file bounds those local terms explicitly:

* the work wires of a node (`card_WW4_succ`, `card_CWt_le`) and its signal wires (`nWg_le`), the
  persistent wires (`card_CXh_le`), the word scratch (`card_SwT_le`), the timestamp ancillas
  (`card_TsA_le`) and the shared slot registers (`card_PieceR_le`): `O(n²)`;
* the overheads of a time slot (`slotT_le`, `slotO_le`): `O(n²)`;
* the leaf circuit (`leafKn_le`), its temporaries (`tL_le`) and the leaf string (`KL_le`):
  `O(n^{11})`, from `K = 21 b²` and `b = 2^{bexp} ≤ 2 n⁵`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

open Prog Round Depth Colour

/-! ### Cardinalities of the recursive wire types -/

lemma card_WW4_succ (m : ℕ) (hc jc : ℕ → ℕ) (k : ℕ) :
    Fintype.card (WW4 m hc jc (k + 1)) =
      Fintype.card (WW4 m hc jc k) + (10 + 2 * hc k + jc k) := by
  show Fintype.card (Fin 4 ⊕ (Unit ⊕ (Fin (hc k + 1) ⊕ (WN (hc k) (jc k) (WW4 m hc jc k) ⊕
    Unit)))) = _
  simp only [WN, WQ, FW, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  ring

lemma card_WW4_zero (m : ℕ) (hc jc : ℕ → ℕ) : Fintype.card (WW4 m hc jc 0) = m + 1 := by
  show Fintype.card (LW m) = _
  simp [LW]

lemma card_DW_succ (bexp : ℕ) (hc jc : ℕ → ℕ) (k : ℕ) :
    Fintype.card (DW bexp hc jc (k + 1)) = Fintype.card (DW bexp hc jc k) + (hc k + jc k) := by
  show Fintype.card (FW (hc k) (jc k) ⊕ DW bexp hc jc k) = _
  simp only [FW, Fintype.card_sum, Fintype.card_fin]
  ring

lemma card_DW_zero (bexp : ℕ) (hc jc : ℕ → ℕ) : Fintype.card (DW bexp hc jc 0) = bexp := by
  show Fintype.card (Fin bexp) = _
  simp

/-- The work wires grow by at most `10 + 2a + b` per level when `hc ≤ a` and `jc ≤ b`. -/
lemma card_WW4_le (m : ℕ) (hc jc : ℕ → ℕ) {a b : ℕ} (ha : ∀ k, hc k ≤ a) (hb : ∀ k, jc k ≤ b) :
    ∀ k, Fintype.card (WW4 m hc jc k) ≤ m + 1 + k * (10 + 2 * a + b)
  | 0 => by rw [card_WW4_zero]; omega
  | k + 1 => by
    rw [card_WW4_succ]
    have ih := card_WW4_le m hc jc ha hb k
    have := ha k
    have := hb k
    nlinarith

/-- The data wires grow by at most `a + b` per level when `hc ≤ a` and `jc ≤ b`. -/
lemma card_DW_le (bexp : ℕ) (hc jc : ℕ → ℕ) {a b : ℕ} (ha : ∀ k, hc k ≤ a) (hb : ∀ k, jc k ≤ b) :
    ∀ k, Fintype.card (DW bexp hc jc k) ≤ bexp + k * (a + b)
  | 0 => by rw [card_DW_zero]; omega
  | k + 1 => by
    rw [card_DW_succ]
    have ih := card_DW_le bexp hc jc ha hb k
    have := ha k
    have := hb k
    nlinarith

/-! ### The schedule's exponents -/

section Sched

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

lemma uu_le_l (j : ℕ) : uu l j ≤ l := by
  unfold uu
  split_ifs with hj
  · have h1 : pre l (j + 1) ≤ LL l := by rw [← pre_kk hl]; exact pre_mono l (by omega)
    have h2 := LL_le l
    omega
  · omega

omit hl in
lemma ff_le_add (u : ℕ) : ff u ≤ u + 9 := by unfold ff; omega

lemma hcL_le (h : ℕ) : hcL l h ≤ l + 9 :=
  (ff_le_add _).trans (by have := uu_le_l hl (kk l - h); omega)

lemma jcL_le (h : ℕ) : jcL l h ≤ l := by
  unfold jcL; have := uu_le_l hl (kk l - h); omega

lemma kk_succ_le : kk l + 1 ≤ l + 2 := by have := Pub.kk_le l; omega

/-- The child work wires of a node at height `h + 1 ≤ k + 2`: `O(n²)`. -/
lemma card_CWt_le {h : ℕ} (hh : h ≤ kk l + 1) : Fintype.card (CWt l h) ≤ 30 * (l + 1) ^ 2 := by
  have h1 := card_WW4_le (gridExp l) (hcL l) (jcL l) (a := l + 9) (b := l) (hcL_le hl)
    (jcL_le hl) h
  have h2 := Algo.gridExp_le hl
  have h3 := kk_succ_le hl
  have h4 : h * (10 + 2 * (l + 9) + l) ≤ (l + 2) * (3 * l + 28) :=
    Nat.mul_le_mul (by omega) (by omega)
  show Fintype.card (WW4 (gridExp l) (hcL l) (jcL l) h) ≤ _
  nlinarith

/-- The signal wires of a node: `O(n²)`. -/
lemma nWg_le {h : ℕ} (hh : h ≤ kk l + 1) :
    nWg (hcL l h) (jcL l h) (CWt l h) ≤ 32 * (l + 1) ^ 2 := by
  have h1 := card_CWt_le hl hh
  have h2 := hcL_le hl h
  have h3 := jcL_le hl h
  show Fintype.card (Fin 2 ⊕ (Unit ⊕ ((Fin (hcL l h) ⊕ Fin (jcL l h)) ⊕ CWt l h))) ≤ _
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  nlinarith

/-- **The Toffoli overhead of a time slot**: `O(n²)`. -/
lemma slotT_le {h : ℕ} (hh : h ≤ kk l + 1) : slotT l h ≤ 1500 * (l + 1) ^ 2 := by
  have h1 := nWg_le hl hh
  have h2 := hcL_le hl h
  have h3 := jcL_le hl h
  unfold slotT gatesC
  nlinarith

/-- **The operation overhead of a time slot**: `O(n²)`. -/
lemma slotO_le {h : ℕ} (hh : h ≤ kk l + 1) : slotO l h ≤ 6000 * (l + 1) ^ 2 := by
  have h1 := nWg_le hl hh
  have h2 := hcL_le hl h
  have h3 := jcL_le hl h
  unfold slotO gatesC
  nlinarith

/-- The persistent wires of a program at height `h ≤ k + 2`: `O(n²)`. -/
lemma card_CXh_le {h : ℕ} (hh : h ≤ kk l + 2) : Fintype.card (CXh l h) ≤ 70 * (l + 1) ^ 2 := by
  have h1 := card_WW4_le (gridExp l) (hcL l) (jcL l) (a := l + 9) (b := l) (hcL_le hl)
    (jcL_le hl) h
  have h1' := card_DW_le (bexp l) (hcL l) (jcL l) (a := l + 9) (b := l) (hcL_le hl)
    (jcL_le hl) h
  have h2 := Algo.gridExp_le hl
  have h3 := kk_succ_le hl
  have hb := bexp_small hl
  have h4 : h * (10 + 2 * (l + 9) + l) ≤ (l + 3) * (3 * l + 28) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : h * (l + 9 + l) ≤ (l + 3) * (2 * l + 9) := Nat.mul_le_mul (by omega) (by omega)
  show Fintype.card (WW4 (gridExp l) (hcL l) (jcL l) h ⊕ DW (bexp l) (hcL l) (jcL l) h) ≤ _
  rw [Fintype.card_sum]
  nlinarith

/-- The scratch of the basis words: `O(n²)`. -/
lemma card_SwT_le {h : ℕ} (hh : h ≤ kk l) : Fintype.card (SwT l h) ≤ 20 * (l + 1) ^ 2 := by
  have hq := (bal_conds hl (Nat.lt_succ_of_le hh)).2.2
  show Fintype.card (Walsh.WG.Sw (uB l h) (bB l h) (tW l)) ≤ _
  rw [Fintype.card_eq_nat_card]
  show Nat.card (Fin 2 ⊕ ((Fin (2 * tW l + 1) × Fin (uB l h + bB l h)) ⊕
    (Fin (2 * tW l) × Fin ((uB l h + bB l h) + (uB l h + bB l h))))) ≤ _
  rw [Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, tW]
  have e : uB l h + bB l h + (uB l h + bB l h) ≤ 2 * l := by omega
  have e1 : (2 * (2 * (l + 1)) + 1) * (uB l h + bB l h) ≤ (4 * l + 5) * l :=
    Nat.mul_le_mul (by omega) hq
  have e2 : 2 * (2 * (l + 1)) * (uB l h + bB l h + (uB l h + bB l h)) ≤ (4 * l + 4) * (2 * l) :=
    Nat.mul_le_mul (by omega) e
  nlinarith

/-- The timestamp ancillas: `O(n²)`. -/
lemma card_TsA_le {h : ℕ} (hh : h ≤ kk l + 1) : Fintype.card (TsA l h) ≤ 34 * (l + 1) ^ 2 := by
  have h1 := nWg_le hl hh
  have h2 := hcL_le hl h
  show Fintype.card (Fin (hcL l h + nWg (hcL l h) (jcL l h) (CWt l h) + 2)) ≤ _
  generalize nWg (hcL l h) (jcL l h) (CWt l h) = N at h1 ⊢
  rw [Fintype.card_fin]
  nlinarith

/-- The shared registers of the slots: `O(n²)`. -/
lemma card_PieceR_le {h : ℕ} (hh : h ≤ kk l + 1) :
    Fintype.card (PieceR l h) ≤ 70 * (l + 1) ^ 2 := by
  have h1 := nWg_le hl hh
  have h2 := hcL_le hl h
  show Fintype.card (Fin 2 ⊕ ((Fin 6 ⊕ Fin 23) ⊕ ((Fin 1 ⊕ Fin (2 * hcL l h)) ⊕
    (Fin 1 ⊕ Fin (nWg (hcL l h) (jcL l h) (CWt l h)))))) ≤ _
  generalize nWg (hcL l h) (jcL l h) (CWt l h) = N at h1 ⊢
  simp only [Fintype.card_sum, Fintype.card_fin]
  nlinarith

/-- The leaf strings: `K = 21 b² ≤ 84 n^{10}`. -/
lemma KL_le : KL l ≤ 84 * (l + 1) ^ 10 := by
  have h := pow_bexp_le l
  unfold KL
  calc 21 * (2 ^ bexp l) ^ 2 ≤ 21 * (2 * (l + 1) ^ 5) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = 84 * (l + 1) ^ 10 := by ring

lemma bexp_le_l : bexp l ≤ l := by have := bexp_small hl; omega

/-- **The Toffoli bound of the leaf circuit**: `O(n^{11})`. -/
lemma leafKn_le : leafKn l ≤ 60000 * (l + 1) ^ 11 := by
  have h1 := KL_le hl
  have h2 := Algo.gridExp_le hl
  have h3 := bexp_le_l hl
  have h4 : (17 + 7 * gridExp l + 8 * bexp l) * KL l ≤ (17 + 7 * (2 * l + 16) + 8 * l) *
      (84 * (l + 1) ^ 10) := Nat.mul_le_mul (by omega) h1
  have h5 : (17 + 7 * (2 * l + 16) + 8 * l) * (84 * (l + 1) ^ 10) ≤ 84 * 129 * (l + 1) ^ 11 := by
    have : 17 + 7 * (2 * l + 16) + 8 * l ≤ 129 * (l + 1) := by omega
    calc (17 + 7 * (2 * l + 16) + 8 * l) * (84 * (l + 1) ^ 10) ≤
        129 * (l + 1) * (84 * (l + 1) ^ 10) := Nat.mul_le_mul_right _ this
      _ = 84 * 129 * (l + 1) ^ 11 := by ring
  have h6 : 1 ≤ (l + 1) ^ 11 := Nat.one_le_pow _ _ (by omega)
  have h7 : l + 1 ≤ (l + 1) ^ 11 := Nat.le_self_pow (by norm_num) _
  unfold leafKn
  nlinarith

/-- The temporaries of the leaf circuit: `O(n^{11})`. -/
lemma tL_le : Micro.tL (bexp l) (gridExp l) (KL l) ≤ 20000 * (l + 1) ^ 11 := by
  have ht := (Micro.counts_leafCircB (bexp l) (gridExp l) (KL l)).2.2
  have h1 := KL_le hl
  have h2 := Algo.gridExp_le hl
  have h3 := bexp_le_l hl
  have h4 : (17 + 7 * gridExp l + 8 * bexp l) * KL l ≤ 84 * 129 * (l + 1) ^ 11 := by
    have : 17 + 7 * gridExp l + 8 * bexp l ≤ 129 * (l + 1) := by omega
    calc (17 + 7 * gridExp l + 8 * bexp l) * KL l ≤ 129 * (l + 1) * (84 * (l + 1) ^ 10) :=
          Nat.mul_le_mul this h1
      _ = 84 * 129 * (l + 1) ^ 11 := by ring
  have h7 : l + 1 ≤ (l + 1) ^ 11 := Nat.le_self_pow (by norm_num) _
  rw [ht]
  nlinarith

end Sched

end Level

end Graded
