import GradedSynthesis.Tower.Tower

/-!
# The tower counts: the costs of the tower are affine in `2^lz` and `2^lw`

With a split caller label of `lz` undecoded and `lw` decoded wires, every cost of the tower has
the form `a · 2^lz + b · 2^lw + c` (`Aff`): the coefficient `a` is the volume of instruction bits
loaded through split loads (one Toffoli per column value and loaded bit), `b` the volume of the
indicators of the decoded part, `c` the base work. This file computes the three coefficients
level by level:

* `gnodeTcost_eq`, `gnodeWcost_eq`: a graded node's costs in terms of the cost of one child call;
* the large leaf (`leafAffT`, `leafAffW`, `leafTcost_le`, `leafWcost_le`);
* a coded graded node level over a child with affine costs (`nodeAffT`, `nodeAffW`,
  `codedTcost_le`, `nodeTcost_le`, `nodeWcost_le`);
* the tower (`towerAffT`, `towerAffW`, `tower_tcost_le`, `tower_wcost_le`).

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Count

open Node Call Prog LeafCall Tower

/-! ### Affine bounds -/

/-- An affine bound `a · 2^lz + b · 2^lw + c`. -/
structure Aff where
  a : ℝ
  b : ℝ
  c : ℝ

/-- Its value. -/
noncomputable def Aff.ev (f : Aff) (lz lw : ℕ) : ℝ := f.a * 2 ^ lz + f.b * 2 ^ lw + f.c

/-- `g` is bounded by the affine form `f`. -/
def AffLe (g : ℕ → ℕ → ℝ) (f : Aff) : Prop := ∀ lz lw, g lz lw ≤ f.ev lz lw

/-! ### The graded node's costs -/

section Node

variable (h j : ℕ) (CW CD : Type) [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- The constant part of one time slot (non-Clifford). -/
noncomputable def stepK : ℝ :=
  3 * (tcLam h j + (4 * Fintype.card (WN h j CW) + 11)) + 4 +
    2 * (3 * (h + 1) + 30 + 4 * 2 ^ (h + 1 + 3) + 8 * Fintype.card (WN h j CW))

/-- The constant part of one time slot (width). -/
noncomputable def wstepK : ℝ :=
  3 * (wcLam h + (Fintype.card (WN h j CW) + 4)) + 3 +
    2 * ((h + 1) + 10 + 2 ^ (h + 1 + 3) + Fintype.card (WN h j CW))

/-- The size of the basis-word gadget's library (words of length `nb + 3`). -/
noncomputable def libK (nb : ℕ) : ℝ := ((nb + 3 : ℕ) : ℝ) * ((libW (DQ h j CD)).length : ℝ)

lemma libK_nonneg (nb : ℕ) : 0 ≤ libK h j CD nb := by unfold libK; positivity

lemma gnodeTcost_eq (n : ℕ) (Evc : Type) [Fintype Evc] (wc : Evc → ℕ) (tC : ℝ) (nb lz lw : ℕ) :
    gnodeTcost h j CW CD n Evc wc tC nb lz lw =
      3 * n * tC + n * stepK h j CW + 12 * n * (∑ e, (wc e : ℝ)) + 6 * libK h j CD nb +
        (16 + 4 * libK h j CD nb) * 2 ^ lz + 36 * 2 ^ lw := by
  unfold gnodeTcost tcStepG tcWordG stepK libK
  rw [pow_add]
  push_cast
  ring

lemma gnodeWcost_eq (n : ℕ) (wC : ℝ) (nb lz lw : ℕ) :
    gnodeWcost h j CW CD n wC nb lz lw =
      3 * n * wC + n * wstepK h j CW + (7 + 2 * libK h j CD nb) + 3 * 2 ^ lz + 9 * 2 ^ lw := by
  unfold gnodeWcost wcStepG wcWordG wstepK libK
  rw [pow_add]
  push_cast
  ring

end Node

/-! ### The large leaf -/

section Leaf

variable (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) (nb ah al : ℕ)

/-- The constant part of one fed call. -/
noncomputable def leafBase : ℝ :=
  2 * (2 ^ ah + 2 ^ al) + 2 * (2 ^ al * K) + 6 * ((Micro.ipL bexp m K).length : ℝ)

lemma tCL_eq (lz : ℕ) : (tCL bexp m K ah al lz : ℝ) =
    leafBase bexp m K ah al + 12 * (2 * (wd ah al K : ℝ) + 1) * 2 ^ lz := by
  unfold tCL leafBase
  push_cast
  ring

/-- **The non-Clifford cost of the large leaf**, affinely. -/
noncomputable def leafAffT : Aff where
  a := 36 * cs.length * (2 * (wd ah al K : ℝ) + 1) + 4 * libK h j (Fin bexp) nb + 18
  b := 38
  c := 3 * cs.length * leafBase bexp m K ah al + cs.length * stepK h j (Prog.LW m) +
    24 * cs.length * (wd ah al K : ℝ) + 6 * libK h j (Fin bexp) nb

lemma leafTcost_le : AffLe (leafTcost bexp m K h j cs nb ah al) (leafAffT bexp m K h j cs nb ah al) := by
  intro lz lw
  unfold leafTcost Aff.ev leafAffT
  rw [gnodeTcost_eq, tCL_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) lz, pow_pos (by norm_num : (0 : ℝ) < 2) lw]

/-- **The width of the large leaf**, affinely. -/
noncomputable def leafAffW : Aff where
  a := 4
  b := 10
  c := 3 * cs.length * (wCL bexp m K ah al : ℝ) + cs.length * wstepK h j (Prog.LW m) +
    (7 + 2 * libK h j (Fin bexp) nb)

lemma leafWcost_le : AffLe (leafWcost bexp m K h j cs nb ah al) (leafAffW bexp m K h j cs nb ah al) := by
  intro lz lw
  unfold leafWcost Aff.ev leafAffW
  rw [gnodeWcost_eq]
  push_cast
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) lz, pow_pos (by norm_num : (0 : ℝ) < 2) lw]

end Leaf

/-! ### A coded graded node level -/

section Coded

variable (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)

/-- The three coefficients of one coded child call over a child with affine cost `f`
(`P = |PSG|` local label wires). -/
noncomputable def codedAffT (f : Aff) (P : ℕ) : Aff where
  a := f.a + 4 * S.R * S.qt + 4 + 2 * (S.q * S.q + 2 * S.q) * ∑ t, (2 * (hT.tw t : ℝ) + 1)
  b := (4 * f.b + 8) * 2 ^ P
  c := f.c + 8 * S.qt * S.ng + 12 * (S.q * S.q + 2 * S.q) * ∑ t, (hT.tw t : ℝ) + 2 * 2 ^ P

lemma codedTcost_le {f : Aff} (hf : AffLe C.tcost f) (hb : 0 ≤ f.b) (P lz lw : ℕ) :
    codedTcost C hT S lz (lw + 2) P ≤ (codedAffT C hT S f P).ev lz lw := by
  unfold codedTcost Aff.ev codedAffT
  have h1 := hf lz (lw + 2 + P)
  unfold Aff.ev at h1
  have e1 : (2 : ℝ) ^ (lw + 2 + P) = 4 * 2 ^ P * 2 ^ lw := by
    rw [pow_add, pow_add]; ring
  have e2 : (2 : ℝ) ^ (lw + 2) = 4 * 2 ^ lw := by rw [pow_add]; ring
  rw [e1] at h1
  rw [e2]
  have e3 : (∑ t, (12 * (hT.tw t : ℝ) + (2 * hT.tw t + 1) * (2 * 2 ^ lz))) =
      12 * ∑ t, (hT.tw t : ℝ) + 2 * 2 ^ lz * ∑ t, (2 * (hT.tw t : ℝ) + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [e3]
  push_cast
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) lz, pow_pos (by norm_num : (0 : ℝ) < 2) lw,
    pow_pos (by norm_num : (0 : ℝ) < 2) P]

/-- The width coefficients of one coded child call over a child with affine width `f`. -/
noncomputable def codedAffW (f : Aff) (P : ℕ) : Aff where
  a := f.a + 1
  b := (4 * f.b + 4) * 2 ^ P
  c := f.c + ∑ e, (4 * C.width e : ℝ) + (6 * S.R * S.qt + 2 * S.h * (S.qt + Nat.clog 2 S.R) +
    S.ng + nGrp S.M S.q + 2 ^ P + P + (4 * (S.q * S.q + 2 * S.q) + 2) * ∑ t, (hT.tw t : ℝ) + 6)

lemma codedWcost_le {f : Aff} (hf : AffLe C.wcost f) (P lz lw : ℕ) :
    codedWcost C hT S lz (lw + 2) P ≤ (codedAffW C hT S f P).ev lz lw := by
  unfold codedWcost Aff.ev codedAffW
  have h1 := hf lz (lw + 2 + P)
  unfold Aff.ev at h1
  have e1 : (2 : ℝ) ^ (lw + 2 + P) = 4 * 2 ^ P * 2 ^ lw := by
    rw [pow_add, pow_add]; ring
  have e2 : (2 : ℝ) ^ (lw + 2) = 4 * 2 ^ lw := by rw [pow_add]; ring
  rw [e1] at h1
  rw [e2]
  push_cast
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) lz, pow_pos (by norm_num : (0 : ℝ) < 2) lw,
    pow_pos (by norm_num : (0 : ℝ) < 2) P]

variable (h j : ℕ) (hM : S.M = Fintype.card (AltG h j)) (nb : ℕ)

/-- **The non-Clifford cost of a coded graded node level**, affinely. -/
noncomputable def nodeAffT (f : Aff) : Aff where
  a := 3 * (Sec2.colList h).reverse.length * (codedAffT C hT S f (Fintype.card (PSG h j))).a +
    16 + 4 * libK h j C.Dw nb
  b := 3 * (Sec2.colList h).reverse.length * (codedAffT C hT S f (Fintype.card (PSG h j))).b + 36
  c := 3 * (Sec2.colList h).reverse.length * (codedAffT C hT S f (Fintype.card (PSG h j))).c +
    (Sec2.colList h).reverse.length * stepK h j C.W +
    12 * (Sec2.colList h).reverse.length * ((S.R * S.qt : ℕ) : ℝ) + 6 * libK h j C.Dw nb

lemma nodeTcost_le {f : Aff} (hf : AffLe C.tcost f) (hb : 0 ≤ f.b) :
    AffLe (gnodeLevelCoded C hT S h j hM nb).tcost (nodeAffT C hT S h j nb f) := by
  intro lz lw
  show gnodeTcost h j C.W C.Dw (Sec2.colList h).reverse.length Unit (fun _ => S.R * S.qt)
    (codedTcost C hT S lz (lw + 2) (Fintype.card (PSG h j))) nb lz lw ≤ _
  rw [gnodeTcost_eq]
  have h1 := codedTcost_le C hT S hf hb (Fintype.card (PSG h j)) lz lw
  unfold Aff.ev at h1 ⊢
  unfold nodeAffT
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  have hn : (0 : ℝ) ≤ (Sec2.colList h).reverse.length := Nat.cast_nonneg _
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) lz, pow_pos (by norm_num : (0 : ℝ) < 2) lw]

/-- **The width of a coded graded node level**, affinely. -/
noncomputable def nodeAffW (f : Aff) : Aff where
  a := 3 * (Sec2.colList h).reverse.length * (codedAffW C hT S f (Fintype.card (PSG h j))).a + 3
  b := 3 * (Sec2.colList h).reverse.length * (codedAffW C hT S f (Fintype.card (PSG h j))).b + 9
  c := 3 * (Sec2.colList h).reverse.length * (codedAffW C hT S f (Fintype.card (PSG h j))).c +
    (Sec2.colList h).reverse.length * wstepK h j C.W + (7 + 2 * libK h j C.Dw nb)

lemma nodeWcost_le {f : Aff} (hf : AffLe C.wcost f) :
    AffLe (gnodeLevelCoded C hT S h j hM nb).wcost (nodeAffW C hT S h j nb f) := by
  intro lz lw
  show gnodeWcost h j C.W C.Dw (Sec2.colList h).reverse.length
    (codedWcost C hT S lz (lw + 2) (Fintype.card (PSG h j))) nb lz lw ≤ _
  rw [gnodeWcost_eq]
  have h1 := codedWcost_le C hT S hf (Fintype.card (PSG h j)) lz lw
  unfold Aff.ev at h1 ⊢
  unfold nodeAffW
  have hn : (0 : ℝ) ≤ (Sec2.colList h).reverse.length := Nat.cast_nonneg _
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) lz, pow_pos (by norm_num : (0 : ℝ) < 2) lw]

end Coded

/-! ### The tower -/

section TowerAff

variable (bexp m nb : ℕ) {K : ℕ} {hc jc : ℕ → ℕ}

/-- **The affine non-Clifford cost of a tower level.** -/
noncomputable def towerAffT : {H T w : ℕ} → TD K hc jc H T w → Aff
  | _, _, _, .leaf ah al _ =>
    leafAffT bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al
  | _, _, _, .node (H := H) D S hM =>
    nodeAffT (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
      (S.toCoded (towerTriple bexp m nb D)) (hc H) (jc H) nb (towerAffT D)

/-- **The affine width of a tower level.** -/
noncomputable def towerAffW : {H T w : ℕ} → TD K hc jc H T w → Aff
  | _, _, _, .leaf ah al _ =>
    leafAffW bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al
  | _, _, _, .node (H := H) D S hM =>
    nodeAffW (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
      (S.toCoded (towerTriple bexp m nb D)) (hc H) (jc H) nb (towerAffW D)

lemma towerAffT_b_nonneg : ∀ {H T w : ℕ} (D : TD K hc jc H T w), 0 ≤ (towerAffT bexp m nb D).b
  | _, _, _, .leaf ah al _ => by
    show (0 : ℝ) ≤ 38; norm_num
  | _, _, _, .node (H := H) D S hM => by
    have ih := towerAffT_b_nonneg D
    show 0 ≤ 3 * ((csOf (hc H)).length : ℝ) * ((4 * (towerAffT bexp m nb D).b + 8) *
      2 ^ Fintype.card (PSG (hc H) (jc H))) + 36
    have : (0 : ℝ) ≤ (csOf (hc H)).length := Nat.cast_nonneg _
    positivity

/-- **The tower's non-Clifford cost is affine in `2^lz`, `2^lw`.** -/
theorem tower_tcost_le : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    AffLe (tower bexp m nb D).tcost (towerAffT bexp m nb D)
  | _, _, _, .leaf ah al _ =>
    leafTcost_le bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al
  | _, _, _, .node (H := H) D S hM =>
    nodeTcost_le (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
      (S.toCoded (towerTriple bexp m nb D)) (hc H) (jc H) hM nb (tower_tcost_le D)
      (towerAffT_b_nonneg bexp m nb D)

/-- **The tower's width is affine in `2^lz`, `2^lw`.** -/
theorem tower_wcost_le : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    AffLe (tower bexp m nb D).wcost (towerAffW bexp m nb D)
  | _, _, _, .leaf ah al _ =>
    leafWcost_le bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al
  | _, _, _, .node (H := H) D S hM =>
    nodeWcost_le (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
      (S.toCoded (towerTriple bexp m nb D)) (hc H) (jc H) hM nb (tower_wcost_le D)

end TowerAff

end Count

end Graded
