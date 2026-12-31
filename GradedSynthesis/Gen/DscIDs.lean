import GradedSynthesis.Gen.InvMain
import GradedSynthesis.Gen.PrgLeafFeed
import GradedSynthesis.Gen.DscTabCost

/-!
# The description data of the calls from a counted family (Theorem 2.2, Section 7)

The generators of the call circuits read their description data from the counted family of
annotated programs of the call (`Dsc.Fam`, `Dsc.Rep`):

* `idsOf`, **`idsOf_OK`**: the data of an invocation at height `h + 1` (`InvG.IDs`): the seed
  tables of the two basis words (`IWord.sdT`, Eq. (222)) and the table of the correction rule of
  the consumed packed phase state (`InvG.qTab` of `ISup.QI`, Proposition 6.3); with the costs
  `idsOf_sd_cost_le` (one evaluation) and `idsOf_Qt_cost_le` (the whole table);
* `describes_leafCR_leafDR`, `costLE_leafCR_leafDR`: the leaf-level call (Section 7.1) with the
  leaf data `Dsc.leafDR` of a family at height zero, and its cost with `cd + 1` for a family of
  cost at most `cd` on the ranks;
* `rootPrepR_rootFR_val`: the root phase preparation (Eq. (220), `Ext.rootPrepR`) with the
  counted root matrices `Dsc.rootFR` of a family is the preparation `Ext.rootPrep` of the
  matrices `RtSel.rootFm`, relabelled.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Gen

namespace Dsc

open Exec Graded.Round Graded.Level Graded.Sec5 Graded.Prog

section Inv

variable {l : ℕ} (F : SeedFamily l) (R : PlanR)

/-- **The description data of an invocation** at height `h + 1` from a counted family `d`: the
seed tables `sdTR` and the table of the correction rule `QItabR`. -/
def idsOf (h Lr Lc Li : ℕ) (d : Fam F (h + 1)) : InvG.IDs where
  sd := sdTR F R h Li d
  Qt := QItabR F R h Lr Lc Li d

variable {R} {P : Plan l} (hl : 4095 ≤ l)

/-- **The description data of an invocation compute the seed tables and the correction table**
of the selection computed by the family. -/
theorem idsOf_OK (hR : R.OK P) (h Lr Lc Li : ℕ) (d : Fam (walshFam l) (h + 1))
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (hd : Rep (walshFam l) P hl d desc) :
    InvG.IDs.OK P hl h Lr Lc Li desc (idsOf (walshFam l) R h Lr Lc Li d) :=
  ⟨fun i r c y k => sdTR_val hl hR h Lr Lc Li d desc hd i r c y k,
    QItabR_val hl hR h Lr Lc Li d desc hd⟩

/-- **The cost of one evaluation of the seed tables**: the family at the parts of the child
label (at most `cd`) and `Li + Lin (h + 1) + 6` operations. -/
theorem idsOf_sd_cost_le (hR : R.OK P) {Z c cd : ℕ} (h Lr Lc Li : ℕ) (d : Fam F (h + 1))
    (i r cc y k : ℕ) (hC1 : (R.LinR (h + 1)).cost ≤ c) (hL : Li + P.Lin (h + 1) + 1 < Z)
    (hy : y < 2 ^ (Li + P.Lin (h + 1) + 1)) (hi : i < 2 ^ Z)
    (hd : ∀ i' v', i' < 2 ^ Li → v' < 2 ^ P.Lin (h + 1) → (d r cc i' v').cost ≤ cd) :
    ((idsOf F R h Lr Lc Li d).sd i r cc y k).cost ≤
      cd + c + (Li + P.Lin (h + 1) + 6) * cB Z + 1 :=
  sdTR_cost_le F hR h Li d i r cc y k hC1 hL hy hi hd

/-- **The cost of the table of the correction rule** of an invocation (`QItabB`). -/
theorem idsOf_Qt_cost_le (hR : R.OK P) {Z c cd : ℕ} (h Lr Lc Li : ℕ) (d : Fam F (h + 1))
    (hC : R.CostAt P c h) (hZ : bankN P h < 2 ^ Z) (hL : Lr + Lc + Li + 1 < Z)
    (hd : ∀ r cc i v, r < 2 ^ Lr → cc < 2 ^ Lc → i < 2 ^ Li → v < 2 ^ P.Lin (h + 1) →
      (d r cc i v).cost ≤ cd) :
    (idsOf F R h Lr Lc Li d).Qt.cost ≤ QItabB Lr Lc Li (hcL l h) (P.gI h)
      ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)
      (8 * cB Z + bankB (P.sp h).M (Supply.nEv (P.sp h).q (Hn l h)) (P.sp h).q c
        (supDB c cd (cB Z) (Hn l h) (P.wid h)) (cB Z)) c (cB Z) :=
  QItabR_cost_le F hR h Lr Lc Li d hC hZ hL hd

end Inv

section Leaf

variable {l : ℕ} (F : SeedFamily l) {P : Plan l} (hl : 4095 ≤ l)

/-- **The leaf-level call is described with the leaf data of a family** at height zero computing
its selection (`PrgLeaf.describes_leafCR`). -/
theorem describes_leafCR_leafDR {Lr Lc Li : ℕ} (d : Fam F 0) (desc : P.DescF (F := F) 0 Lr Lc Li)
    (hd : Rep F P hl d desc) :
    CallRec.Describes (fun wR => PrgLeaf.leafCR 7 (Depth.bexp l) (gridExp l) (KL l) Lr Lc Li
      P.ah P.al (leafDR F d) wR) (P.leafC desc) :=
  PrgLeaf.describes_leafCR P desc (leafDR F d) (leafDR_val F hl d desc hd)

/-- The leaf data cost one more operation than the family. -/
lemma leafDR_cost_le {Lr Lc Li ah al K cd : ℕ} (d : Fam F 0)
    (hd : ∀ r c i a, r < 2 ^ Lr → c < 2 ^ Lc → i < 2 ^ Li → a < 2 ^ (ah + al) →
      (d r c i a).cost ≤ cd) :
    ∀ r c i a k, r < 2 ^ Lr → c < 2 ^ Lc → i < 2 ^ Li → a < 2 ^ (ah + al) → k < K →
      (leafDR F d r c i a k).cost ≤ cd + 1 := fun r c i a k hr hc hi ha _ => by
  rw [leafDR_cost]
  have := hd r c i a hr hc hi ha
  omega

/-- **The cost of the leaf-level call with the leaf data of a family** (`PrgLeaf.costLE_leafCR`
with `cd + 1`). -/
theorem costLE_leafCR_leafDR {B bexp m K Lr Lc Li ah al Z cd : ℕ}
    (hZ : PrgLeaf.LfZ B bexp m K Lr Lc Li ah al Z) (d : Fam F 0)
    (hd : ∀ r c i a, r < 2 ^ Lr → c < 2 ^ Lc → i < 2 ^ Li → a < 2 ^ (ah + al) →
      (d r c i a).cost ≤ cd) :
    CallRec.CostLE Z (fun wR => PrgLeaf.leafCR B bexp m K Lr Lc Li ah al (leafDR F d) wR)
      (PrgLeaf.leafA B bexp m K Lr Lc Li ah al Z (cd + 1))
      (PrgLeaf.leafN bexp m K Lr Lc Li ah al) :=
  PrgLeaf.costLE_leafCR hZ (leafDR F d) (cd + 1) (leafDR_cost_le F d hd)

end Leaf

section Root

variable {l : ℕ} {R : PlanR} {P : Plan l} (hl : 4095 ≤ l)

/-- **The root phase preparation from a family** (Eq. (220)): `Ext.rootPrepR` with the counted
root matrices `rootFR` is the preparation `Ext.rootPrep` of the matrices `RtSel.rootFm` of the
selection computed by the family, its wires numbered by `f`. -/
theorem rootPrepR_rootFR_val (hR : R.OK P) (h Lr Lc : ℕ) {F : SeedFamily l} (d : Fam F (h + 1))
    (desc : P.DescF (F := F) (h + 1) Lr Lc 0) (hd : Rep F P hl d desc) {ι : Type} (f : ι → ℕ)
    (Rw : Bits (Fin Lr) → ι) (C : Bits (Fin Lc) → ι)
    (res : Fin (P.wid (h + 1) + P.wid (h + 1)) → ι) (A : Bits (Fin Lr) × Fin (P.wid (h + 1)) → ι)
    (B : Bits (Fin Lc) × Fin (P.wid (h + 1)) → ι) (aux : ι) (RR CR resR AR BR : ℕ → Cnt ℕ)
    (hRR : ∀ a, (RR (Rk.rk a)).val = f (Rw a)) (hC : ∀ c, (CR (Rk.rk c)).val = f (C c))
    (hres : ∀ k : Fin (P.wid (h + 1) + P.wid (h + 1)), (resR k).val = f (res k))
    (hA : ∀ p, (AR (Rk.rk p)).val = f (A p)) (hB : ∀ q, (BR (Rk.rk q)).val = f (B q)) :
    (Ext.rootPrepR Lr Lc (P.wid (h + 1)) (rootFR F R h d) RR CR resR AR BR (f aux)).val =
      (Ext.rootPrep (RtSel.rootFm P hl (h + 1) Lr Lc desc) Rw C res A B aux).map (Gate.map f) :=
  Ext.rootPrepR_val f _ Rw C res A B aux _ RR CR resR AR BR
    (fun a c k k' => rootFR_val hl hR h Lr Lc d desc hd a c k k') hRR hC hres hA hB

end Root

end Dsc

end Gen

end Graded
