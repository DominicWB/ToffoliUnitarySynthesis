import GradedSynthesis.Tower.Base
import GradedSynthesis.Prog.Tree

/-!
# The tower over the heights of a schedule

All levels of one fixed-accuracy program, from the shapes `(hc H, jc H)` of the nodes at the
heights `H + 1` (the schedule; the large leaf at height `1`, the root at the top):

* `TD K hc jc H T w`: the per-level parameters (an inductive family). `leaf ah al eAd` is the
  large leaf at height `1` (`leafLevel`, address split `eAd`); `node D S hM` is the coded graded
  node level at height `H + 1` over the tower `D` of height `H`, with the coded call spec
  `S : SpecW Tc wc` of the level below (`S.M = |AltG (hc H) (jc H)|`). The indices `T`, `w` are
  the triple count and the constant event width of the level (`|cs|·2`, `wd ah al K` for the
  leaf; `|cs|`, `R·qt` for coded node levels), so that the parent's spec can be stated before the
  child level exists.
* `towerAux D`: the level as a `LevelOn (WW m hc jc H) (DW bexp hc jc H)` (the program's work
  and data wires of the sampler's tree, `Prog/Tree.lean`) together with its triple structure;
  `tower D` its `LevelImpl`: `(tower D).W = WW m hc jc H` and `(tower D).Dw = DW bexp hc jc H`
  hold by `rfl`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Tower

open Node Call Prog LeafCall

/-- The colours of a node with `h` colour bits, in the order of the graded timestamp product. -/
abbrev csOf (h : ℕ) : List (Fin h → Bool) := (Sec2.colList h).reverse

/-- The enumeration of the pooled alternatives of the large leaf. -/
noncomputable abbrev eAL (h j : ℕ) : AltG h j ≃ Fin (Fintype.card (AltG h j)) :=
  Fintype.equivFin _

/-- **The parameters of all levels of a tower** (indices: height `H`, triple count `T` and
constant event width `w` of the top level). -/
inductive TD (K : ℕ) (hc jc : ℕ → ℕ) : ℕ → ℕ → ℕ → Type
  /-- The large leaf at height `1`, address split `eAd`. -/
  | leaf (ah al : ℕ) (eAd : AdG (hc 0) (jc 0) ≃ Fin ah ⊕ Fin al) :
      TD K hc jc 1 ((csOf (hc 0)).length * Fintype.card (Fin 2)) (wd ah al K)
  /-- The coded graded node level at height `H + 1` over `D`, coded call spec `S`. -/
  | node {H Tc wc : ℕ} (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
      (hM : S.M = Fintype.card (AltG (hc H) (jc H))) :
      TD K hc jc (H + 1) (csOf (hc H)).length (S.R * S.qt)

variable (bexp m nb : ℕ) {K : ℕ} {hc jc : ℕ → ℕ}

/-- The type of the level at height `H`: wire types fixed, with a constant-width triple
structure. -/
abbrev TLev (bexp m : ℕ) (hc jc : ℕ → ℕ) (H T w : ℕ) : Type 1 :=
  (L : LevelOn (WW m hc jc H) (DW bexp hc jc H)) × TripleW L.toImpl T w

/-- **The levels of the tower** with their triple structures. -/
noncomputable def towerAux : {H T w : ℕ} → TD K hc jc H T w → TLev bexp m hc jc H T w
  | _, _, _, .leaf ah al eAd =>
    ⟨(leafLevel bexp m K (hc 0) (jc 0) (csOf (hc 0)) (eAL (hc 0) (jc 0)) nb ah al eAd).toOn,
      leafTripleW bexp m K (hc 0) (jc 0) (csOf (hc 0)) (eAL (hc 0) (jc 0)) nb ah al eAd⟩
  | _, _, _, .node (H := H) D S hM =>
    ⟨(gnodeLevelCoded (towerAux D).1.toImpl (towerAux D).2.toTriple (S.toCoded (towerAux D).2)
        (hc H) (jc H) hM nb).toOn,
      codedTripleW (towerAux D).1.toImpl (towerAux D).2.toTriple (S.toCoded (towerAux D).2)
        (hc H) (jc H) hM nb⟩

/-- **The level of a tower description** (wire types `WW m hc jc H` and `DW bexp hc jc H` by
`rfl`). -/
noncomputable abbrev tower {H T w : ℕ} (D : TD K hc jc H T w) : LevelImpl :=
  (towerAux bexp m nb D).1.toImpl

/-- The triple structure of the level of a tower description (`T` triples of width `w`). -/
noncomputable abbrev towerTriple {H T w : ℕ} (D : TD K hc jc H T w) :
    TripleW (tower bexp m nb D) T w :=
  (towerAux bexp m nb D).2

lemma tower_W {H T w : ℕ} (D : TD K hc jc H T w) : (tower bexp m nb D).W = WW m hc jc H := rfl

lemma tower_Dw {H T w : ℕ} (D : TD K hc jc H T w) :
    (tower bexp m nb D).Dw = DW bexp hc jc H := rfl

lemma tower_leaf (ah al : ℕ) (eAd : AdG (hc 0) (jc 0) ≃ Fin ah ⊕ Fin al) :
    tower bexp m nb (TD.leaf (K := K) (hc := hc) (jc := jc) ah al eAd) =
      leafLevel bexp m K (hc 0) (jc 0) (csOf (hc 0)) (eAL (hc 0) (jc 0)) nb ah al eAd := rfl

lemma tower_node {H Tc wc : ℕ} (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
    (hM : S.M = Fintype.card (AltG (hc H) (jc H))) :
    tower bexp m nb (TD.node D S hM) =
      gnodeLevelCoded (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
        (S.toCoded (towerTriple bexp m nb D)) (hc H) (jc H) hM nb := rfl

/-- The programs of the leaf level: graded node programs over microleaf strings. -/
lemma tower_leaf_Prog (ah al : ℕ) (eAd : AdG (hc 0) (jc 0) ≃ Fin ah ⊕ Fin al) :
    (tower bexp m nb (TD.leaf (K := K) (hc := hc) (jc := jc) ah al eAd)).Prog =
      GProg (hc 0) (jc 0) (Fin bexp) (Bits (Fin K)) nb := rfl

/-- The programs of a node level: graded node programs over the child level's programs. -/
lemma tower_node_Prog {H Tc wc : ℕ} (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
    (hM : S.M = Fintype.card (AltG (hc H) (jc H))) :
    (tower bexp m nb (TD.node D S hM)).Prog =
      GProg (hc H) (jc H) (DW bexp hc jc H) (tower bexp m nb D).Prog nb := rfl

end Tower

end Graded
