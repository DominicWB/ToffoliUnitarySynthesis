import GradedSynthesis.Tower.Tower
import GradedSynthesis.LeafCall.Level4
import GradedSynthesis.Round.Circuit

/-!
# The tower of four-scale levels

The four-scale analogue of `Tower.towerAux`: the same level parameters `TD K hc jc H T w`
(`Tower/Tower.lean`), with the four-scale large leaf `LeafCall.leafLevel4` at height `1` and the
coded four-scale node level `Node.gnodeLevelCoded4` at every height `H + 1`, each consuming the
coded calls of the level below (call spec `S`).

* `leafTripleW4`, `codedTripleW4`: the constant-width triples of the two kinds of levels (the
  same counts and widths as for the cubic levels).
* `towerAux4 D`: the level as a `LevelOn (Round.WW4 m hc jc H) (DW bexp hc jc H)`, the work and
  data wires of the four-scale program (`Round/Circuit.lean`: selector, separate flag,
  timestamp, piece signal and grade above every level), with its triple structure;
  `tower4 D` its `LevelImpl`. `tower4_W`, `tower4_Dw`: the wire types, by `rfl`.
* `tower4_leaf_sem`, `tower4_node_sem`: the logical unitaries of the two kinds of levels: the
  four-scale node program `Logical.nodeG4` over the microleaf unitaries, respectively over the
  logical unitaries of the level below, relabelled to the node's wires by `Round.eN4`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Tower

open Node Call Prog LeafCall

/-! ### The constant-width triples of the four-scale levels -/

/-- **The four-scale large leaf's triples** (`|cs| · 2` triples of width `wd ah al K`). -/
noncomputable def leafTripleW4 (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) (nb ah al : ℕ) (eAd : LeafCall.AdG h j ≃ Fin ah ⊕ Fin al) :
    TripleW (LeafCall.leafLevel4 bexp m K h j cs eA nb ah al eAd)
      (cs.length * Fintype.card (Fin 2)) (LeafCall.wd ah al K) where
  equiv := (LeafCall.leafLevel4_triple bexp m K h j cs eA nb ah al eAd).equiv
  width_eq _ := rfl
  coeffT := (LeafCall.leafLevel4_triple bexp m K h j cs eA nb ah al eAd).coeffT
  coeff_eq := (LeafCall.leafLevel4_triple bexp m K h j cs eA nb ah al eAd).coeff_eq

/-- **The triples of a coded four-scale node level** (`|cs|` triples of width `R · qt`). -/
noncomputable def codedTripleW4 (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (h j : ℕ) (hM : S.M = Fintype.card (AltG h j)) (nb : ℕ) :
    TripleW (gnodeLevelCoded4 C hT S h j hM nb) (Sec2.colList h).reverse.length (S.R * S.qt) where
  equiv := (gnodeLevelCoded4_triple C hT S h j hM nb).equiv
  width_eq _ := rfl
  coeffT := (gnodeLevelCoded4_triple C hT S h j hM nb).coeffT
  coeff_eq := (gnodeLevelCoded4_triple C hT S h j hM nb).coeff_eq

/-! ### The tower -/

variable (bexp m nb : ℕ) {K : ℕ} {hc jc : ℕ → ℕ}

/-- The type of a four-scale level at height `H`: the wire types of the four-scale program,
with a constant-width triple structure. -/
abbrev TLev4 (bexp m : ℕ) (hc jc : ℕ → ℕ) (H T w : ℕ) : Type 1 :=
  (L : LevelOn (Round.WW4 m hc jc H) (DW bexp hc jc H)) × TripleW L.toImpl T w

/-- **The four-scale levels of a tower** with their triple structures. -/
noncomputable def towerAux4 : {H T w : ℕ} → TD K hc jc H T w → TLev4 bexp m hc jc H T w
  | _, _, _, .leaf ah al eAd =>
    ⟨(leafLevel4 bexp m K (hc 0) (jc 0) (csOf (hc 0)) (eAL (hc 0) (jc 0)) nb ah al eAd).toOn,
      leafTripleW4 bexp m K (hc 0) (jc 0) (csOf (hc 0)) (eAL (hc 0) (jc 0)) nb ah al eAd⟩
  | _, _, _, .node (H := H) D S hM =>
    ⟨(gnodeLevelCoded4 (towerAux4 D).1.toImpl (towerAux4 D).2.toTriple
        (S.toCoded (towerAux4 D).2) (hc H) (jc H) hM nb).toOn,
      codedTripleW4 (towerAux4 D).1.toImpl (towerAux4 D).2.toTriple (S.toCoded (towerAux4 D).2)
        (hc H) (jc H) hM nb⟩

/-- **The four-scale level of a tower description** (wire types `Round.WW4 m hc jc H` and
`DW bexp hc jc H` by `rfl`). -/
noncomputable abbrev tower4 {H T w : ℕ} (D : TD K hc jc H T w) : LevelImpl :=
  (towerAux4 bexp m nb D).1.toImpl

/-- The triple structure of the four-scale level of a tower description. -/
noncomputable abbrev tower4Triple {H T w : ℕ} (D : TD K hc jc H T w) :
    TripleW (tower4 bexp m nb D) T w :=
  (towerAux4 bexp m nb D).2

lemma tower4_W {H T w : ℕ} (D : TD K hc jc H T w) :
    (tower4 bexp m nb D).W = Round.WW4 m hc jc H := rfl

lemma tower4_Dw {H T w : ℕ} (D : TD K hc jc H T w) :
    (tower4 bexp m nb D).Dw = DW bexp hc jc H := rfl

lemma tower4_leaf (ah al : ℕ) (eAd : AdG (hc 0) (jc 0) ≃ Fin ah ⊕ Fin al) :
    tower4 bexp m nb (TD.leaf (K := K) (hc := hc) (jc := jc) ah al eAd) =
      leafLevel4 bexp m K (hc 0) (jc 0) (csOf (hc 0)) (eAL (hc 0) (jc 0)) nb ah al eAd := rfl

lemma tower4_node {H Tc wc : ℕ} (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
    (hM : S.M = Fintype.card (AltG (hc H) (jc H))) :
    tower4 bexp m nb (TD.node D S hM) =
      gnodeLevelCoded4 (tower4 bexp m nb D) (tower4Triple bexp m nb D).toTriple
        (S.toCoded (tower4Triple bexp m nb D)) (hc H) (jc H) hM nb := rfl

/-- The programs of the four-scale leaf level: graded node programs over microleaf strings. -/
lemma tower4_leaf_Prog (ah al : ℕ) (eAd : AdG (hc 0) (jc 0) ≃ Fin ah ⊕ Fin al) :
    (tower4 bexp m nb (TD.leaf (K := K) (hc := hc) (jc := jc) ah al eAd)).Prog =
      GProg (hc 0) (jc 0) (Fin bexp) (Bits (Fin K)) nb := rfl

/-- The programs of a four-scale node level: graded node programs over the child level's
programs. -/
lemma tower4_node_Prog {H Tc wc : ℕ} (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
    (hM : S.M = Fintype.card (AltG (hc H) (jc H))) :
    (tower4 bexp m nb (TD.node D S hM)).Prog =
      GProg (hc H) (jc H) (DW bexp hc jc H) (tower4 bexp m nb D).Prog nb := rfl

/-! ### The logical unitaries of the levels -/

/-- The node wires: the level's relabelling `eW4 ∘ e4` is the program's `Round.eN4`. -/
lemma eW4_comp_e4 (H : ℕ) :
    (⇑(eW4 (hc H) (jc H) (Round.WW4 m hc jc H) (DW bexp hc jc H)) ∘
      ⇑(e4 : NW4 (hc H) (jc H) (Round.WW4 m hc jc H) (DW bexp hc jc H) ≃ _)) =
      ⇑(Round.eN4 (m := m) (hc := hc) (jc := jc) (bexp := bexp) H) := by
  funext x
  rcases x with s | (u | (τ | (w | (g | v)))) <;> rfl

/-- **The logical unitary of the four-scale leaf level**: the four-scale node program over the
microleaf unitaries of its child strings, with the program's basis words. -/
theorem tower4_leaf_sem (ah al : ℕ) (eAd : AdG (hc 0) (jc 0) ≃ Fin ah ⊕ Fin al)
    (p : GProg (hc 0) (jc 0) (Fin bexp) (Bits (Fin K)) nb) :
    (tower4 bexp m nb (TD.leaf (K := K) (hc := hc) (jc := jc) ah al eAd)).sem p =
      liftOp (Round.eN4 (m := m) (hc := hc) (jc := jc) (bexp := bexp) 0)
        (Prog.nodeG4 (fun a b => Micro.csemL bexp m K (p.kids a b))
          (Circ.listOp p.vw) (Circ.listOp p.ww)) := by
  show liftOp (eW4 (hc 0) (jc 0) (Prog.LW m) (Fin bexp))
      (liftOp e4 (nodeG4' (csOf (hc 0)) (fun a b => Micro.csemL bexp m K (p.kids a b))
        (Circ.listOp p.vw) (Circ.listOp p.ww))) = _
  rw [nodeG4'_colList, ← liftOp_comp (eW4 _ _ _ _).injective e4.injective]
  exact congrArg (fun f => liftOp f _) (eW4_comp_e4 bexp m 0)

/-- **The logical unitary of a four-scale node level**: the four-scale node program over the
logical unitaries of the level below, with the program's basis words. -/
theorem tower4_node_sem {H Tc wc : ℕ} (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
    (hM : S.M = Fintype.card (AltG (hc H) (jc H)))
    (p : GProg (hc H) (jc H) (DW bexp hc jc H) (tower4 bexp m nb D).Prog nb) :
    (tower4 bexp m nb (TD.node D S hM)).sem p =
      liftOp (Round.eN4 (m := m) (hc := hc) (jc := jc) (bexp := bexp) H)
        (Prog.nodeG4 (fun a b => (tower4 bexp m nb D).sem (p.kids a b))
          (Circ.listOp p.vw) (Circ.listOp p.ww)) := by
  show liftOp (eW4 (hc H) (jc H) (Round.WW4 m hc jc H) (DW bexp hc jc H))
      (liftOp e4 (nodeG4 (fun a b => (tower4 bexp m nb D).sem (p.kids a b))
        (Circ.listOp p.vw) (Circ.listOp p.ww))) = _
  rw [← liftOp_comp (eW4 _ _ _ _).injective e4.injective]
  exact congrArg (fun f => liftOp f _) (eW4_comp_e4 bexp m H)

end Tower

end Graded
