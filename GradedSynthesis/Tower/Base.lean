import GradedSynthesis.LeafCall.Level
import GradedSynthesis.Phys.CallRoute

/-!
# The tower: generic devices

* `LevelOn W Dw`: a `LevelImpl` whose work and data wire types are *parameters*. A recursion over
  the heights whose motive is `LevelOn (WW … H) (DW … H)` fixes the wire types of every level
  definitionally (`LevelOn.toImpl`, `LevelImpl.toOn`).
* `TripleW I T w`: a triple structure with `T` triples of constant width `w` given as parameters
  (`TripleW.toTriple`: `T` and `tw = fun _ => w` hold definitionally), so that the parent's coded
  call spec can be stated before the child level exists (`SpecW`).
* `SpecW Tc wc`: a coded call specification for a child with `Tc` triples of width `wc`
  (`SpecW.toCoded`, `SpecW.ofRoute`).
* The constant-width triples of the two kinds of levels: `leafTripleW`, `codedTripleW`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Tower

open Node Call

/-! ### Levels with fixed wire types -/

/-- A `LevelImpl` whose work and data wire types are parameters. -/
structure LevelOn (W Dw : Type) [Fintype W] [DecidableEq W] [Fintype Dw] [DecidableEq Dw] :
    Type 1 where
  Prog : Type
  sem : Prog → Op (W ⊕ Dw)
  sem_unitary : ∀ p, sem p ∈ Matrix.unitaryGroup (Bits (W ⊕ Dw)) ℂ
  Ev : Type
  fE : Fintype Ev
  dE : DecidableEq Ev
  width : Ev → ℕ
  coeff : Prog → ∀ e, Matrix (Fin (width e)) (Fin (width e)) (ZMod 2)
  tcost : ℕ → ℕ → ℝ
  wcost : ℕ → ℕ → ℝ
  scost : ℕ → ℕ → ℝ
  consume : ∀ (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]
      (tgt : Bits (Lz ⊕ Lw) → Prog × Bool × Bool),
    Node.LCons (Lz ⊕ Lw) (W ⊕ Dw) Ev width (fun x => coeff (tgt x).1)
      (fun x => execOp (sem (tgt x).1) (tgt x).2.1 (tgt x).2.2)
      (tcost (Fintype.card Lz) (Fintype.card Lw)) (wcost (Fintype.card Lz) (Fintype.card Lw))
      (scost (Fintype.card Lz) (Fintype.card Lw))

attribute [instance] LevelOn.fE LevelOn.dE

/-- The `LevelImpl` of a level with fixed wire types (`W`, `Dw` definitionally). -/
@[reducible] noncomputable def LevelOn.toImpl {W Dw : Type} [Fintype W] [DecidableEq W]
    [Fintype Dw] [DecidableEq Dw] (L : LevelOn W Dw) : LevelImpl where
  W := W
  Dw := Dw
  fW := inferInstance
  dW := inferInstance
  fD := inferInstance
  dD := inferInstance
  Prog := L.Prog
  sem := L.sem
  sem_unitary := L.sem_unitary
  Ev := L.Ev
  fE := L.fE
  dE := L.dE
  width := L.width
  coeff := L.coeff
  tcost := L.tcost
  wcost := L.wcost
  scost := L.scost
  consume := L.consume

/-- A `LevelImpl` as a level on its own wire types. -/
@[reducible] noncomputable def _root_.Graded.LevelImpl.toOn (I : LevelImpl) :
    LevelOn I.W I.Dw where
  Prog := I.Prog
  sem := I.sem
  sem_unitary := I.sem_unitary
  Ev := I.Ev
  fE := I.fE
  dE := I.dE
  width := I.width
  coeff := I.coeff
  tcost := I.tcost
  wcost := I.wcost
  scost := I.scost
  consume := I.consume

lemma toOn_toImpl (I : LevelImpl) : I.toOn.toImpl = I := rfl

/-! ### Triples with constant width -/

/-- A triple structure with `T` triples of the constant width `w` (both parameters). -/
structure TripleW (I : LevelImpl) (T w : ℕ) where
  equiv : I.Ev ≃ Fin T × Fin 3
  width_eq : ∀ e, I.width e = w
  coeffT : I.Prog → Fin T → Matrix (Fin w) (Fin w) (ZMod 2)
  coeff_eq : ∀ p e, I.coeff p e =
    (coeffT p (equiv e).1).submatrix (Fin.cast (width_eq e)) (Fin.cast (width_eq e))

/-- The triple structure of a `TripleW` (`T` and `tw = fun _ => w` definitionally). -/
@[reducible] def TripleW.toTriple {I : LevelImpl} {T w : ℕ} (t : TripleW I T w) : I.Triple where
  T := T
  equiv := t.equiv
  tw _ := w
  width_eq := t.width_eq
  coeffT := t.coeffT
  coeff_eq := t.coeff_eq

lemma TripleW.card_Ev {I : LevelImpl} {T w : ℕ} (t : TripleW I T w) :
    Fintype.card I.Ev = T * 3 := by
  rw [Fintype.card_congr t.equiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **The area of a level with a constant-width triple structure**: `3 T w²`. -/
lemma TripleW.area_eq {I : LevelImpl} {T w : ℕ} (t : TripleW I T w) :
    I.area = (T * 3 : ℕ) * (w : ℝ) ^ 2 := by
  unfold LevelImpl.area
  simp only [t.width_eq, Finset.sum_const, Finset.card_univ, t.card_Ev, nsmul_eq_mul]

/-- The sum of the widths of a level with a constant-width triple structure. -/
lemma TripleW.sum_width {I : LevelImpl} {T w : ℕ} (t : TripleW I T w) :
    (∑ e, (I.width e : ℝ)) = (T * 3 : ℕ) * (w : ℝ) := by
  simp only [t.width_eq, Finset.sum_const, Finset.card_univ, t.card_Ev, nsmul_eq_mul]

/-! ### Coded call specifications for a constant-width child template -/

/-- The widths of the encoded group template of a child with `Tc` triples of width `wc`. -/
def encWT (Tc wc q : ℕ) : Fin (Tc * (q * q + (q + q))) → ℕ := fun _ => wc

/-- **A coded call specification** for a child with `Tc` triples of constant width `wc` (a copy
of `Call.CodedSpec`, which depends on the child level; see `SpecW.toCoded`). -/
structure SpecW (Tc wc : ℕ) where
  q : ℕ
  qt : ℕ
  M : ℕ
  R : ℕ
  h : ℕ
  hq : 0 < q
  hqt : 0 < qt
  τ : Fin h ≃ Bank.TileIdx (encWT Tc wc q) qt
  m : Fin (nGrp M q) → Fin h → Fin R × Fin R
  hm : Bank.IsBank m
  rt : Bank.Router R h
  hrt : Bank.BatchW.Tests m rt
  /-- The size condition of the routing lemma under which a random graph passes the tests with
  probability at least `61/70` (`Bank.BatchW.P_tests_ge`). -/
  hdraw : 30 * R * h ≤ 4 ^ rt.k

/-- The number of shared ancillas of the bank event. -/
abbrev SpecW.ng {Tc wc : ℕ} (S : SpecW Tc wc) : ℕ := Bank.BatchW.ancN S.rt.k S.R

/-- The coded call specification for an actual child level. -/
@[reducible] def SpecW.toCoded {Tc wc : ℕ} (S : SpecW Tc wc) {C : LevelImpl}
    (t : TripleW C Tc wc) : CodedSpec C t.toTriple where
  q := S.q
  qt := S.qt
  M := S.M
  R := S.R
  h := S.h
  hq := S.hq
  hqt := S.hqt
  τ := S.τ
  m := S.m
  hm := S.hm
  rt := S.rt
  hrt := S.hrt

/-- A spec from a tiling, a bank and routing data (copy of `CodedSpec.ofRoute`). -/
noncomputable def SpecW.ofRoute (Tc wc q qt M R h : ℕ) (hq : 0 < q) (hqt : 0 < qt)
    (τ : Fin h ≃ Bank.TileIdx (encWT Tc wc q) qt) (m : Fin (nGrp M q) → Fin h → Fin R × Fin R)
    (hm : Bank.IsBank m) (rt : Bank.Router R h) (hrt : Bank.BatchW.Tests m rt)
    (hdraw : 30 * R * h ≤ 4 ^ rt.k) : SpecW Tc wc where
  q := q
  qt := qt
  M := M
  R := R
  h := h
  hq := hq
  hqt := hqt
  τ := τ
  m := m
  hm := hm
  rt := rt
  hrt := hrt
  hdraw := hdraw

lemma SpecW.ofRoute_toCoded (Tc wc q qt M R h : ℕ) (hq : 0 < q) (hqt : 0 < qt)
    (τ : Fin h ≃ Bank.TileIdx (encWT Tc wc q) qt) (m : Fin (nGrp M q) → Fin h → Fin R × Fin R)
    (hm : Bank.IsBank m) (rt : Bank.Router R h) (hrt : Bank.BatchW.Tests m rt)
    (hdraw : 30 * R * h ≤ 4 ^ rt.k) {C : LevelImpl} (t : TripleW C Tc wc) :
    (SpecW.ofRoute Tc wc q qt M R h hq hqt τ m hm rt hrt hdraw).toCoded t =
      CodedSpec.ofRoute t.toTriple q qt M R h hq hqt τ m hm rt hrt := rfl

/-! ### The constant-width triples of the two kinds of levels -/

/-- **The large leaf's triples** (`|cs| · 2` triples of width `wd ah al K`). -/
noncomputable def leafTripleW (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) (nb ah al : ℕ) (eAd : LeafCall.AdG h j ≃ Fin ah ⊕ Fin al) :
    TripleW (LeafCall.leafLevel bexp m K h j cs eA nb ah al eAd)
      (cs.length * Fintype.card (Fin 2)) (LeafCall.wd ah al K) where
  equiv := (LeafCall.leafLevel_triple bexp m K h j cs eA nb ah al eAd).equiv
  width_eq _ := rfl
  coeffT := (LeafCall.leafLevel_triple bexp m K h j cs eA nb ah al eAd).coeffT
  coeff_eq := (LeafCall.leafLevel_triple bexp m K h j cs eA nb ah al eAd).coeff_eq

/-- **The triples of a coded graded node level** (`|cs|` triples of width `R · qt`). -/
noncomputable def codedTripleW (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (h j : ℕ) (hM : S.M = Fintype.card (AltG h j)) (nb : ℕ) :
    TripleW (gnodeLevelCoded C hT S h j hM nb) (Sec2.colList h).reverse.length (S.R * S.qt) where
  equiv := (gnodeLevelCoded_triple C hT S h j hM nb).equiv
  width_eq _ := rfl
  coeffT := (gnodeLevelCoded_triple C hT S h j hM nb).coeffT
  coeff_eq := (gnodeLevelCoded_triple C hT S h j hM nb).coeff_eq

end Tower

end Graded
