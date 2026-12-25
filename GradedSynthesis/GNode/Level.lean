import GradedSynthesis.GNode.Core
import GradedSynthesis.Phys.CallProvider

/-!
# The graded node level

`gnodeLevel C h j cs Pv eA nb` is the level of graded nodes over a child level `C`, generic over
a call provider `Pv` (one selected child execution per execution of `Λ`):

* `W = WNode h j C.W` (timestamp, piece signal, grade), `Dw = DNode h j C.Dw` (block index, child
  data);
* programmes: graded node programmes with bounded words (`GProg … nb`), `sem p = gnodeSem cs C.sem p`;
* events `Fin |cs| × (Fin 3 × Pv.Evc)`: one call per piece execution `(t, i, e)`, width
  `Pv.widthc`, coefficient `Pv.coeffc (altsG p.kids cs[t] ∘ eA.symm)` (the pooled alternatives of
  colour `cs[t]`, independent of the execution `i`: the triple structure of Section 6);
* `consume` from `nodeConsumeG`, costs `gnodeTcost`, `gnodeWcost`.

`gnodeLevelCoded` instantiates the provider with the coded bank call of
`Phys/Call*` (one event of width `R·qt` per piece execution) and the colour order of Section 2;
`gnodeLevelCoded_triple` is its triple structure.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Node

open Logical Prog
open Graded.Call

/-- The wires of one call, regrouped: the caller label first, the local label with the rest. -/
def callEqv (Lz Lx Ly R : Type) : (Lz ⊕ (Lx ⊕ Ly)) ⊕ R ≃ (Lz ⊕ Lx) ⊕ (Ly ⊕ R) :=
  (Equiv.sumCongr (Equiv.sumAssoc Lz Lx Ly).symm (Equiv.refl R)).trans
    (Equiv.sumAssoc (Lz ⊕ Lx) Ly R)

lemma liftOp_callEqv_selOpG {Lz Lx Ly R : Type} [Fintype Lz] [DecidableEq Lz] [Fintype Lx]
    [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly] [Fintype R] [DecidableEq R]
    (N : Bits (Lz ⊕ (Lx ⊕ Ly)) → Op R) :
    liftOp (callEqv Lz Lx Ly R) (selOpG N) = selOpG fun a : Bits (Lz ⊕ Lx) =>
      (selOpG fun b : Bits Ly => N (Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) :
        Op (Ly ⊕ R)) := by
  have h1 : (callEqv Lz Lx Ly R : (Lz ⊕ (Lx ⊕ Ly)) ⊕ R → (Lz ⊕ Lx) ⊕ (Ly ⊕ R)) =
      Equiv.sumAssoc (Lz ⊕ Lx) Ly R ∘ Sum.map (Equiv.sumAssoc Lz Lx Ly).symm id := by
    funext v; rcases v with v | v <;> rfl
  rw [h1, liftOp_comp (Equiv.injective _)
    (Sum.map_injective.2 ⟨Equiv.injective _, Function.injective_id⟩),
    liftOp_sumMapL_selOpG, liftOp_sumAssoc_selOpG]
  refine congrArg selOpG (funext fun a => congrArg selOpG (funext fun b => ?_))
  congr 1
  funext v
  rcases v with v | v | v <;> rfl

/-- **The child-call interface of a call provider.** -/
@[irreducible] noncomputable def callH_ofG {CW Lo CP : Type} [Fintype CW] [DecidableEq CW] [Fintype Lo] [DecidableEq Lo]
    {csem : CP → Op (CW ⊕ Lo)} {Mc : ℕ} (Pv : CallProvider CW Lo CP csem Mc) :
    CallH CW Lo CP csem Mc Pv.Evc Pv.widthc Pv.coeffc Pv.tcostc Pv.wcostc Pv.scostc := by
  intro Lz Lx Ly _ _ _ _ _ _ progs alt adj en
  obtain ⟨T, _, _, lay, c, hc, ht, hw, hd⟩ := Pv.call Lz Lx Ly progs alt adj en
  have h1 := Transfers.spectator_res (callEqv Lz Lx Ly (CW ⊕ Lo)) (Equiv.injective _)
    (callLabP Lz Lx Ly (CW ⊕ Lo)) lay (fun x => Pv.coeffc (progs x)) hc
  rw [liftOp_callEqv_selOpG] at h1
  have e1 : (callEqv Lz Lx Ly (CW ⊕ Lo) ∘ callLabP Lz Lx Ly (CW ⊕ Lo)) = Sum.inl := by
    funext v; rcases v with v | v <;> rfl
  rw [e1] at h1
  have hV : (selOpG fun a : Bits (Lz ⊕ Lx) => (selOpG fun b : Bits Ly =>
      execOp (csem (progs (Sum.elim ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘
          Sum.inl) ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘ Sum.inr ∘ Sum.inl))
        (alt ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘ Sum.inr ∘ Sum.inr))))
        (adj ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘ Sum.inr ∘ Sum.inr))
        (en ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘ Sum.inr ∘ Sum.inr)) :
        Op (Ly ⊕ (CW ⊕ Lo)))) =
      selOpG fun a : Bits (Lz ⊕ Lx) => (selOpG fun b : Bits Ly =>
        execOp (csem (progs a (alt b))) (adj b) (en b) : Op (Ly ⊕ (CW ⊕ Lo))) := by
    refine congrArg selOpG (funext fun a => congrArg selOpG (funext fun b => ?_))
    have e2 : (Sum.elim ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘ Sum.inl)
        ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘ Sum.inr ∘ Sum.inl) :
          Bits (Lz ⊕ Lx)) = a := by
      funext v; rcases v with v | v <;> rfl
    rw [e2]
    rfl
  rw [hV] at h1
  refine ⟨T, inferInstance, inferInstance, lay,
    c.map (Sum.map (callEqv Lz Lx Ly (CW ⊕ Lo)) (id : T → T)), h1, ?_, hw, hd.map _⟩
  rw [Circ.tcount_map]
  exact ht

/-- Transport of a call along an equivalence of label wires. -/
@[irreducible] noncomputable def callAt_relabel {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD]
    [DecidableEq CD] {csem : CP → Op (CW ⊕ CD)} {Mc : ℕ} {eA : AltG h j ≃ Fin Mc}
    {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] (e : L₁ ≃ L₂)
    {tab : Bits L₂ → AltG h j → CP} {tC wC sC : ℝ}
    (hc : CallAt csem eA wc coeffc L₁ (fun y => tab (y ∘ e.symm)) tC wC sC) :
    CallAt csem eA wc coeffc L₂ tab tC wC sC := by
  have h := LCons.relabel e hc
  have e1 : ∀ x : Bits L₂, x ∘ e ∘ e.symm = x := fun x => by
    funext v; simp
  refine (h.congrM fun x => ?_).congrF ?_
  · show sCoreG csem (tab ((x ∘ e) ∘ e.symm)) = _
    rw [Function.comp_assoc, e1]
  · funext x
    show coeffc (tab ((x ∘ e) ∘ e.symm) ∘ eA.symm) = _
    rw [Function.comp_assoc, e1]

/-- The child calls of a node over a call provider, at the node's label with its mode wires. -/
@[irreducible] noncomputable def callAtNode {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD]
    [DecidableEq CD] {csem : CP → Op (CW ⊕ CD)} {Mc : ℕ} (eA : AltG h j ≃ Fin Mc)
    (Pv : CallProvider CW CD CP csem Mc) (cs : List (Fin h → Bool)) {nb : ℕ}
    (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]
    (tgt : Bits (Lz ⊕ Lw) → GProg h j CD CP nb × Bool × Bool) (t : Fin cs.length) :
    CallAt csem eA Pv.widthc Pv.coeffc ((Lz ⊕ Lw) ⊕ Fin 2)
      (fun y => altsG (tgt (y ∘ Sum.inl)).1.kids (colAtG cs t (y (Sum.inr 0))))
      (Pv.tcostc (Fintype.card Lz) (Fintype.card Lw + 2) (Fintype.card (PSG h j)))
      (Pv.wcostc (Fintype.card Lz) (Fintype.card Lw + 2) (Fintype.card (PSG h j)))
      (Pv.scostc (Fintype.card Lz) (Fintype.card Lw + 2) (Fintype.card (PSG h j))) := by
  have h := sCoreG_cons csem eA (callH_ofG Pv) Lz (Lw ⊕ Fin 2)
    (fun y => altsG (tgt (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inl))).1.kids
      (colAtG cs t (y (Sum.inr (Sum.inr 0)))))
  rw [Fintype.card_sum, Fintype.card_fin] at h
  have key : ∀ y : Bits (Lz ⊕ (Lw ⊕ Fin 2)),
      altsG (tgt ((y ∘ ⇑(Equiv.sumAssoc Lz Lw (Fin 2)).symm.symm) ∘ Sum.inl)).1.kids
        (colAtG cs t ((y ∘ ⇑(Equiv.sumAssoc Lz Lw (Fin 2)).symm.symm) (Sum.inr 0))) =
      altsG (tgt (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inl))).1.kids
        (colAtG cs t (y (Sum.inr (Sum.inr 0)))) := by
    intro y
    have e : (y ∘ ⇑(Equiv.sumAssoc Lz Lw (Fin 2)).symm.symm) ∘ Sum.inl =
        Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inl) := by
      funext v; rcases v with v | v <;> rfl
    rw [e]
    rfl
  refine callAt_relabel (Equiv.sumAssoc Lz Lw (Fin 2)).symm ?_
  refine (h.congrM fun x => ?_).congrF ?_
  · exact (congrArg (sCoreG csem) (key x)).symm
  · funext x
    exact (congrArg (fun tab => Pv.coeffc (tab ∘ eA.symm)) (key x)).symm

/-- **The graded node level over a call provider.** -/
noncomputable def gnodeLevel (C : LevelImpl) (h j : ℕ) (cs : List (Fin h → Bool)) {M : ℕ}
    (Pv : CallProvider C.W C.Dw C.Prog C.sem M) (eA : AltG h j ≃ Fin M) (nb : ℕ) : LevelImpl where
  W := WNode h j C.W
  Dw := DNode h j C.Dw
  fW := inferInstance
  dW := inferInstance
  fD := inferInstance
  dD := inferInstance
  Prog := GProg h j C.Dw C.Prog nb
  sem p := gnodeSem cs C.sem p
  sem_unitary p := gnodeSem_mem_unitaryGroup cs C.sem_unitary p
  Ev := Fin cs.length × (Fin 3 × Pv.Evc)
  fE := inferInstance
  dE := inferInstance
  width p := Pv.widthc p.2.2
  coeff p ev := Pv.coeffc (altsG p.kids (cs.get ev.1) ∘ eA.symm) ev.2.2
  tcost lz lw := gnodeTcost h j C.W C.Dw cs.length Pv.Evc Pv.widthc
    (Pv.tcostc lz (lw + 2) (Fintype.card (PSG h j))) nb lz lw
  wcost lz lw := gnodeWcost h j C.W C.Dw cs.length
    (Pv.wcostc lz (lw + 2) (Fintype.card (PSG h j))) nb lz lw
  scost lz lw := gnodeScost h j C.W C.Dw cs.length Pv.Evc Pv.widthc
    (Pv.scostc lz (lw + 2) (Fintype.card (PSG h j))) nb lz lw
  consume Lz Lw _ _ _ _ tgt := nodeConsumeG cs C.sem C.sem_unitary eA nb Lz Lw tgt
    (callAtNode eA Pv cs Lz Lw tgt)

section Spec

variable (C : LevelImpl) (h j : ℕ) (cs : List (Fin h → Bool)) {M : ℕ}
  (Pv : CallProvider C.W C.Dw C.Prog C.sem M) (eA : AltG h j ≃ Fin M) (nb : ℕ)

lemma gnodeLevel_W : (gnodeLevel C h j cs Pv eA nb).W = WNode h j C.W := rfl
lemma gnodeLevel_Dw : (gnodeLevel C h j cs Pv eA nb).Dw = DNode h j C.Dw := rfl
lemma gnodeLevel_Prog : (gnodeLevel C h j cs Pv eA nb).Prog = GProg h j C.Dw C.Prog nb := rfl
lemma gnodeLevel_sem (p : GProg h j C.Dw C.Prog nb) :
    (gnodeLevel C h j cs Pv eA nb).sem p = gnodeSem cs C.sem p := rfl
lemma gnodeLevel_Ev :
    (gnodeLevel C h j cs Pv eA nb).Ev = (Fin cs.length × (Fin 3 × Pv.Evc)) := rfl
lemma gnodeLevel_coeff (p : GProg h j C.Dw C.Prog nb) (ev : Fin cs.length × (Fin 3 × Pv.Evc)) :
    (gnodeLevel C h j cs Pv eA nb).coeff p ev =
      Pv.coeffc (altsG p.kids (cs.get ev.1) ∘ eA.symm) ev.2.2 := rfl
lemma gnodeLevel_tcost (lz lw : ℕ) : (gnodeLevel C h j cs Pv eA nb).tcost lz lw =
    gnodeTcost h j C.W C.Dw cs.length Pv.Evc Pv.widthc
      (Pv.tcostc lz (lw + 2) (Fintype.card (PSG h j))) nb lz lw := rfl
lemma gnodeLevel_wcost (lz lw : ℕ) : (gnodeLevel C h j cs Pv eA nb).wcost lz lw =
    gnodeWcost h j C.W C.Dw cs.length (Pv.wcostc lz (lw + 2) (Fintype.card (PSG h j)))
      nb lz lw := rfl
lemma gnodeLevel_scost (lz lw : ℕ) : (gnodeLevel C h j cs Pv eA nb).scost lz lw =
    gnodeScost h j C.W C.Dw cs.length Pv.Evc Pv.widthc
      (Pv.scostc lz (lw + 2) (Fintype.card (PSG h j))) nb lz lw := rfl

end Spec

/-! ### Triples -/

lemma submatrix_cast_eqG {α : Type} (w : α → ℕ) (F : ∀ a, Matrix (Fin (w a)) (Fin (w a)) (ZMod 2))
    {a b : α} (hab : b = a) (hw : w a = w b) :
    F a = (F b).submatrix (Fin.cast hw) (Fin.cast hw) := by
  subst hab
  ext i j
  rfl

/-- Slot and call-event, enumerated. -/
noncomputable def encSEG (n : ℕ) (Evc : Type) [Fintype Evc] :
    Fin n × Evc ≃ Fin (n * Fintype.card Evc) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin Evc)).trans finProdFinEquiv

/-- The events of a node as triples. -/
noncomputable def evEquivG (n : ℕ) (Evc : Type) [Fintype Evc] :
    Fin n × (Fin 3 × Evc) ≃ Fin (n * Fintype.card Evc) × Fin 3 :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm (Fin 3) Evc)).trans
    ((Equiv.prodAssoc (Fin n) Evc (Fin 3)).symm.trans
      (Equiv.prodCongr (encSEG n Evc) (Equiv.refl (Fin 3))))

lemma evEquivG_fst (n : ℕ) (Evc : Type) [Fintype Evc] (e : Fin n × (Fin 3 × Evc)) :
    (evEquivG n Evc e).1 = encSEG n Evc (e.1, e.2.2) := rfl

/-- **Every graded node level has the triple structure**: the three executions of a piece
consume events with the same matrix. -/
noncomputable def gnodeLevel_triple (C : LevelImpl) (h j : ℕ) (cs : List (Fin h → Bool)) {M : ℕ}
    (Pv : CallProvider C.W C.Dw C.Prog C.sem M) (eA : AltG h j ≃ Fin M) (nb : ℕ) :
    (gnodeLevel C h j cs Pv eA nb).Triple where
  T := cs.length * Fintype.card Pv.Evc
  equiv := evEquivG cs.length Pv.Evc
  tw t := Pv.widthc ((encSEG cs.length Pv.Evc).symm t).2
  width_eq e := by
    show Pv.widthc e.2.2 =
      Pv.widthc ((encSEG cs.length Pv.Evc).symm (evEquivG cs.length Pv.Evc e).1).2
    rw [evEquivG_fst, Equiv.symm_apply_apply]
  coeffT p t := Pv.coeffc (altsG p.kids (cs.get ((encSEG cs.length Pv.Evc).symm t).1) ∘ eA.symm)
    ((encSEG cs.length Pv.Evc).symm t).2
  coeff_eq p e := submatrix_cast_eqG (fun q : Fin cs.length × Pv.Evc => Pv.widthc q.2)
    (fun q => Pv.coeffc (altsG p.kids (cs.get q.1) ∘ eA.symm) q.2)
    (a := (e.1, e.2.2)) (b := (encSEG cs.length Pv.Evc).symm (evEquivG cs.length Pv.Evc e).1)
    (by rw [evEquivG_fst, Equiv.symm_apply_apply]) _

/-! ### The coded instance -/

/-- The pooled alternatives enumerated, given `S.M = |AltG|`. -/
noncomputable def eAltG {h j M : ℕ} (hM : M = Fintype.card (AltG h j)) : AltG h j ≃ Fin M :=
  (Fintype.equivFin _).trans (finCongr hM.symm)

/-- **The graded internal-node level with coded bank calls**, colours in the order of the
graded timestamp product. -/
noncomputable def gnodeLevelCoded (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (h j : ℕ) (hM : S.M = Fintype.card (AltG h j)) (nb : ℕ) : LevelImpl :=
  gnodeLevel C h j (Sec2.colList h).reverse (CallProvider.ofCoded C hT S) (eAltG hM) nb

/-- **The triple structure of a coded graded node level.** -/
noncomputable def gnodeLevelCoded_triple (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (h j : ℕ) (hM : S.M = Fintype.card (AltG h j)) (nb : ℕ) :
    (gnodeLevelCoded C hT S h j hM nb).Triple where
  T := (Sec2.colList h).reverse.length
  equiv := Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit (Fin 3))
  tw _ := S.R * S.qt
  width_eq _ := rfl
  coeffT p t := S.Fhat (altsG p.kids ((Sec2.colList h).reverse.get t) ∘ (eAltG hM).symm)
  coeff_eq p e := by
    ext i j
    simp only [Matrix.submatrix_apply]
    rfl

end Node

end Graded
