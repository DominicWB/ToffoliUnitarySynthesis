import GradedSynthesis.GNode.Step4
import GradedSynthesis.GNode.Core
import GradedSynthesis.Prog.Node4

/-!
# The four-scale node in mode `(a, e)`, as one circuit (Section 4.4, Eq. (69))

* `Node.LCons.unlabel`: label wires of a consumer become persistent wires; the operator becomes
  the selection over their values (the resources must not depend on them).
* `Node.nodeOpG4`, `Node.execOp_nodeOpG4`: the scale-`σ` node operator for the time-slot colours
  `cs`, `Vᴴ · PhG · tsProd (tsListG4 cs U σ) · XG · W` (for the colours in reverse order this is
  `Prog.nodeOp4`, `Node.nodeOpG4_colList`), in mode `(a, e)` with the two basis words in the
  direction the mode requires.
* `Node.coreLevelG4`: the scale-`σ` node with explicit mode wires, the scale read from the label
  wires `sel`, as one circuit for all four scales.
* `Node.gnodeSemN4`, `Node.execOp_gnodeSemN4`: the node program `Prog.nodeG4` (the selector
  Hadamards around the selection of the scale-`σ` nodes, with their signs and the flag flip of the
  zero branch) on selector ⊕ flag ⊕ node wires, in mode `(a, e)`.
* `Node.nodeLevelG4`: the node program as one circuit: the selector Hadamards, the scale-`σ`
  core over the label extended by the selector wires (`Node.LCons.unlabel`), and the sign and flag
  template; its operator is `execOp (gnodeSemN4 …) a e`.
* `Node.LCons.extendL`: a consumer that does not read a part of its label is a consumer on the
  larger label (for child calls that do not read the selector).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Node

open Logical Prog

/-! ### Label wires that become persistent wires -/

section Unlabel

variable {Lw X Ev : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
  [Fintype Ev] [DecidableEq Ev] {w : Ev → ℕ}

/-- **Label wires that become persistent wires**: a consumer whose resources do not read the
label part `S` implements, with `S` among its persistent wires, the selection over `S` of its
operators. -/
@[irreducible] noncomputable def LCons.unlabel {S : Type} [Fintype S] [DecidableEq S]
    {F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)} {M : Bits (Lw ⊕ S) → Op X}
    {tc wc sc : ℝ} (h : LCons (Lw ⊕ S) X Ev w (fun y => F (y ∘ Sum.inl)) M tc wc sc) :
    LCons Lw (S ⊕ X) Ev w F (fun x => selOpG fun s => M (Sum.elim x s)) tc wc sc := by
  obtain ⟨T, _, _, lay, c, hc, ht, hw, hd⟩ := h
  have h1 := Transfers.spectator_res (Equiv.sumAssoc Lw S X) (Equiv.injective _)
    (Sum.inl : Lw ⊕ S → (Lw ⊕ S) ⊕ X) lay (fun y => F (y ∘ Sum.inl)) hc
  rw [liftOp_sumAssoc_selOpG] at h1
  refine ⟨T, inferInstance, inferInstance, lay,
    c.map (Sum.map (Equiv.sumAssoc Lw S X) (id : T → T)), ?_, ?_, hw, hd.map _⟩
  · have e1 : lay.resEmb ((Equiv.sumAssoc Lw S X) ∘ (Sum.inl : Lw ⊕ S → (Lw ⊕ S) ⊕ X))
        (fun y => F (y ∘ Sum.inl)) = lay.resEmb (Sum.inl : Lw → Lw ⊕ (S ⊕ X)) F := rfl
    rwa [e1] at h1
  · rw [Circ.tcount_map]
    exact ht

/-- A selection lifted along the inclusion of a label part. -/
lemma liftOp_sumMapInl_selOpG {S : Type} [Fintype S] [DecidableEq S] (N : Bits Lw → Op X) :
    liftOp (Sum.map Sum.inl id : Lw ⊕ X → (Lw ⊕ S) ⊕ X) (selOpG N) =
      selOpG fun y : Bits (Lw ⊕ S) => N (y ∘ Sum.inl) := by
  have hf : Function.Injective (Sum.map Sum.inl id : Lw ⊕ X → (Lw ⊕ S) ⊕ X) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  ext z z'
  rw [liftOp_apply hf]
  simp only [selOpG, Matrix.of_apply]
  have hag : AgreeOff (Sum.map Sum.inl id : Lw ⊕ X → (Lw ⊕ S) ⊕ X) z z' ↔
      z ∘ Sum.inl ∘ Sum.inr = z' ∘ Sum.inl ∘ Sum.inr := by
    constructor
    · intro hA; funext s; exact hA (.inl (.inr s)) (by rintro ⟨a, ha⟩; rcases a with a | a <;> cases ha)
    · intro hA v hv
      rcases v with (a | s) | x
      · exact absurd ⟨.inl a, rfl⟩ hv
      · exact congrFun hA s
      · exact absurd ⟨.inr x, rfl⟩ hv
  by_cases h1 : z ∘ Sum.inl ∘ Sum.inr = z' ∘ Sum.inl ∘ Sum.inr
  · rw [if_pos (hag.2 h1)]
    by_cases h2 : (z ∘ Sum.map Sum.inl id) ∘ Sum.inl = (z' ∘ Sum.map Sum.inl id) ∘ Sum.inl
    · have h3 : z ∘ Sum.inl = z' ∘ Sum.inl := by
        funext v; rcases v with a | s
        · exact congrFun h2 a
        · exact congrFun h1 s
      rw [if_pos h2, if_pos h3]
      rfl
    · have h3 : ¬ z ∘ Sum.inl = z' ∘ Sum.inl := fun h3 => h2 (by
        funext a; exact congrFun h3 (.inl a))
      rw [if_neg h2, if_neg h3]
  · rw [if_neg (fun h => h1 (hag.1 h))]
    have h3 : ¬ z ∘ Sum.inl = z' ∘ Sum.inl := fun h3 => h1 (by
      funext s; exact congrFun h3 (.inr s))
    rw [if_neg h3]

/-- **A label part that the consumer does not read**: a consumer on the label `Lw` is a consumer
on the label `Lw ⊕ S`, with its operators and resources read from `Lw`. -/
@[irreducible] noncomputable def LCons.extendL {S : Type} [Fintype S] [DecidableEq S]
    {F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)} {M : Bits Lw → Op X}
    {tc wc sc : ℝ} (h : LCons Lw X Ev w F M tc wc sc) :
    LCons (Lw ⊕ S) X Ev w (fun y => F (y ∘ Sum.inl)) (fun y => M (y ∘ Sum.inl)) tc wc sc := by
  obtain ⟨T, _, _, lay, c, hc, ht, hw, hd⟩ := h
  have hf : Function.Injective (Sum.map Sum.inl id : Lw ⊕ X → (Lw ⊕ S) ⊕ X) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  have h1 := Transfers.spectator_res (Sum.map Sum.inl id : Lw ⊕ X → (Lw ⊕ S) ⊕ X) hf
    (Sum.inl : Lw → Lw ⊕ X) lay F hc
  rw [liftOp_sumMapInl_selOpG] at h1
  refine ⟨T, inferInstance, inferInstance, lay,
    c.map (Sum.map (Sum.map Sum.inl id : Lw ⊕ X → (Lw ⊕ S) ⊕ X) (id : T → T)), ?_, ?_, hw,
    hd.map _⟩
  · have e1 : lay.resEmb ((Sum.map Sum.inl id : Lw ⊕ X → (Lw ⊕ S) ⊕ X) ∘
        (Sum.inl : Lw → Lw ⊕ X)) F =
        lay.resEmb (Sum.inl : Lw ⊕ S → (Lw ⊕ S) ⊕ X) (fun y => F (y ∘ Sum.inl)) := rfl
    rwa [e1] at h1
  · rw [Circ.tcount_map]
    exact ht

end Unlabel

variable {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-! ### The scale-`σ` node operator -/

/-- The scale-`σ` node operator for the time-slot colours `cs`. -/
noncomputable def nodeOpG4 (cs : List (Fin h → Bool))
    (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (σ : Fin 4) (Vb Wb : Op (FW h j ⊕ CD)) :
    Op (NW h j CW CD) :=
  liftOp dN Vbᴴ * PhG * tsProd (tsListG4 cs U σ) * XG * liftOp dN Wb

lemma nodeOpG4_colList (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (σ : Fin 4)
    (Vb Wb : Op (FW h j ⊕ CD)) :
    nodeOpG4 (Sec2.colList h).reverse U σ Vb Wb = nodeOp4 U σ Vb Wb := rfl

/-- **The scale-`σ` node operator in mode `(a, e)`.** -/
theorem execOp_nodeOpG4 (cs : List (Fin h → Bool))
    (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (σ : Fin 4)
    (vw ww : List (Gate (FW h j ⊕ CD))) (a e : Bool) :
    execOp (nodeOpG4 cs U σ (Circ.listOp vw) (Circ.listOp ww)) a e =
      liftOp (dqN (CW := CW)) (Circ.listOp (postW vw ww a e)) *
        execOp (tsProd (tsListG4 cs U σ)) a e *
        liftOp (dqN (CW := CW)) (Circ.listOp (preW vw ww a e)) := by
  cases e
  · simp only [execOp_false, preW, postW, Bool.false_eq_true, if_false, Circ.listOp,
      liftOp_one dqN_injective, Matrix.mul_one]
  · cases a
    · simp only [execOp_fwd, preW, postW, if_true, Bool.false_eq_true, if_false,
        Circ.listOp_append, liftOp_mul dqN_injective, liftOp_dqN_listOp_map, liftOp_dqN_x,
        liftOp_dqN_phGates]
      unfold nodeOpG4
      rw [S1.listOp_adjL]
      simp only [Matrix.mul_assoc]
    · simp only [execOp_adj, preW, postW, if_true, Circ.listOp_append, liftOp_mul dqN_injective,
        liftOp_dqN_listOp_map, liftOp_dqN_x, liftOp_dqN_phGatesAdj]
      unfold nodeOpG4
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, XG_conjTranspose,
        ← liftOp_conjTranspose dN_injective, S1.listOp_adjL, Matrix.mul_assoc]

/-- The logical unitary of a four-scale node program at the scale `σ`, on the node's work ⊕
data. -/
noncomputable def gnodeSem4 {nb : ℕ} (cs : List (Fin h → Bool)) (csem : CP → Op (CW ⊕ CD))
    (σ : Fin 4) (p : GProg h j CD CP nb) : Op (XNG h j CW CD) :=
  liftOp eNG (nodeOpG4 cs (fun a b => csem (p.kids a b)) σ (Circ.listOp p.vw)
    (Circ.listOp p.ww))

/-- **The scale-`σ` node with explicit mode wires**, the scale read from the label wires `sel`:
one circuit for all four scales. -/
@[irreducible] noncomputable def coreLevelG4 (cs : List (Fin h → Bool)) (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)} (nb : ℕ)
    (LC : Type) [Fintype LC] [DecidableEq LC] {IZ IH : Type} [Fintype IZ] [DecidableEq IZ]
    [Fintype IH] [DecidableEq IH] (inpZ : IZ → LC) (inpH : IH → LC) (ia ie : IH)
    (Ls : Type) [Fintype Ls] [DecidableEq Ls] (sel : Ls → LC) (σf : Bits Ls → Fin 4)
    (kidsF : Bits LC → Bits (FW h j) → Bits (FW h j) → CP)
    (wds : Bits (IZ ⊕ IH) → List (Gate (FW h j ⊕ CD)) × List (Gate (FW h j ⊕ CD)))
    (hwd : ∀ v, (wds v).1.length ≤ nb ∧ (wds v).2.length ≤ nb) {tC wC sC : ℝ}
    (hcall : ∀ t : Fin cs.length, CallAt csem eA wc coeffc LC
      (fun y => altsG (kidsF y) (colAtG cs t (y (inpH ia)))) tC wC sC) :
    LCons LC (XNG h j CW CD) (Fin cs.length × (Fin 3 × Evc)) (fun p => wc p.2.2)
      (fun y p => coeffc (altsG (kidsF y) (cs.get p.1) ∘ eA.symm) p.2.2)
      (fun y => execOp (gnodeSem4 cs csem (σf (y ∘ sel)) (gprogOf (kidsF y)
          (wds (Sum.elim (y ∘ inpZ) (y ∘ inpH))) (hwd _))) (y (inpH ia)) (y (inpH ie)))
      (cs.length * tcStepG4 h j CW Ls tC +
        4 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ) +
        2 * tcWordG (DQ h j CD) (nb + 3) (Fintype.card IZ) (Fintype.card IH))
      (cs.length * wcStepG4 h j CW Ls wC +
        2 * wcWordG (DQ h j CD) (nb + 3) (Fintype.card IZ) (Fintype.card IH))
      (cs.length * scStepG4 h j CW Ls sC +
        12 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ) +
        2 * scWordG (DQ h j CD) (nb + 3) (Fintype.card IZ) (Fintype.card IH)) := by
  have hT := (tsLevelG4 csem hcs eA LC (inpH ia) (inpH ie) cs Ls sel σf kidsF hcall).mapX eNG
    eNG.injective
  have hPre := (LFree.wordS (Lw := LC) (X := DQ h j CD) inpZ inpH (nb + 3)
    (fun v => preW (wds v).1 (wds v).2 (v (Sum.inr ia)) (v (Sum.inr ie)))
    (fun v => length_preW _ _ (hwd v).1 (hwd v).2 _ _)).mapX (dqX (CW := CW)) dqX_injective
  have hPost := (LFree.wordS (Lw := LC) (X := DQ h j CD) inpZ inpH (nb + 3)
    (fun v => postW (wds v).1 (wds v).2 (v (Sum.inr ia)) (v (Sum.inr ie)))
    (fun v => length_postW _ _ (hwd v).1 (hwd v).2 _ _)).mapX (dqX (CW := CW)) dqX_injective
  have h1 := LCons.pre hPre (LCons.post hT hPost)
  refine (h1.congrM fun y => ?_).weaken ?_ ?_ ?_
  · unfold gnodeSem4 gprogOf
    rw [execOp_liftOp eNG.injective, execOp_nodeOpG4, liftOp_mul eNG.injective,
      liftOp_mul eNG.injective]
    simp only [Sum.elim_inr, Function.comp_apply]
    unfold dqX
    rw [← liftOp_comp eNG.injective dqN_injective, ← liftOp_comp eNG.injective dqN_injective]
  · unfold tcWordG
    push_cast
    linarith
  · unfold wcWordG
    push_cast
    linarith
  · unfold scWordG
    push_cast
    linarith

/-! ### The selector of the four-scale node -/

section Selector

/-- The scale of a selector value: `2, 1+i, 1-i` on `11 00, 11 01, 11 10`, the flagged branch
and the other twelve values at scale one. -/
def σOf (b : Bits (Fin 4)) : Fin 4 :=
  if b 0 = true ∧ b 1 = true then (if b 2 then (if b 3 then 0 else 3) else (if b 3 then 2 else 1))
  else 0

/-- The selector values with a negative sign. -/
def negB (b : Bits (Fin 4)) : Bool := b 0 && b 1 && !(b 2 && b 3)

/-- The selector value of the flagged branch. -/
def flagB (b : Bits (Fin 4)) : Bool := b 0 && b 1 && b 2 && b 3

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The branch of a selector value**: its sign, its flag flip and the node at its scale. -/
lemma selBr_eq (N : Fin 4 → Op X) (b : Bits (Fin 4)) :
    selBr N b = (if negB b then -1 else 1 : ℂ) •
      ((if flagB b then flagFlip else 1) * liftOp Sum.inr (N (σOf b))) := by
  unfold selBr negB flagB σOf
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
    simp [selSpecial]

lemma flagFlip_comm (A : Op X) :
    flagFlip * liftOp Sum.inr A = liftOp Sum.inr A * (flagFlip : Op (Unit ⊕ X)) := by
  have e : (flagFlip : Op (Unit ⊕ X)) = liftOp Sum.inl (Gate.x ()).op := by
    unfold flagFlip
    rw [show (Gate.x (Sum.inl () : Unit ⊕ X)) = (Gate.x ()).map Sum.inl from rfl,
      Gate.op_map Sum.inl_injective]
  rw [e]
  exact liftOp_comm Sum.inl_injective Sum.inr_injective (fun a b => Sum.inl_ne_inr) _ _

/-- **A branch in mode `(a, e)`**: the sign and the flag flip enabled with the branch, the node
at the scale of the selector value in mode `(a, e)`. -/
lemma execOp_selBr (N : Fin 4 → Op X) (b : Bits (Fin 4)) (a e : Bool) :
    execOp (selBr N b) a e = (if e && negB b then -1 else 1 : ℂ) •
      ((if e && flagB b then flagFlip else 1) * liftOp Sum.inr (execOp (N (σOf b)) a e)) := by
  rw [selBr_eq]
  have hF : (flagFlip : Op (Unit ⊕ X))ᴴ = flagFlip := Logical.flagFlip_conjTranspose'
  cases e
  · simp [execOp, liftOp_one Sum.inr_injective]
  · cases a
    · simp [execOp]
    · simp only [execOp, if_true, Bool.true_and]
      rw [conjTranspose_smul, conjTranspose_mul, ← liftOp_conjTranspose Sum.inr_injective]
      cases hn : negB b <;> cases hf : flagB b
      · simp
      · simp only [if_true, hF, ← flagFlip_comm]
        simp
      · simp
      · simp only [if_true, hF, ← flagFlip_comm]
        simp

/-- An average around a selection, in mode `(a, e)`: the adjoint acts on every branch. -/
lemma execOp_sandwich {P : ℕ} (W : Bits (Fin P) → Op X) (a e : Bool) :
    execOp (HcG P X * selectOp W * HcG P X) a e =
      HcG P X * selectOp (fun b => execOp (W b) a e) * HcG P X := by
  cases e
  · simp only [execOp, Bool.false_eq_true, if_false]
    rw [selectOp_one, Matrix.mul_one, HcG_mul_self]
  · cases a
    · rfl
    · change (HcG P X * selectOp W * HcG P X)ᴴ =
        HcG P X * selectOp (fun b => (W b)ᴴ) * HcG P X
      rw [conjTranspose_mul, conjTranspose_mul, HcG_conjTranspose,
        selectOp_conjTranspose', ← Matrix.mul_assoc]

end Selector

/-! ### The four-scale node operator -/

/-- **The four-scale node operator** for the time-slot colours `cs`: the selector average around
the scale-`σ` node operators (`Prog.nodeG4` for the colours in reverse order). -/
noncomputable def nodeG4' (cs : List (Fin h → Bool))
    (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (Vb Wb : Op (FW h j ⊕ CD)) :
    Op (NW4 h j CW CD) :=
  HcG 4 (Unit ⊕ NW h j CW CD) * selectOp (selBr fun σ => nodeOpG4 cs U σ Vb Wb) *
    HcG 4 (Unit ⊕ NW h j CW CD)

lemma nodeG4'_colList (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (Vb Wb : Op (FW h j ⊕ CD)) :
    nodeG4' (Sec2.colList h).reverse U Vb Wb = nodeG4 U Vb Wb := rfl

/-- The wires of the four-scale node: selector, flag, the node's work ⊕ data. -/
abbrev XN4 (h j : ℕ) (CW CD : Type) := Fin 4 ⊕ (Unit ⊕ XNG h j CW CD)

/-- The four-scale node wires relabelled. -/
def e4 : NW4 h j CW CD ≃ XN4 h j CW CD :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) eNG)

/-- The logical unitary of a four-scale node program on the selector, the flag and the node's
work ⊕ data. -/
noncomputable def gnodeSemN4 {nb : ℕ} (cs : List (Fin h → Bool)) (csem : CP → Op (CW ⊕ CD))
    (p : GProg h j CD CP nb) : Op (XN4 h j CW CD) :=
  liftOp e4 (nodeG4' cs (fun a b => csem (p.kids a b)) (Circ.listOp p.vw) (Circ.listOp p.ww))

lemma e4_eq : (e4 : NW4 h j CW CD ≃ XN4 h j CW CD) =
    (Sum.map id (Sum.map id eNG) : NW4 h j CW CD → XN4 h j CW CD) := by
  funext v
  rcases v with b | (u | w) <;> rfl

lemma liftOp_e4_HcG :
    liftOp (e4 (h := h) (j := j) (CW := CW) (CD := CD)) (HcG 4 (Unit ⊕ NW h j CW CD)) =
      HcG 4 (Unit ⊕ XNG h j CW CD) := by
  unfold HcG
  rw [← Circ.listOp_map e4.injective]
  rfl

lemma liftOp_inr_flagFlip {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
    [DecidableEq Y'] {g : Y → Y'} (hg : Function.Injective g) :
    liftOp (Sum.map id g) (flagFlip : Op (Unit ⊕ Y)) = flagFlip := by
  unfold flagFlip
  rw [← Gate.op_map (Sum.map_injective.2 ⟨Function.injective_id, hg⟩)]
  rfl

/-- **The four-scale node in mode `(a, e)`**: the selector Hadamards around the selection of the
branches, each the sign and the flag flip enabled with the node and the scale-`σ` node of its
selector value in mode `(a, e)`. -/
theorem execOp_gnodeSemN4 {nb : ℕ} (cs : List (Fin h → Bool)) (csem : CP → Op (CW ⊕ CD))
    (p : GProg h j CD CP nb) (a e : Bool) :
    execOp (gnodeSemN4 cs csem p) a e =
      HcG 4 (Unit ⊕ XNG h j CW CD) *
        selOpG (fun b => (if e && negB b then -1 else 1 : ℂ) •
          ((if e && flagB b then flagFlip else 1) *
            liftOp Sum.inr (execOp (gnodeSem4 cs csem (σOf b) p) a e))) *
        HcG 4 (Unit ⊕ XNG h j CW CD) := by
  unfold gnodeSemN4 nodeG4'
  rw [execOp_liftOp e4.injective, execOp_sandwich, liftOp_mul e4.injective,
    liftOp_mul e4.injective, liftOp_e4_HcG]
  congr 2
  rw [selectOp_eq_selOpG, e4_eq,
    liftOp_sumMap_selOpG (Sum.map_injective.2 ⟨Function.injective_id, eNG.injective⟩)]
  refine congrArg selOpG (funext fun b => ?_)
  rw [execOp_selBr, liftOp_smul (Sum.map_injective.2 ⟨Function.injective_id, eNG.injective⟩),
    liftOp_mul (Sum.map_injective.2 ⟨Function.injective_id, eNG.injective⟩)]
  congr 2
  · split_ifs
    · exact liftOp_inr_flagFlip eNG.injective
    · exact liftOp_one (Sum.map_injective.2 ⟨Function.injective_id, eNG.injective⟩)
  · unfold gnodeSem4
    rw [execOp_liftOp eNG.injective, ← liftOp_comp (Sum.map_injective.2
      ⟨Function.injective_id, eNG.injective⟩) Sum.inr_injective,
      ← liftOp_comp Sum.inr_injective eNG.injective]
    rfl

/-! ### The four-scale node with explicit mode wires, as one circuit -/

/-- The template of the selector: the sign on the first selector wire and the flag flip. -/
def tmN4 : List (Gate (XN4 h j CW CD) × Fin 2) :=
  [(Gate.z (Sum.inl 0), 0), (Gate.x (Sum.inr (Sum.inl ())), 1)]

/-- Inputs of the selector template: the selector wires and the enable label wire. -/
def inpN4 {Lw : Type} (we : Lw) : Fin 4 ⊕ Fin 1 → Lw ⊕ XN4 h j CW CD :=
  Sum.elim (fun s => .inr (.inl s)) fun _ => .inl we

/-- The conditions of the selector template, with enable `e` and selector value `b`: the sign of
the selector values `11 00, 11 01, 11 10` and the flag flip of `11 11`, both enabled with the
node. -/
def cond2 (e : Bool) (b : Bits (Fin 4)) : Fin 2 → Bool
  | 0 => e && negB b
  | 1 => e && flagB b

/-- The conditions of the selector template, read from its inputs. -/
def fsN4 (κ : Fin 2) (v : Bits (Fin 4 ⊕ Fin 1)) : Bool := cond2 (v (.inr 0)) (v ∘ Sum.inl) κ

lemma fsN4_eq {Lw : Type} (we : Lw) (x : Bits Lw) (r : Bits (XN4 h j CW CD)) (κ : Fin 2) :
    fsN4 κ (Sum.elim x r ∘ inpN4 we) = cond2 (x we) (r ∘ Sum.inl) κ := rfl

lemma tmN4_nodup : ∀ p ∈ (tmN4 (h := h) (j := j) (CW := CW) (CD := CD)), p.1.wires.Nodup := by
  intro p hp
  simp only [tmN4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp [Gate.wires]

lemma tmN4_pres {Lw : Type} (we : Lw) (x : Bits Lw) :
    ∀ p ∈ (tmN4 (h := h) (j := j) (CW := CW) (CD := CD)),
      Pres p.1.op (fun r => fun κ => fsN4 κ (Sum.elim x r ∘ inpN4 we)) := by
  intro p hp
  simp only [tmN4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [op_z']; exact Pres.mono_id _ _
  · apply Pres.gate
    intro z z' hz
    have e : z ∘ Sum.inl = z' ∘ Sum.inl := by
      funext q; exact hz (.inl q) (by simp [Gate.wires])
    have e' : (Sum.elim x z ∘ inpN4 (h := h) (j := j) (CW := CW) (CD := CD) we) =
        (Sum.elim x z' ∘ inpN4 we) := by
      funext v
      rcases v with s | _
      · exact congrFun e s
      · rfl
    rw [e']

/-- **The selector template** is the selection of the enabled signs and flag flips. -/
lemma tmN4_eq {Lw : Type} (we : Lw) (x : Bits Lw) :
    condOp (fun r => fsN4 1 (Sum.elim x r ∘ inpN4 (h := h) (j := j) (CW := CW) (CD := CD) we))
        (Gate.x (Sum.inr (Sum.inl ()) : XN4 h j CW CD)).op *
      condOp (fun r => fsN4 0 (Sum.elim x r ∘ inpN4 (h := h) (j := j) (CW := CW) (CD := CD) we))
        (Gate.z (Sum.inl 0 : XN4 h j CW CD)).op =
      selOpG fun b : Bits (Fin 4) => (if x we && negB b then -1 else 1 : ℂ) •
        (if x we && flagB b then flagFlip else (1 : Op (Unit ⊕ XNG h j CW CD))) := by
  have hsplit : (selOpG fun b : Bits (Fin 4) => (if x we && negB b then -1 else 1 : ℂ) •
      (if x we && flagB b then flagFlip else (1 : Op (Unit ⊕ XNG h j CW CD)))) =
      selOpG (fun b : Bits (Fin 4) => if x we && flagB b then flagFlip else
          (1 : Op (Unit ⊕ XNG h j CW CD))) *
        selOpG (fun b : Bits (Fin 4) => (if x we && negB b then -1 else 1 : ℂ) •
          (1 : Op (Unit ⊕ XNG h j CW CD))) := by
    rw [selOpG_mul]
    refine congrArg selOpG (funext fun b => ?_)
    rw [Matrix.mul_smul, Matrix.mul_one]
  rw [hsplit]
  congr 1
  · have e : (Gate.x (Sum.inr (Sum.inl ()) : XN4 h j CW CD)).op =
        liftOp Sum.inr (flagFlip : Op (Unit ⊕ XNG h j CW CD)) := by
      unfold flagFlip
      rw [← Gate.op_map Sum.inr_injective]
      rfl
    rw [e, selOpG_if]
    exact condOp_congr (fun r => rfl) _
  · rw [op_z', condOp_mono_id, ← mono_id_inl_eq_selOpG]
    apply mono_congr
    · intro r
      simp only [fsN4_eq, cond2, phaseOn]
      cases hw : x we <;> cases hn : negB (r ∘ Sum.inl)
      · simp
      · simp
      · simp
      · have h0 : r (Sum.inl 0) = true := by
          unfold negB at hn
          revert hn
          simp only [Function.comp_apply]
          cases r (Sum.inl 0) <;> simp
        simp [h0]
    · intro r _; rfl

/-- **The four-scale node with explicit mode wires**, one circuit for all four scales: the
selector Hadamards, the scale-`σ` node core (`Node.coreLevelG4`) with the selector among its
persistent wires and the scale read from the selector, the enabled sign and flag flip of the
selector values, and the selector Hadamards. The child calls are given on the label extended by
the selector (one per time slot); their resources do not read the selector. -/
@[irreducible] noncomputable def nodeLevelG4 (cs : List (Fin h → Bool))
    (csem : CP → Op (CW ⊕ CD)) (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    {Mc : ℕ} (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc]
    {wc : Evc → ℕ} {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (nb : ℕ) (Lw : Type) [Fintype Lw] [DecidableEq Lw] {IZ IH : Type} [Fintype IZ]
    [DecidableEq IZ] [Fintype IH] [DecidableEq IH] (inpZ : IZ → Lw) (inpH : IH → Lw) (ia ie : IH)
    (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP)
    (wds : Bits (IZ ⊕ IH) → List (Gate (FW h j ⊕ CD)) × List (Gate (FW h j ⊕ CD)))
    (hwd : ∀ v, (wds v).1.length ≤ nb ∧ (wds v).2.length ≤ nb) {tC wC sC : ℝ}
    (hcall : ∀ t : Fin cs.length, CallAt csem eA wc coeffc (Lw ⊕ Fin 4)
      (fun y => altsG (kids (y ∘ Sum.inl)) (colAtG cs t (y (Sum.inl (inpH ia))))) tC wC sC) :
    LCons Lw (XN4 h j CW CD) (Fin cs.length × (Fin 3 × Evc)) (fun p => wc p.2.2)
      (fun x p => coeffc (altsG (kids x) (cs.get p.1) ∘ eA.symm) p.2.2)
      (fun x => execOp (gnodeSemN4 cs csem (gprogOf (kids x)
          (wds (Sum.elim (x ∘ inpZ) (x ∘ inpH))) (hwd _))) (x (inpH ia)) (x (inpH ie)))
      (cs.length * tcStepG4 h j CW (Fin 4) tC +
        4 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ) +
        2 * tcWordG (DQ h j CD) (nb + 3) (Fintype.card IZ) (Fintype.card IH) + 134)
      (cs.length * wcStepG4 h j CW (Fin 4) wC +
        2 * wcWordG (DQ h j CD) (nb + 3) (Fintype.card IZ) (Fintype.card IH) + 35)
      (cs.length * scStepG4 h j CW (Fin 4) sC +
        12 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ) +
        2 * scWordG (DQ h j CD) (nb + 3) (Fintype.card IZ) (Fintype.card IH) + 414) := by
  have hC := coreLevelG4 cs csem hcs eA nb (Lw ⊕ Fin 4) (Sum.inl ∘ inpZ) (Sum.inl ∘ inpH) ia ie
    (Fin 4) Sum.inr σOf (fun y => kids (y ∘ Sum.inl)) wds hwd hcall
  have hU := (LCons.unlabel (F := fun (x : Bits Lw) (p : Fin cs.length × (Fin 3 × Evc)) =>
    coeffc (altsG (kids x) (cs.get p.1) ∘ eA.symm) p.2.2) hC).mapX (Sum.map id (Sum.inr : XNG h j CW CD → Unit ⊕ XNG h j CW CD))
    (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩)
  have hT := LFree.condT (Lw := Lw) (X := XN4 h j CW CD) (K := Fin 2) (inpN4 (inpH ie)) fsN4
    tmN4 tmN4_nodup (fun x => tmN4_pres (inpH ie) x)
  have hH := LFree.ofGatesX (Lw := Lw) (Circ.hLayer (coinW 4 (Unit ⊕ XNG h j CW CD)))
  have hc : ((Circ.hLayer (coinW 4 (Unit ⊕ XNG h j CW CD))).map Gate.cost).sum = 0 := by
    have e : (Gate.cost ∘ Gate.h : XN4 h j CW CD → ℕ) = fun _ => 0 := by funext; rfl
    simp [Circ.hLayer, e]
  have hl : (Circ.hLayer (coinW 4 (Unit ⊕ XNG h j CW CD))).length = 4 := by
    simp [Circ.hLayer, coinW]
  rw [hc, hl] at hH
  have h1 := LCons.pre hH (LCons.post (LCons.post hU hT) hH)
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rw [gsub_maskT _ tmN4 (tmN4_pres (inpH ie) x)]
    simp only [tmN4, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rw [tmN4_eq, liftOp_sumMap_selOpG Sum.inr_injective, selOpG_mul, execOp_gnodeSemN4]
    simp only [Matrix.mul_assoc]
    congr 2
    refine congrArg selOpG (funext fun b => ?_)
    rw [Matrix.smul_mul]
    rfl
  · simp only [tmN4, List.length_cons, List.length_nil, Fintype.card_sum, Fintype.card_fin]
    push_cast
    linarith
  · simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    linarith
  · simp only [tmN4, List.length_cons, List.length_nil, Fintype.card_sum, Fintype.card_fin]
    push_cast
    linarith

end Node

end Graded
