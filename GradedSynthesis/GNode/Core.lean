import GradedSynthesis.GNode.Step
import GradedSynthesis.Phys.SLoad

/-!
# The graded node consumer

A **graded node programme** (`GProg h j CD CP nb`) consists of the child programmes of all
ordered cells and the two basis words `V`, `W` (gate lists on the node's data wires, length at
most `nb`). Its logical unitary is

`nodeOpG cs U V W = Vᴴ · PhG · tsProd (tsListG cs U) · XG · W`

(`Prog.nodeOp` is the case `cs = colList.reverse`), relabelled to the node's work ⊕ data wires
(`gnodeSem`).

In mode `(a, e)` (`execOp_nodeOpG`): forward, the word `W` and the grade flip, the timestamped
product, the phase `-i` on grade zero and `Vᴴ`; adjoint, `V` and the phase `+i`, the adjoint
product, the grade flip and `Wᴴ`; disabled, the identity. The two outer steps are label-selected
words on the graded data (`preW`, `postW`), so the two basis words are executed in the
direction the mode requires without any controlled synthesis.

* `coreLevelG`: the node with the mode bits on two extra label wires.
* `nodeConsumeG`: the mode bits computed from the caller's label (the `consume` field of the
  node level).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

open Logical Prog

variable {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-! ### Wires of a node level -/

/-- The persistent work of a node: timestamp, piece signal, grade. -/
abbrev WNode (h j : ℕ) (CW : Type) := Fin (h + 1) ⊕ (WN h j CW ⊕ Unit)

/-- The data of a node: block index, child data. -/
abbrev DNode (h j : ℕ) (CD : Type) := FW h j ⊕ CD

/-- The persistent wires of a node. -/
abbrev XNG (h j : ℕ) (CW CD : Type) := WNode h j CW ⊕ DNode h j CD

/-- The node wires as work ⊕ data. -/
def eNG : NW h j CW CD ≃ XNG h j CW CD where
  toFun := Sum.elim (fun τ => .inl (.inl τ))
    (Sum.elim (fun w => .inl (.inr (.inl w)))
      (Sum.elim (fun _ => .inl (.inr (.inr ()))) Sum.inr))
  invFun := Sum.elim (Sum.elim Sum.inl (Sum.elim (fun w => .inr (.inl w))
      (fun _ => .inr (.inr (.inl ())))))
    (fun v => .inr (.inr (.inr v)))
  left_inv := by intro x; rcases x with τ | (w | (u | v)) <;> rfl
  right_inv := by intro x; rcases x with (τ | (w | u)) | v <;> rfl

/-- The graded data inside the node wires. -/
def dqN : DQ h j CD → NW h j CW CD := Sum.inr ∘ Sum.inr

lemma dqN_injective : Function.Injective (dqN : DQ h j CD → NW h j CW CD) :=
  Sum.inr_injective.comp Sum.inr_injective

/-! ### Graded node programmes -/

/-- **A graded node programme**: the child programmes of all ordered cells and the two basis
words (length at most `nb`). -/
structure GProg (h j : ℕ) (CD CP : Type) (nb : ℕ) where
  kids : Bits (FW h j) → Bits (FW h j) → CP
  vw : List (Gate (FW h j ⊕ CD))
  ww : List (Gate (FW h j ⊕ CD))
  vw_le : vw.length ≤ nb
  ww_le : ww.length ≤ nb

/-- The node operator for the time-slot colours `cs`. -/
noncomputable def nodeOpG (cs : List (Fin h → Bool))
    (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (Vb Wb : Op (FW h j ⊕ CD)) :
    Op (NW h j CW CD) :=
  liftOp dN Vbᴴ * PhG * tsProd (tsListG cs U) * XG * liftOp dN Wb

lemma nodeOpG_colList (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (Vb Wb : Op (FW h j ⊕ CD)) :
    nodeOpG (Sec2.colList h).reverse U Vb Wb = nodeOp U Vb Wb := rfl

/-- The logical unitary of a graded node programme on the node's work ⊕ data. -/
noncomputable def gnodeSem {nb : ℕ} (cs : List (Fin h → Bool)) (csem : CP → Op (CW ⊕ CD))
    (p : GProg h j CD CP nb) : Op (XNG h j CW CD) :=
  liftOp eNG (nodeOpG cs (fun a b => csem (p.kids a b)) (Circ.listOp p.vw) (Circ.listOp p.ww))

lemma PhG_mem : (PhG : Op (NW h j CW CD)) ∈ Matrix.unitaryGroup _ ℂ := by
  unfold PhG
  have := mono_equiv_mem_unitaryGroup (Equiv.refl (Bits (NW h j CW CD)))
    (fun z => if z gN then 1 else -Complex.I) (fun z => by
      split_ifs
      · simp
      · rw [Complex.star_def, map_neg, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring)
  simpa using this

lemma XG_mem : (XG : Op (NW h j CW CD)) ∈ Matrix.unitaryGroup _ ℂ := by
  unfold XG
  have := mono_equiv_mem_unitaryGroup (⟨xFun gN, xFun gN, fun z => by
      funext v; simp [xFun, Function.update_apply]; split_ifs <;> simp_all,
    fun z => by funext v; simp [xFun, Function.update_apply]; split_ifs <;> simp_all⟩ :
    Bits (NW h j CW CD) ≃ Bits (NW h j CW CD)) (fun _ => 1) (fun _ => by simp)
  simpa using this

lemma nodeOpG_mem_unitaryGroup (cs : List (Fin h → Bool))
    {U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    {Vb Wb : Op (FW h j ⊕ CD)} (hV : Vb ∈ Matrix.unitaryGroup _ ℂ)
    (hW : Wb ∈ Matrix.unitaryGroup _ ℂ) :
    nodeOpG cs U Vb Wb ∈ Matrix.unitaryGroup (Bits (NW h j CW CD)) ℂ := by
  unfold nodeOpG
  have hVs : Vbᴴ ∈ Matrix.unitaryGroup (Bits (FW h j ⊕ CD)) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
  have hT : tsProd (tsListG cs U) ∈ Matrix.unitaryGroup (Bits (NW h j CW CD)) ℂ := by
    apply tsProd_mem_unitaryGroup
    · intro p hp
      simp only [tsListG, List.mem_map] at hp
      obtain ⟨c, -, rfl⟩ := hp
      exact kap_ne_zb c
    · intro p hp
      simp only [tsListG, List.mem_map] at hp
      obtain ⟨c, -, rfl⟩ := hp
      exact pieceW_mem_unitaryGroup hU c
  exact mul_mem (mul_mem (mul_mem (mul_mem (liftOp_mem_unitaryGroup dN_injective hVs) PhG_mem)
    hT) XG_mem) (liftOp_mem_unitaryGroup dN_injective hW)

lemma gnodeSem_mem_unitaryGroup {nb : ℕ} (cs : List (Fin h → Bool)) {csem : CP → Op (CW ⊕ CD)}
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) (p : GProg h j CD CP nb) :
    gnodeSem cs csem p ∈ Matrix.unitaryGroup (Bits (XNG h j CW CD)) ℂ :=
  liftOp_mem_unitaryGroup eNG.injective
    (nodeOpG_mem_unitaryGroup cs (fun a b => hcs _) (listOp_mem_unitaryGroup' _)
      (listOp_mem_unitaryGroup' _))

/-! ### The outer words in mode `(a, e)` -/

/-- The phase `-i` on grade zero, as gates on the graded data. -/
def phGates : List (Gate (DQ h j CD)) :=
  [Gate.x (Sum.inl ()), Gate.sdg (Sum.inl ()), Gate.x (Sum.inl ())]

/-- The phase `+i` on grade zero. -/
def phGatesAdj : List (Gate (DQ h j CD)) :=
  [Gate.x (Sum.inl ()), Gate.s (Sum.inl ()), Gate.x (Sum.inl ())]

/-- The step before the timestamped product, in mode `(a, e)`. -/
def preW (vw ww : List (Gate (FW h j ⊕ CD))) (a e : Bool) : List (Gate (DQ h j CD)) :=
  if e then
    (if a then vw.map (Gate.map Sum.inr) ++ phGatesAdj
     else ww.map (Gate.map Sum.inr) ++ [Gate.x (Sum.inl ())])
  else []

/-- The step after the timestamped product, in mode `(a, e)`. -/
def postW (vw ww : List (Gate (FW h j ⊕ CD))) (a e : Bool) : List (Gate (DQ h j CD)) :=
  if e then
    (if a then [Gate.x (Sum.inl ())] ++ (S1.adjL ww).map (Gate.map Sum.inr)
     else phGates ++ (S1.adjL vw).map (Gate.map Sum.inr))
  else []

lemma length_preW {nb : ℕ} (vw ww : List (Gate (FW h j ⊕ CD))) (hv : vw.length ≤ nb)
    (hw : ww.length ≤ nb) (a e : Bool) : (preW (h := h) (j := j) vw ww a e).length ≤ nb + 3 := by
  unfold preW
  split_ifs <;> simp [phGatesAdj] <;> omega

lemma length_postW {nb : ℕ} (vw ww : List (Gate (FW h j ⊕ CD))) (hv : vw.length ≤ nb)
    (hw : ww.length ≤ nb) (a e : Bool) : (postW (h := h) (j := j) vw ww a e).length ≤ nb + 3 := by
  unfold postW
  split_ifs <;> simp [phGates, S1.adjL] <;> omega

lemma liftOp_dqN_data (A : Op (FW h j ⊕ CD)) :
    liftOp (dqN (CW := CW)) (liftOp (Sum.inr : FW h j ⊕ CD → DQ h j CD) A) =
      liftOp (dN (CW := CW)) A := by
  rw [← liftOp_comp dqN_injective Sum.inr_injective]
  rfl

lemma liftOp_dqN_listOp_map (gs : List (Gate (FW h j ⊕ CD))) :
    liftOp (dqN (CW := CW)) (Circ.listOp (gs.map (Gate.map (Sum.inr : FW h j ⊕ CD → DQ h j CD)))) =
      liftOp (dN (CW := CW)) (Circ.listOp gs) := by
  rw [Circ.listOp_map Sum.inr_injective, liftOp_dqN_data]

lemma liftOp_dqN_x :
    liftOp (dqN (CW := CW)) (Circ.listOp [Gate.x (Sum.inl () : DQ h j CD)]) =
      (XG : Op (NW h j CW CD)) := by
  rw [← Circ.listOp_map dqN_injective]
  simp only [List.map_cons, List.map_nil, Circ.listOp, Matrix.one_mul]
  rfl

lemma liftOp_dqN_phGates :
    liftOp (dqN (CW := CW)) (Circ.listOp (phGates (h := h) (j := j) (CD := CD))) =
      (PhG : Op (NW h j CW CD)) := by
  rw [← Circ.listOp_map dqN_injective]
  simp only [phGates, List.map_cons, List.map_nil, Circ.listOp, Matrix.one_mul]
  show (Gate.x gN).op * (Gate.sdg gN).op * (Gate.x gN).op = PhG
  rw [op_x', op_sdg', mono_mul_mono, mono_mul_mono]
  unfold PhG
  apply mono_congr
  · intro z
    simp only [phaseOn, Function.comp_apply, id, xFun_self, xFun_xFun, mul_one, one_mul]
    cases z gN <;> simp
  · intro z _
    simp only [Function.comp_apply, id, xFun_xFun]

lemma liftOp_dqN_phGatesAdj :
    liftOp (dqN (CW := CW)) (Circ.listOp (phGatesAdj (h := h) (j := j) (CD := CD))) =
      (PhG : Op (NW h j CW CD))ᴴ := by
  rw [← Circ.listOp_map dqN_injective]
  simp only [phGatesAdj, List.map_cons, List.map_nil, Circ.listOp, Matrix.one_mul]
  show (Gate.x gN).op * (Gate.s gN).op * (Gate.x gN).op = PhGᴴ
  rw [op_x', op_s', mono_mul_mono, mono_mul_mono]
  unfold PhG
  rw [show (mono id fun z : Bits (NW h j CW CD) => if z gN then (1 : ℂ) else -Complex.I)ᴴ =
      mono id fun z => if z gN then (1 : ℂ) else Complex.I from by
    rw [show (id : Bits (NW h j CW CD) → Bits (NW h j CW CD)) = (Equiv.refl _) from rfl,
      conjTranspose_mono_equiv]
    congr 1
    funext z
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    split_ifs <;> simp [Complex.conj_I]]
  apply mono_congr
  · intro z
    simp only [phaseOn, Function.comp_apply, id, xFun_self, xFun_xFun, mul_one, one_mul]
    cases z gN <;> simp
  · intro z _
    simp only [Function.comp_apply, id, xFun_xFun]

lemma XG_conjTranspose : (XG : Op (NW h j CW CD))ᴴ = XG := by
  unfold XG
  exact mono_invol_conjTranspose (xFun_xFun gN)

/-- **The node operator in mode `(a, e)`.** -/
theorem execOp_nodeOpG (cs : List (Fin h → Bool))
    (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (vw ww : List (Gate (FW h j ⊕ CD)))
    (a e : Bool) :
    execOp (nodeOpG cs U (Circ.listOp vw) (Circ.listOp ww)) a e =
      liftOp (dqN (CW := CW)) (Circ.listOp (postW vw ww a e)) *
        execOp (tsProd (tsListG cs U)) a e *
        liftOp (dqN (CW := CW)) (Circ.listOp (preW vw ww a e)) := by
  cases e
  · simp only [execOp_false, preW, postW, Bool.false_eq_true, if_false, Circ.listOp,
      liftOp_one dqN_injective, Matrix.mul_one]
  · cases a
    · simp only [execOp_fwd, preW, postW, if_true, Bool.false_eq_true, if_false,
        Circ.listOp_append, liftOp_mul dqN_injective, liftOp_dqN_listOp_map, liftOp_dqN_x,
        liftOp_dqN_phGates]
      unfold nodeOpG
      rw [S1.listOp_adjL]
      simp only [Matrix.mul_assoc]
    · simp only [execOp_adj, preW, postW, if_true, Circ.listOp_append, liftOp_mul dqN_injective,
        liftOp_dqN_listOp_map, liftOp_dqN_x, liftOp_dqN_phGatesAdj]
      unfold nodeOpG
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, XG_conjTranspose,
        ← liftOp_conjTranspose dN_injective, S1.listOp_adjL, Matrix.mul_assoc]

/-! ### The node with explicit mode wires -/

/-- The graded data inside the node's work ⊕ data. -/
def dqX : DQ h j CD → XNG h j CW CD := eNG ∘ dqN

lemma dqX_injective : Function.Injective (dqX : DQ h j CD → XNG h j CW CD) :=
  eNG.injective.comp dqN_injective

/-- Non-Clifford cost of a split word gadget (`lz` undecoded and `lh` decoded input wires). -/
noncomputable def tcWordG (ι : Type) [Fintype ι] [DecidableEq ι] (K₀ lz lh : ℕ) : ℝ :=
  3 * (K₀ * (libW ι).length) + (4 * (2 ^ lh + 2 ^ lz) + 2 * (K₀ * (libW ι).length) * 2 ^ lz)

/-- Width of a split word gadget. -/
noncomputable def wcWordG (ι : Type) [Fintype ι] [DecidableEq ι] (K₀ lz lh : ℕ) : ℝ :=
  2 + K₀ * (libW ι).length + 2 ^ lz + 2 ^ lh

/-- Description size of a split word gadget. -/
noncomputable def scWordG (ι : Type) [Fintype ι] [DecidableEq ι] (K₀ lz lh : ℕ) : ℝ :=
  11 * (K₀ * (libW ι).length) + 2 * (4 * (2 ^ lh + 2 ^ lz) +
    K₀ * (libW ι).length * (2 ^ lz * (2 * 2 ^ lh + 1)))

/-- The node program of a label value: its call tables `kidsF y` and its basis words read from
the word inputs. -/
def gprogOf {nb : ℕ} (kids : Bits (FW h j) → Bits (FW h j) → CP)
    (wd : List (Gate (FW h j ⊕ CD)) × List (Gate (FW h j ⊕ CD)))
    (hwd : wd.1.length ≤ nb ∧ wd.2.length ≤ nb) : GProg h j CD CP nb :=
  ⟨kids, wd.1, wd.2, hwd.1, hwd.2⟩

/-- **The node with explicit mode wires**, on an arbitrary label `LC`: mode wires `wa`, `we`
(word inputs `ia`, `ie`), the basis words read from the split word inputs `inpZ`, `inpH`, and the
child calls given as hypotheses (one per time slot). -/
@[irreducible] noncomputable def coreLevelG (cs : List (Fin h → Bool)) (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)} (nb : ℕ)
    (LC : Type) [Fintype LC] [DecidableEq LC] {IZ IH : Type} [Fintype IZ] [DecidableEq IZ]
    [Fintype IH] [DecidableEq IH] (inpZ : IZ → LC) (inpH : IH → LC) (ia ie : IH)
    (kidsF : Bits LC → Bits (FW h j) → Bits (FW h j) → CP)
    (wds : Bits (IZ ⊕ IH) → List (Gate (FW h j ⊕ CD)) × List (Gate (FW h j ⊕ CD)))
    (hwd : ∀ v, (wds v).1.length ≤ nb ∧ (wds v).2.length ≤ nb) {tC wC sC : ℝ}
    (hcall : ∀ t : Fin cs.length, CallAt csem eA wc coeffc LC
      (fun y => altsG (kidsF y) (colAtG cs t (y (inpH ia)))) tC wC sC) :
    LCons LC (XNG h j CW CD) (Fin cs.length × (Fin 3 × Evc)) (fun p => wc p.2.2)
      (fun y p => coeffc (altsG (kidsF y) (cs.get p.1) ∘ eA.symm) p.2.2)
      (fun y => execOp (gnodeSem cs csem (gprogOf (kidsF y)
          (wds (Sum.elim (y ∘ inpZ) (y ∘ inpH))) (hwd _))) (y (inpH ia)) (y (inpH ie)))
      (cs.length * tcStepG h j CW tC +
        4 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ) +
        2 * tcWordG (DQ h j CD) (nb + 3) (Fintype.card IZ) (Fintype.card IH))
      (cs.length * wcStepG h j CW wC +
        2 * wcWordG (DQ h j CD) (nb + 3) (Fintype.card IZ) (Fintype.card IH))
      (cs.length * scStepG h j CW sC +
        12 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ) +
        2 * scWordG (DQ h j CD) (nb + 3) (Fintype.card IZ) (Fintype.card IH)) := by
  have hT := (tsLevelG csem hcs eA LC (inpH ia) (inpH ie) cs kidsF hcall).mapX eNG eNG.injective
  have hPre := (LFree.wordS (Lw := LC) (X := DQ h j CD) inpZ inpH (nb + 3)
    (fun v => preW (wds v).1 (wds v).2 (v (Sum.inr ia)) (v (Sum.inr ie)))
    (fun v => length_preW _ _ (hwd v).1 (hwd v).2 _ _)).mapX (dqX (CW := CW)) dqX_injective
  have hPost := (LFree.wordS (Lw := LC) (X := DQ h j CD) inpZ inpH (nb + 3)
    (fun v => postW (wds v).1 (wds v).2 (v (Sum.inr ia)) (v (Sum.inr ie)))
    (fun v => length_postW _ _ (hwd v).1 (hwd v).2 _ _)).mapX (dqX (CW := CW)) dqX_injective
  have h1 := LCons.pre hPre (LCons.post hT hPost)
  refine (h1.congrM fun y => ?_).weaken ?_ ?_ ?_
  · unfold gnodeSem gprogOf
    rw [execOp_liftOp eNG.injective, execOp_nodeOpG, liftOp_mul eNG.injective,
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

/-! ### The node consumer -/

/-- **Non-Clifford cost of one node call** with a split caller label of `lz + lw` wires, whose
child calls cost `tC` each. -/
noncomputable def gnodeTcost (h j : ℕ) (CW CD : Type) [Fintype CW] [DecidableEq CW] [Fintype CD]
    [DecidableEq CD] (n : ℕ) (Evc : Type) [Fintype Evc] (wc : Evc → ℕ) (tC : ℝ)
    (nb lz lw : ℕ) : ℝ :=
  n * tcStepG h j CW tC + 4 * (n * 3 * ∑ e : Evc, (wc e : ℝ)) +
    2 * tcWordG (DQ h j CD) (nb + 3) lz (lw + 2) + (4 * (2 ^ lw + 2 ^ lz) + 4 * 2 ^ lz)

/-- **Width of one node call** (besides label, work, data and resources). -/
noncomputable def gnodeWcost (h j : ℕ) (CW CD : Type) [Fintype CW] [DecidableEq CW] [Fintype CD]
    [DecidableEq CD] (n : ℕ) (wC : ℝ) (nb lz lw : ℕ) : ℝ :=
  n * wcStepG h j CW wC + 2 * wcWordG (DQ h j CD) (nb + 3) lz (lw + 2) +
    (3 + 2 ^ lz + 2 ^ lw)

/-- **Description size of one node call**, whose child calls have size `sC` each. -/
noncomputable def gnodeScost (h j : ℕ) (CW CD : Type) [Fintype CW] [DecidableEq CW] [Fintype CD]
    [DecidableEq CD] (n : ℕ) (Evc : Type) [Fintype Evc] (wc : Evc → ℕ) (sC : ℝ)
    (nb lz lw : ℕ) : ℝ :=
  n * scStepG h j CW sC + 12 * (n * 3 * ∑ e : Evc, (wc e : ℝ)) +
    2 * scWordG (DQ h j CD) (nb + 3) lz (lw + 2) +
    2 * (4 * (2 ^ lw + 2 ^ lz) + 2 * (2 ^ lz * (2 * 2 ^ lw + 1)))

lemma sum_wc_tripleG {n : ℕ} {Evc : Type} [Fintype Evc] (wc : Evc → ℕ) :
    (∑ p : Fin n × (Fin 3 × Evc), (wc p.2.2 : ℝ)) = n * 3 * ∑ e : Evc, (wc e : ℝ) := by
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- The word inputs of the node consumer: the caller label `(z, w)` and the two mode wires. -/
def inpZN (Lz Lw : Type) : Lz → (Lz ⊕ Lw) ⊕ Fin 2 := fun z => .inl (.inl z)

/-- The decoded word inputs. -/
def inpHN (Lz Lw : Type) : Lw ⊕ Fin 2 → (Lz ⊕ Lw) ⊕ Fin 2 :=
  Sum.elim (fun w => .inl (.inr w)) Sum.inr

/-- **The consumption circuit of a graded node level** (the `consume` field, in `LCons` form),
for a split caller label `Lz ⊕ Lw`, given the child calls at the label with the two mode wires. -/
@[irreducible] noncomputable def nodeConsumeG (cs : List (Fin h → Bool)) (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)} (nb : ℕ)
    (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]
    (tgt : Bits (Lz ⊕ Lw) → GProg h j CD CP nb × Bool × Bool) {tC wC sC : ℝ}
    (hcall : ∀ t : Fin cs.length, CallAt csem eA wc coeffc ((Lz ⊕ Lw) ⊕ Fin 2)
      (fun y => altsG (tgt (y ∘ Sum.inl)).1.kids (colAtG cs t (y (Sum.inr 0)))) tC wC sC) :
    LCons (Lz ⊕ Lw) (XNG h j CW CD) (Fin cs.length × (Fin 3 × Evc)) (fun p => wc p.2.2)
      (fun x p => coeffc (altsG (tgt x).1.kids (cs.get p.1) ∘ eA.symm) p.2.2)
      (fun x => execOp (gnodeSem cs csem (tgt x).1) (tgt x).2.1 (tgt x).2.2)
      (gnodeTcost h j CW CD cs.length Evc wc tC nb (Fintype.card Lz) (Fintype.card Lw))
      (gnodeWcost h j CW CD cs.length wC nb (Fintype.card Lz) (Fintype.card Lw))
      (gnodeScost h j CW CD cs.length Evc wc sC nb (Fintype.card Lz) (Fintype.card Lw)) := by
  have hcore := coreLevelG cs csem hcs eA nb ((Lz ⊕ Lw) ⊕ Fin 2) (inpZN Lz Lw) (inpHN Lz Lw)
    (Sum.inr 0) (Sum.inr 1) (fun y => (tgt (y ∘ Sum.inl)).1.kids)
    (fun v => ((tgt (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inl))).1.vw,
      (tgt (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inl))).1.ww))
    (fun v => ⟨(tgt _).1.vw_le, (tgt _).1.ww_le⟩) hcall
  have h1 := LCons.computedL (smloadI (fun z : Lz => (Sum.inl (Sum.inl z) :
        (Lz ⊕ Lw) ⊕ XNG h j CW CD)) (fun w : Lw => Sum.inl (Sum.inr w))
      (fun (k : Fin 2) (v : Bits (Lz ⊕ Lw)) => if k = 0 then (tgt v).2.1 else (tgt v).2.2))
    (fun g hg => smload_classical _ _ g hg)
    (fun x k => if k = 0 then (tgt x).2.1 else (tgt x).2.2)
    (fun z v => smload_persistent _ _ z v)
    (fun y => by
      rw [smloadI_clean]
      have e : (Sum.elim (y ∘ fun z : Lz => (Sum.inl (Sum.inl z) :
          (Lz ⊕ Lw) ⊕ XNG h j CW CD)) (y ∘ fun w : Lw => Sum.inl (Sum.inr w)) :
          Bits (Lz ⊕ Lw)) = y ∘ Sum.inl := by
        funext v; rcases v with v | v <;> rfl
      rw [e]) hcore
  have hl := length_smloadI_le (K := Fin 2) (P := (Lz ⊕ Lw) ⊕ XNG h j CW CD)
    (fun z : Lz => (Sum.inl (Sum.inl z) : (Lz ⊕ Lw) ⊕ XNG h j CW CD))
    (fun w : Lw => Sum.inl (Sum.inr w))
    (fun (k : Fin 2) (v : Bits (Lz ⊕ Lw)) => if k = 0 then (tgt v).2.1 else (tgt v).2.2)
  have hl' := (Nat.cast_le (α := ℝ)).2 hl
  simp only [Fintype.card_fin] at hl'
  push_cast at hl'
  refine (h1.weaken ?_ ?_ ?_).congrM fun x => ?_
  · rw [cost_smloadI]
    unfold gnodeTcost
    rw [← sum_wc_tripleG]
    have hn : 2 * ((2 ^ Fintype.card Lw - 1) + (2 ^ Fintype.card Lz - 1)) +
        Fintype.card (Fin 2) * 2 ^ Fintype.card Lz ≤ 2 * (2 ^ Fintype.card Lw +
        2 ^ Fintype.card Lz) + 2 * 2 ^ Fintype.card Lz := by
      rw [Fintype.card_fin]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.sub_le _ 1)
        (Nat.sub_le _ 1))) _
    have hn' : ((2 * ((2 ^ Fintype.card Lw - 1) + (2 ^ Fintype.card Lz - 1)) +
        Fintype.card (Fin 2) * 2 ^ Fintype.card Lz : ℕ) : ℝ) ≤
        2 * (2 ^ Fintype.card Lw + 2 ^ Fintype.card Lz) + 2 * 2 ^ Fintype.card Lz := by
      exact_mod_cast hn
    simp only [inpZN, inpHN, Fintype.card_sum, Fintype.card_fin] at hn' ⊢
    push_cast at hn' ⊢
    linarith
  · unfold gnodeWcost
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_unit]
    push_cast
    linarith
  · unfold gnodeScost
    rw [← sum_wc_tripleG]
    simp only [inpZN, inpHN, Fintype.card_sum, Fintype.card_fin]
    push_cast
    linarith
  · set y : Bits ((Lz ⊕ Lw) ⊕ Fin 2) :=
      Sum.elim x (fun k : Fin 2 => if k = 0 then (tgt x).2.1 else (tgt x).2.2) with hy
    have e1 : (Sum.elim ((Sum.elim (y ∘ inpZN Lz Lw) (y ∘ inpHN Lz Lw)) ∘ Sum.inl)
        ((Sum.elim (y ∘ inpZN Lz Lw) (y ∘ inpHN Lz Lw)) ∘ Sum.inr ∘ Sum.inl) :
        Bits (Lz ⊕ Lw)) = x := by
      funext v; rcases v with v | v <;> rfl
    have e2 : y ∘ Sum.inl = x := rfl
    have hp : gprogOf (fun a b => (tgt (y ∘ Sum.inl)).1.kids a b)
        (((tgt (Sum.elim ((Sum.elim (y ∘ inpZN Lz Lw) (y ∘ inpHN Lz Lw)) ∘ Sum.inl)
          ((Sum.elim (y ∘ inpZN Lz Lw) (y ∘ inpHN Lz Lw)) ∘ Sum.inr ∘ Sum.inl))).1.vw,
          (tgt (Sum.elim ((Sum.elim (y ∘ inpZN Lz Lw) (y ∘ inpHN Lz Lw)) ∘ Sum.inl)
          ((Sum.elim (y ∘ inpZN Lz Lw) (y ∘ inpHN Lz Lw)) ∘ Sum.inr ∘ Sum.inl))).1.ww))
        ⟨(tgt _).1.vw_le, (tgt _).1.ww_le⟩ = (tgt x).1 := by
      unfold gprogOf
      rw [e1, e2]
    show execOp (gnodeSem cs csem (gprogOf _ _ _)) (y (inpHN Lz Lw (Sum.inr 0)))
      (y (inpHN Lz Lw (Sum.inr 1))) = _
    rw [hp]
    rfl

end Node

end Graded
