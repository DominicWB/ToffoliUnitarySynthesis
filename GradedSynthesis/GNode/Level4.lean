import GradedSynthesis.GNode.Node4
import GradedSynthesis.GNode.Level

/-!
# The four-scale graded node level (Sections 4.4 and 7.2)

The four-scale analogue of `Node.nodeConsumeG` and `Node.gnodeLevel`: the node program of
Section 4.4 (`Prog.nodeG4`, four selector qubits, the separate flag of the zero branch, the
scale-`λ` nodes) as one level of the recursive construction over a call provider.

* `Node.gnodeSemN4_mem_unitaryGroup`: the four-scale node is unitary for unitary children.
* `Node.nodeConsumeG4`: the consumption circuit of one call of the node level for a split caller
  label, the mode bits computed from the caller's label, the child calls given at the caller's
  label with the two mode wires and the selector.
* `Node.callAtNode4`: those child calls from a call provider.
* `Node.gnodeLevel4`: the four-scale graded node level over a call provider: work wires
  `selector ⊕ (flag ⊕ (timestamp, piece signal, grade))`, data `block index ⊕ child data`, the
  semantics `Prog.nodeG4` relabelled (for the colours in reverse order, `Node.nodeG4'_colList`),
  one event per execution of the four-scale average, three per colour.
* `Node.gnodeLevelCoded4`: the level over the coded bank calls of the level below
  (`CallProvider.ofCoded`), with its triple structure (`Node.gnodeLevelCoded4_triple`) and its
  semantics (`Node.gnodeLevelCoded4_sem`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Node

open Logical Prog
open Graded.Call

variable {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-! ### Unitarity -/

lemma nodeOpG4_mem_unitaryGroup (cs : List (Fin h → Bool))
    {U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) (σ : Fin 4)
    {Vb Wb : Op (FW h j ⊕ CD)} (hV : Vb ∈ Matrix.unitaryGroup _ ℂ)
    (hW : Wb ∈ Matrix.unitaryGroup _ ℂ) :
    nodeOpG4 cs U σ Vb Wb ∈ Matrix.unitaryGroup (Bits (NW h j CW CD)) ℂ := by
  unfold nodeOpG4
  have hVs : Vbᴴ ∈ Matrix.unitaryGroup (Bits (FW h j ⊕ CD)) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
  have hT : tsProd (tsListG4 cs U σ) ∈ Matrix.unitaryGroup (Bits (NW h j CW CD)) ℂ := by
    apply tsProd_mem_unitaryGroup
    · intro p hp
      simp only [tsListG4, List.mem_map] at hp
      obtain ⟨c, -, rfl⟩ := hp
      exact kap_ne_zb c
    · intro p hp
      simp only [tsListG4, List.mem_map] at hp
      obtain ⟨c, -, rfl⟩ := hp
      exact pieceW4_mem_unitaryGroup hU c σ
  exact mul_mem (mul_mem (mul_mem (mul_mem (liftOp_mem_unitaryGroup dN_injective hVs) PhG_mem)
    hT) XG_mem) (liftOp_mem_unitaryGroup dN_injective hW)

/-- **The four-scale node is unitary** for unitary children. -/
lemma gnodeSemN4_mem_unitaryGroup {nb : ℕ} (cs : List (Fin h → Bool)) {csem : CP → Op (CW ⊕ CD)}
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) (p : GProg h j CD CP nb) :
    gnodeSemN4 cs csem p ∈ Matrix.unitaryGroup (Bits (XN4 h j CW CD)) ℂ := by
  unfold gnodeSemN4 nodeG4'
  refine liftOp_mem_unitaryGroup e4.injective
    (mul_mem (mul_mem HcG_mem_unitaryGroup ?_) HcG_mem_unitaryGroup)
  exact selectOp_mem_unitaryGroup' _ fun b => selBr_mem_unitaryGroup _
    (fun σ => nodeOpG4_mem_unitaryGroup cs (fun a b => hcs _) σ (listOp_mem_unitaryGroup' _)
      (listOp_mem_unitaryGroup' _)) b

/-! ### The node consumer -/

/-- **Non-Clifford cost of one four-scale node call** with a split caller label of `lz + lw`
wires, whose child calls cost `tC` each. -/
noncomputable def gnodeTcost4 (h j : ℕ) (CW CD : Type) [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD] (n : ℕ) (Evc : Type) [Fintype Evc] (wc : Evc → ℕ) (tC : ℝ)
    (nb lz lw : ℕ) : ℝ :=
  n * tcStepG4 h j CW (Fin 4) tC + 4 * (n * 3 * ∑ e : Evc, (wc e : ℝ)) +
    2 * tcWordG (DQ h j CD) (nb + 3) lz (lw + 2) + 134 + (4 * (2 ^ lw + 2 ^ lz) + 4 * 2 ^ lz)

/-- **Width of one four-scale node call** (besides label, work, data and resources). -/
noncomputable def gnodeWcost4 (h j : ℕ) (CW CD : Type) [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD] (n : ℕ) (wC : ℝ) (nb lz lw : ℕ) : ℝ :=
  n * wcStepG4 h j CW (Fin 4) wC + 2 * wcWordG (DQ h j CD) (nb + 3) lz (lw + 2) + 35 +
    (3 + 2 ^ lz + 2 ^ lw)

/-- **Description size of one four-scale node call**, whose child calls have size `sC` each. -/
noncomputable def gnodeScost4 (h j : ℕ) (CW CD : Type) [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD] (n : ℕ) (Evc : Type) [Fintype Evc] (wc : Evc → ℕ) (sC : ℝ)
    (nb lz lw : ℕ) : ℝ :=
  n * scStepG4 h j CW (Fin 4) sC + 12 * (n * 3 * ∑ e : Evc, (wc e : ℝ)) +
    2 * scWordG (DQ h j CD) (nb + 3) lz (lw + 2) + 414 +
    2 * (4 * (2 ^ lw + 2 ^ lz) + 2 * (2 ^ lz * (2 * 2 ^ lw + 1)))

/-- **The consumption circuit of a four-scale graded node level** (the `consume` field, in
`LCons` form), for a split caller label `Lz ⊕ Lw`, given the child calls at the label with the two
mode wires and the selector. -/
@[irreducible] noncomputable def nodeConsumeG4 (cs : List (Fin h → Bool))
    (csem : CP → Op (CW ⊕ CD)) (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    {Mc : ℕ} (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc]
    {wc : Evc → ℕ} {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (nb : ℕ) (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]
    (tgt : Bits (Lz ⊕ Lw) → GProg h j CD CP nb × Bool × Bool) {tC wC sC : ℝ}
    (hcall : ∀ t : Fin cs.length, CallAt csem eA wc coeffc (((Lz ⊕ Lw) ⊕ Fin 2) ⊕ Fin 4)
      (fun y => altsG (tgt ((y ∘ Sum.inl) ∘ Sum.inl)).1.kids
        (colAtG cs t (y (Sum.inl (Sum.inr 0))))) tC wC sC) :
    LCons (Lz ⊕ Lw) (XN4 h j CW CD) (Fin cs.length × (Fin 3 × Evc)) (fun p => wc p.2.2)
      (fun x p => coeffc (altsG (tgt x).1.kids (cs.get p.1) ∘ eA.symm) p.2.2)
      (fun x => execOp (gnodeSemN4 cs csem (tgt x).1) (tgt x).2.1 (tgt x).2.2)
      (gnodeTcost4 h j CW CD cs.length Evc wc tC nb (Fintype.card Lz) (Fintype.card Lw))
      (gnodeWcost4 h j CW CD cs.length wC nb (Fintype.card Lz) (Fintype.card Lw))
      (gnodeScost4 h j CW CD cs.length Evc wc sC nb (Fintype.card Lz) (Fintype.card Lw)) := by
  have hcore := nodeLevelG4 cs csem hcs eA nb ((Lz ⊕ Lw) ⊕ Fin 2) (inpZN Lz Lw) (inpHN Lz Lw)
    (Sum.inr 0) (Sum.inr 1) (fun y => (tgt (y ∘ Sum.inl)).1.kids)
    (fun v => ((tgt (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inl))).1.vw,
      (tgt (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inl))).1.ww))
    (fun v => ⟨(tgt _).1.vw_le, (tgt _).1.ww_le⟩) hcall
  have h1 := LCons.computedL (smloadI (fun z : Lz => (Sum.inl (Sum.inl z) :
        (Lz ⊕ Lw) ⊕ XN4 h j CW CD)) (fun w : Lw => Sum.inl (Sum.inr w))
      (fun (k : Fin 2) (v : Bits (Lz ⊕ Lw)) => if k = 0 then (tgt v).2.1 else (tgt v).2.2))
    (fun g hg => smload_classical _ _ g hg)
    (fun x k => if k = 0 then (tgt x).2.1 else (tgt x).2.2)
    (fun z v => smload_persistent _ _ z v)
    (fun y => by
      rw [smloadI_clean]
      have e : (Sum.elim (y ∘ fun z : Lz => (Sum.inl (Sum.inl z) :
          (Lz ⊕ Lw) ⊕ XN4 h j CW CD)) (y ∘ fun w : Lw => Sum.inl (Sum.inr w)) :
          Bits (Lz ⊕ Lw)) = y ∘ Sum.inl := by
        funext v; rcases v with v | v <;> rfl
      rw [e]) hcore
  have hl := length_smloadI_le (K := Fin 2) (P := (Lz ⊕ Lw) ⊕ XN4 h j CW CD)
    (fun z : Lz => (Sum.inl (Sum.inl z) : (Lz ⊕ Lw) ⊕ XN4 h j CW CD))
    (fun w : Lw => Sum.inl (Sum.inr w))
    (fun (k : Fin 2) (v : Bits (Lz ⊕ Lw)) => if k = 0 then (tgt v).2.1 else (tgt v).2.2)
  have hl' := (Nat.cast_le (α := ℝ)).2 hl
  simp only [Fintype.card_fin] at hl'
  push_cast at hl'
  refine (h1.weaken ?_ ?_ ?_).congrM fun x => ?_
  · rw [cost_smloadI]
    unfold gnodeTcost4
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
    simp only [Fintype.card_sum, Fintype.card_fin] at hn' ⊢
    push_cast at hn' ⊢
    linarith
  · unfold gnodeWcost4
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_unit]
    push_cast
    linarith
  · unfold gnodeScost4
    rw [← sum_wc_tripleG]
    simp only [Fintype.card_sum, Fintype.card_fin]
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
    show execOp (gnodeSemN4 cs csem (gprogOf _ _ _)) (y (inpHN Lz Lw (Sum.inr 0)))
      (y (inpHN Lz Lw (Sum.inr 1))) = _
    rw [hp]
    rfl

/-! ### The child calls from a call provider -/

/-- The caller label with the two mode wires and the selector, regrouped. -/
def eL4N (Lz Lw : Type) : Lz ⊕ ((Lw ⊕ Fin 2) ⊕ Fin 4) ≃ ((Lz ⊕ Lw) ⊕ Fin 2) ⊕ Fin 4 where
  toFun := Sum.elim (fun z => .inl (.inl (.inl z)))
    (Sum.elim (Sum.elim (fun w => .inl (.inl (.inr w))) fun k => .inl (.inr k)) Sum.inr)
  invFun := Sum.elim (Sum.elim (Sum.elim Sum.inl fun w => .inr (.inl (.inl w)))
    fun k => .inr (.inl (.inr k))) fun s => .inr (.inr s)
  left_inv := by intro v; rcases v with z | ((w | k) | s) <;> rfl
  right_inv := by intro v; rcases v with ((z | w) | k) | s <;> rfl

/-- **The child calls of a four-scale node over a call provider**, at the node's label with its
mode wires and the selector. -/
@[irreducible] noncomputable def callAtNode4 {CW CD CP : Type} [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD] {csem : CP → Op (CW ⊕ CD)} {Mc : ℕ} (eA : AltG h j ≃ Fin Mc)
    (Pv : CallProvider CW CD CP csem Mc) (cs : List (Fin h → Bool)) {nb : ℕ}
    (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]
    (tgt : Bits (Lz ⊕ Lw) → GProg h j CD CP nb × Bool × Bool) (t : Fin cs.length) :
    CallAt csem eA Pv.widthc Pv.coeffc (((Lz ⊕ Lw) ⊕ Fin 2) ⊕ Fin 4)
      (fun y => altsG (tgt ((y ∘ Sum.inl) ∘ Sum.inl)).1.kids
        (colAtG cs t (y (Sum.inl (Sum.inr 0)))))
      (Pv.tcostc (Fintype.card Lz) (Fintype.card Lw + 2 + 4) (Fintype.card (PSG h j)))
      (Pv.wcostc (Fintype.card Lz) (Fintype.card Lw + 2 + 4) (Fintype.card (PSG h j)))
      (Pv.scostc (Fintype.card Lz) (Fintype.card Lw + 2 + 4) (Fintype.card (PSG h j))) := by
  have hc := sCoreG_cons csem eA (callH_ofG Pv) Lz ((Lw ⊕ Fin 2) ⊕ Fin 4)
    (fun y => altsG (tgt (((y ∘ (eL4N Lz Lw).symm) ∘ Sum.inl) ∘ Sum.inl)).1.kids
      (colAtG cs t ((y ∘ (eL4N Lz Lw).symm) (Sum.inl (Sum.inr 0)))))
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc
  exact callAt_relabel (eL4N Lz Lw) hc

/-! ### The four-scale graded node level -/

/-- The four-scale node wires as work ⊕ data: work `selector ⊕ (flag ⊕ node work)`. -/
def eW4 (h j : ℕ) (CW CD : Type) :
    XN4 h j CW CD ≃ (Fin 4 ⊕ (Unit ⊕ WNode h j CW)) ⊕ DNode h j CD where
  toFun := Sum.elim (fun s => .inl (.inl s))
    (Sum.elim (fun u => .inl (.inr (.inl u))) (Sum.elim (fun w => .inl (.inr (.inr w))) Sum.inr))
  invFun := Sum.elim (Sum.elim Sum.inl (Sum.elim (fun u => .inr (.inl u))
    fun w => .inr (.inr (.inl w)))) fun d => .inr (.inr (.inr d))
  left_inv := by intro v; rcases v with s | (u | (w | d)) <;> rfl
  right_inv := by intro v; rcases v with (s | (u | w)) | d <;> rfl

/-- **The four-scale graded node level over a call provider** (the node program of
Section 4.4: four selector qubits, the separate flag, the scale-`λ` nodes with the four-scale
colour operations). -/
noncomputable def gnodeLevel4 (C : LevelImpl) (h j : ℕ) (cs : List (Fin h → Bool)) {M : ℕ}
    (Pv : CallProvider C.W C.Dw C.Prog C.sem M) (eA : AltG h j ≃ Fin M) (nb : ℕ) :
    LevelImpl where
  W := Fin 4 ⊕ (Unit ⊕ WNode h j C.W)
  Dw := DNode h j C.Dw
  fW := inferInstance
  dW := inferInstance
  fD := inferInstance
  dD := inferInstance
  Prog := GProg h j C.Dw C.Prog nb
  sem p := liftOp (eW4 h j C.W C.Dw) (gnodeSemN4 cs C.sem p)
  sem_unitary p := liftOp_mem_unitaryGroup (eW4 h j C.W C.Dw).injective
    (gnodeSemN4_mem_unitaryGroup cs C.sem_unitary p)
  Ev := Fin cs.length × (Fin 3 × Pv.Evc)
  fE := inferInstance
  dE := inferInstance
  width p := Pv.widthc p.2.2
  coeff p ev := Pv.coeffc (altsG p.kids (cs.get ev.1) ∘ eA.symm) ev.2.2
  tcost lz lw := gnodeTcost4 h j C.W C.Dw cs.length Pv.Evc Pv.widthc
    (Pv.tcostc lz (lw + 2 + 4) (Fintype.card (PSG h j))) nb lz lw
  wcost lz lw := gnodeWcost4 h j C.W C.Dw cs.length
    (Pv.wcostc lz (lw + 2 + 4) (Fintype.card (PSG h j))) nb lz lw
  scost lz lw := gnodeScost4 h j C.W C.Dw cs.length Pv.Evc Pv.widthc
    (Pv.scostc lz (lw + 2 + 4) (Fintype.card (PSG h j))) nb lz lw
  consume Lz Lw _ _ _ _ tgt :=
    ((nodeConsumeG4 cs C.sem C.sem_unitary eA nb Lz Lw tgt
      (callAtNode4 eA Pv cs Lz Lw tgt)).mapX (eW4 h j C.W C.Dw)
        (eW4 h j C.W C.Dw).injective).congrM fun _ =>
      (execOp_liftOp (eW4 h j C.W C.Dw).injective _ _ _).symm

/-- **Every four-scale graded node level has the triple structure**: the three executions of a
four-scale colour operation consume events with the same matrix. -/
noncomputable def gnodeLevel4_triple (C : LevelImpl) (h j : ℕ) (cs : List (Fin h → Bool))
    {M : ℕ} (Pv : CallProvider C.W C.Dw C.Prog C.sem M) (eA : AltG h j ≃ Fin M) (nb : ℕ) :
    (gnodeLevel4 C h j cs Pv eA nb).Triple where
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

/-- **The four-scale graded internal-node level with coded bank calls**, colours in the order of
the graded timestamp product. -/
noncomputable def gnodeLevelCoded4 (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (h j : ℕ) (hM : S.M = Fintype.card (AltG h j)) (nb : ℕ) : LevelImpl :=
  gnodeLevel4 C h j (Sec2.colList h).reverse (CallProvider.ofCoded C hT S) (eAltG hM) nb

/-- **The triple structure of a coded four-scale graded node level.** -/
noncomputable def gnodeLevelCoded4_triple (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (h j : ℕ) (hM : S.M = Fintype.card (AltG h j)) (nb : ℕ) :
    (gnodeLevelCoded4 C hT S h j hM nb).Triple where
  T := (Sec2.colList h).reverse.length
  equiv := Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit (Fin 3))
  tw _ := S.R * S.qt
  width_eq _ := rfl
  coeffT p t := S.Fhat (altsG p.kids ((Sec2.colList h).reverse.get t) ∘ (eAltG hM).symm)
  coeff_eq p e := by
    ext i j
    simp only [Matrix.submatrix_apply]
    rfl

/-- The semantics of the coded four-scale level is the node program `Prog.nodeG4`, relabelled. -/
lemma gnodeLevelCoded4_sem (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT)
    (h j : ℕ) (hM : S.M = Fintype.card (AltG h j)) (nb : ℕ)
    (p : GProg h j C.Dw C.Prog nb) :
    (gnodeLevelCoded4 C hT S h j hM nb).sem p =
      liftOp (eW4 h j C.W C.Dw) (liftOp e4 (nodeG4 (fun a b => C.sem (p.kids a b))
        (Circ.listOp p.vw) (Circ.listOp p.ww))) := rfl

end Node

end Graded
