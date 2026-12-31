import GradedSynthesis.GNode.Piece4
import GradedSynthesis.GNode.Step

/-!
# Time slots and the timestamped product of a four-scale node (Section 4.4)

The four-scale analogue of `Node.enPieceG`, `Node.stepLevelG` and `Node.tsLevelG`, with the
four-scale colour operation `Node.pieceLevelG4` and the scale read from the label wires `sel`:

* `Node.enPieceG4`: the four-scale piece of a time slot, enabled by the label wire `we`;
* `Node.stepLevelG4`: time slot `t` in mode `(a, e)`, for the colour `cs[a ? t.rev : t]`, the
  timestamp transposition after the piece in the forward direction and before it in the adjoint
  direction (`Node.stepEG`);
* `Node.tsLevelG4`: the product over all time slots, with the resources routed by the adjoint
  wire, is `execOp (tsProd …) a e` (`Node.execOp_tsListG4_eq`, from `Node.execOp_tsProdG`); one
  event per execution of the four-scale average (`Fin |cs| × (Fin 3 × Evc)`), so three selected
  calls per colour. For the colours of the node in reverse order the product is the timestamp
  product `Prog.tsOp4 U σ` of the scale-`σ` node (`Node.tsListG4_colList`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

open Logical Prog

variable {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- **The four-scale piece of a time slot, enabled by the label wire `we`.** -/
@[irreducible] noncomputable def enPieceG4 (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa we : Lw) (cA : Bool → Fin h → Bool)
    (Ls : Type) [Fintype Ls] [DecidableEq Ls] (sel : Ls → Lw) (σf : Bits Ls → Fin 4)
    (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LCons Lw (ZNG h j CW CD) (Fin 3 × Evc) (fun p => wc p.2)
      (fun x p => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm) p.2)
      (fun x => onSys (execOp (pieceW4 (fun p r => csem (kids x p r)) (cA (x wa))
        (σf (x ∘ sel))) (x wa) (x we)))
      (3 * (tC + tcLam4 h j Ls + (4 * Fintype.card (WN h j CW) + 11)) + 4)
      (3 * (wC + wcLam4 h Ls + (Fintype.card (WN h j CW) + 4)) + 3)
      (3 * (sC + scLam4 h j Ls + (4 * Fintype.card (WN h j CW) + 13)) + 21) := by
  have hP := (pieceLevelG4 csem hcs eA Lw wa cA Ls sel σf kids hcall).mapX
    (Sum.map id (Sum.inr : WN h j CW ⊕ DQ h j CD → ZNG h j CW CD))
    (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩)
  have hP' := hP.congrM (fun x => liftOp_sumMap_selOpG Sum.inr_injective _)
  have hB := LCons.computedR
    (mloadI (fun _ : Fin 1 => (Sum.inl we : Lw ⊕ ZNG h j CW CD)) (fun (_ : Fin 1) v => v 0))
    (fun g hg => mload_classical _ _ g hg)
    (fun x _ => fun _ => x we)
    (fun z v => mload_persistent _ _ z v)
    (fun y => by rw [mloadI_clean]; rfl) hP'
    (fun _ _ _ _ _ => rfl)
  refine (hB.congrM fun x => ?_).weaken ?_ ?_ ?_
  · show (Matrix.of fun r r' => liftOp Sum.inr (execOp (pieceW4 (fun p r => csem (kids x p r))
      (cA (x wa)) (σf (x ∘ sel))) (x wa) ((fun _ : Fin 1 => x we) 0)) r r') = _
    rw [onSys_eq]
    rfl
  · rw [cost_mloadI]
    simp only [Fintype.card_fin, pow_one]
    push_cast
    linarith
  · simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, pow_one]
    push_cast
    linarith
  · have h1 : (mloadI (fun _ : Fin 1 => (Sum.inl we : Lw ⊕ ZNG h j CW CD))
        (fun (_ : Fin 1) v => v 0)).length ≤ (4 + 1) * 2 :=
      calc _ ≤ (4 + Fintype.card (Fin 1)) * 2 ^ Fintype.card (Fin 1) := length_mloadI_le _ _
        _ = (4 + 1) * 2 := by rw [Fintype.card_fin, pow_one]
    have h2 : ((mloadI (fun _ : Fin 1 => (Sum.inl we : Lw ⊕ ZNG h j CW CD))
        (fun (_ : Fin 1) v => v 0)).length : ℝ) ≤ 10 := by exact_mod_cast h1
    linarith

/-! ### One time slot -/

/-- Non-Clifford cost of one four-scale time slot whose call costs `tC`. -/
noncomputable def tcStepG4 (h j : ℕ) (CW Ls : Type) [Fintype CW] [Fintype Ls] (tC : ℝ) : ℝ :=
  3 * (tC + tcLam4 h j Ls + (4 * Fintype.card (WN h j CW) + 11)) + 4 +
    2 * (3 * (h + 1) + 30 + 4 * 2 ^ (h + 1 + 3) + 8 * Fintype.card (WN h j CW))

/-- Width of one four-scale time slot whose call has width `wC`. -/
noncomputable def wcStepG4 (h j : ℕ) (CW Ls : Type) [Fintype CW] [Fintype Ls] (wC : ℝ) : ℝ :=
  3 * (wC + wcLam4 h Ls + (Fintype.card (WN h j CW) + 4)) + 3 +
    2 * ((h + 1) + 10 + 2 ^ (h + 1 + 3) + Fintype.card (WN h j CW))

/-- Description size of one four-scale time slot whose call has size `sC`. -/
noncomputable def scStepG4 (h j : ℕ) (CW Ls : Type) [Fintype CW] [Fintype Ls] (sC : ℝ) : ℝ :=
  3 * (sC + scLam4 h j Ls + (4 * Fintype.card (WN h j CW) + 13)) + 21 +
    2 * (19 * (h + 1) + 46 + 10 * 2 ^ (h + 1 + 3) + 8 * Fintype.card (WN h j CW))

/-- **Four-scale time slot `t` in mode `(a, e)`.** -/
@[irreducible] noncomputable def stepLevelG4 (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa we : Lw) (cs : List (Fin h → Bool))
    (t : Fin cs.length) (Ls : Type) [Fintype Ls] [DecidableEq Ls] (sel : Ls → Lw)
    (σf : Bits Ls → Fin 4) (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (colAtG cs t (x wa))) tC wC sC) :
    LCons Lw (ZNG h j CW CD) (Fin 3 × Evc) (fun p => wc p.2)
      (fun x p => coeffc (altsG (kids x) (colAtG cs t (x wa)) ∘ eA.symm) p.2)
      (fun x => stepEG (kap (colAtG cs t (x wa)))
        (pieceW4 (fun p r => csem (kids x p r)) (colAtG cs t (x wa)) (σf (x ∘ sel))) (x wa)
          (x we))
      (tcStepG4 h j CW Ls tC) (wcStepG4 h j CW Ls wC) (scStepG4 h j CW Ls sC) := by
  have hC := enPieceG4 csem hcs eA Lw wa we (colAtG cs t) Ls sel σf kids hcall
  have hPre := LFree.tsSwapG (t := h + 1) (W := WN h j CW) (D := DQ h j CD) wa we
    (fun a e => e && a) (fun b => kap (colAtG cs t b)) (fun b => kap_ne_zb _)
  have hPost := LFree.tsSwapG (t := h + 1) (W := WN h j CW) (D := DQ h j CD) wa we
    (fun a e => e && !a) (fun b => kap (colAtG cs t b)) (fun b => kap_ne_zb _)
  have h1 := LCons.pre hPre (LCons.post hC hPost)
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rfl
  · unfold tcStepG4; push_cast; linarith
  · unfold wcStepG4; push_cast; linarith
  · unfold scStepG4; push_cast; linarith

/-! ### The timestamped product -/

/-- The timestamp list of a four-scale node program at the scale `σ` for the time-slot colours
`cs`. -/
noncomputable def tsListG4 (cs : List (Fin h → Bool))
    (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (σ : Fin 4) :
    List (Bits (Fin (h + 1)) × Op (WN h j CW ⊕ DQ h j CD)) :=
  cs.map fun t => (kap t, pieceW4 U t σ)

/-- For the colours of the node in reverse order, the list is that of the scale-`σ` node. -/
lemma tsListG4_colList (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (σ : Fin 4) :
    tsListG4 (Sec2.colList h).reverse U σ = tsList4 U σ := rfl

/-- **The four-scale timestamped node product in mode `(a, e)`, slot by slot.** -/
lemma execOp_tsListG4_eq (cs : List (Fin h → Bool))
    (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (σ : Fin 4) (a e : Bool) :
    execOp (tsProd (tsListG4 cs U σ)) a e =
      tprod cs.length (fun t =>
        stepEG (kap (colAtG cs t a)) (pieceW4 U (colAtG cs t a) σ) a e) := by
  unfold tsListG4
  rw [execOp_tsProdG]
  · rw [tprod_castG (List.length_map _)]
    refine congrArg _ (funext fun t => ?_)
    have hidx : (if a then (Fin.cast (List.length_map _).symm t).rev
        else Fin.cast (List.length_map _).symm t) =
        Fin.cast (List.length_map (f := fun c => (kap c, pieceW4 U c σ)) (as := cs)).symm
          (if a then t.rev else t) := by
      ext
      split_ifs <;> simp [Fin.val_rev]
    rw [hidx]
    simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_map]
    rfl
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨c, -, rfl⟩ := hp
    exact kap_ne_zb c

/-- **The timestamped product of a four-scale node in mode `(a, e)`**, one circuit for all four
scales, one event per execution of the four-scale average, the resources routed by the adjoint
wire. -/
@[irreducible] noncomputable def tsLevelG4 (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa we : Lw) (cs : List (Fin h → Bool))
    (Ls : Type) [Fintype Ls] [DecidableEq Ls] (sel : Ls → Lw) (σf : Bits Ls → Fin 4)
    (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : ∀ t : Fin cs.length,
      CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (colAtG cs t (x wa))) tC wC sC) :
    LCons Lw (ZNG h j CW CD) (Fin cs.length × (Fin 3 × Evc)) (fun p => wc p.2.2)
      (fun x p => coeffc (altsG (kids x) (cs.get p.1) ∘ eA.symm) p.2.2)
      (fun x => execOp (tsProd (tsListG4 cs (fun p r => csem (kids x p r)) (σf (x ∘ sel))))
        (x wa) (x we))
      (cs.length * tcStepG4 h j CW Ls tC +
        4 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ))
      (cs.length * wcStepG4 h j CW Ls wC)
      (cs.length * scStepG4 h j CW Ls sC +
        12 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ)) := by
  have hT := LCons.ofFn (E := Fin 3 × Evc) (wE := fun r => wc r.2) cs.length
    (fun t x r => coeffc (altsG (kids x) (colAtG cs t (x wa)) ∘ eA.symm) r.2)
    (fun t x => stepEG (kap (colAtG cs t (x wa)))
      (pieceW4 (fun p r => csem (kids x p r)) (colAtG cs t (x wa)) (σf (x ∘ sel))) (x wa) (x we))
    (fun _ => tcStepG4 h j CW Ls tC)
    (fun _ => wcStepG4 h j CW Ls wC)
    (fun _ => scStepG4 h j CW Ls sC)
    (fun t => stepLevelG4 csem hcs eA Lw wa we cs t Ls sel σf kids (hcall t))
  have hR := LCons.route (E := Fin 3 × Evc) (wE := fun r => wc r.2) wa
    (fun x t r => coeffc (altsG (kids x) (cs.get t) ∘ eA.symm) r.2) hT
  refine (hR.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rw [execOp_tsListG4_eq]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl

end Node

end Graded
