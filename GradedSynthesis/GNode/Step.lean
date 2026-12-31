import GradedSynthesis.GNode.Piece

/-!
# Time slots and the timestamped product of a graded node (Section 4.4)

The graded timestamp product (`Prog/Timestamp`) applies each piece **unconditionally** on the
system and then, controlled on non-clean signal work, transposes the timestamp values `0` and
`κ`. In mode `(a, e)` (adjoint, enable):

* `stepEG κ B a e`: forward, the piece `execOp B a e` and then the transposition; adjoint, the
  transposition first and then the adjoint piece; both only when enabled (`execOp_tsProdG`
  writes `execOp (tsProd l) a e` as the time-ordered product of these steps, with the list read
  in reverse in adjoint mode).
* `enPieceG`: the piece of a time slot enabled by the label wire `we` (the enable bit is copied
  into a computed wire).
* `stepLevelG`: time slot `t` in mode `(a, e)` (adjoint and enable read from two label wires),
  for the colour `cs[a ? t.rev : t]`.
* `tsLevelG`: the product over all time slots, with the resources routed by the adjoint wire, is
  `execOp (tsProd …) a e`; one event per piece execution (`Fin |cs| × (Fin 3 × Evc)`),
  coefficient `coeffc (altsG kids cs[t])`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

open Logical Prog

/-! ### The unconditional timestamped product in mode `(a, e)` -/

section TsLevel

variable {t : ℕ} {W D : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

lemma tsSwap_conjTransposeG (κ : Bits (Fin t)) (hκ : κ ≠ zb) :
    (tsSwap (W := W) (D := D) κ)ᴴ = tsSwap κ :=
  mono_invol_conjTranspose (tsSwapFn_invol κ hκ)

lemma onSys_eq (B : Op (W ⊕ D)) : onSys (t := t) B = liftOp Sum.inr B := by
  unfold onSys
  rw [selectOp_eq_selOpG, selOpG_const]

lemma onSys_one : (onSys (t := t) (1 : Op (W ⊕ D))) = 1 := by
  rw [onSys_eq, liftOp_one Sum.inr_injective]

lemma onSys_conjTranspose (B : Op (W ⊕ D)) : (onSys (t := t) B)ᴴ = onSys Bᴴ := by
  rw [onSys_eq, onSys_eq, liftOp_conjTranspose Sum.inr_injective]

/-- One step of the timestamped product in mode `(a, e)`. -/
noncomputable def stepEG (κ : Bits (Fin t)) (B : Op (W ⊕ D)) (a e : Bool) :
    Op (Fin t ⊕ (W ⊕ D)) :=
  (if (e && !a) then tsSwap κ else 1) * onSys (execOp B a e) * (if (e && a) then tsSwap κ else 1)

lemma stepEG_false (κ : Bits (Fin t)) (B : Op (W ⊕ D)) (a : Bool) :
    stepEG κ B a false = 1 := by
  simp [stepEG, execOp_false, onSys_one]

lemma stepEG_fwd (κ : Bits (Fin t)) (B : Op (W ⊕ D)) : stepEG κ B false true = tsStep κ B := by
  simp [stepEG, execOp_fwd, tsStep]

lemma stepEG_adj (κ : Bits (Fin t)) (hκ : κ ≠ zb) (B : Op (W ⊕ D)) :
    stepEG κ B true true = (tsStep κ B)ᴴ := by
  simp only [stepEG, execOp_adj, tsStep, conjTranspose_mul, tsSwap_conjTransposeG κ hκ,
    onSys_conjTranspose, Bool.true_and, Bool.not_true, Bool.and_false, if_true, Matrix.one_mul,
    Bool.false_eq_true, if_false]

lemma tsProd_eq_tprodG : ∀ l : List (Bits (Fin t) × Op (W ⊕ D)),
    tsProd l = tprod l.length (fun i => tsStep (l.get i).1 (l.get i).2)
  | [] => rfl
  | p :: l => by
    show tsProd l * tsStep p.1 p.2 =
      tprod (l.length + 1) (fun i => tsStep ((p :: l).get i).1 ((p :: l).get i).2)
    rw [tprod_succ, tsProd_eq_tprodG l]
    rfl

lemma ofFn_revG {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    simp at h1
    omega

/-- **The timestamped product in mode `(a, e)`.** -/
theorem execOp_tsProdG (l : List (Bits (Fin t) × Op (W ⊕ D))) (hnz : ∀ p ∈ l, p.1 ≠ zb)
    (a e : Bool) :
    execOp (tsProd l) a e =
      tprod l.length (fun i => stepEG (l.get (if a then i.rev else i)).1
        (l.get (if a then i.rev else i)).2 a e) := by
  cases e
  · simp only [execOp_false, stepEG_false]
    exact (tprod_one _).symm
  · cases a
    · simp only [execOp_fwd, stepEG_fwd, Bool.false_eq_true, if_false]
      exact tsProd_eq_tprodG l
    · simp only [execOp_adj, if_true]
      rw [tprod_congr (fun i => stepEG_adj _ (hnz _ (List.get_mem _ _)) _), tsProd_eq_tprodG,
        tprod_eq, tprod_eq, conjTranspose_list_prod, List.map_reverse, List.reverse_reverse,
        ofFn_revG (fun i => (tsStep (l.get i).1 (l.get i).2)ᴴ), List.reverse_reverse,
        List.map_ofFn]
      rfl

end TsLevel

/-! ### The enabled piece of a time slot -/

variable {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- Wires of the timestamped product of a node: timestamp ⊕ (piece signal ⊕ graded data). -/
abbrev ZNG (h j : ℕ) (CW CD : Type) := ZT (h + 1) (WN h j CW) (DQ h j CD)

/-- **The piece of a time slot, enabled by the label wire `we`.** -/
@[irreducible] noncomputable def enPieceG (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa we : Lw) (cA : Bool → Fin h → Bool)
    (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LCons Lw (ZNG h j CW CD) (Fin 3 × Evc) (fun p => wc p.2)
      (fun x p => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm) p.2)
      (fun x => onSys (execOp (pieceW (fun p r => csem (kids x p r)) (cA (x wa))) (x wa) (x we)))
      (3 * (tC + tcLam h j + (4 * Fintype.card (WN h j CW) + 11)) + 4)
      (3 * (wC + wcLam h + (Fintype.card (WN h j CW) + 4)) + 3)
      (3 * (sC + scLam h j + (4 * Fintype.card (WN h j CW) + 13)) + 21) := by
  have hP := (pieceLevelG csem hcs eA Lw wa cA kids hcall).mapX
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
  · show (Matrix.of fun r r' => liftOp Sum.inr (execOp (pieceW (fun p r => csem (kids x p r))
      (cA (x wa))) (x wa) ((fun _ : Fin 1 => x we) 0)) r r') = _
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

/-- The colour executed in time slot `t` in mode `a`. -/
def colAtG (cs : List (Fin h → Bool)) (t : Fin cs.length) (a : Bool) : Fin h → Bool :=
  cs.get (if a then t.rev else t)

/-- Non-Clifford cost of one time slot whose call costs `tC`. -/
noncomputable def tcStepG (h j : ℕ) (CW : Type) [Fintype CW] (tC : ℝ) : ℝ :=
  3 * (tC + tcLam h j + (4 * Fintype.card (WN h j CW) + 11)) + 4 +
    2 * (3 * (h + 1) + 30 + 4 * 2 ^ (h + 1 + 3) + 8 * Fintype.card (WN h j CW))

/-- Width of one time slot whose call has width `wC`. -/
noncomputable def wcStepG (h j : ℕ) (CW : Type) [Fintype CW] (wC : ℝ) : ℝ :=
  3 * (wC + wcLam h + (Fintype.card (WN h j CW) + 4)) + 3 +
    2 * ((h + 1) + 10 + 2 ^ (h + 1 + 3) + Fintype.card (WN h j CW))

/-- Description size of one time slot whose call has size `sC`. -/
noncomputable def scStepG (h j : ℕ) (CW : Type) [Fintype CW] (sC : ℝ) : ℝ :=
  3 * (sC + scLam h j + (4 * Fintype.card (WN h j CW) + 13)) + 21 +
    2 * (19 * (h + 1) + 46 + 10 * 2 ^ (h + 1 + 3) + 8 * Fintype.card (WN h j CW))

/-- **Time slot `t` in mode `(a, e)`.** -/
@[irreducible] noncomputable def stepLevelG (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa we : Lw) (cs : List (Fin h → Bool))
    (t : Fin cs.length) (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (colAtG cs t (x wa))) tC wC sC) :
    LCons Lw (ZNG h j CW CD) (Fin 3 × Evc) (fun p => wc p.2)
      (fun x p => coeffc (altsG (kids x) (colAtG cs t (x wa)) ∘ eA.symm) p.2)
      (fun x => stepEG (kap (colAtG cs t (x wa)))
        (pieceW (fun p r => csem (kids x p r)) (colAtG cs t (x wa))) (x wa) (x we))
      (tcStepG h j CW tC) (wcStepG h j CW wC) (scStepG h j CW sC) := by
  have hC := enPieceG csem hcs eA Lw wa we (colAtG cs t) kids hcall
  have hPre := LFree.tsSwapG (t := h + 1) (W := WN h j CW) (D := DQ h j CD) wa we
    (fun a e => e && a) (fun b => kap (colAtG cs t b)) (fun b => kap_ne_zb _)
  have hPost := LFree.tsSwapG (t := h + 1) (W := WN h j CW) (D := DQ h j CD) wa we
    (fun a e => e && !a) (fun b => kap (colAtG cs t b)) (fun b => kap_ne_zb _)
  have h1 := LCons.pre hPre (LCons.post hC hPost)
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rfl
  · unfold tcStepG; push_cast; linarith
  · unfold wcStepG; push_cast; linarith
  · unfold scStepG; push_cast; linarith

/-! ### The timestamped product -/

lemma tprod_castG {α : Type*} [Monoid α] {m n : ℕ} (hmn : m = n) (f : Fin m → α) :
    tprod m f = tprod n (fun i => f (Fin.cast hmn.symm i)) := by
  subst hmn; rfl

/-- The timestamp list of a node program for the time-slot colours `cs`. -/
noncomputable def tsListG (cs : List (Fin h → Bool))
    (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) :
    List (Bits (Fin (h + 1)) × Op (WN h j CW ⊕ DQ h j CD)) :=
  cs.map fun t => (kap t, pieceW U t)

/-- **The timestamped node product in mode `(a, e)`, slot by slot.** -/
lemma execOp_tsListG_eq (cs : List (Fin h → Bool))
    (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (a e : Bool) :
    execOp (tsProd (tsListG cs U)) a e =
      tprod cs.length (fun t => stepEG (kap (colAtG cs t a)) (pieceW U (colAtG cs t a)) a e) := by
  unfold tsListG
  rw [execOp_tsProdG]
  · rw [tprod_castG (List.length_map _)]
    refine congrArg _ (funext fun t => ?_)
    have hidx : (if a then (Fin.cast (List.length_map _).symm t).rev
        else Fin.cast (List.length_map _).symm t) =
        Fin.cast (List.length_map (f := fun c => (kap c, pieceW U c)) (as := cs)).symm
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

/-- **The timestamped product of a node in mode `(a, e)`**, one event per piece execution, the
resources routed by the adjoint wire. -/
@[irreducible] noncomputable def tsLevelG (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa we : Lw) (cs : List (Fin h → Bool))
    (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : ∀ t : Fin cs.length,
      CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (colAtG cs t (x wa))) tC wC sC) :
    LCons Lw (ZNG h j CW CD) (Fin cs.length × (Fin 3 × Evc)) (fun p => wc p.2.2)
      (fun x p => coeffc (altsG (kids x) (cs.get p.1) ∘ eA.symm) p.2.2)
      (fun x => execOp (tsProd (tsListG cs (fun p r => csem (kids x p r)))) (x wa) (x we))
      (cs.length * tcStepG h j CW tC +
        4 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ))
      (cs.length * wcStepG h j CW wC)
      (cs.length * scStepG h j CW sC +
        12 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ)) := by
  have hT := LCons.ofFn (E := Fin 3 × Evc) (wE := fun r => wc r.2) cs.length
    (fun t x r => coeffc (altsG (kids x) (colAtG cs t (x wa)) ∘ eA.symm) r.2)
    (fun t x => stepEG (kap (colAtG cs t (x wa)))
      (pieceW (fun p r => csem (kids x p r)) (colAtG cs t (x wa))) (x wa) (x we))
    (fun _ => tcStepG h j CW tC)
    (fun _ => wcStepG h j CW wC)
    (fun _ => scStepG h j CW sC)
    (fun t => stepLevelG csem hcs eA Lw wa we cs t kids (hcall t))
  have hR := LCons.route (E := Fin 3 × Evc) (wE := fun r => wc r.2) wa
    (fun x t r => coeffc (altsG (kids x) (cs.get t) ∘ eA.symm) r.2) hT
  refine (hR.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rw [execOp_tsListG_eq]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl

end Node

end Graded
