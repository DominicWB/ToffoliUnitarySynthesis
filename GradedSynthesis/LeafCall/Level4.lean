import GradedSynthesis.LeafCall.Level
import GradedSynthesis.GNode.Level4

/-!
# The large leaf with four-scale nodes (Sections 4.4 and 7.1)

The four-scale analogue of `LeafCall.leafConsume` and `LeafCall.leafLevel`: the four-scale graded
node (`Node.nodeLevelG4`) over microleaf program strings, its child calls the fed large-leaf
calls of `LeafCall.callAtL` (which do not read the selector, `Node.LCons.extendL`), the indicators
of the caller label and the two mode bits computed once per invocation.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace LeafCall

open Node Prog

section Consume4

variable (bexp m K : ℕ) {h j : ℕ} (cs : List (Fin h → Bool)) {Mc : ℕ} (eA : AltG h j ≃ Fin Mc)
  (nb ah al : ℕ) (eAd : AdG h j ≃ Fin ah ⊕ Fin al)

variable {Lz Lw : Type} [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]

/-- **Non-Clifford cost of one four-scale large-leaf invocation** with a split caller label of
`lz + lw` wires. -/
noncomputable def leafTcost4 (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) (nb ah al lz lw : ℕ) :
    ℝ :=
  gnodeTcost4 h j (Prog.LW m) (Fin bexp) cs.length (Fin 2) (fun _ => wd ah al K)
    (tCL bexp m K ah al lz) nb lz lw + 2 * (2 ^ lz + 2 ^ lw)

/-- **Width of one four-scale large-leaf invocation** (besides label, work, data and resources). -/
noncomputable def leafWcost4 (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) (nb ah al lz lw : ℕ) :
    ℝ :=
  gnodeWcost4 h j (Prog.LW m) (Fin bexp) cs.length (wCL bexp m K ah al) nb lz lw +
    (2 ^ lz + 2 ^ lw)

/-- **Description size of one four-scale large-leaf invocation.** -/
noncomputable def leafScost4 (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) (nb ah al lz lw : ℕ) :
    ℝ :=
  gnodeScost4 h j (Prog.LW m) (Fin bexp) cs.length (Fin 2) (fun _ => wd ah al K)
    (sCL bexp m K ah al lz lw) nb lz lw + 4 * (2 ^ lz + 2 ^ lw)

/-- **The consumption circuit of the four-scale large leaf** (the `consume` field, in `LCons`
form), for a split caller label `Lz ⊕ Lw`. -/
@[irreducible] noncomputable def leafConsume4 (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz]
    [Fintype Lw] [DecidableEq Lw]
    (tgt : Bits (Lz ⊕ Lw) → GProg h j (Fin bexp) (Bits (Fin K)) nb × Bool × Bool) :
    LCons (Lz ⊕ Lw) (XN4 h j (Prog.LW m) (Fin bexp)) (Fin cs.length × (Fin 3 × Fin 2))
      (fun _ => wd ah al K)
      (fun x p => coeffL K eA ah al eAd (altsG (tgt x).1.kids (cs.get p.1) ∘ eA.symm) p.2.2)
      (fun x => execOp (gnodeSemN4 cs (Micro.csemL bexp m K) (tgt x).1) (tgt x).2.1 (tgt x).2.2)
      (leafTcost4 bexp m K h j cs nb ah al (Fintype.card Lz) (Fintype.card Lw))
      (leafWcost4 bexp m K h j cs nb ah al (Fintype.card Lz) (Fintype.card Lw))
      (leafScost4 bexp m K h j cs nb ah al (Fintype.card Lz) (Fintype.card Lw)) := by
  -- the four-scale node over the label with indicators and mode wires
  have hcore := nodeLevelG4 cs (Micro.csemL bexp m K)
    (fun q => Micro.csemL_mem_unitaryGroup q) eA (wc := fun _ : Fin 2 => wd ah al K)
    (coeffc := coeffL K eA ah al eAd) nb (LCI Lz Lw) (IZ := Lz) (IH := Lw ⊕ Fin 2)
    inpZL inpHL (Sum.inr 0) (Sum.inr 1) (kidsL bexp K nb tgt) (wdsL tgt)
    (fun v => ⟨(tgt _).1.vw_le, (tgt _).1.ww_le⟩)
    (fun t => (callAtL bexp m K cs eA nb ah al eAd tgt t).extendL)
  -- the mode bits (split loads)
  have h1 := LCons.computedL (smloadI (fun z : Lz => (Sum.inl (Sum.inl (Sum.inl z)) :
        ((Lz ⊕ Lw) ⊕ KI Lz Lw) ⊕ XN4 h j (Prog.LW m) (Fin bexp)))
      (fun w : Lw => Sum.inl (Sum.inl (Sum.inr w))) (modeL tgt))
    (fun g hg => smload_classical _ _ g hg)
    (fun v k => modeL tgt k (v ∘ Sum.inl))
    (fun z v => smload_persistent _ _ z v)
    (fun y => by
      rw [smloadI_clean]
      have e : (Sum.elim (y ∘ fun z : Lz => (Sum.inl (Sum.inl (Sum.inl z)) :
          ((Lz ⊕ Lw) ⊕ KI Lz Lw) ⊕ XN4 h j (Prog.LW m) (Fin bexp)))
          (y ∘ fun w : Lw => Sum.inl (Sum.inl (Sum.inr w))) : Bits (Lz ⊕ Lw)) =
          (y ∘ Sum.inl) ∘ Sum.inl := by
        funext v; rcases v with v | v <;> rfl
      rw [e]) hcore
  -- the indicators (two separate decoders)
  have h2 := LCons.computedL (decKI (XN4 h j (Prog.LW m) (Fin bexp)))
    (decKI_classical _) indL (fun z v => decKI_persistent _ z v)
    (fun y => decKI_clean _ y) h1
  have hl := length_smloadI_le (K := Fin 2)
    (P := ((Lz ⊕ Lw) ⊕ KI Lz Lw) ⊕ XN4 h j (Prog.LW m) (Fin bexp))
    (fun z : Lz => (Sum.inl (Sum.inl (Sum.inl z)) :
      ((Lz ⊕ Lw) ⊕ KI Lz Lw) ⊕ XN4 h j (Prog.LW m) (Fin bexp)))
    (fun w : Lw => Sum.inl (Sum.inl (Sum.inr w))) (modeL tgt)
  have hl' := (Nat.cast_le (α := ℝ)).2 hl
  have hk := length_decKI_le (Lz := Lz) (Lw := Lw) (XN4 h j (Prog.LW m) (Fin bexp))
  have hk' := (Nat.cast_le (α := ℝ)).2 hk
  simp only [Fintype.card_fin] at hl'
  push_cast at hl' hk'
  refine (h2.weaken ?_ ?_ ?_).congrM (fun x => ?_) |>.congrF ?_
  · -- non-Clifford count
    rw [cost_smloadI, cost_decKI]
    unfold leafTcost4 gnodeTcost4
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
    have hd : ((2 ^ Fintype.card Lz - 1) + (2 ^ Fintype.card Lw - 1) : ℕ) ≤
        2 ^ Fintype.card Lz + 2 ^ Fintype.card Lw :=
      Nat.add_le_add (Nat.sub_le _ 1) (Nat.sub_le _ 1)
    have hd' : (((2 ^ Fintype.card Lz - 1) + (2 ^ Fintype.card Lw - 1) : ℕ) : ℝ) ≤
        2 ^ Fintype.card Lz + 2 ^ Fintype.card Lw := by
      exact_mod_cast hd
    rw [← sum_wc_tripleG]
    simp only [Fintype.card_sum, Fintype.card_fin] at hn' ⊢
    push_cast at hn' hd' ⊢
    linarith
  · -- width
    unfold leafWcost4 gnodeWcost4
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_unit, Fintype.card_empty, KI]
    push_cast
    linarith
  · -- description size
    unfold leafScost4 gnodeScost4
    rw [← sum_wc_tripleG]
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    linarith
  · -- the logical operator
    set v : Bits ((Lz ⊕ Lw) ⊕ KI Lz Lw) := Sum.elim x (indL x) with hv
    set y : Bits (LCI Lz Lw) := Sum.elim v (fun k => modeL tgt k (v ∘ Sum.inl)) with hy
    have hkids : kidsL bexp K nb tgt y = (tgt x).1.kids := by
      unfold kidsL
      rw [kidsB_oneHot ziL gL _ y ((x ∘ Sum.inl) ∘ (Fintype.equivFin Lz).symm)
        ((x ∘ Sum.inr) ∘ (Fintype.equivFin Lw).symm) (fun c => rfl) (fun a => rfl),
        labOf_oneHot]
    have hw : (Sum.elim ((Sum.elim (y ∘ inpZL) (y ∘ inpHL)) ∘ Sum.inl)
        ((Sum.elim (y ∘ inpZL) (y ∘ inpHL)) ∘ Sum.inr ∘ Sum.inl) : Bits (Lz ⊕ Lw)) = x := by
      funext v; rcases v with v | v <;> rfl
    have hp : gprogOf (kidsL bexp K nb tgt y) (wdsL tgt (Sum.elim (y ∘ inpZL) (y ∘ inpHL)))
        (⟨(tgt _).1.vw_le, (tgt _).1.ww_le⟩) = (tgt x).1 := by
      unfold gprogOf wdsL
      rw [hkids, hw]
    show execOp (gnodeSemN4 cs (Micro.csemL bexp m K) (gprogOf _ _ _)) (y (inpHL (Sum.inr 0)))
      (y (inpHL (Sum.inr 1))) = _
    rw [hp]
    rfl
  · -- the coefficients
    funext x p
    set v : Bits ((Lz ⊕ Lw) ⊕ KI Lz Lw) := Sum.elim x (indL x) with hv
    set y : Bits (LCI Lz Lw) := Sum.elim v (fun k => modeL tgt k (v ∘ Sum.inl)) with hy
    have hkids : kidsL bexp K nb tgt y = (tgt x).1.kids := by
      unfold kidsL
      rw [kidsB_oneHot ziL gL _ y ((x ∘ Sum.inl) ∘ (Fintype.equivFin Lz).symm)
        ((x ∘ Sum.inr) ∘ (Fintype.equivFin Lw).symm) (fun c => rfl) (fun a => rfl),
        labOf_oneHot]
    show coeffL K eA ah al eAd (altsG (kidsL bexp K nb tgt y) (cs.get p.1) ∘ eA.symm) p.2.2 = _
    rw [hkids]

end Consume4

/-! ### The four-scale large-leaf level -/

/-- **The large leaf with four-scale nodes as a recursion level**: four-scale graded node
programs over microleaf program strings, work wires `selector ⊕ (flag ⊕ node work)`, events
`Fin |cs| × (Fin 3 × Fin 2)` of width `wd ah al K`. -/
noncomputable def leafLevel4 (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) (nb ah al : ℕ) (eAd : AdG h j ≃ Fin ah ⊕ Fin al) : LevelImpl where
  W := Fin 4 ⊕ (Unit ⊕ WNode h j (Prog.LW m))
  Dw := DNode h j (Fin bexp)
  fW := inferInstance
  dW := inferInstance
  fD := inferInstance
  dD := inferInstance
  Prog := GProg h j (Fin bexp) (Bits (Fin K)) nb
  sem p := liftOp (eW4 h j (Prog.LW m) (Fin bexp)) (gnodeSemN4 cs (Micro.csemL bexp m K) p)
  sem_unitary p := liftOp_mem_unitaryGroup (eW4 h j (Prog.LW m) (Fin bexp)).injective
    (gnodeSemN4_mem_unitaryGroup cs (fun q => Micro.csemL_mem_unitaryGroup q) p)
  Ev := Fin cs.length × (Fin 3 × Fin 2)
  fE := inferInstance
  dE := inferInstance
  width _ := wd ah al K
  coeff p ev := coeffL K eA ah al eAd (altsG p.kids (cs.get ev.1) ∘ eA.symm) ev.2.2
  tcost lz lw := leafTcost4 bexp m K h j cs nb ah al lz lw
  wcost lz lw := leafWcost4 bexp m K h j cs nb ah al lz lw
  scost lz lw := leafScost4 bexp m K h j cs nb ah al lz lw
  consume Lz Lw _ _ _ _ tgt :=
    ((leafConsume4 bexp m K cs eA nb ah al eAd Lz Lw tgt).mapX
      (eW4 h j (Prog.LW m) (Fin bexp)) (eW4 h j (Prog.LW m) (Fin bexp)).injective).congrM
      fun _ => (execOp_liftOp (eW4 h j (Prog.LW m) (Fin bexp)).injective _ _ _).symm

/-- **The triple structure of the four-scale large-leaf level.** -/
noncomputable def leafLevel4_triple (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) (nb ah al : ℕ) (eAd : AdG h j ≃ Fin ah ⊕ Fin al) :
    (leafLevel4 bexp m K h j cs eA nb ah al eAd).Triple where
  T := cs.length * Fintype.card (Fin 2)
  equiv := evEquivG cs.length (Fin 2)
  tw _ := wd ah al K
  width_eq _ := rfl
  coeffT p t := coeffL K eA ah al eAd
    (altsG p.kids (cs.get ((encSEG cs.length (Fin 2)).symm t).1) ∘ eA.symm)
    ((encSEG cs.length (Fin 2)).symm t).2
  coeff_eq p e := submatrix_cast_eqG (fun _ : Fin cs.length × Fin 2 => wd ah al K)
    (fun q => coeffL K eA ah al eAd (altsG p.kids (cs.get q.1) ∘ eA.symm) q.2)
    (a := (e.1, e.2.2)) (b := (encSEG cs.length (Fin 2)).symm (evEquivG cs.length (Fin 2) e).1)
    (by rw [evEquivG_fst, Equiv.symm_apply_apply]) _

end LeafCall

end Graded
