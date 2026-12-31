import GradedSynthesis.Colour.NF
import GradedSynthesis.GNode.FourScale

/-!
# The implemented branch operations in normal form

The direction selection `selT U t` and the implemented branch operation `brImpl (selT U t) ZQ σ m e b`
of the four-scale average, written as normal forms `mono π θ * blk q A` on the selected-child
space and on flag ⊕ selected-child space: the grade flip at the colour-`t` cells and the flag
flip as the permutation, the branch phase and the sector signs as the phase, and `U_{pr}` or
`U_{pr}ᴴ` on the child wires as the local operator.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog Node Logical

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-! ### The direction selection -/

/-- The grade flip of `selT` on the selected-child space. -/
def flipX (t : Fin h → Bool) (z : Bits (XQ h j CW CD)) : Bits (XQ h j CW CD) :=
  if colourQ t z then xFun gW z else z

/-- The child operator of `selT`: `U_{pr}` on grade one, `U_{pr}ᴴ` on grade zero, at the
colour-`t` cells. -/
noncomputable def selA (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool)
    (z : Bits (XQ h j CW CD)) : Op (CW ⊕ CD) :=
  if colourQ t z then (if z gW then U (z ∘ pW) (z ∘ rW) else (U (z ∘ pW) (z ∘ rW))ᴴ) else 1

/-- The child wires inside the selected-child space. -/
def chX : CW ⊕ CD → XQ h j CW CD := eQ ∘ Sum.inr

lemma chX_injective : Function.Injective (chX : CW ⊕ CD → XQ h j CW CD) :=
  eQ.injective.comp Sum.inr_injective

lemma chX_ne_gW (v : CW ⊕ CD) : chX v ≠ (gW : XQ h j CW CD) := by
  rcases v with w | d <;> simp [chX, eQ, gW, cwW, cdW]

lemma not_chX_gW : ¬∃ v, chX v = (gW : XQ h j CW CD) := fun ⟨v, hv⟩ => chX_ne_gW v hv

lemma not_chX_pW (i : FW h j) : ¬∃ v, chX v = (pW i : XQ h j CW CD) := by
  rintro ⟨v, hv⟩; rcases v with w | d <;> simp [chX, eQ, pW, cwW, cdW] at hv

lemma not_chX_rW (i : FW h j) : ¬∃ v, chX v = (rW i : XQ h j CW CD) := by
  rintro ⟨v, hv⟩; rcases v with w | d <;> simp [chX, eQ, rW, cwW, cdW] at hv

lemma offQ_flipX (t : Fin h → Bool) : OffQ (chX : CW ⊕ CD → XQ h j CW CD) (flipX t) := by
  intro z v
  have hc : colourQ t (Function.extend chX v z) = colourQ t z := by
    unfold colourQ
    congr 3
    · funext i; exact extend_apply_off (not_chX_pW i)
    · funext i; exact extend_apply_off (not_chX_rW i)
  unfold flipX
  rw [hc]
  split_ifs
  · unfold xFun
    rw [extend_update_comm not_chX_gW, extend_apply_off not_chX_gW]
  · rfl

lemma readsOff_selA (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool) :
    ReadsOff (chX : CW ⊕ CD → XQ h j CW CD) (selA U t) := by
  intro z v
  have hp : Function.extend chX v z ∘ pW = z ∘ pW := funext fun i => extend_apply_off (not_chX_pW i)
  have hr : Function.extend chX v z ∘ rW = z ∘ rW := funext fun i => extend_apply_off (not_chX_rW i)
  have hc : colourQ t (Function.extend chX v z) = colourQ t z := by
    unfold colourQ; rw [hp, hr]
  unfold selA
  rw [hc, hp, hr, extend_apply_off not_chX_gW]

/-- **The direction selection in normal form.** -/
lemma selT_nf (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool) :
    selT U t = mono (flipX t) (fun _ => 1) * blk chX (selA U t) := by
  have hL : selL U t = mono (flipF t) (fun _ => 1) *
      blk (Sum.inr : CW ⊕ CD → LQ h j ⊕ (CW ⊕ CD)) (fun z => Wsel U t (z ∘ Sum.inl)) := by
    unfold selL flipOp
    rw [selOpG_eq_blk]
  have hπ : OffQ (Sum.inr : CW ⊕ CD → LQ h j ⊕ (CW ⊕ CD)) (flipF t) := by
    intro z v
    have e : (Function.extend Sum.inr v z) ∘ Sum.inl = z ∘ Sum.inl :=
      funext fun a => Function.extend_apply' _ _ _ (by rintro ⟨b, hb⟩; cases hb)
    funext w
    rcases w with w | w
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨b, hb⟩; cases hb)]
      show flipL t ((Function.extend Sum.inr v z) ∘ Sum.inl) w = flipL t (z ∘ Sum.inl) w
      rw [e]
    · rw [Sum.inr_injective.extend_apply]
      show (Function.extend Sum.inr v z) (Sum.inr w) = v w
      rw [Sum.inr_injective.extend_apply]
  unfold selT
  rw [hL, liftOp_nf eQ.injective Sum.inr_injective _ hπ (readsOff_const _)]
  congr 2
  · funext z
    rw [nestP_equiv]
    have hp : lp ((z ∘ eQ) ∘ Sum.inl) = z ∘ pW := rfl
    have hr : lr ((z ∘ eQ) ∘ Sum.inl) = z ∘ rW := rfl
    have hg : lg ((z ∘ eQ) ∘ Sum.inl) = z gW := rfl
    funext w
    show flipF t (z ∘ eQ) (eQ.symm w) = flipX t z w
    unfold flipF flipL flipX colourQ
    rw [hp, hr, hg]
    by_cases hc : colOf (z ∘ pW) (z ∘ rW) = t
    · rw [if_pos hc, if_pos (decide_eq_true hc)]
      rcases w with (i | w) | (u | (i | d)) <;> simp [xFun, mkL, eQ, gW, pW, rW, cwW, cdW]
    · rw [if_neg hc, if_neg (by simpa using hc)]
      rcases w with (i | w) | (u | (i | d)) <;> rfl
  · funext z
    unfold selA Wsel colourQ
    rw [show lp ((z ∘ eQ) ∘ Sum.inl) = z ∘ pW from rfl,
      show lr ((z ∘ eQ) ∘ Sum.inl) = z ∘ rW from rfl,
      show lg ((z ∘ eQ) ∘ Sum.inl) = z gW from rfl]
    simp only [decide_eq_true_eq]

/-! ### The branch operations on flag ⊕ selected-child space -/

/-- The child wires inside flag ⊕ selected-child space. -/
def chY : CW ⊕ CD → Unit ⊕ XQ h j CW CD := Sum.inr ∘ chX

lemma chY_injective : Function.Injective (chY : CW ⊕ CD → Unit ⊕ XQ h j CW CD) :=
  Sum.inr_injective.comp chX_injective

lemma not_chY_flag : ¬∃ v, chY v = (Sum.inl () : Unit ⊕ XQ h j CW CD) := by
  rintro ⟨v, hv⟩; cases hv

lemma not_chY_gW : ¬∃ v, chY v = (Sum.inr gW : Unit ⊕ XQ h j CW CD) := by
  rintro ⟨v, hv⟩; exact not_chX_gW ⟨v, Sum.inr_injective hv⟩

lemma not_chY_pW (i : FW h j) : ¬∃ v, chY v = (Sum.inr (pW i) : Unit ⊕ XQ h j CW CD) := by
  rintro ⟨v, hv⟩; exact not_chX_pW i ⟨v, Sum.inr_injective hv⟩

lemma not_chY_rW (i : FW h j) : ¬∃ v, chY v = (Sum.inr (rW i) : Unit ⊕ XQ h j CW CD) := by
  rintro ⟨v, hv⟩; exact not_chX_rW i ⟨v, Sum.inr_injective hv⟩

/-- The colour test on flag ⊕ selected-child space. -/
def colY (t : Fin h → Bool) (y : Bits (Unit ⊕ XQ h j CW CD)) : Bool := colourQ t (y ∘ Sum.inr)

/-- The grade flip of the call of `selT` under the enable `qb`. -/
def πQ (t : Fin h → Bool) (qb : Bool) (y : Bits (Unit ⊕ XQ h j CW CD)) :
    Bits (Unit ⊕ XQ h j CW CD) :=
  if qb && colY t y then xFun (Sum.inr gW) y else y

/-- The flag flip under the enable `fb`. -/
def πF (fb : Bool) (y : Bits (Unit ⊕ XQ h j CW CD)) : Bits (Unit ⊕ XQ h j CW CD) :=
  if fb then xFun (Sum.inl ()) y else y

/-- The sector sign under the enable `zb`. -/
def θZ (zb : Bool) (y : Bits (Unit ⊕ XQ h j CW CD)) : ℂ :=
  if zb && y (Sum.inr gW) then -1 else 1

/-- The child operator of the call of `selT` under the enable `qb`. -/
noncomputable def AQ (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool)
    (qb : Bool) (y : Bits (Unit ⊕ XQ h j CW CD)) : Op (CW ⊕ CD) :=
  if qb then selA U t (y ∘ Sum.inr) else 1

lemma colY_extend (t : Fin h → Bool) (y : Bits (Unit ⊕ XQ h j CW CD)) (v : Bits (CW ⊕ CD)) :
    colY t (Function.extend chY v y) = colY t y := by
  unfold colY colourQ
  congr 3
  · funext i; exact extend_apply_off (not_chY_pW i)
  · funext i; exact extend_apply_off (not_chY_rW i)

lemma offQ_πQ (t : Fin h → Bool) (qb : Bool) :
    OffQ (chY : CW ⊕ CD → Unit ⊕ XQ h j CW CD) (πQ t qb) := by
  intro z v
  unfold πQ
  rw [colY_extend]
  split_ifs
  · unfold xFun
    rw [extend_update_comm not_chY_gW, extend_apply_off not_chY_gW]
  · rfl

lemma offQ_πF (fb : Bool) : OffQ (chY : CW ⊕ CD → Unit ⊕ XQ h j CW CD) (πF fb) := by
  intro z v
  unfold πF
  split_ifs
  · unfold xFun
    rw [extend_update_comm not_chY_flag, extend_apply_off not_chY_flag]
  · rfl

lemma readsOff_θZ (zb : Bool) : ReadsOff (chY : CW ⊕ CD → Unit ⊕ XQ h j CW CD) (θZ zb) := by
  intro z v
  unfold θZ
  rw [extend_apply_off not_chY_gW]

lemma readsOff_AQ (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool)
    (qb : Bool) : ReadsOff (chY : CW ⊕ CD → Unit ⊕ XQ h j CW CD) (AQ U t qb) := by
  intro z v
  unfold AQ
  split_ifs
  · have e : Function.extend chY v z ∘ Sum.inr = Function.extend chX v (z ∘ Sum.inr) := by
      funext w
      show Function.extend (Sum.inr ∘ chX) v z (Sum.inr w) = _
      rw [extend_comp_eq Sum.inr_injective chX_injective, Sum.inr_injective.extend_apply]
    rw [e, readsOff_selA]
  · rfl

/-- The call of `selT` under the enable `qb`, on flag ⊕ selected-child space. -/
lemma qCall_nf (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool)
    (qb : Bool) :
    liftOp (Sum.inr : XQ h j CW CD → Unit ⊕ XQ h j CW CD) (if qb then selT U t else 1) =
      mono (πQ t qb) (fun _ => 1) * blk chY (AQ U t qb) := by
  cases qb
  · simp only [Bool.false_eq_true, if_false]
    rw [liftOp_one Sum.inr_injective, one_eq_nf chY_injective]
    congr 2
  · simp only [if_true]
    rw [selT_nf, liftOp_nf Sum.inr_injective chX_injective _ (offQ_flipX t) (readsOff_const _)]
    congr 2
    funext y
    rw [nestP_inr]
    funext w
    rcases w with u | x
    · simp only [πQ, colY, Bool.true_and]
      split_ifs <;> simp [xFun, Function.update]
    · simp only [πQ, colY, Bool.true_and, flipX, Sum.elim_inr]
      split_ifs <;> simp [xFun, Function.update]

/-- The sector sign under the enable `zb`, on flag ⊕ selected-child space. -/
lemma zSign_nf (zb : Bool) :
    liftOp (Sum.inr : XQ h j CW CD → Unit ⊕ XQ h j CW CD) (if zb then ZQ else 1) =
      mono id (θZ zb) * blk (chY : CW ⊕ CD → Unit ⊕ XQ h j CW CD) (fun _ => 1) := by
  rw [← mono_eq_nf chY_injective]
  cases zb
  · simp only [Bool.false_eq_true, if_false]
    rw [liftOp_one Sum.inr_injective, ← mono_id_one]
    congr 1
  · simp only [if_true]
    unfold ZQ Sec2.sgnM
    rw [← mono_id_eq_diagonal, liftOp_mono Sum.inr_injective]
    congr 1
    all_goals funext y
    all_goals exact extend_comp_self Sum.inr_injective y

/-- The flag flip under the enable `fb`. -/
lemma flag_nf (fb : Bool) :
    (if fb then flagFlip else (1 : Op (Unit ⊕ XQ h j CW CD))) =
      mono (πF fb) (fun _ => 1) * blk (chY : CW ⊕ CD → Unit ⊕ XQ h j CW CD) (fun _ => 1) := by
  rw [← mono_eq_nf chY_injective]
  cases fb
  · simp only [Bool.false_eq_true, if_false]
    rw [← mono_id_one]
    congr 1
  · simp only [if_true]
    unfold flagFlip
    rw [op_x']
    congr 1

/-- **The implemented branch operation with the direction selection in normal form**: the flag
flip after the grade flip; the branch phase, and the sector sign before the call (adjoint) or
after it (forward); the selected child operator. -/
theorem brS_nf (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool)
    (σ : Fin 4) (m e : Bool) (b : Bits (Fin 2)) :
    brImpl (selT U t) ZQ σ m e b =
      mono (fun y => πF (fEn σ e b) (πQ t (qEn σ e b) y))
        (fun y => brPh σ m e b *
          (if m then θZ (zEn σ e b) y else θZ (zEn σ e b) (πQ t (qEn σ e b) y))) *
        blk chY (AQ U t (qEn σ e b)) := by
  have hq := chY_injective (h := h) (j := j) (CW := CW) (CD := CD)
  unfold brImpl
  rw [qCall_nf, zSign_nf, flag_nf]
  cases m
  · simp only [Bool.false_eq_true, if_false]
    rw [nf_mul_nf hq offQ_id (offQ_πQ t _) (readsOff_θZ _) (readsOff_const _) (readsOff_const _),
      nf_mul_nf hq (offQ_πF _) ((offQ_id).comp (offQ_πQ t _)) (readsOff_const _)
        ((readsOff_θZ _).nf_ph (offQ_πQ t _) (readsOff_const _)) (readsOff_const _),
      smul_nf]
    congr 2
    all_goals funext y
    all_goals first
      | rfl
      | simp
  · simp only [if_true]
    rw [nf_mul_nf hq (offQ_πQ t _) offQ_id (readsOff_const _) (readsOff_θZ _) (readsOff_AQ U t _),
      nf_mul_nf hq (offQ_πF _) ((offQ_πQ t _).comp offQ_id) (readsOff_const _)
        ((readsOff_const _).nf_ph offQ_id (readsOff_θZ _)) (readsOff_const _),
      smul_nf]
    congr 2
    all_goals funext y
    all_goals first
      | rfl
      | simp only [id, one_mul, mul_one]

end Colour

end Graded
