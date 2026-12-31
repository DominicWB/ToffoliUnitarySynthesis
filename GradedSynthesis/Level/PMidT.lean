import GradedSynthesis.Level.PLayout

/-!
# One execution of the colour operation with an abstract call: the logical middle

Between its coin Hadamards and the conjugation by the preparation of `Q_t`, one execution of the
four-scale average in direction `a ⊕ df` (`df` marks the middle execution) with enable `k`, at the
scale of the selector wires, for the child family of the read-only value and the modes, is the
selection over coins and controls of the implemented branch operations
`brImpl (selT …) ZQ σ m k b` (Section 4.4, Eq. (64)). On the wires `CWg` it is the normal form
`midT_nf`: the flag flip and the grade flip at the colour-`t` cells as the permutation, the branch
phase and the sector sign as the phase, and the selected child operator on the child wires `qL`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

namespace CWg

open Prog Node Logical Colour

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW] [DecidableEq CW]
  [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ} {n1 n2 n3 : ℕ}

section Readers

variable (Ro h j CW CD Sc nb wr n1 n2 n3)

/-- The flag ⊕ selected-child part of a state of the colour wires. -/
def yOf (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) : Bits (Unit ⊕ XQ h j CW CD) :=
  fun w => z (nodC Ro h j CW CD Sc nb wr n1 n2 n3 (eP (.inr w)))

/-- The label. -/
def labV (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) : Bits Ro :=
  fun i => z (labC Ro h j CW CD Sc nb wr n1 n2 n3 i)

/-- The read-only value and the modes (direction, enable). -/
def rmV (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) : Bits (Ro ⊕ Fin 2) :=
  Sum.elim (labV Ro h j CW CD Sc nb wr n1 n2 n3 z) (fun i => z (mdC Ro h j CW CD Sc nb wr n1 n2 n3 i))

/-- The selector. -/
def selV (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) : Bits (Fin 4) :=
  fun s => z (selC Ro h j CW CD Sc nb wr n1 n2 n3 s)

/-- The coins. -/
def coinV (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) : Bits (Fin 2) :=
  fun c => z (coinC Ro h j CW CD Sc nb wr n1 n2 n3 c)

/-- The scale of the selector. -/
def sclV (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) : Fin 4 := σOf (selV Ro h j CW CD Sc nb wr n1 n2 n3 z)

/-- The direction of the execution (`df` marks the middle execution). -/
def dirV (df : Bool) (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) : Bool :=
  xor (z (mdC Ro h j CW CD Sc nb wr n1 n2 n3 0)) df

/-- The enable. -/
def enV (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) : Bool := z (mdC Ro h j CW CD Sc nb wr n1 n2 n3 1)

/-- The common enable of the call. -/
def qbV (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) : Bool :=
  qEn (sclV Ro h j CW CD Sc nb wr n1 n2 n3 z) (enV Ro h j CW CD Sc nb wr n1 n2 n3 z)
    (coinV Ro h j CW CD Sc nb wr n1 n2 n3 z)

/-- The enable of the sector sign. -/
def zbV (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) : Bool :=
  zEn (sclV Ro h j CW CD Sc nb wr n1 n2 n3 z) (enV Ro h j CW CD Sc nb wr n1 n2 n3 z)
    (coinV Ro h j CW CD Sc nb wr n1 n2 n3 z)

/-- The enable of the flag flip. -/
def fbV (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) : Bool :=
  fEn (sclV Ro h j CW CD Sc nb wr n1 n2 n3 z) (enV Ro h j CW CD Sc nb wr n1 n2 n3 z)
    (coinV Ro h j CW CD Sc nb wr n1 n2 n3 z)

/-- **The permutation of the logical middle**: the grade flip at the enabled colour-`t` cells,
then the flag flip. -/
def πT (t : Fin h → Bool) (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) :
    Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3) :=
  condX (fbV Ro h j CW CD Sc nb wr n1 n2 n3 z) (flagC Ro h j CW CD Sc nb wr n1 n2 n3)
    (condX (qbV Ro h j CW CD Sc nb wr n1 n2 n3 z && colY t (yOf Ro h j CW CD Sc nb wr n1 n2 n3 z))
      (gC Ro h j CW CD Sc nb wr n1 n2 n3) z)

/-- **The phase of the logical middle**: the branch phase and the sector sign, before the call
(adjoint) or after it (forward). -/
noncomputable def θT (df : Bool) (t : Fin h → Bool) (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) :
    ℂ :=
  brPh (sclV Ro h j CW CD Sc nb wr n1 n2 n3 z) (dirV Ro h j CW CD Sc nb wr n1 n2 n3 df z)
      (enV Ro h j CW CD Sc nb wr n1 n2 n3 z) (coinV Ro h j CW CD Sc nb wr n1 n2 n3 z) *
    (if dirV Ro h j CW CD Sc nb wr n1 n2 n3 df z then
      θZ (zbV Ro h j CW CD Sc nb wr n1 n2 n3 z) (yOf Ro h j CW CD Sc nb wr n1 n2 n3 z)
    else θZ (zbV Ro h j CW CD Sc nb wr n1 n2 n3 z)
      (πQ t (qbV Ro h j CW CD Sc nb wr n1 n2 n3 z) (yOf Ro h j CW CD Sc nb wr n1 n2 n3 z)))

/-- **The child operator of the logical middle.** -/
noncomputable def AT (Uf : Bits (Ro ⊕ Fin 2) → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (t : Fin h → Bool) (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) : Op (CW ⊕ CD) :=
  AQ (Uf (rmV Ro h j CW CD Sc nb wr n1 n2 n3 z)) t (qbV Ro h j CW CD Sc nb wr n1 n2 n3 z)
    (yOf Ro h j CW CD Sc nb wr n1 n2 n3 z)

/-- **The logical middle of one execution**, on the colour wires. -/
noncomputable def midT (Uf : Bits (Ro ⊕ Fin 2) → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (t : Fin h → Bool) (df : Bool) : Op (CWg Ro h j CW CD Sc nb wr n1 n2 n3) :=
  liftOp Sum.inl (selOpG fun c : Bits (Ro ⊕ (Fin 4 ⊕ Fin 2)) =>
    liftOp (eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _)
      (selectOp fun b => brImpl (selT (Uf (rmS c)) t) ZQ (σOf (c ∘ Sum.inr ∘ Sum.inl))
        (xor (c (.inr (.inr 0))) df) (c (.inr (.inr 1))) b))

end Readers

/-- The register of the lifts is the child wires. -/
lemma reg_eq_qL :
    ((Sum.inl : PPg Ro h j CW CD → CWg Ro h j CW CD Sc nb wr n1 n2 n3) ∘
      ((Sum.inr : WN h j CW ⊕ DQ h j CD → PPg Ro h j CW CD) ∘
        (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _) ∘
          ((Sum.inr : Unit ⊕ XQ h j CW CD → _) ∘ chY)))) =
      qL Ro h j CW CD Sc nb wr n1 n2 n3 := by
  funext v
  rcases v with w | d <;> rfl

/-- **The logical middle in normal form.** -/
theorem midT_nf (Uf : Bits (Ro ⊕ Fin 2) → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (t : Fin h → Bool) (df : Bool) :
    midT Ro h j CW CD Sc nb wr n1 n2 n3 Uf t df =
      mono (πT Ro h j CW CD Sc nb wr n1 n2 n3 t) (θT Ro h j CW CD Sc nb wr n1 n2 n3 df t) *
        blk (qL Ro h j CW CD Sc nb wr n1 n2 n3) (AT Ro h j CW CD Sc nb wr n1 n2 n3 Uf t) := by
  unfold midT
  simp only [selectOp_eq_selOpG, selOpG_eq_blk, brS_nf', lvl1, lvl2]
  have hinj1 : Function.Injective (Sum.inr ∘ chY :
      CW ⊕ CD → Fin 2 ⊕ (Unit ⊕ XQ h j CW CD)) :=
    Sum.inr_injective.comp chY_injective
  have hinj2 : Function.Injective (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _) ∘
      (Sum.inr ∘ chY)) := eP.injective.comp hinj1
  have hE : ∀ (z1 : Bits (WN h j CW ⊕ DQ h j CD)) (v : Bits (CW ⊕ CD)),
      Function.extend (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _) ∘
        (Sum.inr ∘ chY)) v z1 ∘ eP ∘ Sum.inl = z1 ∘ eP ∘ Sum.inl ∧
      Function.extend (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _) ∘
        (Sum.inr ∘ chY)) v z1 ∘ eP ∘ Sum.inr = Function.extend chY v (z1 ∘ eP ∘ Sum.inr) := by
    intro z1 v
    have e1 := extend_comp_comp eP.injective hinj1 v z1
    have e2 := extend_comp_comp Sum.inr_injective chY_injective v (z1 ∘ eP)
    constructor
    · rw [← Function.comp_assoc, e1, extend_comp_eq Sum.inr_injective chY_injective,
        extend_inr_comp_inl]
      rfl
    · rw [← Function.comp_assoc, e1, e2]
      rfl
  have hπf : ∀ z : Bits (PPg Ro h j CW CD),
      OffQ (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _) ∘ (Sum.inr ∘ chY))
        (fun z1 => condX (fEn (σOf ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl))
            ((z ∘ Sum.inl) (Sum.inr (Sum.inr 1))) (z1 ∘ eP ∘ Sum.inl))
          (eP (Sum.inr (Sum.inl ())))
          (condX (qEn (σOf ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl))
              ((z ∘ Sum.inl) (Sum.inr (Sum.inr 1))) (z1 ∘ eP ∘ Sum.inl) &&
            colY t (z1 ∘ eP ∘ Sum.inr)) (eP (Sum.inr (Sum.inr gW))) z1)) := by
    intro z
    refine offQ_condX2 ?_ ?_ ?_ ?_
    · rintro ⟨a, ha⟩
      have := eP.injective ha
      cases this
    · rintro ⟨a, ha⟩
      have := Sum.inr_injective (eP.injective ha)
      exact not_chY_gW ⟨a, this⟩
    · intro z1 v
      show fEn _ _ _ = fEn _ _ _
      rw [(hE z1 v).1]
    · intro z1 v
      show (qEn _ _ _ && colY t _) = (qEn _ _ _ && colY t _)
      rw [(hE z1 v).1, (hE z1 v).2, readsOff_colY]
  have hθf : ∀ z : Bits (PPg Ro h j CW CD),
      ReadsOff (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _) ∘ (Sum.inr ∘ chY))
        (fun z1 => θB t (σOf ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl))
          (xor ((z ∘ Sum.inl) (Sum.inr (Sum.inr 0))) df) ((z ∘ Sum.inl) (Sum.inr (Sum.inr 1)))
          (z1 ∘ eP ∘ Sum.inl) (z1 ∘ eP ∘ Sum.inr)) := by
    intro z z1 v
    show θB t _ _ _ _ _ = θB t _ _ _ _ _
    rw [(hE z1 v).1, (hE z1 v).2, readsOff_θB]
  have hπr : ReadsOff (Sum.inr : WN h j CW ⊕ DQ h j CD → PPg Ro h j CW CD)
      (fun z (z1 : Bits (WN h j CW ⊕ DQ h j CD)) =>
        condX (fEn (σOf ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl))
            ((z ∘ Sum.inl) (Sum.inr (Sum.inr 1))) (z1 ∘ eP ∘ Sum.inl))
          (eP (Sum.inr (Sum.inl ())))
          (condX (qEn (σOf ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl))
              ((z ∘ Sum.inl) (Sum.inr (Sum.inr 1))) (z1 ∘ eP ∘ Sum.inl) &&
            colY t (z1 ∘ eP ∘ Sum.inr)) (eP (Sum.inr (Sum.inr gW))) z1)) := by
    intro z v
    simp only [extend_inr_comp_inl]
  have hθr : ReadsOff (Sum.inr : WN h j CW ⊕ DQ h j CD → PPg Ro h j CW CD)
      (fun z (z1 : Bits (WN h j CW ⊕ DQ h j CD)) =>
        θB t (σOf ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl))
          (xor ((z ∘ Sum.inl) (Sum.inr (Sum.inr 0))) df) ((z ∘ Sum.inl) (Sum.inr (Sum.inr 1)))
          (z1 ∘ eP ∘ Sum.inl) (z1 ∘ eP ∘ Sum.inr)) := by
    intro z v
    simp only [extend_inr_comp_inl]
  rw [blk_nf Sum.inr_injective hinj2 _ hπf hθf hπr hθr]
  have hinj3 : Function.Injective ((Sum.inr : WN h j CW ⊕ DQ h j CD → PPg Ro h j CW CD) ∘
      (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _) ∘ (Sum.inr ∘ chY))) :=
    Sum.inr_injective.comp hinj2
  rw [liftOp_nf Sum.inl_injective hinj3 _ (offQ_nestP Sum.inr_injective hinj2 hπf hπr)
    (readsOff_nest Sum.inr_injective hinj2 hθf hθr), reg_eq_qL]
  congr 2
  funext z
  rw [nestP]
  rw [nestP_condX2 Sum.inr_injective, extend_condX Sum.inl_injective,
    extend_condX Sum.inl_injective, extend_comp_self Sum.inl_injective]
  rfl

/-! ### The flag ⊕ selected-child part -/

/-- The flag ⊕ selected-child part as a wire map. -/
def gY : Unit ⊕ XQ h j CW CD → CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  fun w => nodC Ro h j CW CD Sc nb wr n1 n2 n3 (eP (.inr w))

lemma gY_injective : Function.Injective (gY (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h)
    (j := j) (Sc := Sc) (n1 := n1) (n2 := n2) (n3 := n3)) := by
  intro a b hab
  simp only [gY, nodC, Sum.inl.injEq, Sum.inr.injEq] at hab
  exact Sum.inr_injective (eP.injective hab)

lemma qL_eq_gY_chY : qL Ro h j CW CD Sc nb wr n1 n2 n3 = gY ∘ chY := by
  funext v; rcases v with w | d <;> rfl

lemma yOf_eq (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) :
    yOf Ro h j CW CD Sc nb wr n1 n2 n3 z = z ∘ gY := rfl

lemma yOf_extend_qL (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) (v : Bits (CW ⊕ CD)) :
    yOf Ro h j CW CD Sc nb wr n1 n2 n3 (Function.extend (qL Ro h j CW CD Sc nb wr n1 n2 n3) v z) =
      Function.extend chY v (yOf Ro h j CW CD Sc nb wr n1 n2 n3 z) := by
  rw [yOf_eq, yOf_eq, qL_eq_gY_chY, extend_comp_comp gY_injective chY_injective]

end CWg

end Level

end Graded
