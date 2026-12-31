import GradedSynthesis.Colour.Target
import GradedSynthesis.Colour.Layout
import GradedSynthesis.GNode.Node4

/-!
# One execution of the colour operation on the colour wires: the logical middle

Between its coin Hadamards and the conjugation by the preparation of `Q_t`, one execution of the
four-scale average in direction `a ⊕ df` (`df` marks the middle execution) with enable `k`, at the
scale of the selector wires, for the child family of the label, is the selection over coins and
controls of the implemented branch operations `brImpl (selT …) ZQ σ m k b`. On the colour wires
it is the normal form `midT_nf`: the flag flip and the grade flip at the colour-`t` cells as the
permutation, the branch phase and the sector sign as the phase, and the selected child operator
on the child wires.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog Node Logical

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C] {n1 n2 n3 : ℕ}

section Readers

variable (bexp m K L h j C n1 n2 n3)

/-- The flag ⊕ selected-child part of a state of the colour wires. -/
def yOf (z : Bits (CWr bexp m K L h j C n1 n2 n3)) : Bits (Unit ⊕ XQ h j (LW m) (Fin bexp)) :=
  fun w => z (nodC bexp m K L h j C n1 n2 n3 (eP (.inr w)))

/-- The label. -/
def labV (z : Bits (CWr bexp m K L h j C n1 n2 n3)) : Bits (Fin L) :=
  fun i => z (labC bexp m K L h j C n1 n2 n3 i)

/-- The selector. -/
def selV (z : Bits (CWr bexp m K L h j C n1 n2 n3)) : Bits (Fin 4) :=
  fun s => z (selC bexp m K L h j C n1 n2 n3 s)

/-- The coins. -/
def coinV (z : Bits (CWr bexp m K L h j C n1 n2 n3)) : Bits (Fin 2) :=
  fun c => z (coinC bexp m K L h j C n1 n2 n3 c)

/-- The scale of the selector. -/
def sclV (z : Bits (CWr bexp m K L h j C n1 n2 n3)) : Fin 4 := σOf (selV bexp m K L h j C n1 n2 n3 z)

/-- The direction of the execution (`df` marks the middle execution). -/
def dirV (df : Bool) (z : Bits (CWr bexp m K L h j C n1 n2 n3)) : Bool :=
  xor (z (mdC bexp m K L h j C n1 n2 n3 0)) df

/-- The enable. -/
def enV (z : Bits (CWr bexp m K L h j C n1 n2 n3)) : Bool := z (mdC bexp m K L h j C n1 n2 n3 1)

/-- The common enable of the call. -/
def qbV (z : Bits (CWr bexp m K L h j C n1 n2 n3)) : Bool :=
  qEn (sclV bexp m K L h j C n1 n2 n3 z) (enV bexp m K L h j C n1 n2 n3 z)
    (coinV bexp m K L h j C n1 n2 n3 z)

/-- The enable of the sector sign. -/
def zbV (z : Bits (CWr bexp m K L h j C n1 n2 n3)) : Bool :=
  zEn (sclV bexp m K L h j C n1 n2 n3 z) (enV bexp m K L h j C n1 n2 n3 z)
    (coinV bexp m K L h j C n1 n2 n3 z)

/-- The enable of the flag flip. -/
def fbV (z : Bits (CWr bexp m K L h j C n1 n2 n3)) : Bool :=
  fEn (sclV bexp m K L h j C n1 n2 n3 z) (enV bexp m K L h j C n1 n2 n3 z)
    (coinV bexp m K L h j C n1 n2 n3 z)

/-- **The permutation of the logical middle**: the grade flip at the enabled colour-`t` cells,
then the flag flip. -/
def πT (t : Fin h → Bool) (z : Bits (CWr bexp m K L h j C n1 n2 n3)) :
    Bits (CWr bexp m K L h j C n1 n2 n3) :=
  condX (fbV bexp m K L h j C n1 n2 n3 z) (flagC bexp m K L h j C n1 n2 n3)
    (condX (qbV bexp m K L h j C n1 n2 n3 z && colY t (yOf bexp m K L h j C n1 n2 n3 z))
      (gC bexp m K L h j C n1 n2 n3) z)

/-- **The phase of the logical middle**: the branch phase and the sector sign, before the call
(adjoint) or after it (forward). -/
noncomputable def θT (df : Bool) (t : Fin h → Bool) (z : Bits (CWr bexp m K L h j C n1 n2 n3)) :
    ℂ :=
  brPh (sclV bexp m K L h j C n1 n2 n3 z) (dirV bexp m K L h j C n1 n2 n3 df z)
      (enV bexp m K L h j C n1 n2 n3 z) (coinV bexp m K L h j C n1 n2 n3 z) *
    (if dirV bexp m K L h j C n1 n2 n3 df z then
      θZ (zbV bexp m K L h j C n1 n2 n3 z) (yOf bexp m K L h j C n1 n2 n3 z)
    else θZ (zbV bexp m K L h j C n1 n2 n3 z)
      (πQ t (qbV bexp m K L h j C n1 n2 n3 z) (yOf bexp m K L h j C n1 n2 n3 z)))

/-- **The child operator of the logical middle.** -/
noncomputable def AT (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (t : Fin h → Bool) (z : Bits (CWr bexp m K L h j C n1 n2 n3)) : Op (LW m ⊕ Fin bexp) :=
  AQ (Uf (labV bexp m K L h j C n1 n2 n3 z)) t (qbV bexp m K L h j C n1 n2 n3 z)
    (yOf bexp m K L h j C n1 n2 n3 z)

/-- The child wires on the colour wires. -/
def qL : LW m ⊕ Fin bexp → CWr bexp m K L h j C n1 n2 n3 :=
  Sum.elim (cwC bexp m K L h j C n1 n2 n3) (cdC bexp m K L h j C n1 n2 n3)

/-- **The logical middle of one execution**, on the colour wires. -/
noncomputable def midT (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (t : Fin h → Bool) (df : Bool) : Op (CWr bexp m K L h j C n1 n2 n3) :=
  liftOp Sum.inl (selOpG fun c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2)) =>
    liftOp (eP : Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp)) ≃ _)
      (selectOp fun b => brImpl (selT (Uf (c ∘ Sum.inl)) t) ZQ (σOf (c ∘ Sum.inr ∘ Sum.inl))
        (xor (c (.inr (.inr 0))) df) (c (.inr (.inr 1))) b))

end Readers

lemma qL_injective : Function.Injective (qL bexp m K L h j C n1 n2 n3) := by
  rintro (a | a) (b | b) hab <;> simp_all [qL, cwC, cdC, nodC]

/-- The register of the lifts is the child wires. -/
lemma reg_eq_qL :
    ((Sum.inl : PP bexp m L h j → CWr bexp m K L h j C n1 n2 n3) ∘
      ((Sum.inr : WN h j (LW m) ⊕ DQ h j (Fin bexp) → PP bexp m L h j) ∘
        (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp)) ≃ _) : _ → _) ∘
          ((Sum.inr : Unit ⊕ XQ h j (LW m) (Fin bexp) → _) ∘ chY)))) =
      qL bexp m K L h j C n1 n2 n3 := by
  funext v
  rcases v with w | d <;> rfl

lemma offQ_condX2 {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    {q : Q → ι} {x₁ x₂ : ι} (h₁ : ¬∃ a, q a = x₁) (h₂ : ¬∃ a, q a = x₂) {f c : Bits ι → Bool}
    (hf : ReadsOff q f) (hc : ReadsOff q c) :
    OffQ q (fun y => condX (f y) x₁ (condX (c y) x₂ y)) := by
  intro z v
  show condX (f _) x₁ (condX (c _) x₂ _) = Function.extend q v (condX (f z) x₁ (condX (c z) x₂ z))
  rw [hf, hc]
  have e2 := offQ_condX (c := fun _ => c z) h₂ (readsOff_const _) z v
  have e1 := offQ_condX (c := fun _ => f z) h₁ (readsOff_const _) (condX (c z) x₂ z) v
  simp only at e1 e2
  rw [e2, e1]

section Levels

variable {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- The phase of a branch with the direction selection. -/
noncomputable def θB (t : Fin h → Bool) (σ : Fin 4) (dm e : Bool) (b : Bits (Fin 2))
    (y : Bits (Unit ⊕ XQ h j CW CD)) : ℂ :=
  brPh σ dm e b * (if dm then θZ (zEn σ e b) y else θZ (zEn σ e b) (πQ t (qEn σ e b) y))

/-- `brS_nf` with the permutation as two conditional flips. -/
lemma brS_nf' (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool)
    (σ : Fin 4) (dm e : Bool) (b : Bits (Fin 2)) :
    brImpl (selT U t) ZQ σ dm e b =
      mono (fun y => condX (fEn σ e b) (Sum.inl ())
          (condX (qEn σ e b && colY t y) (Sum.inr gW) y))
        (θB t σ dm e b) * blk chY (AQ U t (qEn σ e b)) := brS_nf U t σ dm e b

lemma readsOff_θB (t : Fin h → Bool) (σ : Fin 4) (dm e : Bool) (b : Bits (Fin 2)) :
    ReadsOff (chY : CW ⊕ CD → Unit ⊕ XQ h j CW CD) (θB t σ dm e b) := by
  intro z v
  unfold θB
  split_ifs
  · rw [readsOff_θZ]
  · rw [offQ_πQ, readsOff_θZ]

lemma readsOff_colY (t : Fin h → Bool) :
    ReadsOff (chY : CW ⊕ CD → Unit ⊕ XQ h j CW CD) (colY t) := fun z v => colY_extend t z v

lemma offQ_brS (t : Fin h → Bool) (σ : Fin 4) (e : Bool) (b : Bits (Fin 2)) :
    OffQ (chY : CW ⊕ CD → Unit ⊕ XQ h j CW CD)
      (fun y => condX (fEn σ e b) (Sum.inl ()) (condX (qEn σ e b && colY t y) (Sum.inr gW) y)) :=
  offQ_condX2 not_chY_flag not_chY_gW (readsOff_const _)
    (fun z v => by show (qEn σ e b && colY t _) = _; rw [readsOff_colY])

/-- **Level 1**: the selection over the coins. -/
lemma lvl1 (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool) (σ : Fin 4)
    (dm e : Bool) :
    (blk (Sum.inr : Unit ⊕ XQ h j CW CD → Fin 2 ⊕ (Unit ⊕ XQ h j CW CD)) fun z =>
      mono (fun y => condX (fEn σ e (z ∘ Sum.inl)) (Sum.inl ())
          (condX (qEn σ e (z ∘ Sum.inl) && colY t y) (Sum.inr gW) y))
        (θB t σ dm e (z ∘ Sum.inl)) * blk chY (AQ U t (qEn σ e (z ∘ Sum.inl)))) =
      mono (fun z => condX (fEn σ e (z ∘ Sum.inl)) (Sum.inr (Sum.inl ()))
          (condX (qEn σ e (z ∘ Sum.inl) && colY t (z ∘ Sum.inr)) (Sum.inr (Sum.inr gW)) z))
        (fun z => θB t σ dm e (z ∘ Sum.inl) (z ∘ Sum.inr)) *
        blk (Sum.inr ∘ chY) (fun z => AQ U t (qEn σ e (z ∘ Sum.inl)) (z ∘ Sum.inr)) := by
  have hl : ∀ (z : Bits (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD))) v,
      Function.extend Sum.inr v z ∘ Sum.inl = z ∘ Sum.inl := fun z v =>
    funext fun a => Function.extend_apply' _ _ _ (by rintro ⟨b, hb⟩; cases hb)
  rw [blk_nf Sum.inr_injective chY_injective _ (fun z => offQ_brS t σ e _)
    (fun z => readsOff_θB t σ dm e _) (fun z v => by simp only [hl])
    (fun z v => by simp only [hl])]
  congr 2
  funext z
  exact nestP_condX2 Sum.inr_injective _ _ _ _ z

/-- **Level 2**: the relabelling onto the node's wires. -/
lemma lvl2 (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool) (σ : Fin 4)
    (dm e : Bool) :
    liftOp (eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _)
      (mono (fun z => condX (fEn σ e (z ∘ Sum.inl)) (Sum.inr (Sum.inl ()))
          (condX (qEn σ e (z ∘ Sum.inl) && colY t (z ∘ Sum.inr)) (Sum.inr (Sum.inr gW)) z))
        (fun z => θB t σ dm e (z ∘ Sum.inl) (z ∘ Sum.inr)) *
        blk (Sum.inr ∘ chY) (fun z => AQ U t (qEn σ e (z ∘ Sum.inl)) (z ∘ Sum.inr))) =
      mono (fun z => condX (fEn σ e (z ∘ eP ∘ Sum.inl)) (eP (Sum.inr (Sum.inl ())))
          (condX (qEn σ e (z ∘ eP ∘ Sum.inl) && colY t (z ∘ eP ∘ Sum.inr))
            (eP (Sum.inr (Sum.inr gW))) z))
        (fun z => θB t σ dm e (z ∘ eP ∘ Sum.inl) (z ∘ eP ∘ Sum.inr)) *
        blk (eP ∘ (Sum.inr ∘ chY))
          (fun z => AQ U t (qEn σ e (z ∘ eP ∘ Sum.inl)) (z ∘ eP ∘ Sum.inr)) := by
  have hinj : Function.Injective (Sum.inr ∘ chY : CW ⊕ CD → Fin 2 ⊕ (Unit ⊕ XQ h j CW CD)) :=
    Sum.inr_injective.comp chY_injective
  have hext : ∀ (z : Bits (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD))) (v : Bits (CW ⊕ CD)),
      Function.extend (Sum.inr ∘ chY) v z ∘ Sum.inl = z ∘ Sum.inl ∧
        Function.extend (Sum.inr ∘ chY) v z ∘ Sum.inr = Function.extend chY v (z ∘ Sum.inr) := by
    intro z v
    rw [extend_comp_eq Sum.inr_injective chY_injective]
    refine ⟨funext fun a => Function.extend_apply' _ _ _ (by rintro ⟨b, hb⟩; cases hb), ?_⟩
    exact Function.extend_comp Sum.inr_injective _ _
  have hπ : OffQ (Sum.inr ∘ chY : CW ⊕ CD → Fin 2 ⊕ (Unit ⊕ XQ h j CW CD))
      (fun z => condX (fEn σ e (z ∘ Sum.inl)) (Sum.inr (Sum.inl ()))
          (condX (qEn σ e (z ∘ Sum.inl) && colY t (z ∘ Sum.inr)) (Sum.inr (Sum.inr gW)) z)) := by
    refine offQ_condX2 ?_ ?_ ?_ ?_
    · rintro ⟨a, ha⟩; cases ha
    · rintro ⟨a, ha⟩; exact not_chY_gW ⟨a, Sum.inr_injective ha⟩
    · intro z v; show fEn σ e _ = fEn σ e _; rw [(hext z v).1]
    · intro z v
      show (qEn σ e _ && colY t _) = (qEn σ e _ && colY t _)
      rw [(hext z v).1, (hext z v).2, readsOff_colY]
  have hθ : ReadsOff (Sum.inr ∘ chY : CW ⊕ CD → Fin 2 ⊕ (Unit ⊕ XQ h j CW CD))
      (fun z => θB t σ dm e (z ∘ Sum.inl) (z ∘ Sum.inr)) :=
    readsOff_nest (θ := fun z => θB t σ dm e (z ∘ Sum.inl)) Sum.inr_injective chY_injective
      (fun z => readsOff_θB t σ dm e _) (fun z v => by
        have : Function.extend Sum.inr v z ∘ Sum.inl = z ∘ Sum.inl :=
          funext fun a => Function.extend_apply' _ _ _ (by rintro ⟨b, hb⟩; cases hb)
        show θB t σ dm e (Function.extend Sum.inr v z ∘ Sum.inl) = θB t σ dm e (z ∘ Sum.inl)
        rw [this])
  rw [liftOp_nf eP.injective hinj _ hπ hθ]
  congr 2
  funext z
  exact nestP_condX2 eP.injective _ _ _ _ z

end Levels

/-- **The logical middle in normal form.** -/
theorem midT_nf (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (t : Fin h → Bool) (df : Bool) :
    midT bexp m K L h j C n1 n2 n3 Uf t df =
      mono (πT bexp m K L h j C n1 n2 n3 t) (θT bexp m K L h j C n1 n2 n3 df t) *
        blk (qL bexp m K L h j C n1 n2 n3) (AT bexp m K L h j C n1 n2 n3 Uf t) := by
  unfold midT
  simp only [selectOp_eq_selOpG, selOpG_eq_blk, brS_nf', lvl1, lvl2]
  have hinj1 : Function.Injective (Sum.inr ∘ chY :
      LW m ⊕ Fin bexp → Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp))) :=
    Sum.inr_injective.comp chY_injective
  have hinj2 : Function.Injective (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp)) ≃ _) : _ → _) ∘
      (Sum.inr ∘ chY)) := eP.injective.comp hinj1
  have hE : ∀ (z1 : Bits (WN h j (LW m) ⊕ DQ h j (Fin bexp))) (v : Bits (LW m ⊕ Fin bexp)),
      Function.extend (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp)) ≃ _) : _ → _) ∘
        (Sum.inr ∘ chY)) v z1 ∘ eP ∘ Sum.inl = z1 ∘ eP ∘ Sum.inl ∧
      Function.extend (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp)) ≃ _) : _ → _) ∘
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
  have hπf : ∀ z : Bits (PP bexp m L h j),
      OffQ (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp)) ≃ _) : _ → _) ∘ (Sum.inr ∘ chY))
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
  have hθf : ∀ z : Bits (PP bexp m L h j),
      ReadsOff (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp)) ≃ _) : _ → _) ∘ (Sum.inr ∘ chY))
        (fun z1 => θB t (σOf ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl))
          (xor ((z ∘ Sum.inl) (Sum.inr (Sum.inr 0))) df) ((z ∘ Sum.inl) (Sum.inr (Sum.inr 1)))
          (z1 ∘ eP ∘ Sum.inl) (z1 ∘ eP ∘ Sum.inr)) := by
    intro z z1 v
    show θB t _ _ _ _ _ = θB t _ _ _ _ _
    rw [(hE z1 v).1, (hE z1 v).2, readsOff_θB]
  have hπr : ReadsOff (Sum.inr : WN h j (LW m) ⊕ DQ h j (Fin bexp) → PP bexp m L h j)
      (fun z (z1 : Bits (WN h j (LW m) ⊕ DQ h j (Fin bexp))) =>
        condX (fEn (σOf ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl))
            ((z ∘ Sum.inl) (Sum.inr (Sum.inr 1))) (z1 ∘ eP ∘ Sum.inl))
          (eP (Sum.inr (Sum.inl ())))
          (condX (qEn (σOf ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl))
              ((z ∘ Sum.inl) (Sum.inr (Sum.inr 1))) (z1 ∘ eP ∘ Sum.inl) &&
            colY t (z1 ∘ eP ∘ Sum.inr)) (eP (Sum.inr (Sum.inr gW))) z1)) := by
    intro z v
    simp only [extend_inr_comp_inl]
  have hθr : ReadsOff (Sum.inr : WN h j (LW m) ⊕ DQ h j (Fin bexp) → PP bexp m L h j)
      (fun z (z1 : Bits (WN h j (LW m) ⊕ DQ h j (Fin bexp))) =>
        θB t (σOf ((z ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl))
          (xor ((z ∘ Sum.inl) (Sum.inr (Sum.inr 0))) df) ((z ∘ Sum.inl) (Sum.inr (Sum.inr 1)))
          (z1 ∘ eP ∘ Sum.inl) (z1 ∘ eP ∘ Sum.inr)) := by
    intro z v
    simp only [extend_inr_comp_inl]
  rw [blk_nf Sum.inr_injective hinj2 _ hπf hθf hπr hθr]
  have hinj3 : Function.Injective ((Sum.inr : WN h j (LW m) ⊕ DQ h j (Fin bexp) → PP bexp m L h j) ∘
      (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j (LW m) (Fin bexp)) ≃ _) : _ → _) ∘ (Sum.inr ∘ chY))) :=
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
def gY : Unit ⊕ XQ h j (LW m) (Fin bexp) → CWr bexp m K L h j C n1 n2 n3 :=
  fun w => nodC bexp m K L h j C n1 n2 n3 (eP (.inr w))

lemma gY_injective : Function.Injective (gY (bexp := bexp) (m := m) (K := K) (L := L) (h := h)
    (j := j) (C := C) (n1 := n1) (n2 := n2) (n3 := n3)) := by
  intro a b hab
  simp only [gY, nodC, Sum.inl.injEq, Sum.inr.injEq] at hab
  exact Sum.inr_injective (eP.injective hab)

lemma qL_eq_gY_chY : qL bexp m K L h j C n1 n2 n3 = gY ∘ chY := by
  funext v; rcases v with w | d <;> rfl

lemma yOf_eq (z : Bits (CWr bexp m K L h j C n1 n2 n3)) :
    yOf bexp m K L h j C n1 n2 n3 z = z ∘ gY := rfl

lemma yOf_extend_qL (z : Bits (CWr bexp m K L h j C n1 n2 n3)) (v : Bits (LW m ⊕ Fin bexp)) :
    yOf bexp m K L h j C n1 n2 n3 (Function.extend (qL bexp m K L h j C n1 n2 n3) v z) =
      Function.extend chY v (yOf bexp m K L h j C n1 n2 n3 z) := by
  rw [yOf_eq, yOf_eq, qL_eq_gY_chY, extend_comp_comp gY_injective chY_injective]

end Colour

end Graded
