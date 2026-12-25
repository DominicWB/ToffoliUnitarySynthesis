import GradedSynthesis.GNode.Route
import GradedSynthesis.Prog.Node

/-!
# The graded selection core: one direction-selected child call

**Pooled alternatives.** A colour piece of colour `t` calls only the children of the ordered
cells `(p, r)` of colour `t`. There are `D²/s = 2^{h+2j}` of them, indexed by `AltG h j =
(p, intra bits of r)`; `altsG kids t` is the table of their programmes (`altsG_altG`: at a cell
of colour `t` it is the programme of that cell).

**The selection core** (`sCoreG`) acts on the wires `XSG = (k ⊕ (g ⊕ (p ⊕ r))) ⊕ (CW ⊕ CD)`: on
control `k = 1` and label `(g, p, r)` it applies the child of the table at `(p, r)`, forward on
grade one and as its actual adjoint on grade zero; on `k = 0` the identity. It is exactly one
coherently selected child call of a call provider (`sCoreG_cons`): local label `(k, g, p, r)`,
alternative `altG p r`, adjoint flag `¬g`, enable `k`. The grade is part of the label, so it is
unchanged during the call (Section 2: "the grade is preserved during the one selected child
call, which uses it as a direction bit").
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

open Logical Prog

variable {h j : ℕ}

/-! ### Pooled alternatives of one colour -/

/-- The pooled alternatives of one colour: the first register and the intra-group bits of the
second register. -/
abbrev AltG (h j : ℕ) := Bits (FW h j) × Bits (Fin j)

/-- The pooled index of an ordered cell `(p, r)`. -/
def altG (p r : Bits (FW h j)) : AltG h j := (p, r ∘ Sum.inr)

/-- The child table of colour `t`: alternative `(p, u)` is the cell `(p, nbr t p u)`. -/
def altsG {CP : Type*} (kids : Bits (FW h j) → Bits (FW h j) → CP) (t : Fin h → Bool) :
    AltG h j → CP := fun a => kids a.1 (nbr t a.1 a.2)

lemma altsG_altG {CP : Type*} (kids : Bits (FW h j) → Bits (FW h j) → CP) {t : Fin h → Bool}
    {p r : Bits (FW h j)} (hc : colOf p r = t) : altsG kids t (altG p r) = kids p r := by
  unfold altsG altG
  congr 1
  exact ((eq_nbr_iff t p r (r ∘ Sum.inr)).2 ⟨hc, rfl⟩).symm

/-- The number of pooled alternatives of a colour: `2^{h+2j} = D²/s`. -/
lemma card_AltG : Fintype.card (AltG h j) = 2 ^ (h + 2 * j) := by
  simp only [AltG, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_bool,
    Fintype.card_fin]
  rw [← pow_add]; congr 1; ring

/-! ### The selection core -/

/-- Selection wires of the selection core: the control bit and the label (grade, first and
second register). -/
abbrev PSG (h j : ℕ) := Fin 1 ⊕ LQ h j

/-- Wires of the selection core. -/
abbrev XSG (h j : ℕ) (CW CD : Type) := PSG h j ⊕ (CW ⊕ CD)

variable {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- **The selection core.** -/
noncomputable def sCoreG (csem : CP → Op (CW ⊕ CD)) (tab : AltG h j → CP) : Op (XSG h j CW CD) :=
  selOpG fun y : Bits (PSG h j) =>
    execOp (csem (tab (altG (lp (y ∘ Sum.inr)) (lr (y ∘ Sum.inr))))) (!lg (y ∘ Sum.inr))
      (y (Sum.inl 0))

/-- **One child call at a piece**: the selection core over the alternatives `tab x` of the label
value `x`, as a consumer with costs `tC`, `wC`. -/
def CallAt (csem : CP → Op (CW ⊕ CD)) {Mc : ℕ} (eA : AltG h j ≃ Fin Mc)
    {Evc : Type} [Fintype Evc] [DecidableEq Evc] (wc : Evc → ℕ)
    (coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2))
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (tab : Bits Lw → AltG h j → CP) (tC wC sC : ℝ) :
    Type 1 :=
  LCons Lw (XSG h j CW CD) Evc wc (fun x => coeffc (tab x ∘ eA.symm))
    (fun x => sCoreG csem (tab x)) tC wC sC

/-- **The selection core is one call of the provider** (caller label `Lz ⊕ Lw`, local label the
selection wires). -/
@[irreducible] noncomputable def sCoreG_cons (csem : CP → Op (CW ⊕ CD)) {Mc : ℕ} (eA : AltG h j ≃ Fin Mc)
    {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    {tcostc wcostc scostc : ℕ → ℕ → ℕ → ℝ}
    (hcall : CallH CW CD CP csem Mc Evc wc coeffc tcostc wcostc scostc)
    (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]
    (tab : Bits (Lz ⊕ Lw) → AltG h j → CP) :
    CallAt csem eA wc coeffc (Lz ⊕ Lw) tab
      (tcostc (Fintype.card Lz) (Fintype.card Lw) (Fintype.card (PSG h j)))
      (wcostc (Fintype.card Lz) (Fintype.card Lw) (Fintype.card (PSG h j)))
      (scostc (Fintype.card Lz) (Fintype.card Lw) (Fintype.card (PSG h j))) := by
  have hC := hcall Lz Lw (PSG h j) (fun x => tab x ∘ eA.symm)
    (fun y => eA (altG (lp (y ∘ Sum.inr)) (lr (y ∘ Sum.inr))))
    (fun y => !lg (y ∘ Sum.inr)) (fun y => y (Sum.inl 0))
  refine hC.congrM fun x => ?_
  unfold sCoreG
  refine congrArg selOpG (funext fun y => ?_)
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- The disabled selection core is the identity on its slice. -/
lemma execOp_disabled (U : Op (CW ⊕ CD)) (a : Bool) : execOp U a false = 1 := by
  simp [execOp]

/-- On a colour-`t` cell the enabled core is the direction selection `Wsel`. -/
lemma execOp_core_eq_Wsel (kids : Bits (FW h j) → Bits (FW h j) → CP)
    (csem : CP → Op (CW ⊕ CD)) (t : Fin h → Bool) (ℓ : Bits (LQ h j))
    (hc : colOf (lp ℓ) (lr ℓ) = t) :
    execOp (csem (altsG kids t (altG (lp ℓ) (lr ℓ)))) (!lg ℓ) true =
      Wsel (fun p r => csem (kids p r)) t ℓ := by
  rw [altsG_altG kids hc]
  unfold Wsel
  rw [if_pos hc]
  cases lg ℓ <;> simp [execOp]

end Node

end Graded
