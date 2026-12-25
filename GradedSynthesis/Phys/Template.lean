import GradedSynthesis.Endpoint
import GradedSynthesis.Programs.Grid
import GradedSynthesis.Semantics.SelTeleport

/-!
# Root resource layouts (Proposition 11.1, Eq. (62); Lemma 11.3)

A *public template* for data dimension `d = 2^k` fixes `H` root coefficient events with widths
`w e`. Event `e` of the programme for the target `V` applies the dense binary module
`D_{F_{V,e}} : |a, b⟩ ↦ (-1)^{aᵀ F b} |a, b⟩`. Its *resource* is the Choi state
`(I ⊗ D_F)|Φ⟩`: Bell pairs between a reference register `R_e` and an output register
`O_e = (a, b)`, with `D_F` applied to `O_e`.

-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

/-- Placement of the root resources inside the temporary wires `T`: event `e` has a reference
register `R e` and an output register `O e`, each of `2 w_e` wires (ports `a = castAdd`,
`b = natAdd`). -/
structure ResLayout (T : Type*) (H : ℕ) (w : Fin H → ℕ) where
  R : ∀ e, Fin (w e + w e) → T
  O : ∀ e, Fin (w e + w e) → T
  inj : Function.Injective fun p : (Σ e, Fin (w e + w e)) ⊕ (Σ e, Fin (w e + w e)) =>
    Sum.elim (fun q => R q.1 q.2) (fun q => O q.1 q.2) p

namespace ResLayout

variable {T : Type*} {H : ℕ} {w : Fin H → ℕ} (lay : ResLayout T H w)

lemma R_injective (e : Fin H) : Function.Injective (lay.R e) := by
  intro i j h
  have := @lay.inj (Sum.inl ⟨e, i⟩) (Sum.inl ⟨e, j⟩) h
  simpa using this

lemma O_injective (e : Fin H) : Function.Injective (lay.O e) := by
  intro i j h
  have := @lay.inj (Sum.inr ⟨e, i⟩) (Sum.inr ⟨e, j⟩) h
  simpa using this

lemma R_ne_O (e e' : Fin H) (i : Fin (w e + w e)) (j : Fin (w e' + w e')) :
    lay.R e i ≠ lay.O e' j := by
  intro h
  have := @lay.inj (Sum.inl ⟨e, i⟩) (Sum.inr ⟨e', j⟩) h
  simp at this

lemma O_ne_O {e e' : Fin H} (hee' : e ≠ e') (i : Fin (w e + w e)) (j : Fin (w e' + w e')) :
    lay.O e i ≠ lay.O e' j := by
  intro h
  have := @lay.inj (Sum.inr ⟨e, i⟩) (Sum.inr ⟨e', j⟩) h
  simp only [Sum.inr.injEq, Sigma.mk.injEq] at this
  exact hee' this.1

lemma R_ne_R {e e' : Fin H} (hee' : e ≠ e') (i : Fin (w e + w e)) (j : Fin (w e' + w e')) :
    lay.R e i ≠ lay.R e' j := by
  intro h
  have := @lay.inj (Sum.inl ⟨e, i⟩) (Sum.inl ⟨e', j⟩) h
  simp only [Sum.inl.injEq, Sigma.mk.injEq] at this
  exact hee' this.1

end ResLayout

variable {P : Type*} [Fintype P] [DecidableEq P] {T : Type*} [Fintype T] [DecidableEq T]
variable {H : ℕ} {w : Fin H → ℕ}

/-- Port `a` of event `e` (wires of `P ⊕ T`). -/
def ResLayout.portA (lay : ResLayout T H w) (e : Fin H) : Fin (w e) → P ⊕ T :=
  fun i => Sum.inr (lay.O e (Fin.castAdd (w e) i))

/-- Port `b` of event `e`. -/
def ResLayout.portB (lay : ResLayout T H w) (e : Fin H) : Fin (w e) → P ⊕ T :=
  fun i => Sum.inr (lay.O e (Fin.natAdd (w e) i))

/-- Bell-pair preparation for all root resources. -/
def ResLayout.bellGates (lay : ResLayout T H w) : List (Gate (P ⊕ T)) :=
  (List.finRange H).flatMap fun e =>
    Circ.hReg (fun i => Sum.inr (lay.R e i)) ++
      Circ.cxReg (fun i => Sum.inr (lay.R e i)) (fun i => Sum.inr (lay.O e i))

/-- The coherently selected root modules, applied to the output halves: the label read from
`lab` selects the coefficient matrices `F x e`. -/
noncomputable def ResLayout.selMod {L : ℕ} (lay : ResLayout T H w) (lab : Fin L → P)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) : Op (P ⊕ T) :=
  mono id fun z => sgn (∑ e, Circ.zbil (F (z ∘ Sum.inl ∘ lab) e) (z ∘ lay.portA e)
    (z ∘ lay.portB e))

/-- The input of a consumption circuit: clean persistent-register input, Bell pairs on all root
resources, and the selected modules applied to their output halves. -/
noncomputable def ResLayout.resEmb {L : ℕ} (lay : ResLayout T H w) (lab : Fin L → P)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    Matrix (Bits (P ⊕ T)) (Bits P) ℂ :=
  lay.selMod lab F * Circ.listOp (lay.bellGates (P := P)) * cleanEmb P T

end Graded
