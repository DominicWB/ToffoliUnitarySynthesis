import GradedSynthesis.Lookup.SelLeaf
import GradedSynthesis.Semantics.RecordsLift

/-!
# The selected leaf call placed on a larger wire set

* `SelLeaf.records_sel_map`: the selected leaf call of Section 7.1 placed on any wire set `κ` by an
  injective map `φ`. On every input whose rows satisfy the call's conditions on the placed wires,
  it consumes the two placed pending phase states and applies the placed selected leaf operator,
  with the records of `SelLeaf.records_sel`. The other wires of `κ` are arbitrary and coherent:
  they may carry other pending states, other labels or data.
* `SelLeaf.liftOp_pend`: a placed pending state is the label-selected phase state of the lookup on
  the placed label and resource registers, the form of `Supply.Wires.pendS`.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace SelLeaf

open LeafCall (wd)

variable {bexp m K L ah al : ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}
  {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}

/-- **A placed pending state** is the label-selected phase state of the lookup on the placed
label and resource registers. -/
lemma liftOp_pend {κ : Type*} [Fintype κ] [DecidableEq κ] {φ : SW bexp m K L ah al C → κ}
    (hφ : Function.Injective φ) (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (b : Bool) :
    liftOp φ (pend f b : Op (SW bexp m K L ah al C)) =
      selQ (φ ∘ (W b).lab) (φ ∘ (W b).res) (XorLk.Wires.lkQ f) *
        Circ.listOp (Circ.hReg (φ ∘ (W b).res)) := by
  rw [pend, liftOp_mul hφ, liftOp_selQ hφ, liftOp_hReg hφ]

/-- **The selected leaf call on a larger wire set.** For an injective placement `φ` of the call's
wires, the placed call consumes the placed pending states and applies the placed selected leaf
operator, with the `2^{4w}` records of weight `2^{-2w}`, on every input whose rows satisfy `Good`
and `G` on the placed wires. -/
theorem records_sel_map (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {corr₁ corr₂ : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate (SW bexp m K L ah al C))}
    {G : Bits (SW bexp m K L ah al C) → Prop}
    (hc₁ : CorrValid corr₁ (W false).lab (W false).port (XorLk.Wires.lkQ f) G)
    (hc₂ : CorrValid corr₂ (W true).lab (W true).port (XorLk.Wires.lkQ f) G)
    (hG : ReadsLC G) {κ : Type*} [Fintype κ] [DecidableEq κ] {φ : SW bexp m K L ah al C → κ}
    (hφ : Function.Injective φ) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits κ) Kc ℂ} (hE : ∀ z k, E z k ≠ 0 → Good (z ∘ φ) ∧ G (z ∘ φ)) :
    RecordsAre ((call P corr₁ corr₂).map φ)
      (liftOp φ (pend f false : Op (SW bexp m K L ah al C)) *
        (liftOp φ (pend f true : Op (SW bexp m K L ah al C)) * E))
      (liftOp φ (selOp L ah al C f (fun p => Micro.csemG Lk p) : Op (SW bexp m K L ah al C)) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (wd ah al K + wd ah al K)) := by
  have h := RecordsAre.map_of hφ
    (A := (pend f false : Op (SW bexp m K L ah al C)) * pend f true)
    (B := selOp L ah al C f (fun p => Micro.csemG Lk p)) (P := fun z => Good z ∧ G z)
    (fun E' hE' => (records_sel hP f hc₁ hc₂ hG hE').congr_in (Matrix.mul_assoc _ _ _).symm)
    E hE
  rwa [liftOp_mul hφ, Matrix.mul_assoc] at h

end SelLeaf

end Graded
