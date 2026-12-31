import GradedSynthesis.GNode.Lam4

/-!
# One four-scale colour operation in mode `(a, k)`, as one circuit (Sections 4.4 and 7.2)

`Node.pieceLevelG4`: the scale-`σ` piece of colour `t` in mode `(a, k)`, with the colour and the
adjoint flag read from one label wire and the scale read from the label wires `sel`, is one
circuit for all four scales: three executions of the four-scale average (`Node.lamLevelG4`) in
the chronological directions `(a, ¬a, a)` (`Node.mjG`), the controlled clean reflections before
the second and third (`LFree.ctrlReflG`), and the enabled sign. It makes exactly three selected
calls of the child per colour (events `Fin 3 × Evc`), and every flag operation, phase, sector
sign, control and reflection is charged in its costs, also on branches that are not selected.
Its logical operator is `Σ_k |k⟩⟨k| ⊗ execOp (pieceW4 U t σ) a k` (`Node.execOp_pieceW4`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

open Logical Prog

variable {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- **One four-scale colour operation in mode `(a, k)`**, the colour and the adjoint flag read
from one label wire, the scale from the label wires `sel`. -/
@[irreducible] noncomputable def pieceLevelG4 (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw) (cA : Bool → Fin h → Bool)
    (Ls : Type) [Fintype Ls] [DecidableEq Ls] (sel : Ls → Lw) (σf : Bits Ls → Fin 4)
    (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LCons Lw (XPG h j CW CD) (Fin 3 × Evc) (fun p => wc p.2)
      (fun x p => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm) p.2)
      (fun x => selOpG fun k : Bits (Fin 1) =>
        execOp (pieceW4 (fun p r => csem (kids x p r)) (cA (x wa)) (σf (x ∘ sel))) (x wa) (k 0))
      (3 * (tC + tcLam4 h j Ls + (4 * Fintype.card (WN h j CW) + 11)))
      (3 * (wC + wcLam4 h Ls + (Fintype.card (WN h j CW) + 4)))
      (3 * (sC + scLam4 h j Ls + (4 * Fintype.card (WN h j CW) + 13)) + 1) := by
  set Q' : Bits Lw → Op (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD)) := fun x =>
    avgOp4 (QT (fun p r => csem (kids x p r)) (cA (x wa))) ZQ (σf (x ∘ sel)) with hQ'
  set Rsel : Op (XPG h j CW CD) := selOpG fun k : Bits (Fin 1) =>
    if k 0 then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1 with hRsel
  have hL : ∀ i : Fin 3, LCons Lw (XPG h j CW CD) Evc wc
      (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => liftOp (Sum.map id eP) (selOpG fun k : Bits (Fin 1) =>
        execOp (Q' x) (mjG i (x wa)) (k 0)))
      (tC + tcLam4 h j Ls) (wC + wcLam4 h Ls) (sC + scLam4 h j Ls) := fun i =>
    (lamLevelG4 csem hcs eA Lw wa cA (mjG i) Ls sel σf kids hcall).mapX _ eP_injective'
  have hR := LFree.ctrlReflG (h := h) (j := j) (CW := CW) (CD := CD) (Lw := Lw)
  have hsteps : ∀ i : Fin 3, LCons Lw (XPG h j CW CD) Evc wc
      (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => liftOp (Sum.map id eP) (selOpG fun k : Bits (Fin 1) =>
        execOp (Q' x) (mjG i (x wa)) (k 0)) * (if i = 0 then 1 else Rsel))
      (tC + tcLam4 h j Ls + (4 * Fintype.card (WN h j CW) + 11))
      (wC + wcLam4 h Ls + (Fintype.card (WN h j CW) + 4))
      (sC + scLam4 h j Ls + (4 * Fintype.card (WN h j CW) + 13)) := by
    intro i
    by_cases hi : i = 0
    · refine ((hL i).congrM fun x => ?_).weaken (by linarith) (by linarith) (by linarith)
      rw [if_pos hi, Matrix.mul_one]
    · refine ((LCons.pre hR (hL i)).congrM fun x => ?_).weaken ?_ ?_ ?_
      · rw [if_neg hi]
      · linarith
      · linarith
      · linarith
  have hT := LCons.ofFn 3 (fun _ x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
    _ _ _ _ hsteps
  have hZ := LFree.ofGatesX (Lw := Lw) [Gate.z (kPG (h := h) (j := j) (CW := CW) (CD := CD))]
  have h1 := LCons.post hT hZ
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rw [tprod_succ, tprod_succ, tprod_succ, tprod_zero]
    simp only [Circ.listOp, Matrix.one_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (1 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 0 from by decide,
      if_true, if_false, Matrix.mul_one]
    rw [sign_eqG, hRsel]
    simp only [liftOp_sumMap_selOpG (Equiv.injective (eP (h := h) (j := j) (CW := CW)
        (CD := CD))), selOpG_mul]
    refine congrArg selOpG (funext fun k => ?_)
    rw [show pieceW4 (fun p r => csem (kids x p r)) (cA (x wa)) (σf (x ∘ sel)) =
      liftOp eP (ampWord (Q' x) (avgEmb (Jw (WQ h j CW) (DQ h j CD)))) from rfl,
      execOp_liftOp (Equiv.injective _), piece_prodG]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  · simp only [Fin.sum_univ_three, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Gate.cost]
    push_cast; linarith
  · simp only [Fin.sum_univ_three]
    linarith
  · simp only [Fin.sum_univ_three, List.length_cons, List.length_nil]
    push_cast; linarith

end Node

end Graded
