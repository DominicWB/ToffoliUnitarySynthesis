import GradedSynthesis.Level.NodeWrap
import GradedSynthesis.Semantics.SelTeleport
import GradedSynthesis.Parity.Code

/-!
# A selected call consuming one pending phase state

The interface between consecutive levels of the recursion (Sections 6 and 7.2). A **call**
acts on the wires

`CallW Ro Li CX nb w Sc = (Ro ⊕ Fin Li) ⊕ (Fin 2 ⊕ (CX ⊕ (Fin (w + w) ⊕ Sc)))`:

* a read-only region `Ro` (it contains the outer label of `Lo` bits, at `labO`),
* the inner label `Fin Li` (the cell chosen by the caller),
* two mode wires `μ = (md 0, md 1)`: `(1, 0)` the forward mode, `(0, 1)` the adjoint mode,
  the other two values disabled (`modeOp`, Eq. (41)),
* the persistent wires `CX` on which the called operator acts,
* `nb` resource registers of `2w` qubits, register `b` holding the pending phase state of
  `F b x` for the outer label `x` (`pendOf`, Eq. (158)); `nb = 1` for a call of a node
  (one packed phase) and `nb = 2` for a leaf call (the two lookups),
* clean scratch `Sc`.

On every input whose rows satisfy `Good` on the read-only region, with a clean resource register
and clean scratch, the call consumes the pending phase state and applies, coherently in the
labels and modes, the selected operator `U` in the mode of its mode wires (`modeOp`), with a list
of record weights that does not depend on the labels or the modes (`Call.records`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Level

open Colour

/-- **The wires of a call.** -/
abbrev CallW (Ro : Type) (Li : ℕ) (CX : Type) (nb w : ℕ) (Sc : Type) : Type :=
  (Ro ⊕ Fin Li) ⊕ (Fin 2 ⊕ (CX ⊕ ((Fin nb × Fin (w + w)) ⊕ Sc)))

namespace CallW

variable {Ro : Type} {Li : ℕ} {CX : Type} {nb w : ℕ} {Sc : Type}

/-- The read-only region. -/
def ro (r : Ro) : CallW Ro Li CX nb w Sc := .inl (.inl r)
/-- The inner label. -/
def li (i : Fin Li) : CallW Ro Li CX nb w Sc := .inl (.inr i)
/-- The mode wires. -/
def md (i : Fin 2) : CallW Ro Li CX nb w Sc := .inr (.inl i)
/-- The persistent wires. -/
def per (x : CX) : CallW Ro Li CX nb w Sc := .inr (.inr (.inl x))
/-- The resource registers. -/
def res (b : Fin nb) (i : Fin (w + w)) : CallW Ro Li CX nb w Sc := .inr (.inr (.inr (.inl (b, i))))
/-- The scratch. -/
def sc (s : Sc) : CallW Ro Li CX nb w Sc := .inr (.inr (.inr (.inr s)))

lemma per_injective : Function.Injective (per : CX → CallW Ro Li CX nb w Sc) := by
  intro a b h; simpa [per] using h

lemma res_injective (b : Fin nb) :
    Function.Injective (res b : Fin (w + w) → CallW Ro Li CX nb w Sc) := by
  intro x y h; simpa [res] using h

end CallW

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {Li : ℕ} {CX : Type} [Fintype CX]
  [DecidableEq CX]

/-- **The pending input of a call**: the phase state of `F x` (Eq. (158)) on the resource
register, selected by the outer label `x` read at `labO`. -/
noncomputable def pendOf {ι : Type} [Fintype ι] [DecidableEq ι] {Lo w : ℕ} (labO : Fin Lo → ι)
    (res : Fin (w + w) → ι) (F : Bits (Fin Lo) → Matrix (Fin w) (Fin w) (ZMod 2)) : Op ι :=
  selQ labO res (fun x => Parity.blockQ (F x)) * Circ.listOp (Circ.hReg res)

/-- The pending inputs of all resource registers, register `0` outermost. -/
noncomputable def pendAll {ι : Type} [Fintype ι] [DecidableEq ι] {Lo nb w : ℕ}
    (labO : Fin Lo → ι) (res : Fin nb → Fin (w + w) → ι)
    (F : Fin nb → Bits (Fin Lo) → Matrix (Fin w) (Fin w) (ZMod 2)) : Op ι :=
  ((List.finRange nb).map fun b => pendOf labO (res b) (F b)).prod

/-- The selected operator of a call in the mode of its mode wires, on its persistent wires. -/
noncomputable def callOp {nb w : ℕ} {Sc : Type} [Fintype Sc] [DecidableEq Sc]
    (U : Bits (Ro ⊕ Fin Li) → Op CX) : Op (CallW Ro Li CX nb w Sc) :=
  blk CallW.per fun z => modeOp (U (z ∘ Sum.inl)) (z ∘ CallW.md)

/-- **A selected call consuming one pending phase state.** -/
structure Call (Ro : Type) [Fintype Ro] [DecidableEq Ro] (Li : ℕ) (CX : Type) [Fintype CX]
    [DecidableEq CX] (U : Bits (Ro ⊕ Fin Li) → Op CX) where
  /-- The number of pending phase states. -/
  nb : ℕ
  /-- Their width. -/
  w : ℕ
  /-- The scratch. -/
  Sc : Type
  [fSc : Fintype Sc]
  [dSc : DecidableEq Sc]
  /-- The circuit. -/
  circ : Circ (CallW Ro Li CX nb w Sc)
  /-- The number of outer label bits. -/
  Lo : ℕ
  /-- The outer label in the read-only region. -/
  labO : Fin Lo → Ro
  /-- The matrices of the pending phase states, for each outer label. -/
  F : Fin nb → Bits (Fin Lo) → Matrix (Fin w) (Fin w) (ZMod 2)
  /-- The condition on the read-only region. -/
  Good : Bits Ro → Prop
  /-- The record weights. -/
  γ : List ℝ
  weights : Weights γ 1
  /-- **The records**: from the pending phase state to the selected operator. -/
  records : ∀ {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits (CallW Ro Li CX nb w Sc)) Kc ℂ),
    (∀ z k, E z k ≠ 0 → Good (z ∘ CallW.ro) ∧ (∀ b i, z (CallW.res b i) = false) ∧
      ∀ s, z (CallW.sc s) = false) →
    RecordsAre circ (pendAll (CallW.ro ∘ labO) CallW.res F * E) (callOp U * E) 1 γ

attribute [instance] Call.fSc Call.dSc

end Level

end Graded
