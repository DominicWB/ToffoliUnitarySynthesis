import GradedSynthesis.Phys.CallMain

/-!
# Call providers: one selected child execution per piece execution

A node executes, in every piece execution, one coherently selected child operator
`Σ_z |z⟩⟨z| ⊗ execOp (csem (progs x (alt y))) (adj y) (en y)` (caller label `x`, local label `y`),
consuming the resources of a few events. Internal nodes obtain it from one coded bank call
(`CallProvider.ofCoded`, one event of width `R·qt`). The large leaf combines selected linear-map
modules (Section 7.1) with a fixed interpreter (Section 5.4). The node construction is generic
over a `CallProvider`.
-/

open Matrix
open Graded.Call

namespace Graded

/-- A provider of selected child calls over `M` pooled alternatives with child semantics
`csem : CP → Op (CW ⊕ Lo)`. The resources of one call are the events `Evc` (widths `widthc`) with
coefficients `coeffc progs` depending only on the alternatives' programs. The caller label is
split as `Lz ⊕ Lx` (`Lz` undecoded, read by split loads only). -/
structure CallProvider (CW Lo : Type) [Fintype CW] [DecidableEq CW] [Fintype Lo] [DecidableEq Lo]
    (CP : Type) (csem : CP → Op (CW ⊕ Lo)) (M : ℕ) : Type 1 where
  Evc : Type
  fE : Fintype Evc
  dE : DecidableEq Evc
  widthc : Evc → ℕ
  coeffc : (Fin M → CP) → ∀ e, Matrix (Fin (widthc e)) (Fin (widthc e)) (ZMod 2)
  /-- Non-Clifford cost of one call, in the undecoded caller-label, decoded caller-label and
  local-label sizes. -/
  tcostc : ℕ → ℕ → ℕ → ℝ
  /-- Temporary width of one call besides the resource wires. -/
  wcostc : ℕ → ℕ → ℕ → ℝ
  /-- Description size of one call. -/
  scostc : ℕ → ℕ → ℕ → ℝ
  call : ∀ (Lz Lx Ly : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lx] [DecidableEq Lx]
    [Fintype Ly] [DecidableEq Ly]
    (progs : Bits (Lz ⊕ Lx) → Fin M → CP) (alt : Bits Ly → Fin M) (adj en : Bits Ly → Bool),
    CallCons Lz Lx Ly (CW ⊕ Lo) Evc widthc (fun x => coeffc (progs x))
      (fun z : Bits (Lz ⊕ (Lx ⊕ Ly)) =>
          execOp (csem (progs (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl))
            (alt (z ∘ Sum.inr ∘ Sum.inr))))
          (adj (z ∘ Sum.inr ∘ Sum.inr)) (en (z ∘ Sum.inr ∘ Sum.inr)))
      (tcostc (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly))
      (wcostc (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly) + ∑ e, (4 * widthc e : ℝ))
      (scostc (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly))

attribute [instance] CallProvider.fE CallProvider.dE

/-- The provider of internal nodes: one coded bank call per execution (`codedCall`). -/
noncomputable def CallProvider.ofCoded (C : LevelImpl) (hT : C.Triple) (S : CodedSpec C hT) :
    CallProvider C.W C.Dw C.Prog C.sem S.M where
  Evc := Unit
  fE := inferInstance
  dE := inferInstance
  widthc _ := S.R * S.qt
  coeffc progs _ := S.Fhat progs
  tcostc lz lx ly := codedTcost C hT S lz lx ly
  wcostc lz lx ly := codedWcost C hT S lz lx ly
  scostc lz lx ly := codedScost C hT S lz lx ly
  call Lz Lx Ly _ _ _ _ _ _ progs alt adj en := by
    obtain ⟨T, fT, dT, lay, c, hc, hcost, hwid, hd⟩ := codedCall C hT S Lz Lx Ly progs alt adj en
    refine ⟨T, fT, dT, lay, c, hc, hcost, hwid.trans (le_add_of_nonneg_right ?_), hd⟩
    exact Finset.sum_nonneg fun _ _ => by positivity

end Graded
