import GradedSynthesis.Level.Psi
import GradedSynthesis.Round.Seeds

/-!
# The invariant of the recursion

A call at height `h` (a leaf call at `h = 0`, an invocation of a node program above) is a
circuit on the canonical wires `CallW (RoC Lr Lc Li (kr h)) (Lin h) (CXh l h) (nbOf h) (wid h) Sc`:
the read-only region of its outer label (`Level/Ctx.lean`), its inner label (the compact address
of the cell chosen by its caller), its mode wires, the persistent wires of a program at
height `h`, the resource registers of its `nbOf h` phase states of width `wid h`, and scratch.

* `callUd desc`: the selected operator, the decoded unitary `Round.decU` of the program
  `desc row col int v` of the outer label `(row, col, int)` and the inner label `v`;
* `callF desc`: the matrices of the consumed phase states, `Ψ` of the local family of the outer
  label (`Level/Psi.lean`);
* `Plan.A h`: the number of teleported qubit pairs of a call, so that its record weights are
  `teleWeights (A h)`;
* `CallRec`: **the records of a call**: on every input whose rows satisfy the conditions of the
  read-only region with clean resource registers and scratch, the circuit takes the pending phase
  states to the selected operator in the mode of the mode wires.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Level

open Prog Round Depth

/-- The persistent wires of a program at height `h`. -/
abbrev CXh (l h : ℕ) : Type := WW4 (gridExp l) (hcL l) (jcL l) h ⊕ DW (bexp l) (hcL l) (jcL l) h

namespace Plan

variable {l : ℕ} (P : Plan l)

/-- The read width of a call at height `h`: one correction word (mask and scalar bit) of its
phase states. -/
def kr (h : ℕ) : ℕ := P.wid h + P.wid h + 1

/-- The number of teleported qubit pairs of a call at height `h`: two lookups at a leaf; at a
node, the packed phase and the three calls of every time slot. -/
def A : ℕ → ℕ
  | 0 => P.wid 0 + P.wid 0
  | h + 1 => P.wid (h + 1) + 3 * A h * 2 ^ hcL l h

variable {F : SeedFamily l} (hl : 4095 ≤ l)

/-- The selected programs of a call at height `h`. -/
abbrev DescF (h Lr Lc Li : ℕ) : Type :=
  Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin (P.Lin h)) → FDesc F h

/-- **The selected operator of a call**: the decoded program of its outer and inner label. -/
noncomputable def callUd {h Lr Lc Li : ℕ} (desc : P.DescF (F := F) h Lr Lc Li)
    (z : Bits (RoC Lr Lc Li (P.kr h) ⊕ Fin (P.Lin h))) : Op (CXh l h) :=
  decU hl h (desc (z ∘ Sum.inl ∘ RoC.yr) (z ∘ Sum.inl ∘ RoC.yc) (z ∘ Sum.inl ∘ RoC.yi)
    (z ∘ Sum.inr))

/-- **The matrices of the consumed phase states**: `Ψ` of the local family of the outer label. -/
noncomputable def callF {h Lr Lc Li : ℕ} (desc : P.DescF (F := F) h Lr Lc Li) (b : Fin (nbOf h))
    (x : Bits (Fin (Lr + Lc + Li))) : Matrix (Fin (P.wid h)) (Fin (P.wid h)) (ZMod 2) :=
  P.Ψ hl h (desc (RoC.rowP x) (RoC.colP x) (RoC.intP x)) b

/-- The canonical wires of a call at height `h`. -/
abbrev CW (h Lr Lc Li : ℕ) (Sc : Type) : Type :=
  CallW (RoC Lr Lc Li (P.kr h)) (P.Lin h) (CXh l h) (nbOf h) (P.wid h) Sc

/-- **The records of a call at height `h`**: on every input whose rows satisfy the conditions of
the read-only region with clean resource registers and scratch, the circuit takes the pending
phase states of `callF desc` to the selected operator `callUd desc` in the mode of the mode
wires, with the weights `γ`. -/
def CallRec {h Lr Lc Li : ℕ} {Sc : Type} [Fintype Sc] [DecidableEq Sc]
    (desc : P.DescF (F := F) h Lr Lc Li) (c : Circ (P.CW h Lr Lc Li Sc)) (γ : List ℝ) : Prop :=
  ∀ {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits (P.CW h Lr Lc Li Sc)) Kc ℂ),
    (∀ z k, E z k ≠ 0 → RoC.Good (z ∘ CallW.ro) ∧ (∀ b i, z (CallW.res b i) = false) ∧
      ∀ s, z (CallW.sc s) = false) →
    RecordsAre c (pendAll (CallW.ro ∘ RoC.labO) CallW.res (P.callF hl desc) * E)
      (callOp (P.callUd hl desc) * E) 1 γ

/-- **The invariant at height `h`**: for all sizes of the outer label there is a scratch type such
that every selection of programs has a circuit without `T` gates with the records of a call
and the weights `teleWeights (A h)`. -/
def LevelOK (h : ℕ) : Prop :=
  ∀ Lr Lc Li : ℕ, ∃ (Sc : Type) (_ : Fintype Sc) (_ : DecidableEq Sc),
    ∀ desc : P.DescF (F := F) h Lr Lc Li, ∃ c : Circ (P.CW h Lr Lc Li Sc),
      c.NoT ∧ P.CallRec hl desc c (teleWeights (P.A h))

end Plan

end Level

end Graded
