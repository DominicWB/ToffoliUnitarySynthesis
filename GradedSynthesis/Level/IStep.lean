import GradedSynthesis.Level.IRec
import GradedSynthesis.Level.LfCall

/-!
# The height induction

From calls at height `h` for every selection of programs (`Plan.LevelOK h`), the invocation
circuit `invC` gives calls at height `h + 1` (`levelOK_succ`), for the Walsh family `walshFam l`
and every height below the top of the plan. With the leaf level (`Plan.levelOK_zero`), every
height up to the top holds (`levelOK_le`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank Colour Node Logical TsCirc

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l)

/-- **The circuits of the invocations have no `T` gates** (for every choice of child calls without
`T` gates). -/
def InvNoT (h : ℕ) (hhk : h ≤ kk l) (hh : h ≤ P.top) : Prop :=
  ∀ (Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h))),
    (∀ i, (cs i).NoT) →
      (invC P hl h Lr Lc Li Scc hh desc cs hcs (wordI P hl h hhk Lr Lc Li Scc desc 0)
        (wordI P hl h hhk Lr Lc Li Scc desc 1)).NoT

/-- **The induction step**: calls at height `h` give calls at height `h + 1`. -/
theorem levelOK_succ (h : ℕ) (hhk : h ≤ kk l) (hh : h ≤ P.top) (hN : InvNoT P hl h hhk hh)
    (hK : P.LevelOK (F := walshFam l) hl h) : P.LevelOK (F := walshFam l) hl (h + 1) := by
  intro Lr Lc Li
  obtain ⟨Scc, i1, i2, hScc⟩ := hK Lr Lc (Lch P h Li)
  letI : Rk Scc := Rk.ofEquiv (Fintype.equivFin Scc)
  refine ⟨ScN P h Lr Lc Li Scc, inferInstance, inferInstance, fun desc => ?_⟩
  choose cs hcs using fun i => hScc (childDesc P hl h Lr Lc Li desc i)
  exact ⟨invC P hl h Lr Lc Li Scc hh desc cs (fun i => (hcs i).2)
      (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1),
    hN Lr Lc Li Scc desc cs (fun i => (hcs i).2) (fun i => (hcs i).1),
    callRec_invC P hl h Lr Lc Li Scc hh hhk desc cs (fun i => (hcs i).2)⟩

/-- **Every height up to the top**, given that the invocations have no `T` gates. -/
theorem levelOK_le (htop : kk l ≤ P.top)
    (hN : ∀ h (hhk : h ≤ kk l), InvNoT P hl h hhk (hhk.trans htop)) :
    ∀ h, h ≤ kk l + 1 → P.LevelOK (F := walshFam l) hl h
  | 0, _ => P.levelOK_zero hl
  | h + 1, hle => levelOK_succ P hl h (by omega) (by omega) (hN h (by omega))
      (levelOK_le htop hN h (by omega))

end Level

end Graded
