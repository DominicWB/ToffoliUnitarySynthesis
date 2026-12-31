import GradedSynthesis.Level.IStepC
import GradedSynthesis.Level.WPlan
import GradedSynthesis.Level.AsymRec

/-!
# The recursion for the concrete plans

For the plans of the schedule (`Pub.plan l`) and the seed family (A4) (`walshFam l`), every height
up to the top `k + 1` has calls with the resource bounds `Tn`, `On`, `Wn` of the cost recursion
(`levelOKC_plan`), and the top height gives the root calls of `RtSel.selectWith_of_root`
(`root_plan`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank Colour

variable {l : ℕ} (hl : 4095 ≤ l)

/-- **The invocations have no `T` gates.** -/
theorem invNoT (P : Plan l) (h : ℕ) (hhk : h ≤ kk l) (hh : h ≤ P.top) : InvNoT P hl h hhk hh :=
  fun Lr Lc Li Scc _ _ _ desc cs hcs hT =>
    noT_invC P hl h Lr Lc Li Scc hh desc cs hcs _ _ hT
      (noT_wordI P hl h hhk Lr Lc Li Scc desc 0) (noT_wordI P hl h hhk Lr Lc Li Scc desc 1)

/-- **The leaf level with the bounds of the cost recursion.** -/
theorem levelOKC_zero_rec (P : Plan l) :
    P.LevelOKC (F := walshFam l) hl (Tn P) (On P) (Wn P) 0 := by
  intro Lr Lc Li
  refine ⟨P.LfSc, inferInstance, inferInstance, (card_leafCW_eq_Wn P Lr Lc Li).le, fun desc => ?_⟩
  exact ⟨P.leafC desc, P.noT_leafC desc, P.callRec_leafC hl desc,
    tofCount_leafC_le_Tn P desc, opCount_leafC_le_On P desc⟩

/-- **Every height up to the top, for a plan whose top is the schedule's.** -/
theorem levelOKC_of_top (P : Plan l) (htop : kk l ≤ P.top) :
    ∀ h, h ≤ kk l + 1 → P.LevelOKC (F := walshFam l) hl (Tn P) (On P) (Wn P) h :=
  levelOKC_le P hl (Tn P) (On P) (Wn P) htop
    (fun h hhk => invNoT hl P h hhk (hhk.trans htop))
    (fun h hhk Lr Lc Li Scc _ _ _ desc cs hcs hT hO =>
      ⟨tofCount_invC_le_Tn P hl h Lr Lc Li Scc (hhk.trans htop) hhk desc cs hcs hT,
        opCount_invC_le_On P hl h Lr Lc Li Scc (hhk.trans htop) hhk desc cs hcs hO⟩)
    (fun h _ Lr Lc Li Scc _ _ _ hW => card_CW_succ_le_Wn P h Lr Lc Li Scc hW)
    (levelOKC_zero_rec hl P)

/-- **The concrete plans at every height up to the top.** -/
theorem levelOKC_plan : ∀ h, h ≤ kk l + 1 →
    (Pub.plan l).LevelOKC (F := walshFam l) hl (Tn (Pub.plan l)) (On (Pub.plan l))
      (Wn (Pub.plan l)) h :=
  levelOKC_of_top hl (Pub.plan l) (Pub.plan_top hl).ge

/-- **The root calls of the concrete plans**, in the form of `RtSel.selectWith_of_root`. -/
theorem root_plan (L : ℕ) (xs : Bits (Fin L) → FDesc (walshFam l) (kk l + 1)) :
    ∃ (Sc : Type) (_ : Fintype Sc) (_ : DecidableEq Sc)
      (c : Circ ((Pub.plan l).CW (kk l + 1) (L - L / 2) (L / 2) 0 Sc)) (γ : List ℝ),
      c.NoT ∧ Weights γ 1 ∧
      (Pub.plan l).CallRec hl
        (RtSel.rootDesc (Pub.plan l) (kk l + 1) (L - L / 2) (L / 2) (RtSel.labRt L xs)) c γ ∧
      (c.tofCount : ℝ) ≤ Tn (Pub.plan l) (kk l + 1) (L - L / 2) (L / 2) 0 ∧
      (Fintype.card ((Pub.plan l).CW (kk l + 1) (L - L / 2) (L / 2) 0 Sc) : ℝ) ≤
        Wn (Pub.plan l) (kk l + 1) (L - L / 2) (L / 2) 0 ∧
      ((Fintype.card ((Pub.plan l).CW (kk l + 1) (L - L / 2) (L / 2) 0 Sc) + c.opCount : ℕ) : ℝ) ≤
        ((Wn (Pub.plan l) (kk l + 1) (L - L / 2) (L / 2) 0 +
          On (Pub.plan l) (kk l + 1) (L - L / 2) (L / 2) 0 : ℕ) : ℝ) :=
  root_of_levelOKC (Pub.plan l) hl (Tn (Pub.plan l)) (On (Pub.plan l)) (Wn (Pub.plan l))
    (levelOKC_plan hl (kk l + 1) le_rfl) L xs

end Level

end Graded
