import GradedSynthesis.Level.INl

/-!
# The child calls of an invocation

Time slot `i` of an invocation at height `h + 1` calls, three times, the programs of the
children of colour `colF i` (forward) or `colF i.rev` (adjoint), selected by the child label: the
invocation's outer label, its inner label and its direction.

* `childDesc desc i`: the selected programs of the child calls of slot `i` (Eq. (221)): at the
  child label `(row, column, (internal, inner, direction))` and the child's inner label read as a
  compact address `(p, r_intra)`, the child at `(p, nbr t p r_intra)` of the node selected by the
  invocation's label, `t` the colour of the slot in the direction of the child label.
* `callUd_childDesc`: the selected operator of these calls is the compact table `tableG` of the
  selected colour (`Level/PShift.lean`), so that the colour circuit of `PShift` applies.
* `mkCallT`: a call of height `h` with these programs, as the abstract call of the colour
  circuit.
* `callF_childDesc`: the consumed matrices of these calls are those the supply prepares for the
  slot (`gslI`), routed by the conditional reversal (`RRev.tabG`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

section ChildDesc

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ)

/-- **The selected programs of the child calls of slot `i`.** -/
noncomputable def childDesc (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (i : Fin (2 ^ hcL l h)) :
    P.DescF (F := F) h Lr Lc (Lch P h Li) :=
  fun a c y v => P.childFam hl h (desc a c (chInt y) (chInn y))
    (if chDir y then colF l h i.rev else colF l h i) v

/-- **The child family of the slots**: at the child read-only value `λ` and the pair `(p, r)`, the
child at the cell `(p, r)` of the node selected by the invocation's label in `λ`. -/
noncomputable def VfI (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (lb : Bits (RoC Lr Lc (Lch P h Li) (P.kr h))) (p r : Bits (FW (hcL l h) (jcL l h))) :
    Op (CXh l h) :=
  decU hl h ((desc (lb ∘ RoC.yr) (lb ∘ RoC.yc) (chInt (lb ∘ RoC.yi)) (chInn (lb ∘ RoC.yi))).2
    (encBL hl h p, encBL hl h r))

lemma VfI_mem (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (lb p r) :
    VfI P hl h Lr Lc Li desc lb p r ∈ Matrix.unitaryGroup (Bits (CXh l h)) ℂ :=
  decU_mem_unitaryGroup hl h _

/-- The direction bit of the child read-only region. -/
abbrev kcI : RoC Lr Lc (Lch P h Li) (P.kr h) := kcD Lr Lc (Li + P.Lin (h + 1)) (P.kr h)

/-- **The selected operator of the child calls is the compact table of the selected colour.** -/
theorem callUd_childDesc (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (i : Fin (2 ^ hcL l h)) :
    P.callUd hl (childDesc P hl h Lr Lc Li desc i) =
      tableG (P.eIn h hh) (colSelG (colF l h i) (colF l h i.rev) (kcI P h Lr Lc Li))
        (VfI P hl h Lr Lc Li desc) := by
  funext x
  simp only [Plan.callUd, childDesc, tableG, VfI, colSelG, kcI, kcD]
  rw [P.childFam_of_le hl h hh]
  rfl

end ChildDesc

section MkCall

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc]

/-- **A call of the slot from a call circuit of height `h`**: the abstract call of the colour
circuit, with the records of `CallRec` read through `callUd_childDesc`. -/
noncomputable def mkCallT (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (i : Fin (2 ^ hcL l h)) (c : Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hc : P.CallRec hl (childDesc P hl h Lr Lc Li desc i) c (teleWeights (P.A h))) :
    Call (RoC Lr Lc (Lch P h Li) (P.kr h)) (P.Lin h) (CXh l h)
      (tableG (P.eIn h hh) (colSelG (colF l h i) (colF l h i.rev) (kcI P h Lr Lc Li))
        (VfI P hl h Lr Lc Li desc)) where
  nb := nbOf h
  w := P.wid h
  Sc := Scc
  circ := c
  Lo := Lr + Lc + Lch P h Li
  labO := RoC.labO
  F := P.callF hl (childDesc P hl h Lr Lc Li desc i)
  Good := RoC.Good
  γ := teleWeights (P.A h)
  weights := teleWeights_weights _
  records := fun E hE => by
    rw [← callUd_childDesc P hl h Lr Lc Li hh desc i]
    exact hc E hE

end MkCall

section ChildF

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ)

lemma slotOf_eq_colG (c : Fin (Hn l h)) : slotOf l h c = RRev.colG (hHn h) c := rfl

lemma bunOf_eq_eltG (c : Fin (Hn l h)) : bunOf l h c = RRev.eltG (hHn h) c := rfl

lemma slotOf_trG (i : Fin (2 ^ hcL l h)) (b : Fin (nbOf h)) :
    slotOf l h (RRev.trG (hHn h) i b) = i := by
  rw [slotOf_eq_colG, RRev.colG_trG]

lemma bunOf_trG (i : Fin (2 ^ hcL l h)) (b : Fin (nbOf h)) :
    bunOf l h (RRev.trG (hHn h) i b) = b := by
  rw [bunOf_eq_eltG, RRev.eltG_trG]

/-- **The consumed matrices of the child calls of slot `i` are the routed matrices of the
supply**: matrix `b` at the child label `y` is the triple matrix of slot `i` (forward) or slot
`i.rev` (adjoint), bundle `b`. -/
theorem callF_childDesc (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (i : Fin (2 ^ hcL l h))
    (b : Fin (nbOf h)) (y : Bits (Fin (Lr + Lc + Lch P h Li))) :
    P.callF hl (childDesc P hl h Lr Lc Li desc i) b y =
      RRev.tabG (RRev.revTG (hHn h)) (gslI P hl h Lr Lc Li desc) (kDir P h Lr Lc Li)
        (RRev.trG (hHn h) i b) y := by
  unfold RRev.tabG
  rw [RRev.revTG_trG]
  have hd : chDir (RoC.intP y) = y (kDir P h Lr Lc Li) := rfl
  unfold Plan.callF gslI childDesc
  rw [slotOf_trG, bunOf_trG, slotOf_trG, bunOf_trG]
  by_cases hy : y (kDir P h Lr Lc Li) = true
  · rw [if_pos hy]
    simp only [hd, hy, if_true]
  · rw [if_neg hy]
    simp only [hd, hy, Bool.false_eq_true, if_false]

end ChildF

end Level

end Graded
