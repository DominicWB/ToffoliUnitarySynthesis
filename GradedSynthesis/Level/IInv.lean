import GradedSynthesis.Level.ICore

/-!
# One invocation at height `h + 1`

The circuit of an invocation of a node program at height `h + 1` (Sections 7.3–7.5):
in the mode of its direction and enable (`modeC`), it prepares the indicators of the full child
label (`Ext.gPrep`), runs the packed supply with the conditional reversal of the bundles
(`supI`), the node wrapper (`NodeLay.nodeC`) around the two basis words and the timestamped
product of its time slots (`coreI`), and erases the indicators.

This file fixes the circuit (`invC`, with the two word circuits as parameters) and the basic
facts on the preparation of the indicators.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank Colour Node Logical TsCirc

section Defs

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- The row indicators of the invocation. -/
def iRI (a : Bits (Fin Lr)) : IW P h Lr Lc Li Scc := CallW.ro (RoC.iR a)

/-- **The preparation of the indicators of the full child label**: the internal indicators `e'`
and the combined indicators `g' (a, b) = R a ∧ e' b`. -/
noncomputable def prepI : List (Gate (IW P h Lr Lc Li Scc)) :=
  Ext.gPrep (yiCh P h Lr Lc Li Scc) (iRI P h Lr Lc Li Scc) (eW' P h Lr Lc Li Scc)
    (gW' P h Lr Lc Li Scc)

/-- **The supply stage of the invocation**: the packed supply of its packed phase state with the
corrections of the outer label, then the conditional reversal of the bundles. -/
noncomputable def supI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) : Circ (IW P h Lr Lc Li Scc) :=
  (USup.pSupG (P.sp h).rt (ulay P h Lr Lc Li Scc) (P.wid_pos h) (P.sp h).encG (P.sp h).enc
    (P.sp h).m' (corrI P hl h Lr Lc Li Scc desc)).seq
    (Circ.ofList (RRev.revG (ulay P h Lr Lc Li Scc).W.yW (RRev.revTG (hHn h))
      (waW P h Lr Lc Li Scc)))

/-- **The body of the invocation**: indicators, supply, node wrapper, indicators erased. -/
noncomputable def bodyI (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (w₁ w₂ : Circ (IW P h Lr Lc Li Scc)) : Circ (IW P h Lr Lc Li Scc) :=
  (Circ.ofList (prepI P h Lr Lc Li Scc)).seq ((supI P hl h Lr Lc Li Scc desc).seq
    (((nlI P h Lr Lc Li Scc).nodeC (coreI P hl h Lr Lc Li Scc hh desc cs hcs) w₁ w₂).seq
      (Circ.ofList (prepI P h Lr Lc Li Scc).reverse)))

/-- **The circuit of an invocation at height `h + 1`**: the body in the mode of the direction and
the enable `μ 0 ⊕ μ 1`. -/
noncomputable def invC (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (w₁ w₂ : Circ (IW P h Lr Lc Li Scc)) : Circ (IW P h Lr Lc Li Scc) :=
  modeC CallW.md (enW P h Lr Lc Li Scc) (bodyI P hl h Lr Lc Li Scc hh desc cs hcs w₁ w₂)

end Defs

section Prep

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

lemma yiCh_cases (k : Fin (Lch P h Li)) :
    (∃ a, yiCh P h Lr Lc Li Scc k = CallW.ro (RoC.yi a)) ∨
      (∃ b, yiCh P h Lr Lc Li Scc k = CallW.li b) ∨ yiCh P h Lr Lc Li Scc k = waW P h Lr Lc Li Scc := by
  unfold yiCh
  induction k using Fin.addCases with
  | left k =>
    rw [Fin.addCases_left]
    induction k using Fin.addCases with
    | left a => exact Or.inl ⟨a, by rw [Fin.addCases_left]⟩
    | right b => exact Or.inr (Or.inl ⟨b, by rw [Fin.addCases_right]⟩)
  | right u => exact Or.inr (Or.inr (by rw [Fin.addCases_right]))

/-- The wires of the indicator preparation are distinct. -/
lemma prepOK_I : Ext.PrepOK (yiCh P h Lr Lc Li Scc) (iRI P h Lr Lc Li Scc) (eW' P h Lr Lc Li Scc)
    (gW' P h Lr Lc Li Scc) where
  e_inj := fun a b hab => by simpa [eW', sN, CallW.sc] using hab
  g_inj := fun a b hab => by simpa [gW', sN, CallW.sc] using hab
  yi_e := fun i b => by
    rcases yiCh_cases P h Lr Lc Li Scc i with ⟨a, ha⟩ | ⟨c, hc⟩ | hw
    · rw [ha]; simp [CallW.ro, eW', sN, CallW.sc]
    · rw [hc]; simp [CallW.li, eW', sN, CallW.sc]
    · rw [hw]; simp [waW, CallW.md, eW', sN, CallW.sc]
  R_e := fun a b => by simp [iRI, CallW.ro, eW', sN, CallW.sc]
  R_g := fun a p => by simp [iRI, CallW.ro, gW', sN, CallW.sc]
  e_g := fun b p => by simp [eW', gW', sN, CallW.sc]

lemma prepI_classical : ∀ g ∈ prepI P h Lr Lc Li Scc, Circ.Classical g :=
  Ext.gPrep_classical _ _ _ _

/-- **The preparation changes only the indicators of the full child label.** -/
lemma listFn_prepI_off (z : Bits (IW P h Lr Lc Li Scc)) (v : IW P h Lr Lc Li Scc)
    (he : ∀ b, eW' P h Lr Lc Li Scc b ≠ v) (hg : ∀ p, gW' P h Lr Lc Li Scc p ≠ v) :
    Circ.listFn (prepI P h Lr Lc Li Scc) z v = z v := by
  apply Circ.listFn_apply_of_not_target
  intro g hg' hv
  unfold prepI Ext.gPrep at hg'
  rcases List.mem_append.1 hg' with hd | ht
  · obtain ⟨a, ha⟩ := Circ.decoder_targets _ _ _ g hd v hv
    exact he a ha
  · unfold Ext.gLayer Ext.tofList at ht
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
    simp only [Gate.targets, List.mem_singleton] at hv
    exact hg _ hv.symm

end Prep

end Level

end Graded
