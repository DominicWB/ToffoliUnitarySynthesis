import GradedSynthesis.Gen.CallRecCost
import GradedSynthesis.Gen.PrgLeafFeed
import GradedSynthesis.Gen.InvMain

/-!
# The description of the call circuits of the explicit recursion (Section 7; Theorem 2.2)

The recursion `CallRec.genCall` (Gen/CallRec.lean) instantiated with the generators of the
construction:

* at height `0` the leaf call `PrgLeaf.leafCR 7 …` (Gen/PrgLeaf.lean), from a counted family of
  the leaf strings of the programs;
* at height `h + 1` the invocation `InvG.invR (ISz.of …) …` (Gen/InvMain.lean), from counted rank
  functions of the invocation's wires (`IRk`), counted plan data (`IPl`) and counted description
  data (`IDs`).

The families of programs `Fam h`, their meaning `Rep`, the child families and the counted data
are parameters. **`describes_genCallX`**: under the value hypotheses of the data, the recursive
description describes the call circuit `circX P hl htop h hh Lr Lc Li desc` at every height
`h ≤ kk l + 1` (`CallRec.Describes`: for every injective numbering computed on the ranks, it
expands to the relabelled call circuit, with legalisable consumptions).
-/

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Round Graded.Depth Graded.Prog Graded.Supply Graded.Bank Graded.Colour

namespace CallX

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (htop : kk l ≤ P.top)
  (Fam : ℕ → Type)
  (Rep : ∀ {h Lr Lc Li : ℕ}, Fam h → P.DescF (F := walshFam l) h Lr Lc Li → Prop)
  (leafData : ℕ → ℕ → ℕ → Fam 0 → ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
  (rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk) (plI : ℕ → InvG.IPl)
  (idsI : (h Lr Lc Li : ℕ) → Fam (h + 1) → InvG.IDs)
  (childF : (h Lr Lc Li : ℕ) → Fam (h + 1) → Fin (2 ^ hcL l h) → Fam h)

/-- The leaf generator of the recursion. -/
noncomputable def leafGX (Lr Lc Li : ℕ) (d : Fam 0) : CallRec.NGen := fun wR =>
  PrgLeaf.leafCR 7 (bexp l) (gridExp l) (KL l) Lr Lc Li P.ah P.al (leafData Lr Lc Li d) wR

/-- The invocation generator of the recursion. -/
noncomputable def invGX (h Lr Lc Li : ℕ) (d : Fam (h + 1))
    (chG : Fin (2 ^ hcL l h) → CallRec.NGen) :
    CallRec.NGen :=
  InvG.invR (InvG.ISz.of P h Lr Lc Li (ScX P h Lr Lc (Lch P h Li))) (rkI h Lr Lc Li) (plI h)
    (idsI h Lr Lc Li d) chG

/-- **The description of the call circuits.** -/
noncomputable def genCallX : (h Lr Lc Li : ℕ) → Fam h → CallRec.NGen :=
  CallRec.genCall P Fam (leafGX P Fam leafData) (invGX P Fam rkI plI idsI) childF

/-- **The recursive description describes the call circuits** under the value hypotheses of the
counted data. -/
theorem describes_genCallX
    (hleaf : ∀ (Lr Lc Li : ℕ) (desc : P.DescF (F := walshFam l) 0 Lr Lc Li) (d : Fam 0),
      Rep d desc → ∀ (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li))
        (a : Bits (Fin (P.Lin 0))) (k : Fin (KL l)),
        (leafData Lr Lc Li d (Rk.rk r) (Rk.rk c) (Rk.rk i) (Rk.rk a) k).val = desc r c i a k)
    (hrk : ∀ (h : ℕ) (hh : h ≤ kk l) (Lr Lc Li : ℕ),
      (rkI h Lr Lc Li).OK P hl h hh Lr Lc Li (ScX P h Lr Lc (Lch P h Li)))
    (hpl : ∀ (h : ℕ) (hT : h ≤ P.top), (plI h).OK P h hT)
    (hids : ∀ (h Lr Lc Li : ℕ) (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
      (d : Fam (h + 1)), Rep d desc → (idsI h Lr Lc Li d).OK P hl h Lr Lc Li desc)
    (hchild : ∀ (h Lr Lc Li : ℕ) (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
      (d : Fam (h + 1)) (i : Fin (2 ^ hcL l h)), Rep d desc →
        Rep (childF h Lr Lc Li d i) (childDesc P hl h Lr Lc Li desc i)) :
    ∀ (h : ℕ) (hh : h ≤ kk l + 1) (Lr Lc Li : ℕ) (desc : P.DescF (F := walshFam l) h Lr Lc Li)
      (d : Fam h), Rep d desc →
      CallRec.Describes (genCallX P Fam leafData rkI plI idsI childF h Lr Lc Li d)
        (circX P hl htop h hh Lr Lc Li desc).1 := by
  refine CallRec.describes_genCall P hl htop Fam Rep _ _ childF ?_ hchild ?_
  · intro Lr Lc Li desc d hd
    exact PrgLeaf.describes_leafCR P desc (leafData Lr Lc Li d) (hleaf Lr Lc Li desc d hd)
  · intro h hh Lr Lc Li desc d hd cs hcs chG hch
    exact InvG.invR_describes P hl h hh (hh.trans htop) Lr Lc Li (ScX P h Lr Lc (Lch P h Li))
      desc (hrk h hh Lr Lc Li) (hpl h (hh.trans htop)) (hids h Lr Lc Li desc d hd) cs hcs chG hch

end CallX

end Gen

end Graded
