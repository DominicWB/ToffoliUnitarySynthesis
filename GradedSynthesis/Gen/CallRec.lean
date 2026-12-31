import GradedSynthesis.Level.Explicit
import GradedSynthesis.Gen.PrgLegal

/-!
# The description of the call circuits by recursion on the height (Section 7)

The call circuits `Level.circX` (Level/Explicit.lean) are defined by recursion on the height: the
leaf call at height `0`, and at height `h + 1` the invocation `invC` around the call circuits of
the children `childDesc … i` of every time slot and the two basis words. Their descriptions
(`Gen.Prg` with the consumptions' correction rules `CRule`) follow the same recursion.

Here the recursion is set up once, generically in

* the type `Fam h` of the counted families of programs at height `h` and their meaning
  `Rep d desc` (a family `d` computes the programs `desc`),
* the generator `leafG` of the leaf calls, the generator `invG` of one invocation from the
  generators of its children, and the counted child families `childF`.

**`genCall`** is the recursive description. **`describes_genCall`**: if the leaf generator describes
the leaf calls, the invocation generator describes the invocations whenever its child generators
describe the child calls, and the child families compute the child programs, then
`genCall h … gR d` describes the call circuit `circX P hl htop h hh Lr Lc Li desc` relabelled by
every injective numbering `g` computed on the ranks by `gR`, and all its consumptions satisfy
`FeedOK` (the condition of the legalisation `legalP`).
-/

namespace Graded

namespace Gen

open Exec Level Round Depth Prog Supply Bank Colour

namespace CallRec

/-- The ranking of the scratch of an invocation, from the ranking of its child scratch (the
explicit ranking of sums and products; it makes the ranking of the invocation's wires
`IW P h Lr Lc Li Scc` available to instance search, and it is the ranking `ScX.instRkI` at the
next height). -/
noncomputable instance instRkScN {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Rk Scc] :
    Rk (ScN P h Lr Lc Li Scc) := inferInstance

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (htop : kk l ≤ P.top)

example (h Lr Lc Li : ℕ) : (inferInstance : Rk (IW P h Lr Lc Li (ScX P h Lr Lc (Lch P h Li)))) =
    (inferInstance : Rk (P.CW (h + 1) Lr Lc Li (ScX P (h + 1) Lr Lc Li))) := rfl

/-- **A generator of descriptions of call circuits on numbered wires**: from a counted numbering
of the call's wires on their ranks. -/
abbrev NGen : Type := (ℕ → Cnt ℕ) → Cnt (Prg CRule ℕ)

/-- **`G` describes the circuit `c`** relabelled by every injective numbering computed on the
ranks, with legalisable consumptions. -/
def Describes {ι : Type} [Rk ι] (G : NGen) (c : Circ ι) : Prop :=
  ∀ (g : ι → ℕ), Function.Injective g → ∀ gR : ℕ → Cnt ℕ,
    (∀ w : ι, (gR (Rk.rk w)).val = g w) →
      Prg.circ CRule.sem (G gR).val = c.map g ∧ Prg.FeedOK (G gR).val

variable (Fam : ℕ → Type)
  (Rep : ∀ {h Lr Lc Li : ℕ}, Fam h → P.DescF (F := walshFam l) h Lr Lc Li → Prop)
  (leafG : ℕ → ℕ → ℕ → Fam 0 → NGen)
  (invG : (h Lr Lc Li : ℕ) → Fam (h + 1) → (Fin (2 ^ hcL l h) → NGen) → NGen)
  (childF : (h Lr Lc Li : ℕ) → Fam (h + 1) → Fin (2 ^ hcL l h) → Fam h)

/-- **The recursive description of the call circuits.** -/
def genCall : (h Lr Lc Li : ℕ) → Fam h → NGen
  | 0, Lr, Lc, Li, d => leafG Lr Lc Li d
  | h + 1, Lr, Lc, Li, d =>
    invG h Lr Lc Li d fun i => genCall h Lr Lc (Lch P h Li) (childF h Lr Lc Li d i)

lemma genCall_zero (Lr Lc Li : ℕ) (d : Fam 0) :
    genCall P Fam leafG invG childF 0 Lr Lc Li d = leafG Lr Lc Li d := rfl

lemma genCall_succ (h Lr Lc Li : ℕ) (d : Fam (h + 1)) :
    genCall P Fam leafG invG childF (h + 1) Lr Lc Li d =
      invG h Lr Lc Li d fun i => genCall P Fam leafG invG childF h Lr Lc (Lch P h Li)
        (childF h Lr Lc Li d i) := rfl

/-- **The recursive description describes the call circuits.** -/
theorem describes_genCall
    (hleaf : ∀ (Lr Lc Li : ℕ) (desc : P.DescF (F := walshFam l) 0 Lr Lc Li) (d : Fam 0),
      Rep d desc → Describes (leafG Lr Lc Li d) (P.leafC desc))
    (hchild : ∀ (h Lr Lc Li : ℕ) (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
      (d : Fam (h + 1)) (i : Fin (2 ^ hcL l h)), Rep d desc →
        Rep (childF h Lr Lc Li d i) (childDesc P hl h Lr Lc Li desc i))
    (hinv : ∀ (h : ℕ) (hh : h ≤ kk l) (Lr Lc Li : ℕ)
      (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (d : Fam (h + 1)), Rep d desc →
      ∀ (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) (ScX P h Lr Lc (Lch P h Li))))
        (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i)
          (teleWeights (P.A h)))
        (chG : Fin (2 ^ hcL l h) → NGen), (∀ i, Describes (chG i) (cs i)) →
        Describes (invG h Lr Lc Li d chG)
          (invC P hl h Lr Lc Li (ScX P h Lr Lc (Lch P h Li)) (hh.trans htop) desc cs hcs
            (wordI P hl h hh Lr Lc Li (ScX P h Lr Lc (Lch P h Li)) desc 0)
            (wordI P hl h hh Lr Lc Li (ScX P h Lr Lc (Lch P h Li)) desc 1))) :
    ∀ (h : ℕ) (hh : h ≤ kk l + 1) (Lr Lc Li : ℕ) (desc : P.DescF (F := walshFam l) h Lr Lc Li)
      (d : Fam h), Rep d desc →
      Describes (genCall P Fam leafG invG childF h Lr Lc Li d)
        (circX P hl htop h hh Lr Lc Li desc).1
  | 0, _, Lr, Lc, Li, desc, d, hd => by
    rw [genCall_zero, circX_zero]
    exact hleaf Lr Lc Li desc d hd
  | h + 1, hh, Lr, Lc, Li, desc, d, hd => by
    rw [genCall_succ, circX_succ]
    exact hinv h (Nat.le_of_succ_le_succ hh) Lr Lc Li desc d hd _ _ _ fun i =>
      describes_genCall hleaf hchild hinv h _ Lr Lc (Lch P h Li) _ _
        (hchild h Lr Lc Li desc d i hd)

end CallRec

end Gen

end Graded
