import GradedSynthesis.Gen.CallRec
import GradedSynthesis.Gen.PrgWork

/-!
# The cost of the recursive description of the call circuits (Theorem 2.2)

A generator of descriptions on numbered wires (`CallRec.NGen`) is charged its own operations and
the evaluations of the numbering it is given. `CostLE Z G A n` states that, for every numbering
with values below `2^Z` whose evaluations cost at most `cg` each, the generator costs at most
`A + n · cg`.

* **`costLE_genCall`**: if the leaf generators satisfy `CostLE … (AL …) (nL …)`, the invocation
  generator costs at most its local part `AI` plus `nI` numbering evaluations plus the costs of
  its child generators, each called `3 · 2^{hc}` times in all with a numbering costing at most
  `cr` more than its own (the placements), then the recursive description satisfies
  `CostLE (genCall h …) (Acall h …) (ncall h …)` for the bounds defined by the same recursion as
  the operation counts: `ncall (h + 1) = nI + 3 · 2^{hc} · ncall h`,
  `Acall (h + 1) = AI + 3 · 2^{hc} · (Acall h + ncall h · cr)`.
* `SizeLE Z G S`, **`sizeLE_genCall`**: the same recursion for the sizes of the descriptions
  (`Scall`), for numberings with values below `2^Z`.
* `ShapeOK Z G`, **`shapeOK_genCall`**: the descriptions have no repetition node and all their
  wires below `2^Z` (the conditions of `Prg.work_le_size` and of the cost of the legalisation).
-/

namespace Graded

namespace Gen

open Exec Level Round Depth Prog

namespace CallRec

/-- **The cost bound of a generator**: at most `A + n · cg` for every numbering with values below
`2^Z` whose evaluations cost at most `cg`. -/
def CostLE (Z : ℕ) (G : NGen) (A n : ℕ) : Prop :=
  ∀ (cg : ℕ) (gR : ℕ → Cnt ℕ), (∀ r, (gR r).val < 2 ^ Z) → (∀ r, (gR r).cost ≤ cg) →
    (G gR).cost ≤ A + n * cg

variable {l : ℕ} (P : Plan l)
  (Fam : ℕ → Type)
  (leafG : ℕ → ℕ → ℕ → Fam 0 → NGen)
  (invG : (h Lr Lc Li : ℕ) → Fam (h + 1) → (Fin (2 ^ hcL l h) → NGen) → NGen)
  (childF : (h Lr Lc Li : ℕ) → Fam (h + 1) → Fin (2 ^ hcL l h) → Fam h)

/-- The numbering-evaluation counts of the recursion. -/
def ncall (nL : ℕ → ℕ → ℕ → ℕ) (nI : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, Lr, Lc, Li => nL Lr Lc Li
  | h + 1, Lr, Lc, Li => nI h Lr Lc Li + 3 * 2 ^ hcL l h * ncall nL nI h Lr Lc (Lch P h Li)

/-- The fixed costs of the recursion. -/
def Acall (AL : ℕ → ℕ → ℕ → ℕ) (nL : ℕ → ℕ → ℕ → ℕ) (AI nI : ℕ → ℕ → ℕ → ℕ → ℕ) (cr : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, Lr, Lc, Li => AL Lr Lc Li
  | h + 1, Lr, Lc, Li => AI h Lr Lc Li + 3 * 2 ^ hcL l h *
      (Acall AL nL AI nI cr h Lr Lc (Lch P h Li) + ncall P nL nI h Lr Lc (Lch P h Li) * cr)

/-- **The cost of the recursive description.** -/
theorem costLE_genCall (Z : ℕ) (AL nL : ℕ → ℕ → ℕ → ℕ) (AI nI : ℕ → ℕ → ℕ → ℕ → ℕ) (cr : ℕ)
    (hleaf : ∀ Lr Lc Li d, CostLE Z (leafG Lr Lc Li d) (AL Lr Lc Li) (nL Lr Lc Li))
    (hinv : ∀ h Lr Lc Li d (chG : Fin (2 ^ hcL l h) → NGen) (Ac nc : ℕ),
      (∀ i, CostLE Z (chG i) Ac nc) →
        CostLE Z (invG h Lr Lc Li d chG)
          (AI h Lr Lc Li + 3 * 2 ^ hcL l h * (Ac + nc * cr))
          (nI h Lr Lc Li + 3 * 2 ^ hcL l h * nc)) :
    ∀ h Lr Lc Li (d : Fam h),
      CostLE Z (genCall P Fam leafG invG childF h Lr Lc Li d)
        (Acall P AL nL AI nI cr h Lr Lc Li) (ncall P nL nI h Lr Lc Li)
  | 0, Lr, Lc, Li, d => hleaf Lr Lc Li d
  | h + 1, Lr, Lc, Li, d => by
    rw [genCall_succ]
    exact hinv h Lr Lc Li d _ _ _ fun i =>
      costLE_genCall Z AL nL AI nI cr hleaf hinv h Lr Lc (Lch P h Li) (childF h Lr Lc Li d i)

end CallRec

end Gen

end Graded

namespace Graded

namespace Gen

open Exec Level Round Depth Prog

namespace CallRec

/-! ### Size, repetition-freeness and wire bounds of the recursive description -/

/-- **The size bound of a generator**: for every numbering with values below `2^Z`, the
description has size at most `S`. -/
def SizeLE (Z : ℕ) (G : NGen) (S : ℕ) : Prop :=
  ∀ gR : ℕ → Cnt ℕ, (∀ r, (gR r).val < 2 ^ Z) → Prg.size CRule.sem (G gR).val ≤ S

/-- **The generated descriptions have no repetition and all their wires below `2^Z`** for every
numbering with values below `2^Z`. -/
def ShapeOK (Z : ℕ) (G : NGen) : Prop :=
  ∀ gR : ℕ → Cnt ℕ, (∀ r, (gR r).val < 2 ^ Z) →
    Prg.RepFree (G gR).val ∧ Prg.WireBound (2 ^ Z) (G gR).val

variable {l : ℕ} (P : Plan l)
  (Fam : ℕ → Type)
  (leafG : ℕ → ℕ → ℕ → Fam 0 → NGen)
  (invG : (h Lr Lc Li : ℕ) → Fam (h + 1) → (Fin (2 ^ hcL l h) → NGen) → NGen)
  (childF : (h Lr Lc Li : ℕ) → Fam (h + 1) → Fin (2 ^ hcL l h) → Fam h)

/-- The size bounds of the recursion. -/
def Scall (SL : ℕ → ℕ → ℕ → ℕ) (SI : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, Lr, Lc, Li => SL Lr Lc Li
  | h + 1, Lr, Lc, Li => SI h Lr Lc Li + 3 * 2 ^ hcL l h * Scall SL SI h Lr Lc (Lch P h Li)

/-- **The size of the recursive description.** -/
theorem sizeLE_genCall (Z : ℕ) (SL : ℕ → ℕ → ℕ → ℕ) (SI : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hleaf : ∀ Lr Lc Li d, SizeLE Z (leafG Lr Lc Li d) (SL Lr Lc Li))
    (hinv : ∀ h Lr Lc Li d (chG : Fin (2 ^ hcL l h) → NGen) (Sc : ℕ),
      (∀ i, SizeLE Z (chG i) Sc) →
        SizeLE Z (invG h Lr Lc Li d chG) (SI h Lr Lc Li + 3 * 2 ^ hcL l h * Sc)) :
    ∀ h Lr Lc Li (d : Fam h),
      SizeLE Z (genCall P Fam leafG invG childF h Lr Lc Li d) (Scall P SL SI h Lr Lc Li)
  | 0, Lr, Lc, Li, d => hleaf Lr Lc Li d
  | h + 1, Lr, Lc, Li, d => by
    rw [genCall_succ]
    exact hinv h Lr Lc Li d _ _ fun i =>
      sizeLE_genCall Z SL SI hleaf hinv h Lr Lc (Lch P h Li) (childF h Lr Lc Li d i)

/-- **The shape of the recursive description.** -/
theorem shapeOK_genCall (Z : ℕ)
    (hleaf : ∀ Lr Lc Li d, ShapeOK Z (leafG Lr Lc Li d))
    (hinv : ∀ h Lr Lc Li d (chG : Fin (2 ^ hcL l h) → NGen),
      (∀ i, ShapeOK Z (chG i)) → ShapeOK Z (invG h Lr Lc Li d chG)) :
    ∀ h Lr Lc Li (d : Fam h), ShapeOK Z (genCall P Fam leafG invG childF h Lr Lc Li d)
  | 0, Lr, Lc, Li, d => hleaf Lr Lc Li d
  | h + 1, Lr, Lc, Li, d => by
    rw [genCall_succ]
    exact hinv h Lr Lc Li d _ fun i =>
      shapeOK_genCall Z hleaf hinv h Lr Lc (Lch P h Li) (childF h Lr Lc Li d i)

end CallRec

end Gen

end Graded

namespace Graded

namespace Gen

open Exec Level Round Depth Prog

namespace CallRec

/-! ### Bounds on the ranks of the wires

A generator evaluates its numbering only at the ranks of the wires of its call. The bounds below
quantify over numberings bounded only on the ranks below `D` (the number of wires of the call):
`CostLED Z D G A n`, `SizeLED Z D G S` and `ShapeOKD Z D G`. Their recursions
(`costLED_genCall`, `sizeLED_genCall`, `shapeOKD_genCall`) take the numbers of wires of the calls
as a function `D h Lr Lc Li`. -/

/-- **The cost bound of a generator on the ranks below `D`**: at most `A + n · cg` for every
numbering with values below `2^Z` whose evaluations at the ranks below `D` cost at most `cg`. -/
def CostLED (Z D : ℕ) (G : NGen) (A n : ℕ) : Prop :=
  ∀ (cg : ℕ) (gR : ℕ → Cnt ℕ), (∀ r, r < D → (gR r).val < 2 ^ Z) →
    (∀ r, r < D → (gR r).cost ≤ cg) → (G gR).cost ≤ A + n * cg

/-- **The size bound of a generator on the ranks below `D`.** -/
def SizeLED (Z D : ℕ) (G : NGen) (S : ℕ) : Prop :=
  ∀ gR : ℕ → Cnt ℕ, (∀ r, r < D → (gR r).val < 2 ^ Z) → Prg.size CRule.sem (G gR).val ≤ S

/-- **The shape of the generated descriptions on the ranks below `D`**: no repetition node and
all wires below `2^Z` for every numbering with values below `2^Z` on the ranks below `D`. -/
def ShapeOKD (Z D : ℕ) (G : NGen) : Prop :=
  ∀ gR : ℕ → Cnt ℕ, (∀ r, r < D → (gR r).val < 2 ^ Z) →
    Prg.RepFree (G gR).val ∧ Prg.WireBound (2 ^ Z) (G gR).val

lemma CostLED.mono {Z D : ℕ} {G : NGen} {A n A' n' : ℕ} (h : CostLED Z D G A n) (hA : A ≤ A')
    (hn : n ≤ n') : CostLED Z D G A' n' := fun cg gR hv hc =>
  (h cg gR hv hc).trans (Nat.add_le_add hA (Nat.mul_le_mul_right _ hn))

lemma SizeLED.mono {Z D : ℕ} {G : NGen} {S S' : ℕ} (h : SizeLED Z D G S) (hS : S ≤ S') :
    SizeLED Z D G S' := fun gR hv => (h gR hv).trans hS

variable {l : ℕ} (P : Plan l)
  (Fam : ℕ → Type)
  (leafG : ℕ → ℕ → ℕ → Fam 0 → NGen)
  (invG : (h Lr Lc Li : ℕ) → Fam (h + 1) → (Fin (2 ^ hcL l h) → NGen) → NGen)
  (childF : (h Lr Lc Li : ℕ) → Fam (h + 1) → Fin (2 ^ hcL l h) → Fam h)
  (D : ℕ → ℕ → ℕ → ℕ → ℕ)

/-- **The cost of the recursive description**, on the ranks of the wires of the calls. -/
theorem costLED_genCall (Z : ℕ) (AL nL : ℕ → ℕ → ℕ → ℕ) (AI nI : ℕ → ℕ → ℕ → ℕ → ℕ) (cr : ℕ)
    (hleaf : ∀ Lr Lc Li d, CostLED Z (D 0 Lr Lc Li) (leafG Lr Lc Li d) (AL Lr Lc Li)
      (nL Lr Lc Li))
    (hinv : ∀ h Lr Lc Li d (chG : Fin (2 ^ hcL l h) → NGen) (Ac nc : ℕ),
      (∀ i, CostLED Z (D h Lr Lc (Lch P h Li)) (chG i) Ac nc) →
        CostLED Z (D (h + 1) Lr Lc Li) (invG h Lr Lc Li d chG)
          (AI h Lr Lc Li + 3 * 2 ^ hcL l h * (Ac + nc * cr))
          (nI h Lr Lc Li + 3 * 2 ^ hcL l h * nc)) :
    ∀ h Lr Lc Li (d : Fam h),
      CostLED Z (D h Lr Lc Li) (genCall P Fam leafG invG childF h Lr Lc Li d)
        (Acall P AL nL AI nI cr h Lr Lc Li) (ncall P nL nI h Lr Lc Li)
  | 0, Lr, Lc, Li, d => hleaf Lr Lc Li d
  | h + 1, Lr, Lc, Li, d => by
    rw [genCall_succ]
    exact hinv h Lr Lc Li d _ _ _ fun i =>
      costLED_genCall Z AL nL AI nI cr hleaf hinv h Lr Lc (Lch P h Li) (childF h Lr Lc Li d i)

/-- **The cost of the recursive description under an invariant of the families**: when the
cost bounds of the leaf and invocation generators hold only for families with a property `Good`
(e.g. a bound on the cost of their evaluations) that the child families inherit. -/
theorem costLED_genCall_inv (Z : ℕ) (AL nL : ℕ → ℕ → ℕ → ℕ) (AI nI : ℕ → ℕ → ℕ → ℕ → ℕ)
    (cr : ℕ) (Good : (h Lr Lc Li : ℕ) → Fam h → Prop)
    (hchild : ∀ h Lr Lc Li d i, Good (h + 1) Lr Lc Li d →
      Good h Lr Lc (Lch P h Li) (childF h Lr Lc Li d i))
    (hleaf : ∀ Lr Lc Li d, Good 0 Lr Lc Li d →
      CostLED Z (D 0 Lr Lc Li) (leafG Lr Lc Li d) (AL Lr Lc Li) (nL Lr Lc Li))
    (hinv : ∀ h Lr Lc Li d (chG : Fin (2 ^ hcL l h) → NGen) (Ac nc : ℕ),
      Good (h + 1) Lr Lc Li d → (∀ i, CostLED Z (D h Lr Lc (Lch P h Li)) (chG i) Ac nc) →
        CostLED Z (D (h + 1) Lr Lc Li) (invG h Lr Lc Li d chG)
          (AI h Lr Lc Li + 3 * 2 ^ hcL l h * (Ac + nc * cr))
          (nI h Lr Lc Li + 3 * 2 ^ hcL l h * nc)) :
    ∀ h Lr Lc Li (d : Fam h), Good h Lr Lc Li d →
      CostLED Z (D h Lr Lc Li) (genCall P Fam leafG invG childF h Lr Lc Li d)
        (Acall P AL nL AI nI cr h Lr Lc Li) (ncall P nL nI h Lr Lc Li)
  | 0, Lr, Lc, Li, d, hd => hleaf Lr Lc Li d hd
  | h + 1, Lr, Lc, Li, d, hd => by
    rw [genCall_succ]
    exact hinv h Lr Lc Li d _ _ _ hd fun i =>
      costLED_genCall_inv Z AL nL AI nI cr Good hchild hleaf hinv h Lr Lc (Lch P h Li)
        (childF h Lr Lc Li d i) (hchild h Lr Lc Li d i hd)

/-- **The size of the recursive description**, on the ranks of the wires of the calls. -/
theorem sizeLED_genCall (Z : ℕ) (SL : ℕ → ℕ → ℕ → ℕ) (SI : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hleaf : ∀ Lr Lc Li d, SizeLED Z (D 0 Lr Lc Li) (leafG Lr Lc Li d) (SL Lr Lc Li))
    (hinv : ∀ h Lr Lc Li d (chG : Fin (2 ^ hcL l h) → NGen) (Sc : ℕ),
      (∀ i, SizeLED Z (D h Lr Lc (Lch P h Li)) (chG i) Sc) →
        SizeLED Z (D (h + 1) Lr Lc Li) (invG h Lr Lc Li d chG)
          (SI h Lr Lc Li + 3 * 2 ^ hcL l h * Sc)) :
    ∀ h Lr Lc Li (d : Fam h),
      SizeLED Z (D h Lr Lc Li) (genCall P Fam leafG invG childF h Lr Lc Li d)
        (Scall P SL SI h Lr Lc Li)
  | 0, Lr, Lc, Li, d => hleaf Lr Lc Li d
  | h + 1, Lr, Lc, Li, d => by
    rw [genCall_succ]
    exact hinv h Lr Lc Li d _ _ fun i =>
      sizeLED_genCall Z SL SI hleaf hinv h Lr Lc (Lch P h Li) (childF h Lr Lc Li d i)

/-- **The size of the recursive description under an invariant of the families.** -/
theorem sizeLED_genCall_inv (Z : ℕ) (SL : ℕ → ℕ → ℕ → ℕ) (SI : ℕ → ℕ → ℕ → ℕ → ℕ)
    (Good : (h Lr Lc Li : ℕ) → Fam h → Prop)
    (hchild : ∀ h Lr Lc Li d i, Good (h + 1) Lr Lc Li d →
      Good h Lr Lc (Lch P h Li) (childF h Lr Lc Li d i))
    (hleaf : ∀ Lr Lc Li d, Good 0 Lr Lc Li d →
      SizeLED Z (D 0 Lr Lc Li) (leafG Lr Lc Li d) (SL Lr Lc Li))
    (hinv : ∀ h Lr Lc Li d (chG : Fin (2 ^ hcL l h) → NGen) (Sc : ℕ),
      Good (h + 1) Lr Lc Li d → (∀ i, SizeLED Z (D h Lr Lc (Lch P h Li)) (chG i) Sc) →
        SizeLED Z (D (h + 1) Lr Lc Li) (invG h Lr Lc Li d chG)
          (SI h Lr Lc Li + 3 * 2 ^ hcL l h * Sc)) :
    ∀ h Lr Lc Li (d : Fam h), Good h Lr Lc Li d →
      SizeLED Z (D h Lr Lc Li) (genCall P Fam leafG invG childF h Lr Lc Li d)
        (Scall P SL SI h Lr Lc Li)
  | 0, Lr, Lc, Li, d, hd => hleaf Lr Lc Li d hd
  | h + 1, Lr, Lc, Li, d, hd => by
    rw [genCall_succ]
    exact hinv h Lr Lc Li d _ _ hd fun i =>
      sizeLED_genCall_inv Z SL SI Good hchild hleaf hinv h Lr Lc (Lch P h Li)
        (childF h Lr Lc Li d i) (hchild h Lr Lc Li d i hd)

/-- **The shape of the recursive description under an invariant of the families.** -/
theorem shapeOKD_genCall_inv (Z : ℕ) (Good : (h Lr Lc Li : ℕ) → Fam h → Prop)
    (hchild : ∀ h Lr Lc Li d i, Good (h + 1) Lr Lc Li d →
      Good h Lr Lc (Lch P h Li) (childF h Lr Lc Li d i))
    (hleaf : ∀ Lr Lc Li d, Good 0 Lr Lc Li d → ShapeOKD Z (D 0 Lr Lc Li) (leafG Lr Lc Li d))
    (hinv : ∀ h Lr Lc Li d (chG : Fin (2 ^ hcL l h) → NGen),
      Good (h + 1) Lr Lc Li d → (∀ i, ShapeOKD Z (D h Lr Lc (Lch P h Li)) (chG i)) →
        ShapeOKD Z (D (h + 1) Lr Lc Li) (invG h Lr Lc Li d chG)) :
    ∀ h Lr Lc Li (d : Fam h), Good h Lr Lc Li d →
      ShapeOKD Z (D h Lr Lc Li) (genCall P Fam leafG invG childF h Lr Lc Li d)
  | 0, Lr, Lc, Li, d, hd => hleaf Lr Lc Li d hd
  | h + 1, Lr, Lc, Li, d, hd => by
    rw [genCall_succ]
    exact hinv h Lr Lc Li d _ hd fun i =>
      shapeOKD_genCall_inv Z Good hchild hleaf hinv h Lr Lc (Lch P h Li)
        (childF h Lr Lc Li d i) (hchild h Lr Lc Li d i hd)

/-- **The shape of the recursive description**, on the ranks of the wires of the calls. -/
theorem shapeOKD_genCall (Z : ℕ)
    (hleaf : ∀ Lr Lc Li d, ShapeOKD Z (D 0 Lr Lc Li) (leafG Lr Lc Li d))
    (hinv : ∀ h Lr Lc Li d (chG : Fin (2 ^ hcL l h) → NGen),
      (∀ i, ShapeOKD Z (D h Lr Lc (Lch P h Li)) (chG i)) →
        ShapeOKD Z (D (h + 1) Lr Lc Li) (invG h Lr Lc Li d chG)) :
    ∀ h Lr Lc Li (d : Fam h),
      ShapeOKD Z (D h Lr Lc Li) (genCall P Fam leafG invG childF h Lr Lc Li d)
  | 0, Lr, Lc, Li, d => hleaf Lr Lc Li d
  | h + 1, Lr, Lc, Li, d => by
    rw [genCall_succ]
    exact hinv h Lr Lc Li d _ fun i =>
      shapeOKD_genCall Z hleaf hinv h Lr Lc (Lch P h Li) (childF h Lr Lc Li d i)

end CallRec

end Gen

end Graded
