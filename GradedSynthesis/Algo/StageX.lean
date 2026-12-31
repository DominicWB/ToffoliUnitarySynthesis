import GradedSynthesis.Algo.CompileX
import GradedSynthesis.Algo.XRoot

/-!
# The executed stage of the compiler (Section 8, Eq. (249))

The executed stage of the compiler of Theorem 2.2 at the layout `l ≥ 4095` and the common
exponent `E ≥ eB l (kk l + 1)` of the targets: the executed basis search `searchOps`
(`Algo/CompileX.lean`), then attempts consisting of the executed leaf draw `drawXX`, the
descriptions and the explicit data of the actual blocks `postTree`, the actual block `blockX`
(exponent `eB l (kk l + 1)`, aligned to `E + 1`) and the executed root test `rootTestC`; the
next target is the executed residual `2 (A − B)` at the exponent `E`.

* `castD`, `RepX.repI`, `repI_iff`: the numerators on `Fin (dim h)` and on the ranks of the
  index; `RepX.two_smul_of_succ`: numerators at `e + 1` represent twice the matrix at `e`.
* `postX`, `residX`: the executed attempt and residual update.
* **`stageOps hl hE : XStage (searchOps hl E)`**: the executed stage with the invariant
  `Inv E` of the targets; the canonical block of a description is its block at the exponent
  `E + 1` (`canonBE`). Every residual of an accepted stage is again an `Inv E` target, and its
  numerators at `E` are computed exactly from the numerators of the target and of the canonical
  block.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Algo

namespace X

open Exec Sec5 Round Depth Prog

variable {l : ℕ} (hl : 4095 ≤ l) (E : ℕ)

section Casts

lemma castD_castD {a b : ℕ} (hab : b = a) (X : DM a a) :
    castD hab.symm (castD hab X) = X := by
  funext i j
  rfl

/-- Numerators on the ranks of the index give numerators on `Fin (dim h)`. -/
lemma RepX.repI {e h : ℕ} {Y : DM (Rk.card (Ix (shp l) h)) (Rk.card (Ix (shp l) h))}
    {A : Mat (shp l) h} (hY : RepX e Y A) :
    RepI e h (castD (rkcard_Ix (shp l) h).symm Y) A := by
  unfold RepI
  funext i j
  rw [← hY i j]
  rfl

lemma repI_iff {e h : ℕ} {X : DM ((shp l).dim h) ((shp l).dim h)} {A : Mat (shp l) h} :
    RepI e h X A ↔ RepX e (castD (rkcard_Ix (shp l) h) X) A := by
  refine ⟨RepI.repX, fun hY => ?_⟩
  have := hY.repI
  rwa [castD_castD] at this

/-- **Numerators at `e + 1` represent twice the matrix at `e`.** -/
lemma RepX.two_smul_of_succ {ι : Type} [Rk ι] {e : ℕ} {Y : DM (Rk.card ι) (Rk.card ι)}
    {B : Matrix ι ι ℂ} (hY : RepX (e + 1) Y B) : RepX e Y ((2 : ℂ) • B) := by
  have hC := repX_matOf (ι := ι) e Y
  have h1 := hC.exp 1
  have hB : B = ((2 : ℂ) ^ 1)⁻¹ • matOf (ι := ι) e Y := (hY.eq_matOf).trans (h1.eq_matOf).symm
  have hB2 : (2 : ℂ) • B = matOf (ι := ι) e Y := by
    rw [hB, pow_one, smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul]
  rw [hB2]
  exact hC

end Casts

/-- The explicit blocks: numerators on the ranks of the index at the root height. -/
abbrev BXX (l : ℕ) : Type :=
  DM (Rk.card (Ix (shp l) (kk l + 1))) (Rk.card (Ix (shp l) (kk l + 1)))

section Stage

variable {hl E}

/-- **The canonical explicit block of a description**: the numerators of its decoded block at
the exponent `E + 1`. -/
noncomputable def canonBE (x : FDesc (walshFam l) (kk l + 1)) : BXX l :=
  ofMat (E + 1) (decBlock hl x)

/-- **The executed attempt after the leaf draw**: the descriptions and the explicit data of the
actual blocks, the actual block aligned to `E + 1`, and the root test against the target. -/
noncomputable def postX (x : XT (searchOps hl E) (kk l + 1)) (X : TX l (kk l + 1))
    (ω : Om (shp l) (kk l + 1)) : Cnt (Bool × FDesc (walshFam l) (kk l + 1) × BXX l) := do
  let pt ← postTree (kk l + 1) x ω
  let B ← blockX pt.2
  let B' ← alignD (eB l (kk l + 1)) (E + 1) B
  let ok ← rootTestC (Ix (shp l) (kk l + 1)) (E + 1) E B' (castD (rkcard_Ix (shp l) (kk l + 1)) X)
  pure (ok, pt.1, B')

/-- **The executed residual update**: `2 A − 2 B` at the exponent `E`, from the numerators of the
target at `E` and of the block at `E + 1`. -/
def residX (X : TX l (kk l + 1)) (B : BXX l) : Cnt (TX l (kk l + 1)) := do
  let X2 ← shlD 1 (castD (rkcard_Ix (shp l) (kk l + 1)) X)
  let D ← subD X2 B
  pure (castD (rkcard_Ix (shp l) (kk l + 1)).symm D)

lemma postX_desc (x : XT (searchOps hl E) (kk l + 1)) (X : TX l (kk l + 1))
    (A : Mat (shp l) (kk l + 1)) (ω : Om (shp l) (kk l + 1))
    (hx : TreeRep (searchOps hl E) (kk l + 1) x A) :
    (postX x X ω).val.2.1 = genD hl (gS l) (kk l + 1) (forget (searchOps hl E) _ x) A ω := by
  simp only [postX, val_bind, val_pure]
  exact postTree_desc (kk l + 1) x A ω hx

/-- The target's numerators at the root height represent it at `E` on the ranks. -/
lemma rep_root {X : TX l (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : (searchOps hl E).rep (kk l + 1) X A) :
    RepX E (castD (rkcard_Ix (shp l) (kk l + 1)) X) A := by
  have h : RepI (Et l E (kk l + 1)) (kk l + 1) X A := hX
  rw [Et_root] at h
  exact h.repX

variable (hE : eB l (kk l + 1) ≤ E)
include hE

/-- The aligned actual block represents the decoded block of the generated description. -/
lemma alignBlk_rep (x : XT (searchOps hl E) (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (ω : Om (shp l) (kk l + 1)) (hx : TreeRep (searchOps hl E) (kk l + 1) x A)
    (hτ : LeafTau (alS l) (tauS l 0) (kk l + 1) (basesT hl _ (forget (searchOps hl E) _ x)) A) :
    RepX (E + 1) (alignD (eB l (kk l + 1)) (E + 1) (blockX (postTree (kk l + 1) x ω).val.2).val).val
      (decBlock hl (genD hl (gS l) (kk l + 1) (forget (searchOps hl E) _ x) A ω)) :=
  (blockX_rep x A hx hτ ω).align (by omega)

lemma postX_blk (x : XT (searchOps hl E) (kk l + 1)) (X : TX l (kk l + 1))
    (A : Mat (shp l) (kk l + 1)) (ω : Om (shp l) (kk l + 1))
    (hx : TreeRep (searchOps hl E) (kk l + 1) x A)
    (hτ : LeafTau (alS l) (tauS l 0) (kk l + 1) (basesT hl _ (forget (searchOps hl E) _ x)) A) :
    RepX (E + 1) (postX x X ω).val.2.2
      (decBlock hl (genD hl (gS l) (kk l + 1) (forget (searchOps hl E) _ x) A ω)) := by
  have hB := alignBlk_rep hE x A ω hx hτ
  simp only [postX, val_bind, val_pure]
  exact hB

lemma postX_ok (x : XT (searchOps hl E) (kk l + 1)) (X : TX l (kk l + 1))
    (A : Mat (shp l) (kk l + 1)) (ω : Om (shp l) (kk l + 1))
    (hx : TreeRep (searchOps hl E) (kk l + 1) x A) (hX : (searchOps hl E).rep (kk l + 1) X A)
    (hτ : LeafTau (alS l) (tauS l 0) (kk l + 1) (basesT hl _ (forget (searchOps hl E) _ x)) A) :
    (postX x X ω).val.1 = bdec (RootOK hl (walshFam l) (forget (searchOps hl E) _ x) A ω) := by
  have hB := alignBlk_rep hE x A ω hx hτ
  have hA := rep_root hX
  simp only [postX, val_bind, val_pure]
  rw [rootTestC_val hB hA]
  unfold RootOK bdec
  congr 1

lemma postX_canon (x : XT (searchOps hl E) (kk l + 1)) (X : TX l (kk l + 1))
    (A : Mat (shp l) (kk l + 1)) (ω : Om (shp l) (kk l + 1))
    (hx : TreeRep (searchOps hl E) (kk l + 1) x A)
    (hτ : LeafTau (alS l) (tauS l 0) (kk l + 1) (basesT hl _ (forget (searchOps hl E) _ x)) A) :
    (postX x X ω).val.2.2 = canonBE (hl := hl) (E := E) (postX x X ω).val.2.1 := by
  have hB := postX_blk hE x X A ω hx hτ
  rw [postX_desc x X A ω hx]
  obtain ⟨w, hw⟩ := exists_bnd (postX x X ω).val.2.2
  exact hB.eq_ofMat (hB.mgd hw)

omit hE in
/-- **The executed residual represents the next target**: for every description `x` whose
residual is an `Inv E` target, the residual of the target's numerators and of the canonical
block of `x` represents `2 (A − B)` at `E`. -/
lemma residX_rep (X : TX l (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (x : FDesc (walshFam l) (kk l + 1)) (hX : (searchOps hl E).rep (kk l + 1) X A)
    (hQ : Inv E (nextT hl (walshFam l) A x)) :
    (searchOps hl E).rep (kk l + 1) (residX X (canonBE (hl := hl) (E := E) x)).val
      (nextT hl (walshFam l) A x) := by
  have hA := rep_root hX
  set cX := castD (rkcard_Ix (shp l) (kk l + 1)) X with hcX
  set B := decBlock hl x with hBdef
  have hM : MGD E (E + 1) ((2 : ℂ) • (A - B)) := hQ.2
  have hN : RepX E (ofMat E ((2 : ℂ) • (A - B))) ((2 : ℂ) • (A - B)) := repX_ofMat hM
  have h2B := (hA.shl 1).sub hN
  have e1 : (2 : ℂ) ^ 1 • A - (2 : ℂ) • (A - B) = ((2 : ℂ) ^ 1) • B := by
    rw [pow_one, smul_sub]; abel
  rw [e1] at h2B
  have hB1 := h2B.exp 1
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul] at hB1
  obtain ⟨w, hw⟩ := exists_bnd (subD (shlD 1 cX).val (ofMat E ((2 : ℂ) • (A - B)))).val
  have hcan : canonBE (hl := hl) (E := E) x =
      (subD (shlD 1 cX).val (ofMat E ((2 : ℂ) • (A - B)))).val :=
    (hB1.eq_ofMat (hB1.mgd hw)).symm
  have hcB : RepX (E + 1) (canonBE (hl := hl) (E := E) x) B := by rw [hcan]; exact hB1
  have h2 := hcB.two_smul_of_succ
  have hR := (hA.shl 1).sub h2
  have e2 : (2 : ℂ) ^ 1 • A - (2 : ℂ) • B = nextT hl (walshFam l) A x := by
    unfold nextT; rw [pow_one, smul_sub]
  rw [e2] at hR
  show RepI (Et l E (kk l + 1)) (kk l + 1) (residX X (canonBE (hl := hl) (E := E) x)).val
    (nextT hl (walshFam l) A x)
  rw [Et_root]
  simp only [residX, val_bind, val_pure]
  exact hR.repI

/-- **The executed stage of the compiler** at the common exponent `E ≥ eB l (kk l + 1)`. -/
noncomputable def stageOps : XStage (searchOps hl E) where
  top_le := le_rfl
  BX := BXX l
  Q := Inv E
  Q_env := fun _ hA => hA.1
  Q_next := fun tc ac m _ _ hA hx => inv_next hl hE tc ac m hA hx
  drawX := drawXX
  drawX_eq := fun x A hx => drawXX_eq x A hx
  post := postX
  post_ok := fun x X A ω hx hX hτ => postX_ok hE x X A ω hx hX hτ
  post_desc := fun x X A ω hx _ => postX_desc x X A ω hx
  canonB := canonBE (hl := hl) (E := E)
  post_blk := fun x X A ω hx _ hτ => postX_canon hE x X A ω hx hτ
  resid := residX
  resid_rep := fun X A x hX hQ => residX_rep X A x hX hQ

end Stage

end X

end Algo

end Graded
