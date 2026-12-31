import GradedSynthesis.Algo.SimX
import GradedSynthesis.Algo.XNodeCost
import GradedSynthesis.Algo.XLeafCode
import GradedSynthesis.Algo.XBlock

/-!
# The executed basis search of the compiler (Section 8, Theorem 2.2)

The explicit operations of the basis search (`Algo.XSearch`) for the seed family of Section 5.1 at
the layout `l` and the root exponent `E`:

* the explicit target at height `h` is the matrix of numerators at the exponent `Et l E h` in the
  order of the ranks (`rkIx`), with, at the leaves, the table of the leaf coordinates' dyadic
  parts used by the leaf rounding (`leafTabC`): `TX`, `repX`, `canonX` (the canonical
  representation, unique: `repX_canon`);
* the node data are the two basis words at the exponent `EW l`;
* `testX`: **the executed node test** (`nodeTestC`, deciding `NodeOK` exactly), the child targets
  (`childrenC`), the two basis words (`nodeWordC`) and, above the leaves, the leaf tables;
* `searchOps`: the `XSearch` structure, with `top = kk l + 1`.

By `Algo.sim_search`, the executed search `searchX (searchOps hl E) m` simulates the basis search
`search` with the charge `tcO`, the count of `testX` at the canonical representation.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

namespace X

open Exec Round Sec5 Depth Prog

variable {l : ℕ} (hl : 4095 ≤ l) (E : ℕ)

/-- **The explicit targets** at height `h`: the numerators at `Et l E h` (ranked), with the leaf
tables at the leaves. -/
abbrev TX (l : ℕ) : ℕ → Type
  | 0 => DM ((shp l).dim 0) ((shp l).dim 0) × (Fin (Rk.card (LQ (shp l))) → ℕ × ℕ)
  | h + 1 => DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))

/-- The explicit data of a node at height `h + 1`: the two basis words at the exponent `EW l`. -/
abbrev NDX (l h : ℕ) : Type :=
  DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1)) × DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))

/-- The numerators of a matrix at height `h` represent it at the exponent `e`. -/
def RepI (e h : ℕ) (X : DM ((shp l).dim h) ((shp l).dim h)) (A : Mat (shp l) h) : Prop :=
  (toC e X).submatrix (rkIx (shp l) h) (rkIx (shp l) h) = A

/-- **The representation of the targets.** -/
def repX : (h : ℕ) → TX l h → Mat (shp l) h → Prop
  | 0, X, A => RepI (Et l E 0) 0 X.1 A ∧ X.2 = (leafTabC (shp l) (Et l E 0) (gridExp l) X.1).val
  | h + 1, X, A => RepI (Et l E (h + 1)) (h + 1) X A

/-- The numerators of a matrix at height `h` at the exponent `e`. -/
noncomputable def ofI (e h : ℕ) (A : Mat (shp l) h) : DM ((shp l).dim h) ((shp l).dim h) :=
  ofM e (A.submatrix (rkIx (shp l) h).symm (rkIx (shp l) h).symm)

/-- **The canonical representation of the targets.** -/
noncomputable def canonX : (h : ℕ) → Mat (shp l) h → TX l h
  | 0, A => (ofI (Et l E 0) 0 A, (leafTabC (shp l) (Et l E 0) (gridExp l) (ofI (Et l E 0) 0 A)).val)
  | h + 1, A => ofI (Et l E (h + 1)) (h + 1) A

lemma ofM_toC {n : ℕ} (e : ℕ) (X : DM n n) : ofM e (toC e X) = X := by
  funext i j
  exact Prod.ext (numRe_toC e X i j) (numIm_toC e X i j)

lemma RepI.eq_ofI {e h : ℕ} {X : DM ((shp l).dim h) ((shp l).dim h)} {A : Mat (shp l) h}
    (hX : RepI e h X A) : X = ofI e h A := by
  unfold ofI
  rw [← hX, Matrix.submatrix_submatrix]
  simp only [Equiv.self_comp_symm, Matrix.submatrix_id_id]
  exact (ofM_toC e X).symm

lemma repX_canon : ∀ (h : ℕ) (X : TX l h) (A : Mat (shp l) h), repX E h X A → X = canonX E h A
  | 0, X, A, ⟨h1, h2⟩ => by
    obtain ⟨X₁, X₂⟩ := X
    have e1 := RepI.eq_ofI h1
    simp only at e1 h2
    subst e1
    rw [h2]
    rfl
  | h + 1, X, A, hX => RepI.eq_ofI hX

/-! ### The executed node test -/

/-- **The executed node test** at height `h + 1`: the decision of `NodeOK`, the two basis words
at `EW l`, the child targets (and their leaf tables above the leaves). -/
noncomputable def testX : (h : ℕ) → TX l (h + 1) → SeedPair (walshFam l) h →
    Cnt (Bool × NDX l h × (Cell (shp l) h → TX l h))
  | 0, X, sd => do
    let ok ← nodeTestC l 0 (Et l E 1) sd X
    let ch ← childrenC l 0 sd X
    let V ← nodeWordC l 0 sd.1
    let W ← nodeWordC l 0 sd.2
    let V' ← shlD (EW l - eWd l 0) V
    let W' ← shlD (EW l - eWd l 0) W
    let tb ← tabC ((shp l).R 0) fun i => tabC ((shp l).R 0) fun j =>
      leafTabC (shp l) (Et l E 0) (gridExp l) (ch (i, j))
    pure (ok, (V', W'), fun c => (ch c, tb c.1 c.2))
  | h + 1, X, sd => do
    let ok ← nodeTestC l (h + 1) (Et l E (h + 2)) sd X
    let ch ← childrenC l (h + 1) sd X
    let V ← nodeWordC l (h + 1) sd.1
    let W ← nodeWordC l (h + 1) sd.2
    let V' ← shlD (EW l - eWd l (h + 1)) V
    let W' ← shlD (EW l - eWd l (h + 1)) W
    pure (ok, (V', W'), ch)

lemma testX_ok : ∀ (h : ℕ) (X : TX l (h + 1)) (A : Mat (shp l) (h + 1))
    (sd : SeedPair (walshFam l) h), h < kk l + 1 → repX E (h + 1) X A →
    (testX E h X sd).val.1 = bdec (NodeOK hl (walshFam l) A sd)
  | 0, X, A, sd, hh, hX => by
    simp only [testX, val_bind, val_pure]
    exact nodeTestC_val hl hh sd hX
  | h + 1, X, A, sd, hh, hX => by
    simp only [testX, val_bind, val_pure]
    exact nodeTestC_val hl hh sd hX

lemma RepI.child {h : ℕ} (hh : h < kk l + 1) (sd : SeedPair (walshFam l) h)
    {X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))} {A : Mat (shp l) (h + 1)}
    (hX : RepI (Et l E (h + 1)) (h + 1) X A) (c : Cell (shp l) h) :
    RepI (Et l E h) h ((childrenC l h sd X).val c) (tgt (alS l) (nodeT hl sd) A c) := by
  unfold RepI
  rw [← Et_succ hh]
  exact toC_childrenC hl hh sd hX c

lemma repI_zero_iff {e : ℕ} {X : DM ((shp l).dim 0) ((shp l).dim 0)} {A : Mat (shp l) 0} :
    RepI e 0 X A ↔ RepX e X A := by
  unfold RepI RepX
  constructor
  · intro h i j
    rw [← h]
    rfl
  · intro h
    funext i j
    exact h i j

lemma testX_child : ∀ (h : ℕ) (X : TX l (h + 1)) (A : Mat (shp l) (h + 1))
    (sd : SeedPair (walshFam l) h), h < kk l + 1 → repX E (h + 1) X A → ∀ c,
    repX E h ((testX E h X sd).val.2.2 c) (tgt (alS l) (nodeT hl sd) A c)
  | 0, X, A, sd, hh, hX, c => by
    have hc := RepI.child hl E hh sd hX c
    refine ⟨?_, ?_⟩
    · simpa [testX, val_bind, val_pure] using hc
    · simp only [testX, val_bind, val_pure, tabC_val]
  | h + 1, X, A, sd, hh, hX, c => by
    simp only [testX, val_bind, val_pure]
    exact RepI.child hl E hh sd hX c

/-- **The explicit operations of the basis search** of the compiler. -/
noncomputable def searchOps : XSearch hl (walshFam l) where
  top := kk l + 1
  T := TX l
  ND := NDX l
  rep := repX E
  canon := canonX E
  rep_canon := repX_canon E
  test := testX E
  test_ok h X A sd hh hX := testX_ok hl E h X A sd hh hX
  test_child h X A sd hh hX := testX_child hl E h X A sd hh hX

/-! ### The executed attempt: leaf draws, descriptions and actual blocks -/

section Attempt

variable {hl E}

/-- The numerators on the ranks of `Ix` (`Rk.card`) of numerators on `Fin (dim h)`. -/
def castD {a b : ℕ} (hab : b = a) (X : DM a a) : DM b b :=
  fun i j => X (Fin.cast hab i) (Fin.cast hab j)

lemma RepI.repX {e h : ℕ} {X : DM ((shp l).dim h) ((shp l).dim h)} {A : Mat (shp l) h}
    (hX : RepI e h X A) : RepX e (castD (rkcard_Ix (shp l) h) X) A := by
  intro i j
  rw [← hX]
  rfl

/-- The leaf tables of an explicit searched tree. -/
def tabOf : (h : ℕ) → XT (searchOps hl E) h → LTab l h
  | 0, x => x.2
  | h + 1, x => fun c => tabOf h (x.2.2 c)

/-- The explicit leaf targets of an explicit searched tree. -/
def tgtOf : (h : ℕ) → XT (searchOps hl E) h → LTgt l h
  | 0, x => x.1
  | h + 1, x => fun c => tgtOf h (x.2.2 c)

lemma tabOf_eq : ∀ (h : ℕ) (x : XT (searchOps hl E) h) (A : Mat (shp l) h),
    TreeRep (searchOps hl E) h x A → tabOf h x = (tabLT (Et l E 0) (gridExp l) h (tgtOf h x)).val
  | 0, x, A, hx => hx.2
  | h + 1, x, A, hx => by
    funext c
    simp only [tabOf, tgtOf, tabLT, tabCellC_val]
    exact tabOf_eq h (x.2.2 c) _ (hx.2 c)

lemma repLT_tgtOf : ∀ (h : ℕ) (x : XT (searchOps hl E) h) (A : Mat (shp l) h),
    TreeRep (searchOps hl E) h x A →
      RepLT (Et l E 0) h (basesT hl h (forget (searchOps hl E) h x)) A (tgtOf h x)
  | 0, _, _, hx => repI_zero_iff.1 hx.1
  | h + 1, x, _, hx => fun c => repLT_tgtOf h (x.2.2 c) _ (hx.2 c)

/-- **The executed leaf draw** of an explicit searched tree. -/
def drawXX (x : XT (searchOps hl E) (kk l + 1)) : Rnd (Om (shp l) (kk l + 1)) :=
  drawOmX (kk l + 1) (tabOf (kk l + 1) x)

theorem drawXX_eq (x : XT (searchOps hl E) (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (hx : TreeRep (searchOps hl E) (kk l + 1) x A) :
    drawXX x = drawOm (gS l) (kk l + 1) (basesT hl _ (forget (searchOps hl E) _ x)) A := by
  unfold drawXX
  rw [tabOf_eq _ x A hx]
  exact drawOmX_tabLT_gS _ _ _ A _ (repLT_tgtOf _ x A hx)

/-- **The descriptions and the explicit data of the actual blocks** below a node: the leaf
strings and the rounded leaf matrices of the leaf draw, the seeds and the basis words. -/
noncomputable def postTree : (h : ℕ) → XT (searchOps hl E) h → Om (shp l) h →
    Cnt (FDesc (walshFam l) h × XTr (shp l) h)
  | 0, x, ω => do
    let nq ← nqC l (Et l E 0) (gridExp l) x.1 ω
    let ls ← leafStrC (bexp l) (KL l) nq
    let bl ← rndC (shp l) (Et l E 0) (gridExp l) x.1 ω
    pure (ls, bl)
  | h + 1, x, ω => do
    let sub ← tabCellC fun c => postTree h (x.2.2 c) (ω c)
    pure ((x.1, fun c => (sub c).1),
      ((castD (rkcard_Ix (shp l) (h + 1)) x.2.1.1, castD (rkcard_Ix (shp l) (h + 1)) x.2.1.2),
        fun c => (sub c).2))

lemma postTree_desc : ∀ (h : ℕ) (x : XT (searchOps hl E) h) (A : Mat (shp l) h)
    (ω : Om (shp l) h), TreeRep (searchOps hl E) h x A →
    (postTree h x ω).val.1 = genD hl (gS l) h (forget (searchOps hl E) h x) A ω
  | 0, x, A, ω, hx => by
    simp only [postTree, val_bind, val_pure]
    exact leafStrC_genD hl (repI_zero_iff.1 hx.1) _ ω
  | h + 1, x, A, ω, hx => by
    simp only [postTree, val_bind, val_pure, tabCellC_val]
    show (x.1, fun c => _) = (x.1, fun c => _)
    congr 1
    funext c
    exact postTree_desc h (x.2.2 c) _ (ω c) (hx.2 c)

/-- The node data of an explicit searched tree are the basis words of its seeds. -/
lemma nd_words {h : ℕ} (hh : h < kk l + 1) (sd : SeedPair (walshFam l) h)
    (X : TX l (h + 1)) :
    RepI (EW l) (h + 1) ((testX E h X sd).val.2.1.1) (nodeT hl sd).V ∧
      RepI (EW l) (h + 1) ((testX E h X sd).val.2.1.2) (nodeT hl sd).W := by
  have hk := eWd_le_EW hl hh
  have hs : ∀ (Y : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))),
      toC (EW l) (shlD (EW l - eWd l h) Y).val = toC (eWd l h) Y := fun Y => by
    have := toC_shlD (eWd l h) (EW l - eWd l h) Y
    rwa [show eWd l h + (EW l - eWd l h) = EW l by omega] at this
  have hV := toC_nodeWordC hl hh sd.1
  have hW := toC_nodeWordC hl hh sd.2
  cases h with
  | zero =>
    simp only [testX, val_bind, val_pure]
    unfold RepI
    rw [hs, hs]
    exact ⟨hV, hW⟩
  | succ h =>
    simp only [testX, val_bind, val_pure]
    unfold RepI
    rw [hs, hs]
    exact ⟨hV, hW⟩

lemma postTree_rep : ∀ (h : ℕ), h ≤ kk l + 1 → ∀ (x : XT (searchOps hl E) h)
    (A : Mat (shp l) h) (ω : Om (shp l) h), TreeRep (searchOps hl E) h x A →
    TrRepL l (gS l) (gridExp l) (fun _ => EW l) (fun _ => EW l) h (postTree h x ω).val.2
      (basesT hl h (forget (searchOps hl E) h x)) A ω
  | 0, _, x, A, ω, hx => by
    simp only [postTree, val_bind, val_pure]
    exact repX_rndC_gS (repI_zero_iff.1 hx.1) ω
  | h + 1, hh, x, A, ω, hx => by
    obtain ⟨hnd, hch⟩ := hx
    have hw := nd_words (hl := hl) (E := E) (by omega) x.1 (canonX E (h + 1) A)
    simp only [postTree, val_bind, val_pure, tabCellC_val]
    refine ⟨?_, ?_, fun c => postTree_rep h (by omega) (x.2.2 c) _ (ω c) (hch c)⟩
    · have : x.2.1 = (testX E h (canonX E (h + 1) A) x.1).val.2.1 := hnd
      rw [this]
      exact hw.1.repX
    · have : x.2.1 = (testX E h (canonX E (h + 1) A) x.1).val.2.1 := hnd
      rw [this]
      exact hw.2.repX

end Attempt

/-! ### The actual block of a generated description -/

section Block

variable {hl E}

/-- **The executed actual block** of the explicit data of a tree (Eq. (105)), at the exponent
`eB l (kk l + 1)`. -/
noncomputable def blockX (T : XTr (shp l) (kk l + 1)) : Cnt (DM (Rk.card (Ix (shp l) (kk l + 1)))
    (Rk.card (Ix (shp l) (kk l + 1)))) :=
  blkC l (gridExp l) (fun _ => EW l) (fun _ => EW l) (kk l + 1) T

/-- **The canonical explicit block of a description**: the numerators of its decoded block at
the exponent `eB l (kk l + 1)`. -/
noncomputable def canonBX (x : FDesc (walshFam l) (kk l + 1)) :
    DM (Rk.card (Ix (shp l) (kk l + 1))) (Rk.card (Ix (shp l) (kk l + 1))) :=
  ofMat (eB l (kk l + 1)) (decBlock hl x)

/-- **The executed block of a searched tree and a leaf draw represents the decoded block of the
generated description**, for a tree passing the leaf envelope. -/
theorem blockX_rep (x : XT (searchOps hl E) (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (hx : TreeRep (searchOps hl E) (kk l + 1) x A)
    (hτ : LeafTau (alS l) (tauS l 0) (kk l + 1) (basesT hl _ (forget (searchOps hl E) _ x)) A)
    (ω : Om (shp l) (kk l + 1)) :
    RepX (eB l (kk l + 1)) (blockX (postTree (kk l + 1) x ω).val.2).val
      (decBlock hl (genD hl (gS l) (kk l + 1) (forget (searchOps hl E) _ x) A ω)) := by
  have hB := repX_blkC_eB hl (kk l + 1) (postTree (kk l + 1) x ω).val.2
    (basesT hl _ (forget (searchOps hl E) _ x)) A ω (colOK_basesT hl _ _)
    (postTree_rep (kk l + 1) le_rfl x A ω hx)
  rw [decBlock_genD hl _ A (LeafTau.mono (tauS_zero_le hl) hτ) ω]
  exact hB

theorem blockX_eq (x : XT (searchOps hl E) (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (hx : TreeRep (searchOps hl E) (kk l + 1) x A)
    (hτ : LeafTau (alS l) (tauS l 0) (kk l + 1) (basesT hl _ (forget (searchOps hl E) _ x)) A)
    (ω : Om (shp l) (kk l + 1)) :
    (blockX (postTree (kk l + 1) x ω).val.2).val =
      canonBX (hl := hl) (genD hl (gS l) (kk l + 1) (forget (searchOps hl E) _ x) A ω) := by
  have h := blockX_rep x A hx hτ ω
  obtain ⟨w, hw⟩ := exists_bnd (blockX (postTree (kk l + 1) x ω).val.2).val
  exact h.eq_ofMat (h.mgd hw)

end Block

end X

end Algo

end Graded
