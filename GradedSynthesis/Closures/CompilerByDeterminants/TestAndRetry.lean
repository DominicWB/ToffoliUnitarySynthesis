import GradedSynthesis.Algo.CostXFinal
import GradedSynthesis.Closures.CompilerByDeterminants.DeterminantNorms

/-!
# Test and retry at each subdivision

The classical algorithm of Section 8 with the tests of the proof of Proposition 8.2.  For each
matrix we subdivide, we sample a pair of bases, calculate all the blocks and test them; if one of
the tests fails, we sample again *for this matrix only*.  When all the bases are fixed we round the
leaves, calculate the clean block at the root and test it, and repeat only the rounding if this
test fails.

* `SameTest`, `withTest`, `SamePost`, `withPost`: we may replace the tests in such an algorithm by
  other tests with the same answers; only the charges change.
* `compareCost`: the comparisons of the random integers with the probabilities in the rounding.
* `testD`, `postD`, `searchDet`, `stageDet`: the algorithm with the operator norms tested by
  determinants and interpolation.
* `tcD_le`, `acD_le`: the bit cost of one pair of bases and of one trial of the rounding.
* `stageDet_ecost`: the expected bit cost for one program is polynomial, uniformly in the number of
  repetitions we allow in each loop.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded.Paper.TestAndRetry

open Graded.Algo Graded.Algo.X Graded.Exec Graded.Round Graded.Sec5 Graded.Depth Graded.Prog
open Graded.Paper.DeterminantTest

/-! ### Tests with the same answers -/

section Replace

variable {l : ℕ} {hl : 4095 ≤ l} {F : SeedFamily l}

/-- Another calculation of the tests and the blocks at a subdivision, with the same results. -/
structure SameTest (O : XSearch hl F) where
  /-- The calculation. -/
  test : ∀ h, O.T (h + 1) → SeedPair F h → Cnt (Bool × O.ND h × (Cell (shp l) h → O.T h))
  val_eq : ∀ h X sd, (test h X sd).val = (O.test h X sd).val

/-- The choice of the bases with the new tests. -/
def withTest (O : XSearch hl F) (t : SameTest O) : XSearch hl F where
  top := O.top
  T := O.T
  ND := O.ND
  rep := O.rep
  canon := O.canon
  rep_canon := O.rep_canon
  test := t.test
  test_ok h X A sd hh hX := by rw [t.val_eq]; exact O.test_ok h X A sd hh hX
  test_child h X A sd hh hX c := by rw [t.val_eq]; exact O.test_child h X A sd hh hX c

variable {O : XSearch hl F} (t : SameTest O)

/-- The tree of bases and blocks found with the new tests, as a tree for the old tests. -/
def toOld : (h : ℕ) → XT (withTest O t) h → XT O h
  | 0, x => x
  | h + 1, x => (x.1, x.2.1, fun c => toOld h (x.2.2 c))

lemma forget_toOld : ∀ (h : ℕ) (x : XT (withTest O t) h),
    forget O h (toOld t h x) = forget (withTest O t) h x
  | 0, _ => rfl
  | h + 1, x => by
    show (x.1, fun c => forget O h (toOld t h (x.2.2 c))) = (x.1, fun c => _)
    congr 1
    funext c
    exact forget_toOld h (x.2.2 c)

lemma treeRep_toOld : ∀ (h : ℕ) (x : XT (withTest O t) h) (A : Mat (shp l) h),
    TreeRep (withTest O t) h x A → TreeRep O h (toOld t h x) A
  | 0, _, _, hx => hx
  | h + 1, x, A, ⟨h1, h2⟩ => by
    refine ⟨?_, fun c => treeRep_toOld h (x.2.2 c) _ (h2 c)⟩
    have h3 : x.2.1 = (t.test h (O.canon (h + 1) A) x.1).val.2.1 := h1
    rw [t.val_eq] at h3
    exact h3

lemma toOld_canonTree : ∀ (h : ℕ) (S : STree F h) (A : Mat (shp l) h),
    toOld t h (canonTree (withTest O t) h S A) = canonTree O h S A
  | 0, _, _ => rfl
  | h + 1, S, A => by
    show (S.1, (t.test h (O.canon (h + 1) A) S.1).val.2.1,
      fun c => toOld t h (canonTree (withTest O t) h (S.2 c) _)) = (S.1, _, fun c => _)
    rw [t.val_eq]
    congr 2
    funext c
    exact toOld_canonTree h (S.2 c) _

/-- Another calculation of the clean block and its test at the root, with the same results. -/
structure SamePost (G : XStage O) where
  /-- The calculation. -/
  post : XT O (kk l + 1) → O.T (kk l + 1) → Om (shp l) (kk l + 1) →
    Cnt (Bool × FDesc F (kk l + 1) × G.BX)
  val_eq : ∀ x X ω, (post x X ω).val = (G.post x X ω).val

/-- The calculation of one program with the new tests. -/
def withPost (G : XStage O) (q : SamePost G) : XStage (withTest O t) where
  top_le := G.top_le
  BX := G.BX
  Q := G.Q
  Q_env := G.Q_env
  Q_next := G.Q_next
  drawX x := G.drawX (toOld t _ x)
  drawX_eq x A hx := by
    rw [G.drawX_eq _ A (treeRep_toOld t _ x A hx), forget_toOld]
  post x X ω := q.post (toOld t _ x) X ω
  post_ok x X A ω hx hX hτ := by
    rw [q.val_eq, ← forget_toOld]
    exact G.post_ok _ X A ω (treeRep_toOld t _ x A hx) hX (by rwa [forget_toOld])
  post_desc x X A ω hx hX := by
    rw [q.val_eq, ← forget_toOld]
    exact G.post_desc _ X A ω (treeRep_toOld t _ x A hx) hX
  canonB := G.canonB
  post_blk x X A ω hx hX hτ := by
    rw [q.val_eq]
    exact G.post_blk _ X A ω (treeRep_toOld t _ x A hx) hX (by rwa [forget_toOld])
  resid := G.resid
  resid_rep := G.resid_rep

/-- The charge of a trial of the rounding with the new tests. -/
lemma acO_withPost (G : XStage O) (q : SamePost G) (S : STree F (kk l + 1))
    (A : Mat (shp l) (kk l + 1)) (ω : Om (shp l) (kk l + 1)) :
    acO (withPost t G q) S A ω = (q.post (canonTree O _ S A) (O.canon _ A) ω).cost := by
  show (q.post (toOld t _ (canonTree (withTest O t) _ S A)) (O.canon _ A) ω).cost = _
  rw [toOld_canonTree]

/-- The charge of the next target is unchanged. -/
lemma rcO_withPost (G : XStage O) (q : SamePost G) (A : Mat (shp l) (kk l + 1))
    (x : FDesc F (kk l + 1)) : rcO (withPost t G q) A x = rcO G A x := rfl

end Replace

/-! ### The algorithm with determinants -/

section Det

variable {l : ℕ}

/-- **One pair of bases**: the tests of all the blocks by determinants, then the blocks and the two
changes of basis. -/
noncomputable def testD (E : ℕ) : (h : ℕ) → TX l (h + 1) → SeedPair (walshFam l) h →
    Cnt (Bool × NDX l h × (Cell (shp l) h → TX l h))
  | 0, X, sd => do
    let ok ← nodeTestD l 0 (Et l E 1) sd X
    let ch ← childrenC l 0 sd X
    let V ← nodeWordC l 0 sd.1
    let W ← nodeWordC l 0 sd.2
    let V' ← shlD (EW l - eWd l 0) V
    let W' ← shlD (EW l - eWd l 0) W
    let tb ← tabC ((shp l).R 0) fun i => tabC ((shp l).R 0) fun j =>
      leafTabC (shp l) (Et l E 0) (gridExp l) (ch (i, j))
    pure (ok, (V', W'), fun c => (ch c, tb c.1 c.2))
  | h + 1, X, sd => do
    let ok ← nodeTestD l (h + 1) (Et l E (h + 2)) sd X
    let ch ← childrenC l (h + 1) sd X
    let V ← nodeWordC l (h + 1) sd.1
    let W ← nodeWordC l (h + 1) sd.2
    let V' ← shlD (EW l - eWd l (h + 1)) V
    let W' ← shlD (EW l - eWd l (h + 1)) W
    pure (ok, (V', W'), ch)

lemma testD_val (E : ℕ) : ∀ (h : ℕ) (X : TX l (h + 1)) (sd : SeedPair (walshFam l) h),
    (testD E h X sd).val = (testX E h X sd).val
  | 0, X, sd => by simp only [testD, testX, val_bind, val_pure, nodeTestD_eq]
  | h + 1, X, sd => by simp only [testD, testX, val_bind, val_pure, nodeTestD_eq]

/-- The additional bit cost of the determinants for one pair of bases. -/
def detNode (l E h : ℕ) : ℕ :=
  (shp l).R h * ((shp l).R h * detB ((shp l).dim h) (hintBound ((shp l).dim h) (Et l E h)
    (3 * (Et l E h + wT l E h + EW l)) (aNum l h) (aDen l h)))

lemma testD_cost_le (hl : 4095 ≤ l) (E : ℕ) : ∀ (h : ℕ), h < kk l + 1 → ∀ (X : TX l (h + 1))
    (sd : SeedPair (walshFam l) h), Bnd (Et l E (h + 1) + 1) X →
    (testD E h X sd).cost ≤ (testX E h X sd).cost + detNode l E h
  | 0, hh, X, sd, hX => by
    have h1 : (nodeTestD l 0 (Et l E 1) sd X).cost ≤ (nodeTestC l 0 (Et l E 1) sd X).cost +
        detNode l E 0 := by
      have h2 := nodeTestD_cost_le (e := Et l E 1) sd hX (wCl_le hl (E := E) hh)
      rw [Et_succ hh] at h2
      exact h2
    simp only [testD, testX, cost_bind, cost_pure]
    omega
  | h + 1, hh, X, sd, hX => by
    have h1 : (nodeTestD l (h + 1) (Et l E (h + 2)) sd X).cost ≤
        (nodeTestC l (h + 1) (Et l E (h + 2)) sd X).cost + detNode l E (h + 1) := by
      have h2 := nodeTestD_cost_le (e := Et l E (h + 2)) sd hX (wCl_le hl (E := E) hh)
      rw [Et_succ hh] at h2
      exact h2
    simp only [testD, testX, cost_bind, cost_pure]
    omega

variable (hl : 4095 ≤ l) (E : ℕ)

/-- The tests by determinants give the same answers. -/
noncomputable def sameTest : SameTest (searchOps hl E) where
  test := testD E
  val_eq := testD_val E

/-- **The choice of the bases**, with the tests by determinants. -/
noncomputable def searchDet : XSearch hl (walshFam l) := withTest (searchOps hl E) (sameTest hl E)

variable {hl E}

/-- The bit cost of the comparisons for the rounding.  For every coordinate of every leaf we compare
a random integer with `t` bits with the numerator of the probability `j / 2^t`. -/
def compareCost {l : ℕ} : (h : ℕ) → LTab l h → ℕ
  | 0, T => ∑ k, cB (T k).1
  | h + 1, T => ∑ c, compareCost h (T c)

/-- **One trial of the rounding**: the comparisons of the random integers with the probabilities, the
clean blocks from the leaves up to the root, and the test at the root by determinants. -/
noncomputable def postD (x : XT (searchOps hl E) (kk l + 1)) (X : TX l (kk l + 1))
    (ω : Om (shp l) (kk l + 1)) : Cnt (Bool × FDesc (walshFam l) (kk l + 1) × BXX l) := do
  tick (compareCost (kk l + 1) (tabOf (kk l + 1) x))
  let pt ← postTree (kk l + 1) x ω
  let B ← blockX pt.2
  let B' ← alignD (eB l (kk l + 1)) (E + 1) B
  let ok ← rootTestD (Ix (shp l) (kk l + 1)) (E + 1) E B' (castD (rkcard_Ix (shp l) (kk l + 1)) X)
  pure (ok, pt.1, B')

lemma postD_val (x : XT (searchOps hl E) (kk l + 1)) (X : TX l (kk l + 1))
    (ω : Om (shp l) (kk l + 1)) : (postD x X ω).val = (postX x X ω).val := by
  simp only [postD, postX, val_bind, val_pure, rootTestD_eq]

variable (hE : eB l (kk l + 1) ≤ E)

/-- The test at the root by determinants gives the same answers. -/
noncomputable def samePost : SamePost (stageOps (hl := hl) hE) where
  post := postD
  val_eq := postD_val

/-- **The calculation of one program**, with the tests by determinants. -/
noncomputable def stageDet : XStage (searchDet hl E) :=
  withPost (sameTest hl E) (stageOps (hl := hl) hE) (samePost hE)

/-! ### Charges -/

/-- The additional bit cost of the determinants for one trial of the rounding. -/
noncomputable def detRoot (l E : ℕ) : ℕ :=
  detB (Rk.card (Ix (shp l) (kk l + 1))) (hintBound (Rk.card (Ix (shp l) (kk l + 1))) (E + 1)
    (wR l E + 2) 1 (2 ^ 24))

/-- The bound for the comparisons in one trial of the rounding. -/
def compareRoot (l E : ℕ) : ℕ := leaves l (kk l + 1) * (Rk.card (LQ (shp l)) * cB (tauL l E))

/-- One comparison costs at most `cB t` for a random integer with `t` bits. -/
lemma compare_le (e gx : ℕ) (X : LTgt l 0) (k : Fin (Rk.card (LQ (shp l)))) {x : ℕ}
    (hx : x < 2 ^ ((leafTabC (shp l) e gx X).val k).1) :
    Exec.cN x ((leafTabC (shp l) e gx X).val k).2 ≤ cB ((leafTabC (shp l) e gx X).val k).1 :=
  cN_le_cB hx (leafTabC_le (shp l) e gx X k).2

lemma compareCost_le (e gx : ℕ) : ∀ (h : ℕ) (X : LTgt l h),
    compareCost h (tabLT e gx h X).val ≤ leaves l h * (Rk.card (LQ (shp l)) * cB e)
  | 0, X => by
    have h1 : ∀ k ∈ Finset.univ, cB ((leafTabC (shp l) e gx X).val k).1 ≤ cB e := fun k _ =>
      cB_mono ((leafTabC_le (shp l) e gx X k).1.trans (Nat.sub_le _ _))
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, leaves, one_mul]
  | h + 1, X => by
    have h1 : ∀ c ∈ Finset.univ, compareCost h ((tabLT e gx (h + 1) X).val c) ≤
        leaves l h * (Rk.card (LQ (shp l)) * cB e) := fun c _ => by
      rw [tabLT, tabCellC_val]; exact compareCost_le e gx h (X c)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, leaves]
    exact le_of_eq (by ring)

/-- **The bit cost of one pair of bases.** -/
theorem tcD_le (h : ℕ) (A : Mat (shp l) (h + 1)) (sd : SeedPair (walshFam l) h)
    (hA : Adm E (h + 1) A) : tcO (searchDet hl E) h A sd ≤ 7 * Tn l E h + detNode l E h := by
  have h1 := tcO_le hl E h A sd hA
  have h2 := testD_cost_le hl E h (by have := hA.1; omega) (ofI (Et l E (h + 1)) (h + 1) A) sd
    (repI_ofI (l := l) hA.2.2.2).2
  exact h2.trans (Nat.add_le_add_right h1 _)

omit hE in
/-- The additional cost of the comparisons and of the determinants for one trial, from the bit
lengths of the clean block and of the target. -/
lemma postD_cost_le (x : XT (searchOps hl E) (kk l + 1)) (X : TX l (kk l + 1))
    (ω : Om (shp l) (kk l + 1))
    (hB : Bnd (wB l E (kk l + 1)) (blockX (postTree (kk l + 1) x ω).val.2).val)
    (hX : Bnd (E + 1) X) : (postD x X ω).cost ≤ (postX x X ω).cost +
      (compareCost (kk l + 1) (tabOf (kk l + 1) x) + detRoot l E) := by
  have h2 : (rootTestD (Ix (shp l) (kk l + 1)) (E + 1) E
      (alignD (eB l (kk l + 1)) (E + 1) (blockX (postTree (kk l + 1) x ω).val.2).val).val
      (castD (rkcard_Ix (shp l) (kk l + 1)) X)).cost ≤
      (rootTestC (Ix (shp l) (kk l + 1)) (E + 1) E
      (alignD (eB l (kk l + 1)) (E + 1) (blockX (postTree (kk l + 1) x ω).val.2).val).val
      (castD (rkcard_Ix (shp l) (kk l + 1)) X)).cost + detRoot l E := by
    have h := rootTestD_cost_le (ι := Ix (shp l) (kk l + 1)) (eb := E + 1) (E := E)
      (W := wR l E + 2) (bnd_alignD (eB l (kk l + 1)) (E + 1) hB)
      (bnd_castD (rkcard_Ix (shp l) (kk l + 1)) hX) (by unfold wR; omega)
    rw [max_eq_left (by omega : E ≤ E + 1)] at h
    exact h
  simp only [postD, postX, cost_bind, cost_pure, cost_tick]
  omega

lemma acD_eq (S : STree (walshFam l) (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (ω : Om (shp l) (kk l + 1)) : acO (stageDet (hl := hl) hE) S A ω =
      (postD (canonTree (searchOps hl E) _ S A) (canonX E _ A) ω).cost :=
  acO_withPost (sameTest hl E) (stageOps (hl := hl) hE) (samePost hE) S A ω

omit hE in
/-- The bit length of the clean block at the root in a trial of the rounding. -/
lemma bnd_blockX (A : Mat (shp l) (kk l + 1)) (hA : Inv E A) (S : STree (walshFam l) (kk l + 1))
    (hF : Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A) (ω : Om (shp l) (kk l + 1)) :
    Bnd (wB l E (kk l + 1)) (blockX (postTree (kk l + 1)
      (canonTree (searchOps hl E) (kk l + 1) S A) ω).val.2).val := by
  have hAw := root_wT hA.2
  have hTR := treeRep_canonTree hl E (kk l + 1) le_rfl S A hF hAw
  have hrep := repX_blkC_eB hl (g := gS l) (kk l + 1) _ _ A ω (colOK_basesT hl _ _)
    (postTree_rep (kk l + 1) le_rfl _ A ω hTR)
  rw [forget_canonTree hl E] at hrep
  have hmgd := blk_gd hl E (kk l + 1) le_rfl S A hF hAw ω
  have he := hrep.eq_ofMat hmgd
  show Bnd (wB l E (kk l + 1)) (blkC l (gridExp l) (fun _ => EW l) (fun _ => EW l)
    (kk l + 1) (postTree (kk l + 1) (canonTree (searchOps hl E) (kk l + 1) S A) ω).val.2).val
  rw [he]
  exact bnd_ofM (hmgd.submatrix _ _)

omit hE in
/-- The comparisons in a trial of the rounding. -/
lemma compareCost_root (A : Mat (shp l) (kk l + 1)) (hA : Inv E A)
    (S : STree (walshFam l) (kk l + 1))
    (hF : Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A) :
    compareCost (kk l + 1) (tabOf (kk l + 1) (canonTree (searchOps hl E) (kk l + 1) S A)) ≤
      compareRoot l E := by
  rw [tabOf_eq _ _ A (treeRep_canonTree hl E (kk l + 1) le_rfl S A hF (root_wT hA.2))]
  exact compareCost_le _ _ _ _

omit hE in
lemma bnd_canonX (A : Mat (shp l) (kk l + 1)) (hA : Inv E A) :
    Bnd (E + 1) (canonX E (kk l + 1) A) :=
  (repI_ofI (l := l) (MGD.cast (Et_root E).symm le_rfl hA.2)).2

/-- **The bit cost of one trial of the rounding.** -/
theorem acD_le (A : Mat (shp l) (kk l + 1)) (hA : Inv E A) (S : STree (walshFam l) (kk l + 1))
    (hF : Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A)
    (hτ : LeafTau (alS l) (2 * lamS l 0) (kk l + 1) (basesT hl _ S) A)
    (ω : Om (shp l) (kk l + 1)) :
    acO (stageDet (hl := hl) hE) S A ω ≤ 300 * Bac l E + (compareRoot l E + detRoot l E) := by
  have h1 : acO (stageOps (hl := hl) hE) S A ω ≤ 300 * Bac l E := acO_le hl hE A hA S hF hτ ω
  have h2 := postD_cost_le (canonTree (searchOps hl E) (kk l + 1) S A) (canonX E (kk l + 1) A) ω
    (bnd_blockX A hA S hF ω) (bnd_canonX A hA)
  have h3 : acO (stageOps (hl := hl) hE) S A ω =
    (postX (canonTree (searchOps hl E) (kk l + 1) S A) (canonX E (kk l + 1) A) ω).cost := rfl
  have h4 := acD_eq (hl := hl) hE S A ω
  rw [h3] at h1
  rw [h4]
  exact h2.trans (Nat.add_le_add h1
    (Nat.add_le_add_right (compareCost_root A hA S hF) _))

/-- The bit cost of the next target. -/
theorem rcD_le (A : Mat (shp l) (kk l + 1)) (x : FDesc (walshFam l) (kk l + 1)) (hA : Inv E A) :
    rcO (stageDet (hl := hl) hE) A x ≤ 4 * resArith l E :=
  (rcO_withPost (sameTest hl E) (stageOps (hl := hl) hE) (samePost hE) A x).le.trans
    (rcO_le hl hE A x hA)

end Det

/-! ### Polynomial bounds -/

section Poly

variable {l : ℕ} (hl : 4095 ≤ l) (p S : ℕ)
include hl

lemma le_Zb : 4096 ≤ Zb l p S := (small_le hl le_rfl).trans (D_le_Z hl p S)

/-- The determinants for one pair of bases cost a polynomial number of bit operations. -/
lemma pdetNode {h : ℕ} (hh : h < kk l + 1) : Pb (Zb l p S) (detNode l (Er l p S) h) 150 := by
  have hZ := hZ2 hl p S
  have hk := kk_le hl
  have ha : Pb (Zb l p S) (12 * (kk l + 1 - h) + sumU l (kk l + 1 - h)) 2 := by
    have := sumU_le hl (j := kk l + 1 - h) (by omega)
    exact Pb.le (b := 13 * l) (by omega) ((pc hl p S (c := 13) (by norm_num)).mul (pl hl p S))
  have hb : Pb (Zb l p S) (20 + 2 * sumF l (kk l + 1 - h)) 2 := by
    have := (sumF_le_sumU hl (j := kk l + 1 - h) (by omega)).trans (sumU_le hl (by omega))
    exact Pb.le (b := 22 * l) (by omega) ((pc hl p S (c := 22) (by norm_num)).mul (pl hl p S))
  have hw := (pc hl p S (c := 3) (by norm_num)).mul
    (((pEt hl p S h).add hZ (pwT hl p S hh)).add hZ (pEW hl p S))
  have hd := pdim hl p S (h := h) (by omega)
  have hH := (((((ha.add hZ hb).add hZ ((pc hl p S (c := 2) (by norm_num)).mul (pEt hl p S h))).add
    hZ ((pc hl p S (c := 2) (by norm_num)).mul hw)).add hZ hd).add hZ
      (pc hl p S (c := 2) (by norm_num)))
  have hM := hint_le (n := (shp l).dim h) (e := Et l (Er l p S) h)
    (w := 3 * (Et l (Er l p S) h + wT l (Er l p S) h + EW l)) (le_refl (aNum l h))
    (le_refl (aDen l h))
  have hu := (hd.add hZ hH).add hZ (pc hl p S (c := 3) (by norm_num))
  have hD := pDetB (le_Zb hl p S) hM hu
  have hR : Pb (Zb l p S) ((shp l).R h) 1 :=
    Pb.le (b := (2 ^ l) ^ 1) (by rw [pow_one]; exact R_le hl h) (pD hl p S 1 (by norm_num))
  exact Pb.mono (hZ1 hl p S) (hR.mul (hR.mul hD)) (by norm_num)

/-- The comparisons and the determinants for one trial of the rounding cost a polynomial number of
bit operations. -/
lemma pdetRoot : Pb (Zb l p S) (compareRoot l (Er l p S) + detRoot l (Er l p S)) 150 := by
  have hZ := hZ2 hl p S
  have c2 := pc hl p S (c := 2) (by norm_num)
  have hwR : Pb (Zb l p S) (wR l (Er l p S) + 2) 7 := by
    have h := (((pU hl p S).add hZ (pE hl p S)).add hZ c2).add hZ c2
    refine Pb.mono (hZ1 hl p S) (Pb.le ?_ h) (by norm_num)
    unfold wR
    omega
  have hd : Pb (Zb l p S) (Rk.card (Ix (shp l) (kk l + 1))) 1 := by
    rw [Rk.card_eq_fintypeCard]; exact pcard hl p S le_rfl
  have hE1 := (pE hl p S).add hZ (pc hl p S (c := 1) (by norm_num))
  have hH := (((((pc hl p S (c := 0) (by norm_num)).add hZ (pc hl p S (c := 24) (by norm_num))).add hZ
    (c2.mul hE1)).add hZ (c2.mul hwR)).add hZ hd).add hZ c2
  have hM := hint_le (n := Rk.card (Ix (shp l) (kk l + 1))) (e := Er l p S + 1)
    (w := wR l (Er l p S) + 2) (num := 1) (den := 2 ^ 24) (a := 0) (b := 24) (by norm_num) le_rfl
  have hu := (hd.add hZ hH).add hZ (pc hl p S (c := 3) (by norm_num))
  have hc : Pb (Zb l p S) (compareRoot l (Er l p S)) 21 := by
    have h1 := pLQ hl p S
    rw [← Rk.card_eq_fintypeCard] at h1
    exact (pleaves hl p S).mul (h1.mul (Pb.le (X.cB_le_cQ _) ((ptauL hl p S).cQ hZ)))
  exact Pb.mono (hZ1 hl p S) (hc.add hZ (pDetB (le_Zb hl p S) hM hu)) (by norm_num)

omit hl in
lemma one_le_Tn (E h : ℕ) : 1 ≤ Tn l E h := by
  have h1 : 1 ≤ (shp l).dim (h + 1) ^ 3 := Nat.one_le_pow _ _ (dim_pos _ _)
  have h2 := one_le_cQ (Et l E h + wT l E h + EW l)
  have h3 : 1 ≤ nodeArith l E h := by unfold nodeArith; exact Nat.mul_pos (by omega) h2
  unfold Tn; omega

omit hl in
lemma one_le_Bac (E : ℕ) : 1 ≤ Bac l E := by
  have h1 : 0 < Fintype.card (Ix (shp l) (kk l + 1) ⊕ Ix (shp l) (kk l + 1)) := by
    rw [Fintype.card_sum, card_Ix]; have := dim_pos (shp l) (kk l + 1); omega
  have h3 : 1 ≤ psdBR l E := by
    unfold psdBR
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos h1)) (one_le_cQ _)
  unfold Bac; omega

/-- **The expected bit cost for one program**, for every number `m` of repetitions we allow in each
loop. -/
theorem stageDet_ecost (hE : eB l (kk l + 1) ≤ Er l p S) (m : ℕ) {A : Mat (shp l) (kk l + 1)}
    (hA : Inv (Er l p S) A) {K : ℕ} (hK : 300 + Zb l p S ^ 150 ≤ K) :
    Rnd.ecost (stage hl (walshFam l) (tcO (searchDet hl (Er l p S)))
      (acO (stageDet (hl := hl) hE)) m A) ≤ (K : ℝ) * ((Zb l p S ^ 63 : ℕ) : ℝ) := by
  have hdN : ∀ h, h < kk l + 1 → 300 + detNode l (Er l p S) h ≤ K := fun h hh =>
    (Nat.add_le_add_left (pdetNode hl p S hh) _).trans hK
  have hdR : 300 + (compareRoot l (Er l p S) + detRoot l (Er l p S)) ≤ K := (Nat.add_le_add_left (pdetRoot hl p S) _).trans hK
  have h2 := Bst_le hl p S
  clear hK
  generalize ((Zb l p S ^ 63 : ℕ) : ℝ) = Y at h2 ⊢
  generalize Er l p S = E at *
  have hSP : SeedProb (walshFam l) hl := walshFam_eq hl ▸ seedProb_walsh hl
  have hT : ∀ h A sd, Adm E (h + 1) A → (tcO (searchDet hl E) h A sd : ℝ) ≤
      (K : ℝ) * (Tn l E h : ℝ) := fun h A sd hA => by
    have h1 := tcD_le (hl := hl) h A sd hA
    have h2 := hdN h (by have := hA.1; omega)
    have h3 : detNode l E h * 1 ≤ detNode l E h * Tn l E h :=
      Nat.mul_le_mul_left _ (one_le_Tn E h)
    have h4 : (300 + detNode l E h) * Tn l E h ≤ K * Tn l E h := Nat.mul_le_mul_right _ h2
    have h5 : tcO (searchDet hl E) h A sd ≤ K * Tn l E h := by
      rw [Nat.add_mul] at h4; omega
    exact_mod_cast h5
  have hB : ∀ S', Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S') A →
      LeafTau (alS l) (2 * lamS l 0) (kk l + 1) (basesT hl _ S') A → ∀ ω,
      (acO (stageDet (hl := hl) hE) S' A ω : ℝ) ≤ (K : ℝ) * (Bac l E : ℝ) :=
    fun S' hF hτ ω => by
      have h1 := acD_le hE A hA S' hF hτ ω
      have h3 : (compareRoot l E + detRoot l E) * 1 ≤ (compareRoot l E + detRoot l E) * Bac l E :=
        Nat.mul_le_mul_left _ (one_le_Bac E)
      have h4 : (300 + (compareRoot l E + detRoot l E)) * Bac l E ≤ K * Bac l E :=
        Nat.mul_le_mul_right _ hdR
      have h5 : acO (stageDet (hl := hl) hE) S' A ω ≤ K * Bac l E := by
        rw [Nat.add_mul] at h4; omega
      exact_mod_cast h5
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := by linarith
  have hst := stage_ecostL hl _ (tcO (searchDet hl E)) (acO (stageDet (hl := hl) hE)) m hSP (Adm E)
    (fun h A hA => ⟨hA.2.1, hA.2.2.1⟩) (adm_child hl E) (fun h => (K : ℝ) * (Tn l E h : ℝ))
    (fun h => mul_nonneg hK0 (Nat.cast_nonneg _)) hT (tauL l E) ((K : ℝ) * (Bac l E : ℝ)) A
    (adm_root hA) (fun S' _ => dyl_root hl hA S') (mul_nonneg hK0 (Nat.cast_nonneg _)) hB
  have h1 := searchB_smul l (walshFam l).r (T := fun h => (Tn l E h : ℝ))
    (fun h => Nat.cast_nonneg _) hK1 (kk l + 1)
  have hL : (0 : ℝ) ≤ ((leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) : ℕ) : ℝ) *
      (tauL l E : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hK0)
  unfold Bst
  have h4 := le_mul_of_one_le_left hL hK1
  linarith

end Poly

end Graded.Paper.TestAndRetry
