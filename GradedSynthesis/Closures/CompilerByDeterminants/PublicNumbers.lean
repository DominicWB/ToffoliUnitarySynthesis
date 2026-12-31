import GradedSynthesis.Algo.CostXSetup
import GradedSynthesis.Algo.FieldCost
import GradedSynthesis.Gen.PlanList
import GradedSynthesis.Closures.SelBin.PaidCorrections

/-!
# The numbers we calculate before the tests

The tests of Section 8.1 use numbers that depend only on the dimension and on the common
denominator of the targets: the dimensions of the matrices, the exponents of the denominators, the
rational bounds on the two norms, the number of random bits for each change of basis, and for every
dimension an irreducible binary polynomial.  As in Section 8.3, we find each polynomial once, by
trial division.  Here we calculate all of them and count the bit operations.

* `publicC_val`: the results are the numbers which the algorithm uses.
* `publicC_cost`: the number of bit operations is polynomial.
* `scan_cost`: so is the number of bit operations for reading the input to find its bit length.
-/

namespace Graded.Paper.CompilerRoute

open Graded.Algo Graded.Algo.X Graded.Exec Graded.Round Graded.Sec5 Graded.Depth

/-- The numbers for the subdivisions into matrices at height `h`. -/
structure LevelData where
  /-- The exponent of the common denominator of the targets. -/
  expo : ℕ
  /-- The base two logarithm of the dimension of the changes of basis. -/
  logDim : ℕ
  /-- The irreducible polynomial over the field of two elements. -/
  field : ℕ
  /-- The exponent of the denominators in the changes of basis. -/
  wordExpo : ℕ
  /-- The number of random bits for one change of basis. -/
  seed : ℕ
  /-- The squared bound on the operator norm, as a numerator and a denominator. -/
  op : ℕ × ℕ
  /-- The squared bound on the normalised Frobenius norm, which is the Frobenius norm divided by the
  square root of the dimension, as a numerator and a denominator. -/
  frob : ℕ × ℕ

/-- The exponent of the denominators in the changes of basis in dimension `2^q`, and the number of
random bits for one of them. -/
def seedC (l q : ℕ) : Cnt (ℕ × ℕ) := do
  let l1 ← addN l 1
  let t ← Gen.mulC 2 l1
  let tq ← Gen.mulC t q
  let w ← Gen.mulC 4 tq
  let m ← Gen.mulC 2 tq
  let t8 ← Gen.mulC 8 t
  let n ← addN t8 1
  let r ← Gen.mulC n m
  pure (w, r)

/-- The squared bounds for the operator norm and for the normalised Frobenius norm after `j`
subdivisions. -/
def boundsC (l j : ℕ) : Cnt ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let s ← sumUFC l j
  let j12 ← Gen.mulC 12 j
  let x ← addN j12 s.1
  let an ← Gen.pow2C x
  let f2 ← Gen.mulC 2 s.2
  let y ← addN 20 f2
  let ad ← Gen.pow2C y
  let j2 ← Gen.mulC 2 j
  let l2 ← addN l 2
  let b ← Gen.Plan.powC l2 j2
  let j4 ← Gen.mulC 4 j
  let z ← addN j4 s.1
  let c ← Gen.pow2C z
  let tn ← Gen.mulC b c
  let l1 ← addN l 1
  let b' ← Gen.Plan.powC l1 j2
  let td ← Gen.mulC b' ad
  pure ((an, ad), (tn, td))

/-- The calculation of the numbers for one height, with the search for the irreducible polynomial
by trial division. -/
def levelC (l E h : ℕ) : Cnt LevelData := do
  let e ← EtC l E h
  let q ← dimEC l (h + 1)
  let F ← Field.irrC q
  let s ← seedC l q
  let k ← kkC l
  let k1 ← addN k 1
  let j ← Gen.subC k1 h
  let b ← boundsC l j
  pure ⟨e, q, F, s.1, s.2, b.1, b.2⟩

lemma dimE_node {l : ℕ} (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1) :
    dimE l (h + 1) = uB l h + bB l h := by
  have h1 := dim_shp hl h hh.le
  rw [dim_shp_pow] at h1
  have h2 : dimE l h = bB l h := Nat.pow_right_injective le_rfl h1
  rw [dimE, h2]

theorem levelC_val {l : ℕ} (hl : 4095 ≤ l) (E : ℕ) {h : ℕ} (hh : h < kk l + 1) :
    (levelC l E h).val = ⟨Et l E h, uB l h + bB l h, Field.irrMask (uB l h + bB l h), eWd l h,
      (walshFam l).r h, (aNum l h, aDen l h), (tNum l h, tDen l h)⟩ := by
  have hr : (walshFam l).r h = (8 * tW l + 1) * (2 * tW l * (uB l h + bB l h)) := by
    rw [walshFam_eq hl]; rfl
  simp only [levelC, seedC, boundsC, val_bind, val_pure, EtC_val, dimEC_val, Field.irrC_val,
    kkC_val, addN_val, Gen.subC_val, sumUFC_val, Gen.mulC_val, Gen.pow2C_val, Gen.Plan.powC_val,
    dimE_node hl hh, hr, eWd, tW, aNum, aDen, tNum, tDen, LevelData.mk.injEq, true_and, and_true]
  refine ⟨by ring, by ring⟩

/-- A bound on the bit length of the numbers in the calculation for one height that depend only on
the dimensions. It does not bound the exponents that depend on the common denominator of the
targets; for these the cost bound uses `zR l E`. -/
def levelW (l : ℕ) : ℕ := 4 * (l + 9) ^ 2

lemma lt_levelW {l a : ℕ} (ha : a ≤ (l + 9) ^ 5) : a < 2 ^ levelW l :=
  (lt_zS ha).trans_le (Nat.pow_le_pow_right (by norm_num) (by unfold zS levelW; nlinarith))

lemma lt_levelW' {l a : ℕ} (ha : a ≤ 16 * (l + 9)) : a < 2 ^ levelW l := by
  refine lt_levelW (ha.trans ?_)
  have h2 : (l + 9) ^ 3 ≤ (l + 9) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 9 ^ 2 * (l + 9) ≤ (l + 9) ^ 2 * (l + 9) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
  have h4 : (l + 9) ^ 2 * (l + 9) = (l + 9) ^ 3 := by ring
  omega

lemma seedC_cost {l q : ℕ} (hq : q ≤ l) : (seedC l q).cost ≤ 8 * cB (levelW l) := by
  have hq2 : 2 * (l + 1) * q ≤ 2 * (l + 9) ^ 2 := by
    calc 2 * (l + 1) * q ≤ 2 * (l + 9) * (l + 9) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * (l + 9) ^ 2 := by ring
  have hq4 : 4 * (l + 9) ^ 2 ≤ (l + 9) ^ 5 := by
    calc 4 * (l + 9) ^ 2 ≤ (l + 9) ^ 3 * (l + 9) ^ 2 := Nat.mul_le_mul_right _ (by
          calc 4 ≤ 9 ^ 3 := by norm_num
            _ ≤ (l + 9) ^ 3 := Nat.pow_le_pow_left (by omega) 3)
      _ = (l + 9) ^ 5 := by ring
  have e1 := cN_le_cB (lt_levelW' (l := l) (a := l) (by omega)) (lt_levelW' (a := 1) (by omega))
  have e2 := cN_le_cB (lt_levelW' (l := l) (a := 2) (by omega)) (lt_levelW' (a := l + 1) (by omega))
  have e3 := cN_le_cB (lt_levelW' (l := l) (a := 2 * (l + 1)) (by omega))
    (lt_levelW' (a := q) (by omega))
  have e4 := cN_le_cB (lt_levelW' (l := l) (a := 4) (by omega))
    (lt_levelW (a := 2 * (l + 1) * q) (by omega))
  have e5 := cN_le_cB (lt_levelW' (l := l) (a := 2) (by omega))
    (lt_levelW (a := 2 * (l + 1) * q) (by omega))
  have e6 := cN_le_cB (lt_levelW' (l := l) (a := 8) (by omega))
    (lt_levelW' (a := 2 * (l + 1)) (by omega))
  have e7 := cN_le_cB (lt_levelW' (l := l) (a := 8 * (2 * (l + 1))) (by omega))
    (lt_levelW' (a := 1) (by omega))
  have e8 := cN_le_cB (lt_levelW (l := l) (a := 8 * (2 * (l + 1)) + 1) (by nlinarith))
    (lt_levelW (a := 2 * (2 * (l + 1) * q)) (by omega))
  simp only [seedC, cost_bind, cost_pure, addN_val, Gen.mulC_val, addN_cost, Gen.mulC_cost]
  omega

lemma pow_lt_levelW {l j a : ℕ} (hj : j ≤ l) (ha : a ≤ l + 2) : a ^ (2 * j) < 2 ^ levelW l := by
  have h1 : (l + 2) * (2 * j) ≤ (l + 2) * (2 * l) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (l + 2) * (2 * l) < levelW l := by unfold levelW; nlinarith
  calc a ^ (2 * j) ≤ (2 ^ (l + 2)) ^ (2 * j) :=
        Nat.pow_le_pow_left (ha.trans Nat.lt_two_pow_self.le) _
    _ = 2 ^ ((l + 2) * (2 * j)) := by rw [← pow_mul]
    _ < 2 ^ levelW l := Nat.pow_lt_pow_right (by norm_num) (h1.trans_lt h2)

lemma pow2C_levelW {l i : ℕ} (hi : i + 1 ≤ levelW l) :
    (Gen.pow2C i).cost ≤ levelW l * cB (levelW l) :=
  (Gen.pow2C_cost_le i).trans (Nat.mul_le_mul (by omega) (cB_mono hi))

lemma powC_levelW {l j a : ℕ} (hj : j ≤ l) (ha : a ≤ l + 2) :
    (Gen.Plan.powC a (2 * j)).cost ≤ levelW l * cB (levelW l) :=
  (Gen.Plan.powC_cost_le a (lt_levelW' (by omega)) (lt_levelW' (by omega)) _
    (pow_lt_levelW hj ha)).trans (Nat.mul_le_mul_right _ (by unfold levelW; nlinarith))

lemma boundsC_cost {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l + 1) :
    (boundsC l j).cost ≤ l * (50 * wS l) + 5 * (levelW l * cB (levelW l)) +
      12 * cB (levelW l) := by
  have hk := kk_le hl
  have c5 := (sumUFC_cost_le l j (by omega)).trans
    (Nat.mul_le_mul_right (50 * wS l) (show j ≤ l by omega))
  have hU := Algo.sumU_le hl hj
  have hF := (sumF_le_sumU hl hj).trans hU
  have hj' : j ≤ l := by omega
  have hWl : 20 * l + 40 ≤ levelW l := by unfold levelW; nlinarith
  simp only [boundsC, cost_bind, cost_pure, sumUFC_val, addN_val, Gen.mulC_val, Gen.pow2C_val,
    Gen.Plan.powC_val, addN_cost, Gen.mulC_cost]
  generalize (sumUFC l j).cost = v at *
  generalize sumU l j = u at *
  generalize sumF l j = f at *
  have two : ∀ i, i < levelW l → 2 ^ i < 2 ^ levelW l := fun i hi =>
    Nat.pow_lt_pow_right (by norm_num) hi
  have e1 := cN_le_cB (lt_levelW' (l := l) (a := 12) (by omega)) (lt_levelW' (a := j) (by omega))
  have e2 := cN_le_cB (lt_levelW' (l := l) (a := 12 * j) (by omega))
    (lt_levelW' (a := u) (by omega))
  have e3 := cN_le_cB (lt_levelW' (l := l) (a := 2) (by omega)) (lt_levelW' (a := f) (by omega))
  have e4 := cN_le_cB (lt_levelW' (l := l) (a := 20) (by omega))
    (lt_levelW' (a := 2 * f) (by omega))
  have e5 := cN_le_cB (lt_levelW' (l := l) (a := 2) (by omega)) (lt_levelW' (a := j) (by omega))
  have e6 := cN_le_cB (lt_levelW' (l := l) (a := l) (by omega)) (lt_levelW' (a := 2) (by omega))
  have e7 := cN_le_cB (lt_levelW' (l := l) (a := 4) (by omega)) (lt_levelW' (a := j) (by omega))
  have e8 := cN_le_cB (lt_levelW' (l := l) (a := 4 * j) (by omega))
    (lt_levelW' (a := u) (by omega))
  have e9 := cN_le_cB (pow_lt_levelW hj' (a := l + 2) le_rfl) (two (4 * j + u) (by omega))
  have e10 := cN_le_cB (lt_levelW' (l := l) (a := l) (by omega)) (lt_levelW' (a := 1) (by omega))
  have e11 := cN_le_cB (pow_lt_levelW hj' (a := l + 1) (by omega)) (two (20 + 2 * f) (by omega))
  have p1 := pow2C_levelW (l := l) (i := 12 * j + u) (by omega)
  have p2 := pow2C_levelW (l := l) (i := 20 + 2 * f) (by omega)
  have p3 := pow2C_levelW (l := l) (i := 4 * j + u) (by omega)
  have p4 := powC_levelW hj' (a := l + 2) le_rfl
  have p5 := powC_levelW hj' (a := l + 1) (by omega)
  linarith

/-- The cost of the calculation for one height. -/
lemma levelC_cost {l : ℕ} (hl : 4095 ≤ l) (E : ℕ) {h : ℕ} (hh : h < kk l + 1) :
    (levelC l E h).cost ≤ 15 * wS l + cB (zR l E) + (l + 1) * (50 * wS l) + pubC l +
      8 * cB (levelW l) + 7 * wS l + 2 * cB (levelW l) + (l * (50 * wS l) +
        5 * (levelW l * cB (levelW l)) + 12 * cB (levelW l)) := by
  have hk := kk_le hl
  have c1 := EtC_cost_le (l := l) (Er := E) (h := h) (by omega)
  have c2 := (dimEC_cost_le l (h + 1) (by omega)).trans
    (Nat.mul_le_mul_right (50 * wS l) (show h + 1 + 1 ≤ l + 1 by omega))
  have c3 : (Field.irrC (uB l h + bB l h)).cost ≤ pubC l :=
    (Finset.single_le_sum (f := fun h => (Field.irrC (uB l h + bB l h)).cost)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hh)).trans (fieldCost_le_pubC hl)
  have c4 := kkC_cost_le l
  have c5 := boundsC_cost hl (j := kk l + 1 - h) (by omega)
  have c6 := seedC_cost (bal_conds hl hh).2.2
  have e1 := cN_le_cB (lt_levelW' (l := l) (a := kk l) (by omega))
    (lt_levelW' (a := 1) (by omega))
  have e2 := cN_le_cB (lt_levelW' (l := l) (a := kk l + 1) (by omega))
    (lt_levelW' (a := h) (by omega))
  simp only [levelC, cost_bind, cost_pure, EtC_val, dimEC_val, Field.irrC_val, kkC_val, addN_val,
    Gen.subC_val, dimE_node hl hh, addN_cost, Gen.subC_cost]
  linarith

/-- The numbers for all the subdivisions and for the rounding. -/
structure PublicData (l : ℕ) where
  /-- The dimensions and the numbers of blocks in each row, for every height. -/
  dims : List (ℕ × ℕ)
  /-- The number of bits which a program contains for each leaf. -/
  leafBits : ℕ
  /-- The numbers for each height. -/
  level : Fin (kk l + 1) → LevelData

/-- **The numbers we calculate once**, before all the tests. -/
def publicC (l E : ℕ) : Cnt (PublicData l) := do
  let k ← kkC l
  let k1 ← addN k 1
  let ds ← dimsC l k1
  let b ← bexpC l
  let z ← Gen.pow2C b
  let z2 ← Gen.mulC z z
  let r ← Gen.mulC 21 z2
  let T ← tabC (kk l + 1) fun h => levelC l E h
  pure ⟨ds, r, T⟩

/-- **These are the numbers which the algorithm uses.** -/
theorem publicC_val {l : ℕ} (hl : 4095 ≤ l) (E : ℕ) :
    (publicC l E).val = ⟨dimsL l (kk l + 1), KL l, fun h => ⟨Et l E h, uB l h + bB l h,
      Field.irrMask (uB l h + bB l h), eWd l h, (walshFam l).r h, (aNum l h, aDen l h),
      (tNum l h, tDen l h)⟩⟩ := by
  simp only [publicC, val_bind, val_pure, kkC_val, addN_val, dimsC_val, bexpC_val, Gen.pow2C_val,
    Gen.mulC_val, tabC_val, KL, sq, PublicData.mk.injEq, true_and]
  exact funext fun h => levelC_val hl E h.2

/-- The numbers for one height cost a polynomial number of bit operations. -/
lemma plevel {l : ℕ} (hl : 4095 ≤ l) (p S : ℕ) {h : ℕ} (hh : h < kk l + 1) :
    Pb (Zb l p S) (levelC l (Er l p S) h).cost 60 := by
  have hZ := hZ2 hl p S
  have hw := (pc hl p S (c := 50) (by norm_num)).mul (pwS hl p S)
  have hw15 := (pc hl p S (c := 15) (by norm_num)).mul (pwS hl p S)
  have hw7 := (pc hl p S (c := 7) (by norm_num)).mul (pwS hl p S)
  have hl1 : Pb (Zb l p S) (l + 1) 1 :=
    Pb.le (b := 2 ^ l) (by have := lin_le hl; omega) (p2l hl p S)
  have hl9 : Pb (Zb l p S) (l + 9) 1 :=
    Pb.le (b := 2 ^ l) (by have := lin_le hl; omega) (p2l hl p S)
  have hzR : Pb (Zb l p S) (zR l (Er l p S)) 5 := by
    have h1 : Nat.size (Er l p S) ≤ Er l p S := Nat.size_le.2 Nat.lt_two_pow_self
    exact Pb.le (b := zS l + 2 + Er l p S) (by unfold zR; omega)
      ((pzS2 hl p S).add hZ (pE hl p S))
  have hR := pB hl p S hzR
  have hW : Pb (Zb l p S) (levelW l) 3 := (pc hl p S (c := 4) (by norm_num)).mul (hl9.pow 2)
  have hc := pB hl p S hW
  have hP : Pb (Zb l p S) (pubC l) 1 := pD hl p S 4 (by norm_num)
  have h5 := (pc hl p S (c := 5) (by norm_num)).mul (hW.mul hc)
  have h8 := (pc hl p S (c := 8) (by norm_num)).mul hc
  have h2 := (pc hl p S (c := 2) (by norm_num)).mul hc
  have h12 := (pc hl p S (c := 12) (by norm_num)).mul hc
  have hs := ((((((hw15.add hZ hR).add hZ (hl1.mul hw)).add hZ hP).add hZ h8).add hZ hw7).add hZ
    h2).add hZ ((((pl hl p S).mul hw).add hZ h5).add hZ h12)
  exact Pb.le (levelC_cost hl (Er l p S) hh) (Pb.mono (hZ1 hl p S) hs (by norm_num))

/-- **The cost of these numbers is polynomial.** -/
theorem publicC_cost {l : ℕ} (hl : 4095 ≤ l) (p S : ℕ) :
    (publicC l (Er l p S)).cost ≤ Zb l p S ^ 190 := by
  have hZ := hZ2 hl p S
  have hk := kk_le hl
  have hb5 := bexp_le l
  have hlin := lin_le hl
  have h1 := pc hl p S (c := 1) (by norm_num)
  have hw7 := (pc hl p S (c := 7) (by norm_num)).mul (pwS hl p S)
  have hl1 : Pb (Zb l p S) (l + 1) 1 := Pb.le (b := 2 ^ l) (by omega) (p2l hl p S)
  have hb1 : Pb (Zb l p S) (bexp l + 1) 1 := Pb.le (b := 2 ^ l) (by omega) (p2l hl p S)
  have hb3 : Pb (Zb l p S) (10 * l + 10) 1 := Pb.le (b := 2 ^ l) (by omega) (p2l hl p S)
  have hdims := (pkk hl p S).mul (((pc hl p S (c := 50) (by norm_num)).mul (pvS hl p S)).add hZ
    ((pl hl p S).mul (pB hl p S hl1)))
  have hpow := (hb1.mul (pB hl p S hb1))
  have hc := pB hl p S hb3
  have hT := tabC_cost_le (fun h : Fin (kk l + 1) => levelC l (Er l p S) h)
    fun h => plevel hl p S h.2
  have c1 := kkC_cost_le l
  have c2 := dimsC_cost_le hl (kk l + 1) le_rfl
  have c3 := bexpC_cost_le l
  have c4 : (Gen.pow2C (bexp l)).cost ≤ (bexp l + 1) * cB (bexp l + 1) :=
    (Gen.pow2C_cost_le _).trans (Nat.mul_le_mul_right _ (by omega))
  have hself : ∀ {a : ℕ}, a ≤ 10 * l + 9 → a < 2 ^ (10 * l + 10) := fun h =>
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have e1 := cN_le_cB (hself (a := kk l) (by omega)) (hself (a := 1) (by omega))
  have e2 := cN_le_cB (Nat.pow_lt_pow_right (a := 2) (by norm_num)
    (show bexp l < 10 * l + 10 by omega)) (Nat.pow_lt_pow_right (a := 2) (by norm_num)
    (show bexp l < 10 * l + 10 by omega))
  have e3 := cN_le_cB (hself (a := 21) (by omega)) (show 2 ^ bexp l * 2 ^ bexp l < 2 ^ (10 * l + 10)
    by rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hL : Pb (Zb l p S) (Zb l p S ^ 60) 60 := le_rfl
  have hs := ((((((hw7.add hZ hc).add hZ hdims).add hZ hw7).add hZ hpow).add hZ hc).add hZ hc).add
    hZ ((pkk hl p S).mul (hL.add hZ h1))
  refine Pb.le ?_ (Pb.mono (hZ1 hl p S) hs (by norm_num))
  simp only [publicC, cost_bind, cost_pure, kkC_val, addN_val, bexpC_val, Gen.pow2C_val,
    Gen.mulC_val, addN_cost, Gen.mulC_cost]
  linarith

/-- **We read the input once** to find its bit length, with a polynomial number of bit
operations. -/
theorem scan_cost {l : ℕ} (hl : 4095 ≤ l) (p : ℕ) {n : ℕ} (M : InMat n) (hn : n ≤ 2 ^ l) :
    (Paid.inputWidth M).cost ≤ Zb l p M.size ^ 190 := by
  have hZ := hZ2 hl p M.size
  have hd : Pb (Zb l p M.size) n 1 := Pb.le hn (p2l hl p M.size)
  have hc := pB hl p M.size (pS (l := l) p M.size)
  have h1 := pc hl p M.size (c := 1) (by norm_num)
  have h7 := pc hl p M.size (c := 7) (by norm_num)
  have row := hd.mul (((h7.mul hc).add hZ hc).add hZ h1)
  exact Pb.le (Paid.inputWidth_cost M)
    (Pb.mono (hZ1 hl p M.size) (hd.mul ((row.add hZ hc).add hZ h1)) (by norm_num))

end Graded.Paper.CompilerRoute
