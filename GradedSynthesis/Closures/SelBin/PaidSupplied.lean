import GradedSynthesis.Algo.SuppliedCounts
import GradedSynthesis.Algo.AlignX

/-!
Finite supplied descriptions. The traversal, tabulation and tree estimates below
specialize the recurrences in Algo.DecodeXLeaf and Algo.DecodeX with a different
leaf primitive. The results compare both decoders on the same input.
-/

set_option synthInstance.maxSize 65536

namespace Graded.Algo.X.Paid

open Exec Round Sec5 Depth Prog

variable {l : ℕ}

/-- Walk the list and copy one signed coefficient. The decoder proves a
magnitude bound of 2^(K+7) even on malformed bit strings. -/
def leafGet (K : ℕ) (vs : List ℤ) (p : ℕ) : Cnt ℤ := do
  let z ← Gen.Bank.nthC 0 vs p
  tick (K + 8)
  pure z

theorem leafGet_val (K : ℕ) (vs : List ℤ) (p : ℕ) :
    (leafGet K vs p).val = vs.getD p 0 := by
  simp only [leafGet, val_bind, Gen.Bank.nthC_val, val_pure]

theorem leafGet_cost (K : ℕ) (vs : List ℤ) (p : ℕ) :
    (leafGet K vs p).cost ≤ p + 1 + (K + 8) := by
  simp only [leafGet, cost_bind, cost_pure, cost_tick, Nat.add_zero]
  exact Nat.add_le_add_right (Gen.Bank.nthC_cost_le 0 vs p) _

def decodeLeaf (bexp K : ℕ) (s : Bits (Fin K)) : Cnt (Fin (Rk.card (LQb bexp)) → ℤ) := do
  let L ← leafBitsC s
  let b ← Gen.pow2C bexp
  let bsq ← Gen.mulC b b
  let N ← addN bsq bsq
  let r ← blocksDecC N L
  tabC (Rk.card (LQb bexp)) fun k => do
    let p ← leafPubC b k
    leafGet K r.1 p

theorem decodeLeaf_val (b K : ℕ) (s : Bits (Fin K)) :
    (decodeLeaf b K s).val = (leafDecC b K s).val := by
  simp only [decodeLeaf, leafDecC, val_bind, tabC_val, leafGet_val, leafGetC_val]

theorem decodeLeaf_width (b K : ℕ) (s : Bits (Fin K)) (i : Fin (Rk.card (LQb b))) :
    |(decodeLeaf b K s).val i| < 2 ^ (K + 7) := by
  rw [decodeLeaf_val]
  exact abs_leafDecC_lt _ _ _ _

theorem decodeLeaf_exact (b K : ℕ) (nq : LQb b → ℤ)
    (h : (Micro.encListB 7 b nq).length ≤ K) (q : LQb b) :
    (decodeLeaf b K (Micro.encLB 7 b K nq)).val (Rk.rk q) = nq q := by
  rw [decodeLeaf_val]
  exact leafDecC_val b K nq h q

/-- At most n visits for each of n coordinates, plus the signed output widths. -/
def walkB (b K : ℕ) : ℕ := 2 ^ k2 b * (2 ^ k2 b + (K + 8))

theorem decodeLeaf_cost_le (bexp K : ℕ) (s : Bits (Fin K)) :
    (decodeLeaf bexp K s).cost ≤ 30 * (K + 2 ^ k2 bexp + bexp + 1) * cB (leafZ bexp K) +
      walkB bexp K := by
  have hcost : (decodeLeaf bexp K s).cost = K + (Gen.pow2C bexp).cost +
      Exec.cN (2 ^ bexp) (2 ^ bexp) + Exec.cN (2 ^ bexp * 2 ^ bexp) (2 ^ bexp * 2 ^ bexp) +
      (blocksDecC (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp) (Micro.pbits K s)).cost +
      (tabC (Rk.card (LQb bexp)) fun k => leafPubC (2 ^ bexp) k >>= fun p =>
        leafGet K (blocksDecC (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp)
          (Micro.pbits K s)).val.1 p).cost := by
    simp only [decodeLeaf, cost_bind, leafBitsC_cost, leafBitsC_val, Gen.pow2C_val, Gen.mulC_cost,
      Gen.mulC_val, addN_cost, addN_val]
    ring_nf
  have hc1 := one_le_cB (leafZ bexp K)
  have hcard : Rk.card (LQb bexp) = 2 ^ bexp * (2 ^ bexp * 2) := rfl
  have hN : 2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp = 2 ^ k2 bexp := (two_pow_k2 bexp).symm
  have hNc : 2 ^ bexp * (2 ^ bexp * 2) = 2 ^ k2 bexp := by rw [← hN]; ring
  -- sizes
  have hZK : 128 * (K + 2) ≤ 2 ^ leafZ bexp K := by
    have h1 : K < 2 ^ Nat.size K := Nat.lt_size_self K
    have h2 : 2 ^ leafZ bexp K = 2 ^ Nat.size K * 2 ^ (2 * bexp + 10) := by
      rw [← pow_add, leafZ, add_assoc]
    have h3 : 2 ^ 10 ≤ 2 ^ (2 * bexp + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h2]
    norm_num at h3
    nlinarith
  have hbZ : 2 ^ bexp < 2 ^ leafZ bexp K :=
    Nat.pow_lt_pow_right (by norm_num) (by unfold leafZ; omega)
  have hNZ : 2 ^ k2 bexp < 2 ^ leafZ bexp K :=
    Nat.pow_lt_pow_right (by norm_num) (by unfold leafZ; simp only [k2]; omega)
  have hbbZ : 2 ^ bexp * 2 ^ bexp < 2 ^ leafZ bexp K := by omega
  -- the parts
  have c1 := Gen.pow2C_cost_le bexp
  have c1' : bexp * cB (bexp + 1) ≤ bexp * cB (leafZ bexp K) :=
    Nat.mul_le_mul_left _ (cB_mono (by unfold leafZ; omega))
  have c2 : Exec.cN (2 ^ bexp) (2 ^ bexp) ≤ cB (leafZ bexp K) := cN_le_cB hbZ hbZ
  have c3 : Exec.cN (2 ^ bexp * 2 ^ bexp) (2 ^ bexp * 2 ^ bexp) ≤ cB (leafZ bexp K) :=
    cN_le_cB hbbZ hbbZ
  have hL : (Micro.pbits K s).length = K := length_pbits s
  have c4 := blocksDecC_cost_le (Z := leafZ bexp K) (by unfold leafZ; omega)
    (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp) (Micro.pbits K s) (by rw [hL]; exact hZK)
  rw [hL] at c4
  have c5 : (tabC (Rk.card (LQb bexp)) fun k => leafPubC (2 ^ bexp) k >>= fun p =>
      leafGet K (blocksDecC (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp)
        (Micro.pbits K s)).val.1 p).cost ≤
      Rk.card (LQb bexp) * (9 * cB (leafZ bexp K) + (2 ^ k2 bexp + (K + 8)) + 1) := by
    refine tabC_cost_le _ fun k => ?_
    have hk : (k : ℕ) < 2 ^ bexp * (2 ^ bexp * 2) := by rw [← hcard]; exact k.isLt
    have hp1 := leafPubC_cost_le (Z := leafZ bexp K) hk (by unfold leafZ; omega)
    have hp2 := leafPubC_lt (Nat.two_pow_pos bexp) hk
    have hg := leafGet_cost K (blocksDecC (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp)
      (Micro.pbits K s)).val.1 (leafPubC (2 ^ bexp) k).val
    simp only [cost_bind]
    omega
  rw [Nat.add_right_comm (9 * cB (leafZ bexp K)) (2 ^ k2 bexp + (K + 8)) 1,
    Nat.mul_add, show Rk.card (LQb bexp) * (2 ^ k2 bexp + (K + 8)) =
      walkB bexp K by rw [hcard, hNc]; rfl] at c5
  rw [hcost]
  generalize cB (leafZ bexp K) = c at *
  have t1 : K ≤ K * c := Nat.le_mul_of_pos_right _ hc1
  have t2 : (2 ^ bexp * 2 ^ bexp + 2 ^ bexp * 2 ^ bexp) * (18 * c + 1) ≤
      19 * (2 ^ k2 bexp * c) := by
    rw [hN]; nlinarith
  have t3 : Rk.card (LQb bexp) * (9 * c + 1) ≤ 10 * (2 ^ k2 bexp * c) := by
    rw [hcard, hNc]; nlinarith
  have t4 : c * K = K * c := Nat.mul_comm _ _
  have e : 30 * (K + 2 ^ k2 bexp + bexp + 1) * c =
      30 * (K * c) + 30 * (2 ^ k2 bexp * c) + 30 * (bexp * c) + 30 * c := by ring
  rw [e]
  omega

noncomputable def decodeTree (l : ℕ) : (h : ℕ) → FDesc (walshFam l) h → Cnt (XTr (shp l) h)
  | 0, s => do
    let T ← decodeLeaf (bexp l) (KL l) s
    leafMatC l T
  | h + 1, x => do
    let V ← nodeWordC l h x.1.1
    let W ← nodeWordC l h x.1.2
    let V' ← shlD (EW l - eWd l h) V
    let W' ← shlD (EW l - eWd l h) W
    let sub ← tabCellC fun c => decodeTree l h (x.2 c)
    pure ((castD (rkcard_Ix (shp l) (h + 1)) V', castD (rkcard_Ix (shp l) (h + 1)) W'), sub)

theorem decodeTree_val : ∀ h (x : FDesc (walshFam l) h),
    (decodeTree l h x).val = (decTreeC l h x).val
  | 0, s => by simp only [decodeTree, decTreeC, val_bind, decodeLeaf_val]
  | h+1, x => by
    have ih := fun c => decodeTree_val h (x.2 c)
    simp only [decodeTree, decTreeC, val_bind, val_pure, tabCellC_val, ih]

noncomputable def decodeBlock (l : ℕ) (x : FDesc (walshFam l) (kk l + 1)) :
    Cnt (DM (Rk.card (Ix (shp l) (kk l + 1))) (Rk.card (Ix (shp l) (kk l + 1)))) := do
  let T ← decodeTree l (kk l + 1) x
  blockX T

theorem decodeBlock_eq (x : FDesc (walshFam l) (kk l + 1)) :
    (decodeBlock l x).val = (decBlkC l x).val := by
  simp only [decodeBlock, decBlkC, val_bind, decodeTree_val]

theorem decodeBlock_val (hl : 4095 ≤ l) (x : FDesc (walshFam l) (kk l + 1))
    (hx : WFDesc (kk l + 1) x) : (decodeBlock l x).val = canonBX (hl := hl) x := by
  rw [decodeBlock_eq]
  exact decBlkC_val hl x hx

theorem decodeBlock_rep (hl : 4095 ≤ l) (x : FDesc (walshFam l) (kk l + 1))
    (hx : WFDesc (kk l + 1) x) :
    RepX (eB l (kk l + 1)) (decodeBlock l x).val (decBlock hl x) := by
  rw [decodeBlock_eq]
  exact repX_decBlkC hl x hx

def paidLeafB (l : ℕ) := leafB l + walkB (bexp l) (KL l)

lemma decodeTree_zero_cost_le (s : FDesc (walshFam l) 0) : (decodeTree l 0 s).cost ≤ paidLeafB l := by
  have h1 := decodeLeaf_cost_le (bexp l) (KL l) s
  have h2 := leafMatC_cost_le (l := l) (decodeLeaf (bexp l) (KL l) s).val
  simp only [decodeTree, cost_bind]
  unfold paidLeafB leafB
  omega

/-- This result holds under the hypotheses of `Graded.Algo.X.Paid.decodeTree_cost_le`. Each internal node spends at most `5 NB` on words and alignment and
`2 · 4^l` on the cell loop. Every leaf pays `paidLeafB` including the walks. -/
theorem decodeTree_cost_le (hl : 4095 ≤ l) (E NB : ℕ)
    (hNB : ∀ h < kk l + 1, nodeArith l E h ≤ NB) :
    ∀ (h : ℕ), h ≤ kk l + 1 → ∀ (x : FDesc (walshFam l) h),
    (decodeTree l h x).cost ≤ nodes l h * (5 * NB + 2 * (2 ^ l) ^ 2) + leaves l h * paidLeafB l
  | 0, _, s => by
    have := decodeTree_zero_cost_le s
    simp only [nodes, leaves, zero_mul, one_mul, zero_add]
    exact this
  | h + 1, hh, x => by
    have hX : Bnd (Et l E (h + 1) + 1)
        (fun _ _ => ((0 : ℤ), (0 : ℤ)) : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))) :=
      fun _ _ => ⟨by simp, by simp⟩
    have hn := node_extra_le hl (E := E) (by omega : h < kk l + 1) x.1 hX
    have hNB' := hNB h (by omega)
    have hc : ∀ c, (decodeTree l h (x.2 c)).cost ≤
        nodes l h * (5 * NB + 2 * (2 ^ l) ^ 2) + leaves l h * paidLeafB l :=
      fun c => decodeTree_cost_le hl E NB hNB h (by omega) (x.2 c)
    have ht := tabCellC_cost_le _ hc
    have e : (decodeTree l (h + 1) x).cost = (nodeWordC l h x.1.1).cost +
        (nodeWordC l h x.1.2).cost + (shlD (EW l - eWd l h) (nodeWordC l h x.1.1).val).cost +
        (shlD (EW l - eWd l h) (nodeWordC l h x.1.2).val).cost +
        (tabCellC fun c => decodeTree l h (x.2 c)).cost := by
      simp only [decodeTree, cost_bind, cost_pure]
      ring
    rw [e]
    have hR := R_le hl h
    have hRR : (shp l).R h * (shp l).R h + (shp l).R h ≤ 2 * (2 ^ l) ^ 2 := by
      have k1 : (shp l).R h * (shp l).R h ≤ (2 ^ l) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hR hR
      have k2 : (shp l).R h ≤ (shp l).R h * (shp l).R h := Nat.le_mul_self _
      omega
    have k1 := node_step_le (a := nodes l h * (5 * NB + 2 * (2 ^ l) ^ 2))
      (b := leaves l h * paidLeafB l) hRR
    have e2 : nodes l (h + 1) * (5 * NB + 2 * (2 ^ l) ^ 2) + leaves l (h + 1) * paidLeafB l =
        (5 * NB + 2 * (2 ^ l) ^ 2) +
          (shp l).R h * (shp l).R h * (nodes l h * (5 * NB + 2 * (2 ^ l) ^ 2)) +
          (shp l).R h * (shp l).R h * (leaves l h * paidLeafB l) := by
      simp only [nodes, leaves]
      ring
    rw [e2]
    omega

noncomputable def paidBlockB (l : ℕ) : ℕ :=
  nodes l (kk l + 1) * (5 * Zb l 0 (KL l) ^ 26 + 2 * (2 ^ l) ^ 2) +
    leaves l (kk l + 1) * paidLeafB l +
    nodes l (kk l + 1) * (216 * nodeAtt l (Er l 0 (KL l)) + 2 * (2 ^ l) ^ 2)

/-- **The cost of a decoded block is at most `paidBlockB`**, for every description at `l ≥ 4095`. -/
theorem decodeBlock_cost_le_paidBlockB (hl : 4095 ≤ l) (x : FDesc (walshFam l) (kk l + 1)) :
    (decodeBlock l x).cost ≤ paidBlockB l := by
  have h1 := decodeTree_cost_le hl (Er l 0 (KL l)) (Zb l 0 (KL l) ^ 26)
    (fun h hh => pNode hl 0 (KL l) hh) (kk l + 1) le_rfl x
  have hT := trBnd_decTreeC (l := l) (KL_le_wB l) (kk l + 1) x
  have h2 := blkC_cost_le hl (eL := gridExp l) (eV := fun _ => EW l) (eW := fun _ => EW l)
    (kk l + 1) _ hT
  have h3 := cTree_le hl (Er l 0 (KL l)) (kk l + 1) le_rfl
  have e : (decodeBlock l x).cost = (decodeTree l (kk l + 1) x).cost +
      (blkC l (gridExp l) (fun _ => EW l) (fun _ => EW l) (kk l + 1)
        (decTreeC l (kk l + 1) x).val).cost := by
    simp only [decodeBlock, cost_bind, decodeTree_val]
    rfl
  rw [e]
  unfold paidBlockB
  omega

theorem paidBlockB_le (hl : 4095 ≤ l) : paidBlockB l ≤ Zb l 0 (KL l) ^ 37 := by
  have hZ := hZ2 hl 0 (KL l)
  have hZ1 := hZ1 hl 0 (KL l)
  have hb : 2 ^ bexp l ≤ 2 ^ l := dim_le hl (h := 0) (Nat.zero_le _)
  have hbl : bexp l ≤ l := (Nat.pow_le_pow_iff_right (by norm_num)).1 hb
  have hL := Graded.Algo.lin_le hl
  have hD1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hb2 : (2 ^ bexp l) ^ 2 ≤ (2 ^ l) ^ 2 := Nat.pow_le_pow_left hb 2
  have hD2 : 2 ^ l ≤ (2 ^ l) ^ 2 := Nat.le_self_pow (by norm_num) _
  -- the parts
  have pD2 := pD hl 0 (KL l) 2 (by norm_num)
  have pD1 := pD hl 0 (KL l) 1 (by norm_num)
  have A1 : Pb (Zb l 0 (KL l)) (nodes l (kk l + 1) * (5 * Zb l 0 (KL l) ^ 26 +
      2 * (2 ^ l) ^ 2)) 29 :=
    Pb.mono hZ1 ((pnodes hl 0 (KL l)).mul ((((pc hl 0 (KL l) (c := 5) (by norm_num)).mul
      (le_refl (Zb l 0 (KL l) ^ 26))).add hZ
      ((pc hl 0 (KL l) (c := 2) (by norm_num)).mul pD2)))) (by norm_num)
  have hK1 : Pb (Zb l 0 (KL l)) (KL l + 2 ^ k2 (bexp l) + bexp l + 1) 2 := by
    refine Pb.le ?_ ((pc hl 0 (KL l) (c := 25) (by norm_num)).mul pD2)
    have e : 2 ^ k2 (bexp l) = 2 * (2 ^ bexp l) ^ 2 := by rw [two_pow_k2]; ring
    rw [e]
    unfold KL
    omega
  have hK2 : Pb (Zb l 0 (KL l)) (leafZ (bexp l) (KL l)) 2 := by
    refine Pb.le ?_ ((pc hl 0 (KL l) (c := 33) (by norm_num)).mul pD2)
    have hs : Nat.size (KL l) ≤ KL l := Nat.size_le.2 Nat.lt_two_pow_self
    unfold leafZ
    unfold KL at hs ⊢
    omega
  have hK3 : Pb (Zb l 0 (KL l)) (2 * bexp l + 2) 1 := by
    refine Pb.le ?_ pD1
    rw [pow_one]
    omega
  have hcB2 : Pb (Zb l 0 (KL l)) (cB (leafZ (bexp l) (KL l))) 13 :=
    Pb.le (cB_le_cQ _) (hK2.cQ hZ)
  have hcB1 : Pb (Zb l 0 (KL l)) (cB (2 * bexp l + 2)) 10 :=
    Pb.le (cB_le_cQ _) (hK3.cQ hZ)
  have hbP : Pb (Zb l 0 (KL l)) (2 ^ bexp l) 1 := Pb.le (by rw [pow_one]; exact hb) pD1
  have pL1 : Pb (Zb l 0 (KL l)) (30 * (KL l + 2 ^ k2 (bexp l) + bexp l + 1) *
      cB (leafZ (bexp l) (KL l))) 16 :=
    ((pc hl 0 (KL l) (c := 30) (by norm_num)).mul hK1).mul hcB2
  have pL2 : Pb (Zb l 0 (KL l)) (2 ^ bexp l * (2 ^ bexp l * (8 * cB (2 * bexp l + 2) + 1) + 1))
      15 :=
    Pb.mono hZ1 (hbP.mul ((hbP.mul (((pc hl 0 (KL l) (c := 8) (by norm_num)).mul hcB1).add hZ
      (pc hl 0 (KL l) (c := 1) (by norm_num)))).add hZ
      (pc hl 0 (KL l) (c := 1) (by norm_num)))) (by norm_num)
  have pLB : Pb (Zb l 0 (KL l)) (leafB l) 17 := by
    unfold leafB
    exact Pb.mono hZ1 (pL1.add hZ pL2) (by norm_num)
  have pn : Pb (Zb l 0 (KL l)) (2 ^ k2 (bexp l)) 2 := Pb.le (by omega) hK1
  have ps : Pb (Zb l 0 (KL l)) (2 ^ k2 (bexp l) + (KL l + 8)) 3 :=
    Pb.le (by omega) (hK1.add hZ (pc hl 0 (KL l) (c := 8) (by norm_num)))
  have pw : Pb (Zb l 0 (KL l)) (walkB (bexp l) (KL l)) 5 := pn.mul ps
  have pPaid : Pb (Zb l 0 (KL l)) (paidLeafB l) 18 :=
    Pb.mono hZ1 (pLB.add hZ pw) (by norm_num)
  have A2 : Pb (Zb l 0 (KL l)) (leaves l (kk l + 1) * paidLeafB l) 19 :=
    (pleaves hl 0 (KL l)).mul pPaid
  -- the recursion
  have hnodes : 1 ≤ nodes l (kk l + 1) := by simp only [nodes]; omega
  have hAtt : nodeAtt l (Er l 0 (KL l)) ≤ attArith l (Er l 0 (KL l)) := by
    rw [attArith_eq]
    exact le_add_right (Nat.le_mul_of_pos_left _ hnodes)
  have pAtt' : Pb (Zb l 0 (KL l)) (nodeAtt l (Er l 0 (KL l))) 33 :=
    Pb.le hAtt (pAtt hl 0 (KL l))
  have A3 : Pb (Zb l 0 (KL l)) (nodes l (kk l + 1) * (216 * nodeAtt l (Er l 0 (KL l)) +
      2 * (2 ^ l) ^ 2)) 36 :=
    Pb.mono hZ1 ((pnodes hl 0 (KL l)).mul (((pc hl 0 (KL l) (c := 216) (by norm_num)).mul
      pAtt').add hZ ((pc hl 0 (KL l) (c := 2) (by norm_num)).mul pD2))) (by norm_num)
  unfold paidBlockB
  exact Pb.mono hZ1 ((A1.add hZ A2).add hZ A3) (by norm_num)

/-- For `l ≥ 4095` every description fits the original degree 296, even with the list walks
and signed copies. The cost estimate is independent of code validity. -/
theorem decodeBlock_cost_le (hl : 4095 ≤ l) (x : FDesc (walshFam l) (kk l + 1)) :
    (decodeBlock l x).cost ≤ (2 ^ l) ^ 296 := by
  have h1 := decodeBlock_cost_le_paidBlockB hl x
  have h2 := paidBlockB_le hl
  have h3 : Zb l 0 (KL l) ^ 37 ≤ (2 ^ l) ^ 296 :=
    calc Zb l 0 (KL l) ^ 37 ≤ ((2 ^ l) ^ 8) ^ 37 := Nat.pow_le_pow_left (Zb_KL_le hl) 37
      _ = (2 ^ l) ^ 296 := by rw [← pow_mul]
  omega

noncomputable def decodeList (l : ℕ) (xs : List (FDesc (walshFam l) (kk l + 1))) :
    Cnt (List (DM (Rk.card (Ix (shp l) (kk l + 1))) (Rk.card (Ix (shp l) (kk l + 1))))) :=
  Gen.mapC (decodeBlock l) xs

/-- This result holds under the hypotheses of `Graded.Algo.X.Paid.decodeList_val`. On well-formed input the counted map returns the exact numerators at
`eB l (kk l + 1)`, in program order. -/
theorem decodeList_val (hl : 4095 ≤ l) (xs : List (FDesc (walshFam l) (kk l + 1)))
    (hxs : ∀ x ∈ xs, WFDesc (kk l + 1) x) :
    (decodeList l xs).val = xs.map (canonBX (hl := hl)) := by
  rw [decodeList, Gen.mapC_val]
  exact List.map_congr_left fun x hx => decodeBlock_val hl x (hxs x hx)

/-- This result holds under the hypotheses of `Graded.Algo.X.Paid.decodeList_rep`. **Every returned entry represents the decoded block of its description** exactly at the
exponent `eB l (kk l + 1)`. -/
theorem decodeList_rep (hl : 4095 ≤ l) (xs : List (FDesc (walshFam l) (kk l + 1)))
    (hxs : ∀ x ∈ xs, WFDesc (kk l + 1) x) :
    List.Forall₂ (fun X x => RepX (eB l (kk l + 1)) X (decBlock hl x))
      (decodeList l xs).val xs := by
  rw [decodeList, Gen.mapC_val, List.forall₂_map_left_iff]
  exact List.forall₂_same.2 fun x hx => decodeBlock_rep hl x (hxs x hx)

/-- **The cost of a supplied list of `m` descriptions** is at most `m (d^{296} + 1)`, for every
list at `l ≥ 4095` (no hypothesis on how it was produced). -/
theorem decodeList_cost_le (hl : 4095 ≤ l) (xs : List (FDesc (walshFam l) (kk l + 1))) :
    (decodeList l xs).cost ≤ xs.length * ((2 ^ l) ^ 296 + 1) :=
  Gen.mapC_cost_le _ xs fun x _ => decodeBlock_cost_le hl x

end Graded.Algo.X.Paid
