import GradedSynthesis.Algo.Growth

/-!
# Theorem 2.2: the Las Vegas compiler with expected polynomial bit cost

`compile_of_select`: **the compiler `compile` satisfies `CompileSpec`** (Theorem 2.2), given only
the selection of Proposition 3.1(ii) for the core of the family (A4) (`Round.SelectWith`), which is
used for the circuit of the returned descriptions and not by the classical algorithm.

For `N ≥ 2` and `p ≥ 1`, every charge is at most a power of `Z = d⁵ (p + |M| + 2)` (`Pb`), with
`d = 2^{q(N)} ≤ 2^{4095} N`; the failure bound: `P (nodes + 1) ≤ 2^{12289} (N + p + 2)^4`.
-/

set_option linter.unusedSectionVars false

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Round Sec5 Depth Prog Precision Upper

/-- The common bound `Z = d⁵ (p + |M| + 2)` of all sizes and charges. -/
def Zb (l p S : ℕ) : ℕ := (2 ^ l) ^ 5 * (p + S + 2)

section Costs

variable {l : ℕ} (hl : 4095 ≤ l) (p S : ℕ)
include hl

lemma small_le {c : ℕ} (hc : c ≤ 4096) : c ≤ 2 ^ l :=
  hc.trans ((show (4096 : ℕ) = 2 ^ 12 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega))

lemma D5_le : (2 ^ l) ^ 5 ≤ Zb l p S := Nat.le_mul_of_pos_right _ (by omega)

lemma D_le_Z : 2 ^ l ≤ Zb l p S := (Nat.le_self_pow (by norm_num) _).trans (D5_le hl p S)

lemma pD (k : ℕ) (hk : k ≤ 5) : Pb (Zb l p S) ((2 ^ l) ^ k) 1 := by
  unfold Pb; rw [pow_one]
  exact (Nat.pow_le_pow_right Nat.one_le_two_pow hk).trans (D5_le hl p S)

lemma hZ2 : 2 ≤ Zb l p S := (small_le hl (by norm_num)).trans (D_le_Z hl p S)

lemma hZ1 : 1 ≤ Zb l p S := by have := hZ2 hl p S; omega

lemma pc {c : ℕ} (hc : c ≤ 4096) : Pb (Zb l p S) c 1 := by
  unfold Pb; rw [pow_one]; exact (small_le hl hc).trans (D_le_Z hl p S)

lemma pl : Pb (Zb l p S) l 1 := by
  unfold Pb; rw [pow_one]
  exact ((Nat.le_succ l).trans (lt_D hl).le).trans (D_le_Z hl p S)

lemma pE : Pb (Zb l p S) (Er l p S) 1 := by
  unfold Pb Er E0; rw [pow_one]
  refine max_le ?_ ?_
  · have h23 : 23 ≤ (2 ^ l) ^ 5 :=
      (small_le hl (by norm_num)).trans (Nat.le_self_pow (by norm_num) _)
    unfold Zb
    calc 2 * p + 23 + S ≤ 23 * (p + S + 2) := by omega
      _ ≤ (2 ^ l) ^ 5 * (p + S + 2) := Nat.mul_le_mul_right _ h23
  · refine (eB_le hl).trans (le_trans ?_ (D5_le hl p S))
    have hG := gridExp_le hl
    have hk := kk_le hl
    have hL := lin_le hl
    have h1 : gridExp l + (kk l + 1) * 2 ^ l ≤ 2 * (2 ^ l) ^ 2 := by
      have : (kk l + 1) * 2 ^ l ≤ 2 ^ l * 2 ^ l := Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 ^ l ≤ 2 ^ l * 2 ^ l := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
      rw [sq]; omega
    have h2 : 2 ≤ 2 ^ l := small_le hl (by norm_num)
    calc (2 ^ l) ^ 2 * (gridExp l + (kk l + 1) * 2 ^ l) ≤ (2 ^ l) ^ 2 * (2 * (2 ^ l) ^ 2) :=
          Nat.mul_le_mul_left _ h1
      _ = 2 * (2 ^ l) ^ 4 := by ring
      _ ≤ 2 ^ l * (2 ^ l) ^ 4 := Nat.mul_le_mul_right _ h2
      _ = (2 ^ l) ^ 5 := by ring

lemma Z_sq {a c : ℕ} (hc : c ≤ 4096) (ha : a ≤ c * Zb l p S) : Pb (Zb l p S) a 2 := by
  unfold Pb
  calc a ≤ c * Zb l p S := ha
    _ ≤ Zb l p S * Zb l p S := Nat.mul_le_mul_right _ ((small_le hl hc).trans (D_le_Z hl p S))
    _ = Zb l p S ^ 2 := by ring

lemma pEt (h : ℕ) : Pb (Zb l p S) (Et l (Er l p S) h) 2 := by
  have h1 := Et_le hl (Er l p S) h
  have hE := pE hl p S
  have hD := pD hl p S 2 (by norm_num)
  unfold Pb at hE hD; rw [pow_one] at hE hD
  exact Z_sq hl p S (c := 3) (by norm_num) (by omega)

lemma pwT {h : ℕ} (hh : h < kk l + 1) : Pb (Zb l p S) (wT l (Er l p S) h) 2 := by
  have h1 := wT_le hl (Er l p S) hh
  have hE := pE hl p S
  have hD := pD hl p S 2 (by norm_num)
  unfold Pb at hE hD; rw [pow_one] at hE hD
  exact Z_sq hl p S (c := 4) (by norm_num) (by omega)

lemma pEW : Pb (Zb l p S) (EW l) 1 := by
  have := EW_le hl
  exact Pb.le (b := (2 ^ l) ^ 1) (by rw [pow_one]; omega) (pD hl p S 1 (by norm_num))

lemma pdim {h : ℕ} (hh : h ≤ kk l + 1) : Pb (Zb l p S) ((shp l).dim h) 1 :=
  Pb.le (by rw [pow_one]; exact dim_le hl hh) (pD hl p S 1 (by norm_num))

lemma pcard {h : ℕ} (hh : h ≤ kk l + 1) : Pb (Zb l p S) (Fintype.card (Ix (shp l) h)) 1 := by
  rw [card_Ix]; exact pdim hl p S hh

lemma pcard2 {h : ℕ} (hh : h ≤ kk l + 1) :
    Pb (Zb l p S) (Fintype.card (Ix (shp l) h ⊕ Ix (shp l) h)) 1 := by
  rw [Fintype.card_sum, card_Ix]
  have h1 := dim_le hl hh
  have h2 : 2 ≤ 2 ^ l := small_le hl (by norm_num)
  refine Pb.le (b := (2 ^ l) ^ 2) ?_ (pD hl p S 2 (by norm_num))
  rw [sq]
  calc (shp l).dim h + (shp l).dim h ≤ 2 * 2 ^ l := by omega
    _ ≤ 2 ^ l * 2 ^ l := Nat.mul_le_mul_right _ h2

lemma pcell (h : ℕ) : Pb (Zb l p S) (Fintype.card (Cell (shp l) h)) 1 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  refine Pb.le ?_ (pD hl p S 2 (by norm_num))
  rw [sq]; exact Nat.mul_le_mul (R_le hl h) (R_le hl h)

lemma pU : Pb (Zb l p S) (eB l (kk l + 1) + wB l (Er l p S) (kk l + 1)) 4 := by
  have h1 := U_le hl (Er l p S)
  have hG := gridExp_le hl
  have hL := lin_le hl
  have hk := kk_le hl
  have hw := wT_le hl (Er l p S) (h := 0) (by omega)
  have h0 : eB l 0 + wB l (Er l p S) 0 + (kk l + 1) * 2 ^ l ≤ Er l p S + 5 * (2 ^ l) ^ 2 := by
    show gridExp l + (wT l (Er l p S) 0 + gridExp l + 1) + (kk l + 1) * 2 ^ l ≤ _
    have : (kk l + 1) * 2 ^ l ≤ 2 ^ l * 2 ^ l := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ l ≤ 2 ^ l * 2 ^ l := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    rw [sq] at hw ⊢; omega
  have hA : Pb (Zb l p S) (Er l p S + 5 * (2 ^ l) ^ 2) 3 :=
    Pb.mono (hZ1 hl p S) ((pE hl p S).add (hZ2 hl p S)
      ((pc hl p S (c := 5) (by norm_num)).mul (pD hl p S 2 (by norm_num)))) (by norm_num)
  exact Pb.le (h1.trans (Nat.mul_le_mul_left _ h0)) ((pD hl p S 2 (by norm_num)).mul hA)

lemma pnodes : Pb (Zb l p S) (nodes l (kk l + 1)) 1 := by
  have h1 := nodes_le_aux (l := l) (kk l + 1)
  have h2 := dim_le hl (le_refl (kk l + 1))
  have hk := kk_le hl
  have hL := lin_le hl
  refine Pb.le (h1.trans ?_) (pD hl p S 3 (by norm_num))
  calc (kk l + 1) * ((shp l).dim (kk l + 1)) ^ 2 ≤ 2 ^ l * (2 ^ l) ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h2 2)
    _ = (2 ^ l) ^ 3 := by ring

lemma pleaves : Pb (Zb l p S) (leaves l (kk l + 1)) 1 := by
  refine Pb.le ((leaves_le_aux (l := l) (kk l + 1)).trans ?_) (pD hl p S 2 (by norm_num))
  exact Nat.pow_le_pow_left (dim_le hl le_rfl) 2

lemma pLQ : Pb (Zb l p S) (Fintype.card (Sec5.LQ (shp l))) 1 := by
  have := cardLQ_le hl
  have h2 : 2 ≤ 2 ^ l := small_le hl (by norm_num)
  refine Pb.le this (Pb.le (b := (2 ^ l) ^ 3) ?_ (pD hl p S 3 (by norm_num)))
  calc 2 * (2 ^ l) ^ 2 ≤ 2 ^ l * (2 ^ l) ^ 2 := Nat.mul_le_mul_right _ h2
    _ = (2 ^ l) ^ 3 := by ring

lemma pG : Pb (Zb l p S) (gridExp l) 1 := by
  have := gridExp_le hl
  have hL := lin_le hl
  exact Pb.le (b := (2 ^ l) ^ 1) (by rw [pow_one]; omega) (pD hl p S 1 (by norm_num))

lemma pkk : Pb (Zb l p S) (kk l + 1) 1 := Pb.le (kk_le hl) (pl hl p S)

lemma pWord : Pb (Zb l p S) (wordOps l) 5 := by
  have htW : Pb (Zb l p S) (tW l) 1 := by
    have := lin_le hl
    exact Pb.le (b := (2 ^ l) ^ 1) (by unfold tW; rw [pow_one]; omega) (pD hl p S 1 (by norm_num))
  have h2D : Pb (Zb l p S) (2 ^ (l + 1)) 1 := by
    have h2 : 2 ≤ 2 ^ l := small_le hl (by norm_num)
    refine Pb.le (b := (2 ^ l) ^ 2) ?_ (pD hl p S 2 (by norm_num))
    rw [pow_succ, sq]; exact Nat.mul_le_mul_left _ h2
  exact ((pc hl p S (c := 32) (by norm_num)).mul htW).mul (h2D.pow 3)

lemma pNode {h : ℕ} (hh : h < kk l + 1) : Pb (Zb l p S) (nodeArith l (Er l p S) h) 26 := by
  have hZ := hZ2 hl p S
  have A := (pc hl p S (c := 2) (by norm_num)).mul (pWord hl p S)
  have B := (pc hl p S (c := 4) (by norm_num)).mul ((pdim hl p S (h := h + 1) (by omega)).pow 3)
  have C := (((pEt hl p S h).add hZ (pwT hl p S hh)).add hZ (pEW hl p S)).cQ hZ
  exact Pb.mono (hZ1 hl p S) ((A.add hZ B).mul C) (by norm_num)

lemma pPsdB {h : ℕ} (hh : h < kk l + 1) : Pb (Zb l p S) (psdB l (Er l p S) h) 50 := by
  have hZ := hZ2 hl p S
  have hk := kk_le hl
  have ha : Pb (Zb l p S) (12 * (kk l + 1 - h) + sumU l (kk l + 1 - h)) 2 := by
    have := sumU_le hl (j := kk l + 1 - h) (by omega)
    exact Pb.le (b := 13 * l) (by omega) ((pc hl p S (c := 13) (by norm_num)).mul (pl hl p S))
  have hb : Pb (Zb l p S) (20 + 2 * sumF l (kk l + 1 - h)) 2 := by
    have := (sumF_le_sumU hl (j := kk l + 1 - h) (by omega)).trans (sumU_le hl (by omega))
    exact Pb.le (b := 22 * l) (by omega) ((pc hl p S (c := 22) (by norm_num)).mul (pl hl p S))
  have hH := (((((ha.add hZ hb).add hZ ((pc hl p S (c := 2) (by norm_num)).mul (pEt hl p S h))).add hZ
    ((pc hl p S (c := 2) (by norm_num)).mul (pwT hl p S hh))).add hZ
    (pcard hl p S (h := h) (by omega))).add hZ (pc hl p S (c := 2) (by norm_num)))
  have hM := hint_le (n := Fintype.card (Ix (shp l) h)) (e := Et l (Er l p S) h)
    (w := wT l (Er l p S) h) (le_refl (aNum l h)) (le_refl (aDen l h))
  have hsig := Pb.sig hZ (pcard2 hl p S (h := h) (by omega)) hM hH
  have h4 := ((pc hl p S (c := 4) (by norm_num)).mul hsig).cQ hZ
  have h5 := (pc hl p S (c := 5) (by norm_num)).mul ((pcard2 hl p S (h := h) (by omega)).pow 3)
  exact Pb.mono (hZ1 hl p S) (h5.mul h4) (by norm_num)

lemma pTn {h : ℕ} (hh : h < kk l + 1) : Pb (Zb l p S) (Tn l (Er l p S) h) 52 :=
  Pb.mono (hZ1 hl p S) ((pNode hl p S hh).add (hZ2 hl p S) ((pcell hl p S h).mul (pPsdB hl p S hh)))
    (by norm_num)

lemma pDraw {h : ℕ} (hh : h < kk l + 1) :
    Pb (Zb l p S) (2 * (walshFam l).r h + Tn l (Er l p S) h) 53 := by
  have hr : Pb (Zb l p S) ((walshFam l).r h) 1 :=
    Pb.le (b := (2 ^ l) ^ 1) (by rw [pow_one]; exact r_le hl hh) (pD hl p S 1 (by norm_num))
  exact Pb.mono (hZ1 hl p S) (((pc hl p S (c := 2) (by norm_num)).mul hr).add (hZ2 hl p S)
    (pTn hl p S hh)) (by norm_num)

lemma pAtt : Pb (Zb l p S) (attArith l (Er l p S)) 33 := by
  have hZ := hZ2 hl p S
  have hk := kk_le hl
  have h1 := (pc hl p S (c := 12) (by norm_num)).mul (pD hl p S 1 (by norm_num))
  have h1' : Pb (Zb l p S) (12 * 2 ^ l + 16) 3 := by
    have := h1.add hZ (pc hl p S (c := 16) (by norm_num))
    rw [pow_one] at this; exact this
  have h2 : Pb (Zb l p S) (2 * 2 ^ l) 2 := by
    have := (pc hl p S (c := 2) (by norm_num)).mul (pD hl p S 1 (by norm_num))
    rw [pow_one] at this; exact this
  have h3 := ((pU hl p S).add hZ ((pc hl p S (c := 2) (by norm_num)).mul (pEW hl p S))).cQ hZ
  have h4 := (((pwT hl p S (h := 0) (by omega)).add hZ (pG hl p S)).add hZ
    (pc hl p S (c := 1) (by norm_num))).cQ hZ
  have A := (((pnodes hl p S).mul h1').mul (h2.pow 3)).mul h3
  have B := ((pleaves hl p S).mul (pLQ hl p S)).mul h4
  exact Pb.mono (hZ1 hl p S) (A.add hZ B) (by norm_num)

lemma pPsdBR : Pb (Zb l p S) (psdBR l (Er l p S)) 59 := by
  have hZ := hZ2 hl p S
  have hk := kk_le hl
  have hwR : Pb (Zb l p S) (wR l (Er l p S)) 6 := by
    have h := ((pU hl p S).add hZ (pE hl p S)).add hZ (pc hl p S (c := 2) (by norm_num))
    refine Pb.mono (hZ1 hl p S) (Pb.le ?_ h) (by norm_num)
    unfold wR
    omega
  have hH := (((((pc hl p S (c := 0) (by norm_num)).add hZ (pc hl p S (c := 24) (by norm_num))).add hZ
    ((pc hl p S (c := 2) (by norm_num)).mul (pE hl p S))).add hZ
    ((pc hl p S (c := 2) (by norm_num)).mul hwR)).add hZ
    (pcard hl p S (h := kk l + 1) le_rfl)).add hZ (pc hl p S (c := 2) (by norm_num))
  have hM := hint_le (n := Fintype.card (Ix (shp l) (kk l + 1))) (e := Er l p S)
    (w := wR l (Er l p S)) (num := 1) (den := 2 ^ 24) (a := 0) (b := 24) (by norm_num) le_rfl
  have hsig := Pb.sig hZ (pcard2 hl p S (h := kk l + 1) le_rfl) hM hH
  have h4 := ((pc hl p S (c := 4) (by norm_num)).mul hsig).cQ hZ
  have h5 := (pc hl p S (c := 5) (by norm_num)).mul ((pcard2 hl p S (h := kk l + 1) le_rfl).pow 3)
  exact Pb.mono (hZ1 hl p S) (h5.mul h4) (by norm_num)

lemma pBac : Pb (Zb l p S) (Bac l (Er l p S)) 60 :=
  Pb.mono (hZ1 hl p S) ((pAtt hl p S).add (hZ2 hl p S) (pPsdBR hl p S)) (by norm_num)

lemma ptauL : Pb (Zb l p S) (tauL l (Er l p S)) 4 :=
  Pb.mono (hZ1 hl p S) ((pE hl p S).add (hZ2 hl p S)
    (((pc hl p S (c := 2) (by norm_num)).mul (pEW hl p S)).mul (pkk hl p S))) (by norm_num)

lemma pRes : Pb (Zb l p S) (resArith l (Er l p S)) 26 := by
  have hZ := hZ2 hl p S
  have hw : Pb (Zb l p S) (Er l p S + wB l (Er l p S) (kk l + 1) + 4) 6 := by
    have h := ((pE hl p S).add hZ (pU hl p S)).add hZ (pc hl p S (c := 4) (by norm_num))
    refine Pb.mono (hZ1 hl p S) (Pb.le ?_ h) (by norm_num)
    omega
  exact Pb.mono (hZ1 hl p S) ((pD hl p S 2 (by norm_num)).mul (hw.cQ hZ)) (by norm_num)

/-- **The bound of one stage is at most `Z^{63}`.** -/
lemma Bst_le : Bst l (Er l p S) ≤ ((Zb l p S ^ 63 : ℕ) : ℝ) := by
  have hZ := hZ2 hl p S
  have hs := searchB_le l (walshFam l).r (fun h => (Tn l (Er l p S) h : ℝ))
    ((Zb l p S ^ 53 : ℕ) : ℝ) (kk l + 1) (fun h hh => by
      have := pDraw hl p S hh
      unfold Pb at this
      exact_mod_cast this) (kk l + 1) le_rfl
  have hN : Pb (Zb l p S) (2 * nodes l (kk l + 1) * Zb l p S ^ 53 +
      2 * (leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) * tauL l (Er l p S) +
        Bac l (Er l p S))) 63 :=
    Pb.mono (hZ1 hl p S) ((((pc hl p S (c := 2) (by norm_num)).mul (pnodes hl p S)).mul
      (le_refl (Zb l p S ^ 53))).add hZ ((pc hl p S (c := 2) (by norm_num)).mul
      ((((pleaves hl p S).mul (pLQ hl p S)).mul (ptauL hl p S)).add hZ (pBac hl p S))))
      (by norm_num)
  unfold Pb at hN
  have hN' : ((2 * nodes l (kk l + 1) * Zb l p S ^ 53 +
      2 * (leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) * tauL l (Er l p S) +
        Bac l (Er l p S)) : ℕ) : ℝ) ≤ ((Zb l p S ^ 63 : ℕ) : ℝ) := by exact_mod_cast hN
  unfold Bst
  push_cast at hN' hs ⊢
  linarith

lemma nodes_le3 : nodes l (kk l + 1) ≤ (2 ^ l) ^ 3 := by
  have h1 := nodes_le_aux (l := l) (kk l + 1)
  have h2 := dim_le hl (le_refl (kk l + 1))
  have hk := kk_le hl
  have hL := lin_le hl
  refine h1.trans ?_
  calc (kk l + 1) * ((shp l).dim (kk l + 1)) ^ 2 ≤ 2 ^ l * (2 ^ l) ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h2 2)
    _ = (2 ^ l) ^ 3 := by ring

lemma pp : Pb (Zb l p S) p 1 := by
  unfold Pb Zb; rw [pow_one]
  calc p ≤ 1 * (p + S + 2) := by omega
    _ ≤ (2 ^ l) ^ 5 * (p + S + 2) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by positivity))

lemma pPub : Pb (Zb l p S) (pubC l + ctC p + initC l p S) 21 := by
  have hZ := hZ2 hl p S
  have h1 : Pb (Zb l p S) (pubC l) 1 := pD hl p S 4 (by norm_num)
  have h2 : Pb (Zb l p S) (ctC p) 19 := by
    have a := ((pp hl p S).add hZ (pc hl p S (c := 18) (by norm_num))).mul
      (pc hl p S (c := 3217) (by norm_num))
    have b := ((pc hl p S (c := 3217) (by norm_num)).mul
      ((pp hl p S).add hZ (pc hl p S (c := 20) (by norm_num)))).cQ hZ
    exact Pb.mono (hZ1 hl p S) (a.mul b) (by norm_num)
  have h3 : Pb (Zb l p S) (initC l p S) 14 := by
    have hq : Pb (Zb l p S) (p + S + 30) 1 := by
      unfold Pb Zb; rw [pow_one]
      have h15 : 15 ≤ (2 ^ l) ^ 5 :=
        (small_le hl (by norm_num)).trans (Nat.le_self_pow (by norm_num) _)
      calc p + S + 30 ≤ 15 * (p + S + 2) := by omega
        _ ≤ (2 ^ l) ^ 5 * (p + S + 2) := Nat.mul_le_mul_right _ h15
    have b := ((pc hl p S (c := 4) (by norm_num)).mul hq).cQ hZ
    exact Pb.mono (hZ1 hl p S) ((pD hl p S 2 (by norm_num)).mul b) (by norm_num)
  exact Pb.mono (hZ1 hl p S) ((h1.add hZ h2).add hZ h3) (by norm_num)

end Costs

lemma Bst_nonneg (l E : ℕ) : 0 ≤ Bst l E := by
  unfold Bst
  have := searchB_nonneg l (walshFam l).r (T := fun h => (Tn l E h : ℝ))
    (fun h => Nat.cast_nonneg _) (kk l + 1)
  positivity

/-! ### Theorem 2.2 -/

/-- The constant `2^{4095}` of the layout (`2^{q(N)} ≤ 2^{4095} N`), kept opaque. -/
irreducible_def cN : ℕ := 2 ^ 4095

lemma sixteen_le_cN : 16 ≤ cN := by
  rw [cN_def]
  exact (show 16 ≤ 2 ^ 4 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))

lemma Zb_le {N p S : ℕ} (hN : 1 ≤ N) :
    Zb (Fintype.card (Fin (qOf N))) p S ≤ cN ^ 5 * (N + p + S + 2) ^ 6 := by
  rw [Fintype.card_fin]
  have hD := two_pow_qOf_le hN
  rw [← cN_def] at hD
  unfold Zb
  calc (2 ^ qOf N) ^ 5 * (p + S + 2) ≤ (cN * N) ^ 5 * (p + S + 2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD 5)
    _ ≤ (cN * (N + p + S + 2)) ^ 5 * (N + p + S + 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) 5) (by omega)
    _ = cN ^ 5 * (N + p + S + 2) ^ 6 := by ring

lemma Zpow_le {Z : ℕ} (hZ : 2 ≤ Z) : Z ^ 21 + Z * (Z ^ 63 + Z ^ 63) ≤ Z ^ 70 := by
  have e1 : Z ^ 21 ≤ Z ^ 64 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : 2 ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left hZ 2
  have e2 : 3 * Z ^ 64 ≤ Z ^ 2 * Z ^ 64 := Nat.mul_le_mul_right _ (by norm_num at h4; omega)
  have e3 : Z ^ 2 * Z ^ 64 = Z ^ 66 := by ring
  have e4 : Z ^ 66 ≤ Z ^ 70 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e5 : Z * (Z ^ 63 + Z ^ 63) = 2 * Z ^ 64 := by ring
  omega

/-- **The expected cost of the compiler is at most `c_N^{350} (N + p + |M| + 2)^{420}`**,
`c_N = 2^{4095}`. -/
theorem compile_ecost_poly {N p : ℕ} (M : InMat N) (hN : 2 ≤ N) (hp : 1 ≤ p)
    {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) (m : ℕ) :
    Rnd.ecost (compile N p M m) ≤ (cN : ℝ) ^ 350 * ((N + p + M.size + 2 : ℕ) : ℝ) ^ 420 := by
  have hl := hlN N
  have hZ := hZ2 hl p M.size
  have h1 : pubC _ + ctC p + initC _ p M.size ≤ Zb _ p M.size ^ 21 := pPub hl p M.size
  have h3 := Bst_le hl p M.size
  have h4 : resArith _ (Er _ p M.size) ≤ Zb _ p M.size ^ 63 :=
    Pb.mono (hZ1 hl p M.size) (pRes hl p M.size) (by norm_num)
  have hP : 2 ^ (kOf p + 1) ≤ Zb (Fintype.card (Fin (qOf N))) p M.size := by
    have h8 := two_pow_kOf_le hp
    have h8' : 8 ≤ (2 ^ Fintype.card (Fin (qOf N))) ^ 5 :=
      (small_le hl (by norm_num)).trans (Nat.le_self_pow (by norm_num) _)
    have : 8 * p ≤ Zb (Fintype.card (Fin (qOf N))) p M.size := by
      unfold Zb
      calc 8 * p ≤ 8 * (p + M.size + 2) := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ h8'
    omega
  have hB0 := Bst_nonneg (Fintype.card (Fin (qOf N))) (Er (Fintype.card (Fin (qOf N))) p M.size)
  have hE := compile_ecost M hU₀ hM m
  have hZb := Zb_le (N := N) (p := p) (S := M.size) (by omega)
  have hnat := Zpow_le hZ
  have h70 : Zb (Fintype.card (Fin (qOf N))) p M.size ^ 70 ≤
      cN ^ 350 * (N + p + M.size + 2) ^ 420 := by
    calc Zb (Fintype.card (Fin (qOf N))) p M.size ^ 70
        ≤ (cN ^ 5 * (N + p + M.size + 2) ^ 6) ^ 70 := Nat.pow_le_pow_left hZb 70
      _ = cN ^ 350 * (N + p + M.size + 2) ^ 420 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  generalize Zb (Fintype.card (Fin (qOf N))) p M.size = Z at *
  generalize Bst (Fintype.card (Fin (qOf N))) (Er (Fintype.card (Fin (qOf N))) p M.size) = B at *
  generalize resArith (Fintype.card (Fin (qOf N))) (Er (Fintype.card (Fin (qOf N))) p M.size) = R at *
  generalize pubC (Fintype.card (Fin (qOf N))) + ctC p + initC (Fintype.card (Fin (qOf N))) p M.size
    = A at *
  generalize 2 ^ (kOf p + 1) = P at *
  have hZr : ((Z ^ 70 : ℕ) : ℝ) ≤ (cN : ℝ) ^ 350 * ((N + p + M.size + 2 : ℕ) : ℝ) ^ 420 := by
    exact_mod_cast h70
  have h1' : (A : ℝ) ≤ ((Z ^ 21 : ℕ) : ℝ) := by exact_mod_cast h1
  have h4' : (R : ℝ) ≤ ((Z ^ 63 : ℕ) : ℝ) := by exact_mod_cast h4
  have hP' : (P : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hP
  have hnat' : ((Z ^ 21 + Z * (Z ^ 63 + Z ^ 63) : ℕ) : ℝ) ≤ ((Z ^ 70 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  have hBR : B + (R : ℝ) ≤ ((Z ^ 63 : ℕ) : ℝ) + ((Z ^ 63 : ℕ) : ℝ) := by linarith
  have hPB : (P : ℝ) * (B + (R : ℝ)) ≤ (Z : ℝ) * (((Z ^ 63 : ℕ) : ℝ) + ((Z ^ 63 : ℕ) : ℝ)) :=
    mul_le_mul hP' hBR (by linarith) hZ0
  have hsum : ((Z ^ 21 : ℕ) : ℝ) + (Z : ℝ) * (((Z ^ 63 : ℕ) : ℝ) + ((Z ^ 63 : ℕ) : ℝ)) ≤
      ((Z ^ 70 : ℕ) : ℝ) := by
    have : ((Z ^ 21 + Z * (Z ^ 63 + Z ^ 63) : ℕ) : ℝ) =
        ((Z ^ 21 : ℕ) : ℝ) + (Z : ℝ) * (((Z ^ 63 : ℕ) : ℝ) + ((Z ^ 63 : ℕ) : ℝ)) := by push_cast; ring
    rw [← this]; exact hnat'
  linarith

/-- **The compiler returns nothing with probability at most `16 c_N³ (N + p + 2)^4 2^{−m}`.** -/
theorem compile_fail_poly {N p : ℕ} (M : InMat N) (hN : 2 ≤ N) (hp : 1 ≤ p)
    {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) (m : ℕ) :
    Rnd.prob (compile N p M m) (fun o => o = none) ≤
      16 * (cN : ℝ) ^ 3 * ((N + p + 2 : ℕ) : ℝ) ^ 4 * (1 / 2) ^ m := by
  have hl := hlN N
  have h1 := compile_fail M hU₀ hM m
  have hn := nodes_le3 hl
  have hD := two_pow_qOf_le (N := N) (by omega)
  rw [← cN_def] at hD
  rw [Fintype.card_fin] at hn
  have hP := two_pow_kOf_le hp
  have hc : 1 ≤ cN * N := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by have := sixteen_le_cN; omega) (by omega))
  have hnat : 2 ^ (kOf p + 1) * (nodes (Fintype.card (Fin (qOf N)))
      (kk (Fintype.card (Fin (qOf N))) + 1) + 1) ≤ 16 * cN ^ 3 * (N + p + 2) ^ 4 := by
    rw [Fintype.card_fin]
    have h2 : nodes (qOf N) (kk (qOf N) + 1) + 1 ≤ 2 * (cN * N) ^ 3 := by
      have : (2 ^ qOf N) ^ 3 ≤ (cN * N) ^ 3 := Nat.pow_le_pow_left hD 3
      have : 1 ≤ (cN * N) ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    calc 2 ^ (kOf p + 1) * (nodes (qOf N) (kk (qOf N) + 1) + 1)
        ≤ (8 * p) * (2 * (cN * N) ^ 3) := Nat.mul_le_mul hP h2
      _ = 16 * cN ^ 3 * (p * N ^ 3) := by ring
      _ ≤ 16 * cN ^ 3 * ((N + p + 2) * (N + p + 2) ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3))
      _ = 16 * cN ^ 3 * (N + p + 2) ^ 4 := by ring
  have hnat' : ((2 ^ (kOf p + 1) : ℕ) : ℝ) * ((nodes (Fintype.card (Fin (qOf N)))
      (kk (Fintype.card (Fin (qOf N))) + 1) + 1 : ℕ) : ℝ) ≤
      16 * (cN : ℝ) ^ 3 * ((N + p + 2 : ℕ) : ℝ) ^ 4 := by
    have := (Nat.cast_le (α := ℝ)).2 hnat
    push_cast at this ⊢
    exact this
  have hm : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  calc Rnd.prob (compile N p M m) (fun o => o = none)
      ≤ ((2 ^ (kOf p + 1) : ℕ) : ℝ) * ((nodes (Fintype.card (Fin (qOf N)))
          (kk (Fintype.card (Fin (qOf N))) + 1) + 1 : ℕ) * (1 / 2) ^ m) := h1
    _ = (((2 ^ (kOf p + 1) : ℕ) : ℝ) * ((nodes (Fintype.card (Fin (qOf N)))
          (kk (Fintype.card (Fin (qOf N))) + 1) + 1 : ℕ) : ℝ)) * (1 / 2) ^ m := by ring
    _ ≤ 16 * (cN : ℝ) ^ 3 * ((N + p + 2 : ℕ) : ℝ) ^ 4 * (1 / 2) ^ m :=
        mul_le_mul_of_nonneg_right hnat' hm

/-- **Theorem 2.2.** The compiler `compile` (fair coins, charged bit operations) is a Las Vegas
algorithm with expected polynomial bit cost: for every `N ≥ 2`, `p ≥ 1` and complex dyadic `M`
with `‖M − U₀‖ ≤ 2^{−p−6}` for some unitary `U₀`, its expected bit cost is at most
`C (N + p + |M| + 2)^k` for every cap, it returns nothing with probability at most
`C (N + p + 2)^k 2^{−m}`, and every returned description decodes to a circuit with the bounds of
Eqs. (5)–(7) at `ℓ = p` and diamond error at most `2^{−p}` for every unitary `U` with
`‖M − U‖ ≤ 2^{−p−6}`. The only external input is the selection of Proposition 3.1(ii) for the core
of the family (A4), used for the circuit and not by the classical algorithm. -/
theorem compile_of_select (Csel : ℝ) (hsel : SelectWith KW Csel) : CompileSpec compile := by
  refine ⟨(cN : ℝ) ^ 350, Kup ((KW.raise (max KW.C Csel) (le_max_left _ _)).toScheme
      (selectFor_raise KW Csel hsel)), 420, by have := sixteen_le_cN; positivity, Kup_pos _, ?_⟩
  intro N p M hN hp U₀ hU₀ hM
  refine ⟨fun m => compile_ecost_poly M hN hp hU₀ hM m, fun m => ?_,
    fun m o ho => compile_sound Csel hsel M hN hp hU₀ hM m o ho⟩
  refine (compile_fail_poly M hN hp hU₀ hM m).trans ?_
  have hX : (1 : ℝ) ≤ ((N + p + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + p + 2)
  have h1 : ((N + p + 2 : ℕ) : ℝ) ^ 4 ≤ ((N + p + 2 : ℕ) : ℝ) ^ 420 :=
    pow_le_pow_right₀ hX (by norm_num)
  have h16 : (16 : ℝ) ≤ cN := by exact_mod_cast sixteen_le_cN
  have hc1 : (1 : ℝ) ≤ cN := by linarith
  have h2 : 16 * (cN : ℝ) ^ 3 ≤ (cN : ℝ) ^ 350 := by
    calc 16 * (cN : ℝ) ^ 3 ≤ (cN : ℝ) * (cN : ℝ) ^ 3 := by gcongr
      _ = (cN : ℝ) ^ 4 := by ring
      _ ≤ (cN : ℝ) ^ 350 := pow_le_pow_right₀ hc1 (by norm_num)
  have hm : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  have h0 : (0 : ℝ) ≤ ((N + p + 2 : ℕ) : ℝ) ^ 4 := by positivity
  calc 16 * (cN : ℝ) ^ 3 * ((N + p + 2 : ℕ) : ℝ) ^ 4 * (1 / 2) ^ m
      ≤ (cN : ℝ) ^ 350 * ((N + p + 2 : ℕ) : ℝ) ^ 420 * (1 / 2) ^ m := by gcongr

end Algo

end Graded
