import GradedSynthesis.Gen.InvLayNumSz
import GradedSynthesis.Gen.RootSel

/-!
# The counted sizes of the returned circuit (Theorem 2.2)

The generator of the description of the circuit returned by the compiler (`Root.selAmpR`) takes
the sizes `Root.SelN.of q k` of the selection circuit as a parameter: the number `q` of data
wires, the label width `k + 1`, the width of the program work register `concWork q`, the number
of temporaries of the root and the sizes `RtN.of` of the root (Section 7.5) at the height
`k_q + 1`. They are computed here by counted operations from the public data of the recursion
computed once (`Plan.planSetupC q`) and the grid exponent `gridExp q` (Eq. (133)):

* **`selNC`**, **`selNC_val`**: the counted sizes are `Root.SelN.of q k` (`q ≥ 4095`);
* `rtNOf_sz_le`, `rtNOf_sz_lt`: the numbers of the root are at most
  `2^18 C_root² 2^{7 l} 2^{Lr + Lc}`, below `2^Z` for `Z ≥ zIW l (Lr + Lc)`;
* **`selNC_cost_le`**: for `Z ≥ Zpl` and `Z ≥ zIW q (k + 1 + q + 1)`, linear in `q + k`, the
  cost is at most `(q + 1) (7 cAt q Z + (110 q + 150) U q Z) + 3 cAt q Z + 60 U q Z`.
-/

namespace Graded

namespace Gen

namespace Root

open Exec Graded.Level Graded.Level.Pub Graded.Level.RtSel Graded.Round

/-- **The counted sizes of the selection circuit of the compiler** (`Root.SelN.of q k`), from the
public data `D` of the layout `q` and the grid exponent `gE`: the split `L_r = (k + 1) − (k + 1)/2`,
`L_c = (k + 1)/2` of the label, the width and the inner label of the root call at the height
`k_q + 1` (read in `D`), the work and data wires of the programs (`cwdC`), the scratch of the
root call (`scCardC`) and the temporaries of the root, `oAux + 1 − nPW` from the offsets of the
root (`offR`). -/
def selNC (D : Plan.PubData) (gE q k : ℕ) : Cnt SelN := do
  let k1 ← addN k 1
  let Lc ← divC k1 2
  let Lr ← subC k1 Lc
  let h ← addN D.top 1
  let w ← Plan.widAtC D h
  let nLi ← Plan.LinAtC D h
  let cd ← IL.cwdC gE q h
  let nCX ← addN cd.1 cd.2
  let nb ← Gen.Level.nbOfR h
  let nSc ← IL.scCardC D gE q h Lr Lc 0
  let O ← offR ⟨Lr, Lc, w, nLi, nCX, nb, nSc⟩
  let o1 ← addN O.oAux 1
  let t ← subC o1 O.nPW
  pure ⟨q, k, cd.1, t, ⟨Lr, Lc, w, nLi, nCX, nb, nSc⟩⟩

/-- **The counted sizes are `Root.SelN.of q k`** (`q ≥ 4095`), on the public data computed by
`Plan.planSetupC q` and the grid exponent `gridExp q`. -/
theorem selNC_val {q : ℕ} (hq : 4095 ≤ q) (k : ℕ) :
    (selNC (Plan.planSetupC q).val (gridExp q) q k).val = SelN.of q k := by
  have ht : (Plan.planSetupC q).val.top = Depth.kk q := by
    rw [Plan.planSetupC_top hq, Plan.top_eq_kk hq]
  obtain ⟨vw, -, -, vLin, -, -, -, -, -⟩ := Plan.planNum_val hq (Depth.kk q + 1)
  simp only [selNC, val_bind, val_pure, addN_val, divC_val, subC_val, ht, vw, vLin,
    IL.cwdC_val, Gen.Level.nbOfR_val, IL.scCardC_val hq]
  have eN : (⟨(k + 1) - (k + 1) / 2, (k + 1) / 2, (plan q).wid (Depth.kk q + 1),
      (plan q).Lin (Depth.kk q + 1),
      Rk.card (CWt q (Depth.kk q + 1)) + Rk.card (CDt q (Depth.kk q + 1)),
      nbOf (Depth.kk q + 1),
      Rk.card (ScX (plan q) (Depth.kk q + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2) 0)⟩ : RtN) =
      RtN.of (plan q) (Depth.kk q + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2) (ScRt q (k + 1)) :=
    rfl
  rw [eN]
  have hAW := card_AW_eq (plan q) (Depth.kk q + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
    (ScRt q (k + 1))
  have hPW := card_PW (plan q) (Depth.kk q + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
    (ScRt q (k + 1))
  have e1 : Rk.card (AW (plan q) (Depth.kk q + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
      (ScRt q (k + 1))) = Rk.card (PW q (Depth.kk q + 1) ((k + 1) - (k + 1) / 2 + (k + 1) / 2)) +
        Rk.card (TWRt q (k + 1)) := rfl
  have e2 : Rk.card (TWRt q (k + 1)) = Fintype.card (TWRt q (k + 1)) := Rk.card_eq_fintypeCard
  have hW : Rk.card (CWt q (Depth.kk q + 1)) = concWork q := by
    rw [concWork, if_pos hq, Rk.card_eq_fintypeCard]
  have eO : (offR (RtN.of (plan q) (Depth.kk q + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
      (ScRt q (k + 1)))).val = rtOff (RtN.of (plan q) (Depth.kk q + 1) ((k + 1) - (k + 1) / 2)
        ((k + 1) / 2) (ScRt q (k + 1))) := rfl
  rw [eO, hW]
  unfold SelN.of
  generalize hn : Fintype.card (Fin q) = n
  obtain rfl : n = q := hn.symm.trans (Fintype.card_fin q)
  have ht : (rtOff (RtN.of (plan n) (Depth.kk n + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
      (ScRt n (k + 1)))).oAux + 1 - (rtOff (RtN.of (plan n) (Depth.kk n + 1)
        ((k + 1) - (k + 1) / 2) ((k + 1) / 2) (ScRt n (k + 1)))).nPW =
      Fintype.card (TWRt n (k + 1)) := by omega
  rw [ht]


section Size

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- **A crude bound of the sizes of the root** (Section 7.5): every number used by its offsets is
at most `2^18 C_root² 2^{7 l} 2^{Lr + Lc}` (`l ≥ 4095`). -/
theorem rtNOf_sz_le (Lr Lc : ℕ) :
    (RtN.of (plan l) (Depth.kk l + 1) Lr Lc (ScX (plan l) (Depth.kk l + 1) Lr Lc 0)).sz ≤
      2 ^ 18 * Level.Pub.CWroot ^ 2 * 2 ^ (7 * l) * 2 ^ (Lr + Lc) := by
  rw [RtN.sz_eq]
  have hScr := IL.card_ScX_bnd hl Lr Lc (Depth.kk l + 1) le_rfl 0
  have eT : 2 ^ 18 * Level.Pub.CWroot ^ 2 * 2 ^ (7 * l) * 2 ^ (Lr + Lc) =
      2 ^ 18 * (IL.wdB l ^ 2 * (2 ^ l) ^ 5 * (2 ^ Lr * 2 ^ Lc)) := by
    unfold IL.wdB
    rw [pow_add, show 7 * l = l * 7 by ring, pow_mul]
    ring
  rw [eT]
  have hW1 := IL.one_le_wdB hl
  have hD := IL.two_pow_le_wdB hl
  have hw := IL.wid_le_wdB hl (h := Depth.kk l + 1) le_rfl
  have hLin : (plan l).Lin (Depth.kk l + 1) = 0 := plan_Lin_top hl
  have hCX : Rk.card (CXh l (Depth.kk l + 1)) ≤ 2 ^ l := by
    have h1 := card_CXh_le hl (h := Depth.kk l + 1) (by omega)
    have h2 := IL.cube_le_pow2 hl
    have h3 : (l + 1) ^ 2 ≤ (l + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [Rk.card_eq_fintypeCard]
    omega
  have hnb : nbOf (Depth.kk l + 1) = 1 := rfl
  have hG := IL.labGro_le hl (h := Depth.kk l + 1) le_rfl
  have hP : 2 ^ (0 + IL.labGro l (Depth.kk l + 1)) ≤ 2 * 2 ^ l := by
    calc 2 ^ (0 + IL.labGro l (Depth.kk l + 1)) ≤ 2 ^ (l + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 * 2 ^ l := by rw [pow_succ]; ring
  have hk2 : Depth.kk l + 1 + 1 ≤ 2 ^ l := by
    have := Algo.kk_le hl
    have : l < 2 ^ l := Nat.lt_two_pow_self
    omega
  have s1 := Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ 16 * IL.wdB l ^ 2 * (2 ^ l) ^ 3) hk2)
    (Nat.mul_le_mul_left (2 ^ Lr * 2 ^ Lc) hP)
  have s2 : 2 ^ l * (2 ^ 16 * IL.wdB l ^ 2 * (2 ^ l) ^ 3) * (2 ^ Lr * 2 ^ Lc * (2 * 2 ^ l)) =
      2 ^ 17 * (IL.wdB l ^ 2 * (2 ^ l) ^ 5 * (2 ^ Lr * 2 ^ Lc)) := by ring
  have hLr : Lr < 2 ^ Lr := Nat.lt_two_pow_self
  have hLc : Lc < 2 ^ Lc := Nat.lt_two_pow_self
  have hA : 1 ≤ 2 ^ Lr := Nat.one_le_two_pow
  have hB : 1 ≤ 2 ^ Lc := Nat.one_le_two_pow
  have hD1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  simp only [RtN.of]
  rw [hLin, hnb]
  generalize Rk.card (ScX (plan l) (Depth.kk l + 1) Lr Lc 0) = S at hScr ⊢
  generalize Rk.card (CXh l (Depth.kk l + 1)) = C at hCX ⊢
  generalize (plan l).wid (Depth.kk l + 1) = w at hw ⊢
  generalize 2 ^ (0 + IL.labGro l (Depth.kk l + 1)) = G at *
  generalize 2 ^ Lr = A at *
  generalize 2 ^ Lc = B at *
  generalize 2 ^ l = D at *
  generalize IL.wdB l = W at *
  have x1 : A ≤ A * B := Nat.le_mul_of_pos_right A hB
  have x2 : B ≤ A * B := Nat.le_mul_of_pos_left B hA
  have hX1 : 1 ≤ A * B := hA.trans x1
  have x3 : B * (w + w + 1) ≤ A * B * (3 * W) := Nat.mul_le_mul x2 (by omega)
  have x4 : A * w ≤ A * B * W := Nat.mul_le_mul x1 hw
  have x5 : B * w ≤ A * B * W := Nat.mul_le_mul x2 hw
  have hWW : W ≤ W ^ 2 := Nat.le_self_pow (by norm_num) W
  have hW2 : 1 ≤ W ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hD5 : 1 ≤ D ^ 5 := Nat.one_le_pow _ _ (by omega)
  have t0 : 1 ≤ W ^ 2 * D ^ 5 := Nat.mul_le_mul hW2 hD5
  have t1 : A * B ≤ W ^ 2 * D ^ 5 * (A * B) := Nat.le_mul_of_pos_left _ t0
  have t2 : A * B * W ≤ W ^ 2 * D ^ 5 * (A * B) := by
    rw [mul_comm (A * B) W]
    exact Nat.mul_le_mul_right _ (hWW.trans (Nat.le_mul_of_pos_right _ hD5))
  have t3 : W ≤ W ^ 2 * D ^ 5 * (A * B) :=
    (hWW.trans (Nat.le_mul_of_pos_right _ hD5)).trans (Nat.le_mul_of_pos_right _ hX1)
  have t4 : 1 ≤ W ^ 2 * D ^ 5 * (A * B) := hW1.trans t3
  linarith

/-- The sizes of the root lie below `2^Z` for `Z ≥ zIW l (Lr + Lc)`. -/
theorem rtNOf_sz_lt (Lr Lc : ℕ) {Z : ℕ} (hZ : IL.zIW l (Lr + Lc) ≤ Z) :
    (RtN.of (plan l) (Depth.kk l + 1) Lr Lc (ScX (plan l) (Depth.kk l + 1) Lr Lc 0)).sz <
      2 ^ Z := by
  have h1 := rtNOf_sz_le hl Lr Lc
  have h2 : Level.Pub.CWroot < 2 ^ Nat.size Level.Pub.CWroot := Nat.lt_size_self _
  have h3 : Level.Pub.CWroot ^ 2 < (2 ^ Nat.size Level.Pub.CWroot) ^ 2 :=
    Nat.pow_lt_pow_left h2 (by norm_num)
  have h4 : 2 ^ 18 * Level.Pub.CWroot ^ 2 * 2 ^ (7 * l) * 2 ^ (Lr + Lc) <
      2 ^ 18 * (2 ^ Nat.size Level.Pub.CWroot) ^ 2 * 2 ^ (7 * l) * 2 ^ (Lr + Lc) := by
    have := mul_lt_mul_of_pos_left h3 (show 0 < 2 ^ 18 by positivity)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right this (by positivity)) (by positivity)
  have e : 2 ^ 18 * (2 ^ Nat.size Level.Pub.CWroot) ^ 2 * 2 ^ (7 * l) * 2 ^ (Lr + Lc) =
      2 ^ (2 * Nat.size Level.Pub.CWroot + 7 * l + (Lr + Lc) + 18) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    ring_nf
  have h5 : 2 ^ (2 * Nat.size Level.Pub.CWroot + 7 * l + (Lr + Lc) + 18) < 2 ^ Z :=
    Nat.pow_lt_pow_right (by norm_num) (by unfold IL.zIW at hZ; omega)
  omega

end Size

/-- The arithmetic of the cost bound of `selNC`. -/
private lemma selNC_arith {n1 n2 n3 n4 a5 a6 a7 n8 a9 a10 a11 n12 n13 cA U cb Q P S V : ℕ}
    (hn1 : n1 ≤ cb) (hn2 : n2 ≤ cb) (hn3 : n3 ≤ cb) (hn4 : n4 ≤ cb) (h5 : a5 ≤ cA)
    (h6 : a6 ≤ cA) (h7 : a7 ≤ V) (hn8 : n8 ≤ cb) (h9 : a9 ≤ cb) (h10 : a10 ≤ S + (cA + 30 * U))
    (h11 : a11 ≤ U) (hn12 : n12 ≤ cb) (hn13 : n13 ≤ cb) (hS : S ≤ P) (hV : V + 7 * cA ≤ Q)
    (hc : 8 * cb ≤ 29 * U) :
    n1 + (n2 + (n3 + (n4 + (a5 + (a6 + (a7 + (n8 + (a9 + (a10 + (a11 + (n12 + (n13 + 0)))))))))))) ≤
      P + Q + (3 * cA + 60 * U) := by
  linarith

section Cost

variable {q Z : ℕ} (hq : 4095 ≤ q)
include hq

/-- **The cost of the sizes of the returned circuit**: at most
`(q + 1) (7 cAt q Z + (110 q + 150) U q Z) + 3 cAt q Z + 60 U q Z` when `Z ≥ Zpl` and
`Z ≥ zIW q (k + 1 + q + 1)` (`zIW q L = 2 size(C_root) + 7 q + L + 19`). -/
theorem selNC_cost_le (k : ℕ)
    (hZ : Plan.Zpl Level.Pub.sc.q Level.Pub.sharpK q ≤ Z ∧ IL.zIW q (k + 1 + q + 1) ≤ Z) :
    (selNC (Plan.planSetupC q).val (gridExp q) q k).cost ≤
      (q + 1) * (7 * Plan.cAt q Z + (110 * q + 150) * Plan.U q Z) +
        (3 * Plan.cAt q Z + 60 * Plan.U q Z) := by
  obtain ⟨hZ1, hX⟩ := hZ
  have ht : (Plan.planSetupC q).val.top = Depth.kk q := by
    rw [Plan.planSetupC_top hq, Plan.top_eq_kk hq]
  obtain ⟨vw, -, -, vLin, -, -, -, -, -⟩ := Plan.planNum_val hq (Depth.kk q + 1)
  have hZ16 := Plan.Zpl_16 hq hZ1
  have hkk := Algo.kk_le hq
  have hLL : (k + 1) - (k + 1) / 2 + (k + 1) / 2 = k + 1 := by omega
  have hsz := rtNOf_sz_lt hq ((k + 1) - (k + 1) / 2) ((k + 1) / 2) (Z := Z)
    (by unfold IL.zIW at hX ⊢; omega)
  simp only [selNC, cost_bind, cost_pure, addN_val, addN_cost, divC_val, divC_cost,
    subC_val, subC_cost, ht, vw, vLin, IL.cwdC_val, Gen.Level.nbOfR_val, IL.scCardC_val hq]
  have hk1 : k + 1 < 2 ^ Z := by
    have : k + 1 < Z := by unfold IL.zIW at hX; omega
    exact this.trans Nat.lt_two_pow_self
  have n1 : cN k 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have n2 : cN (k + 1) 2 ≤ cB Z := cN_le_cB hk1 (Plan.Zpl_lt hq hZ1 (by omega))
  have n3 : cN (k + 1) ((k + 1) / 2) ≤ cB Z := cN_le_cB hk1 (by omega)
  have n4 : cN (Depth.kk q) 1 ≤ cB Z :=
    cN_le_cB (Plan.Zpl_lt hq hZ1 (by omega)) (Plan.Zpl_lt hq hZ1 (by omega))
  have c5 : (Plan.widAtC (Plan.planSetupC q).val (Depth.kk q + 1)).cost ≤ Plan.cAt q Z := by
    rw [Plan.planSetupC_val]; exact Plan.widAtC_cost_le hq hZ1 le_rfl
  have c6 : (Plan.LinAtC (Plan.planSetupC q).val (Depth.kk q + 1)).cost ≤ Plan.cAt q Z := by
    rw [Plan.planSetupC_val]; exact Plan.LinAtC_cost_le hq hZ1 le_rfl
  have c7 := IL.cwdC_cost_le hq hZ1 (Depth.kk q + 1) (by omega)
  have hCX : Rk.card (CWt q (Depth.kk q + 1)) + Rk.card (CDt q (Depth.kk q + 1)) < 2 ^ Z := by
    have h1 := card_CXh_le hq (h := Depth.kk q + 1) (by omega)
    have e : Fintype.card (CXh q (Depth.kk q + 1)) =
        Fintype.card (CWt q (Depth.kk q + 1)) + Fintype.card (CDt q (Depth.kk q + 1)) :=
      Fintype.card_sum
    rw [Rk.card_eq_fintypeCard, Rk.card_eq_fintypeCard]
    have h2 := IL.cube_le_pow2 hq
    have h3 : (q + 1) ^ 2 ≤ (q + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h4 : 2 ^ q < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have n8 : cN (Rk.card (CWt q (Depth.kk q + 1))) (Rk.card (CDt q (Depth.kk q + 1))) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have c9 := Gen.Level.nbOfR_cost_le (Z := Z) (Depth.kk q + 1) (Plan.Zpl_lt hq hZ1 (by omega))
  have c10 := IL.scCardC_cost_le' hq hZ1 (h := Depth.kk q + 1) le_rfl ((k + 1) - (k + 1) / 2)
    ((k + 1) / 2) 0 (by unfold IL.zIW at hX ⊢; omega)
  have c11 : (offR ⟨(k + 1) - (k + 1) / 2, (k + 1) / 2, (plan q).wid (Depth.kk q + 1),
      (plan q).Lin (Depth.kk q + 1),
      Rk.card (CWt q (Depth.kk q + 1)) + Rk.card (CDt q (Depth.kk q + 1)),
      nbOf (Depth.kk q + 1),
      Rk.card (ScX (plan q) (Depth.kk q + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2) 0)⟩).cost ≤
      Plan.U q Z := by
    refine (offR_cost_le _ hsz).trans ?_
    show ((k + 1) - (k + 1) / 2 + (k + 1) / 2 + 27) * cB Z ≤ _
    rw [hLL]
    exact Plan.le_U_of_le (by unfold IL.zIW at hX; omega)
  have hszN : (⟨(k + 1) - (k + 1) / 2, (k + 1) / 2, (plan q).wid (Depth.kk q + 1),
      (plan q).Lin (Depth.kk q + 1),
      Rk.card (CWt q (Depth.kk q + 1)) + Rk.card (CDt q (Depth.kk q + 1)),
      nbOf (Depth.kk q + 1),
      Rk.card (ScX (plan q) (Depth.kk q + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2) 0)⟩ :
        RtN).sz < 2 ^ Z := hsz
  generalize (⟨(k + 1) - (k + 1) / 2, (k + 1) / 2, (plan q).wid (Depth.kk q + 1),
      (plan q).Lin (Depth.kk q + 1),
      Rk.card (CWt q (Depth.kk q + 1)) + Rk.card (CDt q (Depth.kk q + 1)),
      nbOf (Depth.kk q + 1),
      Rk.card (ScX (plan q) (Depth.kk q + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2) 0)⟩ :
        RtN) = N at hszN c11 ⊢
  have eO : (offR N).val = rtOff N := rfl
  rw [eO]
  have hlt := (rtOff_lt_sz N).2.2.2.2.2
  have e1 := rtOff_oRes N
  have e2 := rtOff_oA N
  have e3 := rtOff_nPW N
  have e4 : N.sz = (rtOff N).oAux + 1 + N.nb := rfl
  have n12 : cN (rtOff N).oAux 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have n13 : cN ((rtOff N).oAux + 1) (rtOff N).nPW ≤ cB Z := cN_le_cB (by omega) (by omega)
  have hS : (Depth.kk q + 1) * (7 * Plan.cAt q Z + (110 * (Depth.kk q + 1) + 150) * Plan.U q Z) ≤
      q * (7 * Plan.cAt q Z + (110 * q + 150) * Plan.U q Z) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have hV : (110 * (Depth.kk q + 1) + 11) * Plan.U q Z + 7 * Plan.cAt q Z ≤
      7 * Plan.cAt q Z + (110 * q + 150) * Plan.U q Z := by
    have := Nat.mul_le_mul_right (Plan.U q Z) (show 110 * (Depth.kk q + 1) + 11 ≤ 110 * q + 150 by
      omega)
    omega
  have hc : 8 * cB Z ≤ 29 * Plan.U q Z := by
    have := Plan.cB_le_U q Z
    omega
  have e : (q + 1) * (7 * Plan.cAt q Z + (110 * q + 150) * Plan.U q Z) =
      q * (7 * Plan.cAt q Z + (110 * q + 150) * Plan.U q Z) +
        (7 * Plan.cAt q Z + (110 * q + 150) * Plan.U q Z) := by ring
  rw [e]
  exact selNC_arith n1 n2 n3 n4 c5 c6 c7 n8 c9 c10 c11 n12 n13 hS hV hc

end Cost

end Root

end Gen

end Graded
