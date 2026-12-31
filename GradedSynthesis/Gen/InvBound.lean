import GradedSynthesis.Gen.InvCostI

/-!
# Crude bounds of the size and the cost of an invocation (Theorem 2.2)

Under one crude bound `B` of the numbers of an invocation (`IBase S Z B`: the label widths, the
supply's numbers, the colour and word numbers, `Z` and the powers of two that the bounds use),
the size bound and the cost bound of the description of an invocation are at most a constant
times `(B + 1)^e` times `2^{Li}`, linear in `2^{Li}`:

* **`sizeI_le`**: `sizeI S Z ≤ 7000 (B + 1)^6 2^{Li}`;
* `preB_le`, `supCost_le`, `wordC_le`, `slotLoc_le`, `prepC_le`: the parts of the cost bound;
* **`invE_le`**, **`invA_le`**: `invA S Z cR cD cT cQ ≤ 3300000 (B + 1)^7 (cR + cD + cT + cQ +
  cB Z + 1) 2^{Li}`; **`invN_le`**: `invN S Z cD cT cQ ≤ 6600000 (B + 1)^7 (cD + cT + cQ + cB Z
  + 1) 2^{Li}`.

Each bound replaces every number by `B + 1` (monotonicity, `gcongr`) and bounds the resulting
polynomial in `B + 1`, `2^{Li}` and the cost sum by its leading term.
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace InvG

open Exec Graded.Level Graded.Round Graded.Depth Graded.Prog Graded.Supply Graded.Bank

/-- **Crude bounds of the numbers of an invocation** by one number `B`: the label widths, the
supply's numbers, the colour and word numbers, `Z`, and the powers of two that the bounds use. -/
structure IBase (S : ISz) (Z B : ℕ) : Prop where
  Lr : S.Lr ≤ B
  Lc : S.Lc ≤ B
  Li : S.Li ≤ B
  Lin1 : S.Lin1 ≤ B
  M : S.M ≤ B
  q : S.q ≤ B
  nb : S.nb ≤ B
  w : S.w ≤ B
  Rb : S.Rb ≤ B
  rk : S.rk ≤ B
  g : S.g ≤ B
  k : S.k ≤ B
  hc : S.hc ≤ B
  jc : S.jc ≤ B
  nCW : S.nCW ≤ B
  nw : S.nw ≤ B
  rS : S.rS ≤ B
  t : S.t ≤ B
  u : S.u ≤ B
  β : S.β ≤ B
  cwh : S.cw.h ≤ B
  cwj : S.cw.j ≤ B
  cwn : S.cw.wn ≤ B
  Z : Z ≤ B
  pLr : 2 ^ S.Lr ≤ B
  pLc : 2 ^ S.Lc ≤ B
  pLin1 : 2 ^ S.Lin1 ≤ B
  phc : 2 ^ S.hc ≤ B
  pg : 2 ^ S.g ≤ B
  pk : 2 ^ S.k ≤ B
  prk : 2 ^ S.rk ≤ B
  nEv : Supply.nEv S.q (S.nb * 2 ^ S.hc) ≤ B
  anc : BatchW.ancN S.rk S.Rb ≤ B
  pW : 2 ^ (2 * (S.u + S.β)) ≤ B

/-- **A crude bound of the size bound of an invocation**: `7000 (B + 1)^6 2^{Li}`. -/
theorem sizeI_le (S : ISz) (Z B : ℕ) (hB : IBase S Z B) :
    sizeI S Z ≤ 7000 * (B + 1) ^ 6 * 2 ^ S.Li := by
  obtain ⟨hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS, ht, hu,
    hβ, hcwh, hcwj, hcwn, hZ, hpLr, hpLc, hpLin1, hphc, hpg, hpk, hprk, hnEv, hanc, -⟩ := hB
  simp only [sizeI, supSz, ruleSz, wordSz, wSz, slotSz, pcB, qcB, CWgO.ofN, SupN.m,
    Nat.add_sub_cancel_left, pow_succ, pow_add]
  refine le_trans (b :=
    2 * (2 ^ S.Li * (B + 1) * 2 * 2 + (B + 1) * (2 ^ S.Li * (B + 1) * 2)) + 13 + (2 * ((B + 1) *
      2 + ((B + 1) * 2)) + (B + 1) * (B + 1) * 3 * ((B + 1) + (B + 1)) + 2 * (6 * ((B + 1) * (B
      + 1)) + (B + 1) * (B + 1) * ((B + 1) + (B + 1)) * (3 * ((B + 1) * (B + 1)) + 2 * (B + 1)))
      + 2 * (2 * ((B + 1) * (B + 1)) + (B + 1) * (B + 1) + 2 * ((B + 1) * (2 * (B + 1) + 6 * ((B
      + 1) * (B + 1)) + 3 * (B + 1)))) + 3 * ((B + 1) * (B + 1) * (3 * ((B + 1) + (B + 1)))) +
      ((B + 1) * (B + 1) + (B + 1) * (B + 1) + ((B + 1) * (B + 1) + (B + 1) * (B + 1)) + ((B +
      1) * 2 ^ S.Li * ((B + 1) * ((B + 1) * (B + 1) + (B + 1) * (B + 1) + 1)) * ((B + 1) * (B +
      1) + (B + 1) * (B + 1) + 1) + ((B + 1) + (B + 1) + (B + 1) + 2 * ((B + 1) * (B + 1) + (B +
      1) * (B + 1)) + 4) + (B + 1) * ((B + 1) * (2 ^ S.Li * (((B + 1) * (B + 1) + (B + 1) * (B +
      1)) * ((B + 1) * (B + 1) + (B + 1) * (B + 1))))) + ((B + 1) * 2 ^ S.Li + (B + 1) + (B + 1)
      * ((B + 1) * (B + 1) + (B + 1) * (B + 1) + 1) + ((B + 1) * (B + 1) + (B + 1) * (B + 1)) +
      ((B + 1) * (B + 1) + (B + 1) * (B + 1))) * ((B + 1) + 1) + (B + 1) + (B + 1)) + 1) + 16) +
      52 + 2 * (2 * (6 * ((B + 1) * (2 ^ S.Li * (B + 1) * 2) * ((B + 1) * (B + 1))) + (B + 1) *
      (B + 1)) + ((8 * (B + 1) + 1) * (2 * (2 * (2 * (B + 1) * (3 * ((B + 1) + (B + 1)) * ((B +
      1) + (B + 1)) + ((B + 1) + (B + 1)))) + 1) + ((B + 1) + (B + 1))) + 8) + 3) + ((B + 1) *
      (3 * (3 * (2 * (8 * (B + 1) + 1) + 1 + (21 * (B + 1) + 7 * (B + 1) + 198)) + 3 * (21 * (B
      + 1) + 7 * (B + 1) + 203) + 4) + 4 + 2 * (B + 1) + 4 + 3 + 2 * (8 * ((B + 1) + (B + 1)) +
      14) + 4) + (B + 1) + 1)) ?_ ?_
  · gcongr <;> first | omega | exact (Nat.sub_le _ _).trans (by gcongr; omega)
  · have hX : 1 ≤ 2 ^ S.Li := Nat.one_le_two_pow
    generalize 2 ^ S.Li = X at *
    have hY : 1 ≤ B + 1 := by omega
    generalize B + 1 = Y at *
    have f00 : Y ^ 0 ≤ Y ^ 6 * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 6)).trans (Nat.le_mul_of_pos_right _ hX)
    have f01 : Y ^ 0 * X ≤ Y ^ 6 * X :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 6))
    have f10 : Y ^ 1 ≤ Y ^ 6 * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 6)).trans (Nat.le_mul_of_pos_right _ hX)
    have f11 : Y ^ 1 * X ≤ Y ^ 6 * X :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 6))
    have f20 : Y ^ 2 ≤ Y ^ 6 * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 6)).trans (Nat.le_mul_of_pos_right _ hX)
    have f21 : Y ^ 2 * X ≤ Y ^ 6 * X :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 6))
    have f30 : Y ^ 3 ≤ Y ^ 6 * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 6)).trans (Nat.le_mul_of_pos_right _ hX)
    have f31 : Y ^ 3 * X ≤ Y ^ 6 * X :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 6))
    have f40 : Y ^ 4 ≤ Y ^ 6 * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 6)).trans (Nat.le_mul_of_pos_right _ hX)
    have f41 : Y ^ 4 * X ≤ Y ^ 6 * X :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 6))
    have f50 : Y ^ 5 ≤ Y ^ 6 * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 6)).trans (Nat.le_mul_of_pos_right _ hX)
    have f51 : Y ^ 5 * X ≤ Y ^ 6 * X :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 6))
    have f60 : Y ^ 6 ≤ Y ^ 6 * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 6)).trans (Nat.le_mul_of_pos_right _ hX)
    have f61 : Y ^ 6 * X ≤ Y ^ 6 * X :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 6))
    ring_nf
    ring_nf at f00 f10 f20 f30 f40 f50 f60 f01
    ring_nf at f11 f21 f31 f41 f51 f61
    linarith

lemma cB_succ_le (Z : ℕ) : cB (Z + 1) ≤ 9 * cB Z := by
  unfold cB
  calc 4 * (2 * (Z + 1) + 1) ^ 2 ≤ 4 * (3 * (2 * Z + 1)) ^ 2 := by gcongr; omega
    _ = 9 * (4 * (2 * Z + 1) ^ 2) := by ring

/-- The cost bound of the bank preparation of an invocation, crudely. -/
theorem preB_le (S : ISz) (Z c cD cT cQ B : ℕ) (hB : IBase S Z B) :
    Gen.Bank.preB S.M S.Rb (Supply.nEv S.q (S.nb * 2 ^ S.hc)) S.w S.rk Z (bkC Z c + cD) ≤
      1000000 * (B + 1) ^ 7 * (c + cD + cT + cQ + cB Z + 1) * 2 ^ S.Li := by
  have hB' := hB
  obtain ⟨hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS, ht, hu,
    hβ, hcwh, hcwj, hcwn, hZ, hpLr, hpLc, hpLin1, hphc, hpg, hpk, hprk, hnEv, hanc, hpW⟩ := hB
  have hcB := cB_succ_le Z
  simp only [Gen.Bank.preB, Gen.Bank.loadsB, Gen.Bank.ancTabB, Gen.Bank.swSetB, Gen.Bank.enSetB,
    Gen.Bank.planeB, bkC, pow_succ]
  refine le_trans (b :=
    (B + 1) * (c + cD + cT + cQ + cB Z + 1) + 5 * (c + cD + cT + cQ + cB Z + 1) + ((B + 1) * (c +
      cD + cT + cQ + cB Z + 1) + (B + 1) * ((B + 1) * (c + cD + cT + cQ + cB Z + 1) + 2 * (B + 1)
      + 1) + 2 * ((B + 1) * (B + 1) * (4 * (53 * (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ
      + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1)) + 3 * (c + cD +
      cT + cQ + cB Z + 1) + 3)) + ((B + 1) * (c + cD + cT + cQ + cB Z + 1) + (B + 1) * ((B + 1) *
      (c + cD + cT + cQ + cB Z + 1) + (B + 1) * ((c + cD + cT + cQ + cB Z + 1) + 1) + 2 * (120 *
      (((B + 1) + 1) ^ 0 * ((B + 1) + 1) * ((B + 1) + 1) * ((B + 1) + 1) * ((B + 1) + 1)) * ((B +
      1) + 1 + (c + cD + cT + cQ + cB Z + 1) + (53 * (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT
      + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (53 * (c
      + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) +
      (c + cD + cT + cQ + cB Z + 1)))) + ((B + 1) * (c + cD + cT + cQ + cB Z + 1) + (((B + 1) + (B
      + 1)) * (c + cD + cT + cQ + cB Z + 1) + (B + 1) * ((B + 1) + (53 * (c + cD + cT + cQ + cB Z
      + 1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ +
      cB Z + 1)) + (53 * (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD +
      cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1)) + (B + 1) * (2 * (c + cD + cT + cQ + cB
      Z + 1) + 2) + 1))) + 800 * (B + 1) * (((B + 1) + 1) ^ 0 * ((B + 1) + 1) * ((B + 1) + 1) *
      ((B + 1) + 1) * ((B + 1) + 1) * ((B + 1) + 1)) * ((c + cD + cT + cQ + cB Z + 1) + 1) + ((B +
      1) * (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (B + 1) * (B + 1) * ((c
      + cD + cT + cQ + cB Z + 1) + 1))) + 2 * (120 * (((B + 1) + 1) ^ 0 * ((B + 1) + 1) * ((B + 1)
      + 1) * ((B + 1) + 1) * ((B + 1) + 1)) * ((B + 1) + 1 + (c + cD + cT + cQ + cB Z + 1) + (53 *
      (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z +
      1) + (c + cD + cT + cQ + cB Z + 1) + (53 * (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ
      + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1)))) + ((B + 1) *
      (c + cD + cT + cQ + cB Z + 1) + (B + 1) * (c + cD + cT + cQ + cB Z + 1) + (B + 1) * (3 * ((B
      + 1) * (53 * (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT +
      cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + 2 * (c + cD + cT + cQ + cB Z + 1) + (B + 1)
      + 1) + 1) + 4)) + ((c + cD + cT + cQ + cB Z + 1) + 3 * (B + 1) * ((c + cD + cT + cQ + cB Z +
      1) + 1))) + (3 * ((B + 1) * (B + 1)) + 3 * (B + 1) + (B + 1) + 4) + 1)) + ((B + 1) * (c + cD
      + cT + cQ + cB Z + 1) + 5 * (c + cD + cT + cQ + cB Z + 1)) + ((B + 1) * (c + cD + cT + cQ +
      cB Z + 1) + (B + 1) * (53 * (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) +
      (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + ((B + 1) * (c + cD + cT + cQ
      + cB Z + 1) + (B + 1) * ((B + 1) + (B + 1) + 1) + (B + 1) * (53 * (c + cD + cT + cQ + cB Z +
      1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB
      Z + 1) + 1)) + 2 * (B + 1) + 1)) + ((B + 1) * (B + 1) + 1 + ((B + 1) * (B + 1) + 1))) + 2 *
      ((B + 1) * ((c + cD + cT + cQ + cB Z + 1) + ((B + 1) + (B + 1) + (B + 1) * (B + 1) + 1) *
      (12 * (53 * (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT +
      cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + 3 * (c + cD + cT + cQ + cB Z + 1)) + 6 *
      ((B + 1) + 1) * ((c + cD + cT + cQ + cB Z + 1) + 1) + 20) + 2 * (B + 1) + 6 * ((B + 1) * (B
      + 1)) + 3 * (B + 1) + 1)) + (2 * ((B + 1) * (B + 1)) + (B + 1) * (B + 1) + 1) + (2 * ((B +
      1) * (B + 1)) + (B + 1) * (B + 1) + (B + 1) * (2 * (B + 1) + 6 * ((B + 1) * (B + 1)) + 3 *
      (B + 1)) + 1)) ?_ ?_
  · gcongr <;> omega
  · have hX : 1 ≤ 2 ^ S.Li := Nat.one_le_two_pow
    have hT : 1 ≤ (c + cD + cT + cQ + cB Z + 1) := by omega
    generalize 2 ^ S.Li = X at *
    generalize (c + cD + cT + cQ + cB Z + 1) = T at *
    have hY : 1 ≤ B + 1 := by omega
    generalize B + 1 = Y at *
    have f00 : Y ^ 0 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f0x : Y ^ 0 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f0t : Y ^ 0 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f0xt : Y ^ 0 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7)))
    have f10 : Y ^ 1 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f1x : Y ^ 1 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f1t : Y ^ 1 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f1xt : Y ^ 1 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7)))
    have f20 : Y ^ 2 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f2x : Y ^ 2 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f2t : Y ^ 2 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f2xt : Y ^ 2 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7)))
    have f30 : Y ^ 3 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f3x : Y ^ 3 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f3t : Y ^ 3 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f3xt : Y ^ 3 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7)))
    have f40 : Y ^ 4 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f4x : Y ^ 4 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f4t : Y ^ 4 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f4xt : Y ^ 4 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7)))
    have f50 : Y ^ 5 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f5x : Y ^ 5 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f5t : Y ^ 5 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f5xt : Y ^ 5 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7)))
    have f60 : Y ^ 6 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f6x : Y ^ 6 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f6t : Y ^ 6 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f6xt : Y ^ 6 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7)))
    have f70 : Y ^ 7 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 7 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f7x : Y ^ 7 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 7 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f7t : Y ^ 7 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 7 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f7xt : Y ^ 7 * X * T ≤ Y ^ 7 * T * X := le_of_eq (by ring)
    ring_nf
    ring_nf at f00 f0x f0t f0xt f10 f1x f1t f1xt
    ring_nf at f20 f2x f2t f2xt f30 f3x f3t f3xt
    ring_nf at f40 f4x f4t f4xt f50 f5x f5t f5xt
    ring_nf at f60 f6x f6t f6xt f70 f7x f7t f7xt
    linarith

/-- The cost bound of the supply stage of an invocation, crudely. -/
theorem supCost_le (S : ISz) (Z c cD cT cQ B : ℕ) (hB : IBase S Z B) :
    supCost ⟨S.Lr, S.Lc, S.Li, S.M, S.q, S.nb, 2 ^ S.hc, S.w, S.Rb, S.rk, S.g, S.k⟩ Z c cD cQ ≤
      1010000 * (B + 1) ^ 7 * (c + cD + cT + cQ + cB Z + 1) * 2 ^ S.Li := by
  have hB' := hB
  obtain ⟨hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS, ht, hu,
    hβ, hcwh, hcwj, hcwn, hZ, hpLr, hpLc, hpLin1, hphc, hpg, hpk, hprk, hnEv, hanc, hpW⟩ := hB
  have hcB := cB_succ_le Z
  simp only [supCost, ruleC, SupN.m, pow_succ]
  refine le_trans (b :=
    4 * (c + cD + cT + cQ + cB Z + 1) + ((B + 1) * 2 * ((c + cD + cT + cQ + cB Z + 1) + ((c + cD +
      cT + cQ + cB Z + 1) + ((c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1))) + ((B
      + 1) + 1) * (8 * (c + cD + cT + cQ + cB Z + 1) + 8)) + (B + 1) * 2 * ((c + cD + cT + cQ + cB
      Z + 1) + ((c + cD + cT + cQ + cB Z + 1) + ((c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ
      + cB Z + 1))) + ((B + 1) + 1) * (8 * (c + cD + cT + cQ + cB Z + 1) + 8)) + (B + 1) * 2) +
      ((B + 1) * 2 + ((B + 1) * 2)) + ((B + 1) * (B + 1) + 1) * ((B + 1) + (B + 1) + 1) * (60 * (c
      + cD + cT + cQ + cB Z + 1) + 3 * (c + cD + cT + cQ + cB Z + 1) + 20) + ((B + 1) * (B + 1) +
      1) * (((B + 1) + 1) * ((B + 1) + 1)) * ((B + 1) + (B + 1) + 1) * (150 * (c + cD + cT + cQ +
      cB Z + 1) + 15 * (c + cD + cT + cQ + cB Z + 1) + 60) + (6 * ((B + 1) * (B + 1)) + (B + 1) *
      (B + 1) * ((B + 1) + (B + 1)) * (3 * ((B + 1) * (B + 1)) + 2 * (B + 1))) + 12 * (c + cD + cT
      + cQ + cB Z + 1) + (1000000 * (B + 1) ^ 7 * (c + cD + cT + cQ + cB Z + 1) * 2 ^ S.Li) + (2 *
      ((B + 1) * (B + 1)) + (B + 1) * (B + 1) + 2 * ((B + 1) * (2 * (B + 1) + 6 * ((B + 1) * (B +
      1)) + 3 * (B + 1)))) + (c + cD + cT + cQ + cB Z + 1) + (((B + 1) * (B + 1) + (B + 1) * (B +
      1)) * ((c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + 1) + (((B + 1) * (B +
      1) + (B + 1) * (B + 1)) * ((c + cD + cT + cQ + cB Z + 1) + (5 * (c + cD + cT + cQ + cB Z +
      1) + (55 * (c + cD + cT + cQ + cB Z + 1))) + 1) + ((c + cD + cT + cQ + cB Z + 1) + ((B + 1)
      + (B + 1) + (B + 1)) * (c + cD + cT + cQ + cB Z + 1) + 3 * (c + cD + cT + cQ + cB Z + 1) +
      (B + 1) * 2 ^ S.Li * ((c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + 1) +
      (B + 1) * ((c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + 1) + (B + 1) *
      ((B + 1) * (B + 1) + (B + 1) * (B + 1) + 1) * ((c + cD + cT + cQ + cB Z + 1) + (c + cD + cT
      + cQ + cB Z + 1) + 1) + (c + cD + cT + cQ + cB Z + 1) + ((B + 1) * (B + 1) + (B + 1) * (B +
      1)) * ((c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + 1) + (c + cD + cT +
      cQ + cB Z + 1) + ((B + 1) * (B + 1) + (B + 1) * (B + 1)) * ((c + cD + cT + cQ + cB Z + 1) +
      (5 * (c + cD + cT + cQ + cB Z + 1) + (55 * (c + cD + cT + cQ + cB Z + 1))) + 1)))) + (c + cD
      + cT + cQ + cB Z + 1) + (3 * (c + cD + cT + cQ + cB Z + 1) + (B + 1) * (B + 1) * (3 * ((B +
      1) + (B + 1))) * ((c + cD + cT + cQ + cB Z + 1) + (2 * (c + cD + cT + cQ + cB Z + 1) + 6 *
      (c + cD + cT + cQ + cB Z + 1) + 1) + (18 * (c + cD + cT + cQ + cB Z + 1) + 2 * (13 * (c + cD
      + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1)) + 6 * (c + cD + cT + cQ + cB Z + 1) +
      1) + 7))) ?_ ?_
  · gcongr <;> first | omega | (unfold bkC; omega) | exact preB_le S Z c cD cT cQ B hB'
  · have hX : 1 ≤ 2 ^ S.Li := Nat.one_le_two_pow
    have hT : 1 ≤ (c + cD + cT + cQ + cB Z + 1) := by omega
    generalize 2 ^ S.Li = X at *
    generalize (c + cD + cT + cQ + cB Z + 1) = T at *
    have hY : 1 ≤ B + 1 := by omega
    generalize B + 1 = Y at *
    have f00 : Y ^ 0 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f0x : Y ^ 0 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f0t : Y ^ 0 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f0xt : Y ^ 0 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7)))
    have f10 : Y ^ 1 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f1x : Y ^ 1 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f1t : Y ^ 1 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f1xt : Y ^ 1 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7)))
    have f20 : Y ^ 2 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f2x : Y ^ 2 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f2t : Y ^ 2 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f2xt : Y ^ 2 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7)))
    have f30 : Y ^ 3 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f3x : Y ^ 3 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f3t : Y ^ 3 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f3xt : Y ^ 3 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7)))
    have f40 : Y ^ 4 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f4x : Y ^ 4 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f4t : Y ^ 4 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f4xt : Y ^ 4 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7)))
    have f50 : Y ^ 5 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f5x : Y ^ 5 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f5t : Y ^ 5 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f5xt : Y ^ 5 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7)))
    have f60 : Y ^ 6 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f6x : Y ^ 6 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f6t : Y ^ 6 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f6xt : Y ^ 6 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7)))
    have f70 : Y ^ 7 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 7 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f7x : Y ^ 7 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 7 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f7t : Y ^ 7 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 7 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f7xt : Y ^ 7 * X * T ≤ Y ^ 7 * T * X := le_of_eq (by ring)
    ring_nf
    ring_nf at f00 f0x f0t f0xt f10 f1x f1t f1xt
    ring_nf at f20 f2x f2t f2xt f30 f3x f3t f3xt
    ring_nf at f40 f4x f4t f4xt f50 f5x f5t f5xt
    ring_nf at f60 f6x f6t f6xt f70 f7x f7t f7xt
    linarith

/-- The cost bound of a basis word of an invocation, crudely. -/
theorem wordC_le (S : ISz) (Z c cD cT cQ B : ℕ) (hB : IBase S Z B) :
    wordC S.u S.β S.t S.Lr S.Lc (S.Li + S.Lin1 + 1) S.rS Z cT c ≤
      1120000 * (B + 1) ^ 7 * (c + cD + cT + cQ + cB Z + 1) * 2 ^ S.Li := by
  have hB' := hB
  obtain ⟨hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS, ht, hu,
    hβ, hcwh, hcwj, hcwn, hZ, hpLr, hpLc, hpLin1, hphc, hpg, hpk, hprk, hnEv, hanc, hpW⟩ := hB
  have hcB := cB_succ_le Z
  simp only [wordC, readC, pow_succ, pow_add]
  refine le_trans (b :=
    (6 * (B + 1) + 3) * (c + cD + cT + cQ + cB Z + 1) + (((B + 1) * (2 ^ S.Li * (B + 1) * 2) + (B
      + 1) * (B + 1)) * (c + cD + cT + cQ + cB Z + 1) + (B + 1) * (2 ^ S.Li * (B + 1) * 2) * (2 *
      (B + 1) + 1) + (B + 1) * (2 ^ S.Li * (B + 1) * 2) * ((B + 1) * (B + 1) * ((B + 1) * (2 * (4
      * (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1)) + 3) + (c + cD + cT + cQ +
      cB Z + 1) + 2) + (2 * ((B + 1) * (B + 1)) + 4) * ((c + cD + cT + cQ + cB Z + 1) + 5) + (B +
      1) * (4 * ((B + 1) * (B + 1)) + 8) + 1)) + (((B + 1) + 1) * (c + cD + cT + cQ + cB Z + 1) +
      (B + 1) * (B + 1) * (3 * (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (c
      + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + 1)) + (6 * ((B + 1) * (2 ^ S.Li
      * (B + 1) * 2) * ((B + 1) * (B + 1))) + (B + 1) * (B + 1) + 2) + ((c + cD + cT + cQ + cB Z +
      1) + 1 + ((c + cD + cT + cQ + cB Z + 1) + (B + 1) * 2 * 2 * 64 * (((B + 1) + (B + 1) + 3) ^
      0 * ((B + 1) + (B + 1) + 3) * ((B + 1) + (B + 1) + 3) * ((B + 1) + (B + 1) + 3)) + (8 * (B +
      1) + 1) * (2 * (B + 1) + 1) * (((B + 1) + (B + 1) + ((B + 1) + (B + 1)) + 1) * ((B + 1) +
      1)) * (380 * (9 * (c + cD + cT + cQ + cB Z + 1)) + 20 * (20 * (c + cD + cT + cQ + cB Z + 1)
      + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z +
      1) + (c + cD + cT + cQ + cB Z + 1)) + 110)) + (4 * (6 * ((B + 1) * (2 ^ S.Li * (B + 1) * 2)
      * ((B + 1) * (B + 1))) + (B + 1) * (B + 1)) + 2 * ((8 * (B + 1) + 1) * (2 * (2 * (2 * (B +
      1) * (3 * ((B + 1) + (B + 1)) * ((B + 1) + (B + 1)) + ((B + 1) + (B + 1)))) + 1) + ((B + 1)
      + (B + 1))) + 8) + 8))) ?_ ?_
  · gcongr <;> omega
  · have hX : 1 ≤ 2 ^ S.Li := Nat.one_le_two_pow
    have hT : 1 ≤ (c + cD + cT + cQ + cB Z + 1) := by omega
    generalize 2 ^ S.Li = X at *
    generalize (c + cD + cT + cQ + cB Z + 1) = T at *
    have hY : 1 ≤ B + 1 := by omega
    generalize B + 1 = Y at *
    have f00 : Y ^ 0 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f0x : Y ^ 0 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f0t : Y ^ 0 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f0xt : Y ^ 0 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7)))
    have f10 : Y ^ 1 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f1x : Y ^ 1 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f1t : Y ^ 1 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f1xt : Y ^ 1 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7)))
    have f20 : Y ^ 2 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f2x : Y ^ 2 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f2t : Y ^ 2 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f2xt : Y ^ 2 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7)))
    have f30 : Y ^ 3 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f3x : Y ^ 3 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f3t : Y ^ 3 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f3xt : Y ^ 3 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7)))
    have f40 : Y ^ 4 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f4x : Y ^ 4 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f4t : Y ^ 4 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f4xt : Y ^ 4 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7)))
    have f50 : Y ^ 5 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f5x : Y ^ 5 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f5t : Y ^ 5 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f5xt : Y ^ 5 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7)))
    have f60 : Y ^ 6 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f6x : Y ^ 6 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f6t : Y ^ 6 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f6xt : Y ^ 6 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7)))
    have f70 : Y ^ 7 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 7 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f7x : Y ^ 7 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 7 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f7t : Y ^ 7 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 7 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f7xt : Y ^ 7 * X * T ≤ Y ^ 7 * T * X := le_of_eq (by ring)
    ring_nf
    ring_nf at f00 f0x f0t f0xt f10 f1x f1t f1xt
    ring_nf at f20 f2x f2t f2xt f30 f3x f3t f3xt
    ring_nf at f40 f4x f4t f4xt f50 f5x f5t f5xt
    ring_nf at f60 f6x f6t f6xt f70 f7x f7t f7xt
    linarith

/-- The cost bound of a time slot of an invocation, crudely. -/
theorem slotLoc_le (S : ISz) (Z c cD cT cQ B : ℕ) (hB : IBase S Z B) :
    slotLoc S.hc S.nw S.cw Z c ≤
      47000 * (B + 1) ^ 6 * (c + cD + cT + cQ + cB Z + 1) * 2 ^ S.Li := by
  have hB' := hB
  obtain ⟨hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS, ht, hu,
    hβ, hcwh, hcwj, hcwn, hZ, hpLr, hpLc, hpLin1, hphc, hpg, hpk, hprk, hnEv, hanc, hpW⟩ := hB
  have hcB := cB_succ_le Z
  simp only [slotLoc, preCRB, postCRB, pcB, qcB, CWgO.ofN, Nat.add_sub_cancel_left, pow_succ]
  refine le_trans (b :=
    3 * (c + cD + cT + cQ + cB Z + 1) + 2 * (((B + 1) + (B + 1) + 1) * (9 * (c + cD + cT + cQ + cB
      Z + 1) + 3 * ((c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1)) + ((c + cD + cT
      + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1)) + 6 * (c + cD + cT + cQ + cB Z + 1) + 4 *
      (((B + 1) + 2) * (c + cD + cT + cQ + cB Z + 1)) + 4 * (2 * (c + cD + cT + cQ + cB Z + 1)) +
      80)) + (3 * (c + cD + cT + cQ + cB Z + 1) + 2 * (c + cD + cT + cQ + cB Z + 1) + (B + 1) * (2
      * (c + cD + cT + cQ + cB Z + 1) + (2 * (((B + 1) + 2) * (c + cD + cT + cQ + cB Z + 1)) + 1)
      + (c + cD + cT + cQ + cB Z + 1) + 2) + 3 * (((B + 1) + 1) * (100 * (c + cD + cT + cQ + cB Z
      + 1) + 12 * (c + cD + cT + cQ + cB Z + 1) + ((B + 1) + 2) * (c + cD + cT + cQ + cB Z + 1) +
      50) + ((B + 1) + (B + 1) + 1) * (40 * (c + cD + cT + cQ + cB Z + 1) + 10 * (c + cD + cT + cQ
      + cB Z + 1) + ((B + 1) + 2) * (c + cD + cT + cQ + cB Z + 1) + 40) + 1208 * ((c + cD + cT +
      cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + 1) + (21 * (B + 1) + 7 * (B + 1) + 410) +
      (((B + 1) + 1) * (100 * (c + cD + cT + cQ + cB Z + 1) + 12 * (c + cD + cT + cQ + cB Z + 1) +
      50) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + 3 * (8 * (B + 1) + 1)
      + 3 + (16 * (B + 1) + 4)) + (2 * (8 * (B + 1) + 1) + 1 + (21 * (B + 1) + 7 * (B + 1) + 198))
      * (3 * (c + cD + cT + cQ + cB Z + 1) + 7) + (((B + 1) + 1) * (100 * (c + cD + cT + cQ + cB Z
      + 1) + 12 * (c + cD + cT + cQ + cB Z + 1) + ((B + 1) + 2) * (c + cD + cT + cQ + cB Z + 1) +
      50) + ((B + 1) + (B + 1) + 1) * (40 * (c + cD + cT + cQ + cB Z + 1) + 10 * (c + cD + cT + cQ
      + cB Z + 1) + ((B + 1) + 2) * (c + cD + cT + cQ + cB Z + 1) + 40) + 1215 * ((c + cD + cT +
      cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + 1) + (121 * (B + 1) + 37 * (B + 1) + 1103)
      + (21 * (B + 1) + 7 * (B + 1) + 203) * (3 * (c + cD + cT + cQ + cB Z + 1) + 7))))) ?_ ?_
  · gcongr <;> omega
  · have hX : 1 ≤ 2 ^ S.Li := Nat.one_le_two_pow
    have hT : 1 ≤ (c + cD + cT + cQ + cB Z + 1) := by omega
    generalize 2 ^ S.Li = X at *
    generalize (c + cD + cT + cQ + cB Z + 1) = T at *
    have hY : 1 ≤ B + 1 := by omega
    generalize B + 1 = Y at *
    have f00 : Y ^ 0 ≤ Y ^ 6 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 6)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f0x : Y ^ 0 * X ≤ Y ^ 6 * T * X := by
      rw [Nat.mul_assoc (Y ^ 6)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 6))
        (Nat.le_mul_of_pos_left _ hT)
    have f0t : Y ^ 0 * T ≤ Y ^ 6 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 6))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f0xt : Y ^ 0 * X * T ≤ Y ^ 6 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 6)))
    have f10 : Y ^ 1 ≤ Y ^ 6 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 6)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f1x : Y ^ 1 * X ≤ Y ^ 6 * T * X := by
      rw [Nat.mul_assoc (Y ^ 6)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 6))
        (Nat.le_mul_of_pos_left _ hT)
    have f1t : Y ^ 1 * T ≤ Y ^ 6 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 6))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f1xt : Y ^ 1 * X * T ≤ Y ^ 6 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 6)))
    have f20 : Y ^ 2 ≤ Y ^ 6 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 6)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f2x : Y ^ 2 * X ≤ Y ^ 6 * T * X := by
      rw [Nat.mul_assoc (Y ^ 6)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 6))
        (Nat.le_mul_of_pos_left _ hT)
    have f2t : Y ^ 2 * T ≤ Y ^ 6 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 6))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f2xt : Y ^ 2 * X * T ≤ Y ^ 6 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 6)))
    have f30 : Y ^ 3 ≤ Y ^ 6 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 6)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f3x : Y ^ 3 * X ≤ Y ^ 6 * T * X := by
      rw [Nat.mul_assoc (Y ^ 6)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 6))
        (Nat.le_mul_of_pos_left _ hT)
    have f3t : Y ^ 3 * T ≤ Y ^ 6 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 6))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f3xt : Y ^ 3 * X * T ≤ Y ^ 6 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 6)))
    have f40 : Y ^ 4 ≤ Y ^ 6 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 6)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f4x : Y ^ 4 * X ≤ Y ^ 6 * T * X := by
      rw [Nat.mul_assoc (Y ^ 6)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 6))
        (Nat.le_mul_of_pos_left _ hT)
    have f4t : Y ^ 4 * T ≤ Y ^ 6 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 6))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f4xt : Y ^ 4 * X * T ≤ Y ^ 6 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 6)))
    have f50 : Y ^ 5 ≤ Y ^ 6 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 6)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f5x : Y ^ 5 * X ≤ Y ^ 6 * T * X := by
      rw [Nat.mul_assoc (Y ^ 6)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 6))
        (Nat.le_mul_of_pos_left _ hT)
    have f5t : Y ^ 5 * T ≤ Y ^ 6 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 6))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f5xt : Y ^ 5 * X * T ≤ Y ^ 6 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 6)))
    have f60 : Y ^ 6 ≤ Y ^ 6 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 6)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f6x : Y ^ 6 * X ≤ Y ^ 6 * T * X := by
      rw [Nat.mul_assoc (Y ^ 6)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 6))
        (Nat.le_mul_of_pos_left _ hT)
    have f6t : Y ^ 6 * T ≤ Y ^ 6 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 6))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f6xt : Y ^ 6 * X * T ≤ Y ^ 6 * T * X := le_of_eq (by ring)
    ring_nf
    ring_nf at f00 f0x f0t f0xt f10 f1x f1t f1xt
    ring_nf at f20 f2x f2t f2xt f30 f3x f3t f3xt
    ring_nf at f40 f4x f4t f4xt f50 f5x f5t f5xt
    ring_nf at f60 f6x f6t f6xt
    linarith

/-- The cost bound of the label preparation of an invocation, crudely. -/
theorem prepC_le (S : ISz) (Z c cD cT cQ B : ℕ) (hB : IBase S Z B) :
    prepC S.Lr (S.Li + S.Lin1 + 1) Z c ≤
      300 * (B + 1) ^ 7 * (c + cD + cT + cQ + cB Z + 1) * 2 ^ S.Li := by
  have hB' := hB
  obtain ⟨hLr, hLc, hLi, hLin1, hM, hq, hnb, hw, hRb, hrk, hg, hk, hhc, hjc, hnCW, hnw, hrS, ht, hu,
    hβ, hcwh, hcwj, hcwn, hZ, hpLr, hpLc, hpLin1, hphc, hpg, hpk, hprk, hnEv, hanc, hpW⟩ := hB
  have hcB := cB_succ_le Z
  simp only [prepC, pow_succ, pow_add]
  refine le_trans (b :=
    2 ^ S.Li * (B + 1) * 2 * 2 * ((c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) +
      ((B + 1) + (B + 1) + 1 + 1) * (8 * (c + cD + cT + cQ + cB Z + 1) + 8)) + 2 ^ S.Li * (B + 1)
      * 2 * 2 + ((B + 1) + ((B + 1) + (B + 1) + 1) + 1) * (c + cD + cT + cQ + cB Z + 1) + (B + 1)
      * (2 ^ S.Li * (B + 1) * 2) * (3 * (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z +
      1) + (c + cD + cT + cQ + cB Z + 1) + (c + cD + cT + cQ + cB Z + 1) + 1) + (2 ^ S.Li * (B +
      1) * 2 * 2 + (B + 1) * (2 ^ S.Li * (B + 1) * 2))) ?_ ?_
  · gcongr <;> first | omega | exact (Nat.sub_le _ _).trans (by gcongr; omega)
  · have hX : 1 ≤ 2 ^ S.Li := Nat.one_le_two_pow
    have hT : 1 ≤ (c + cD + cT + cQ + cB Z + 1) := by omega
    generalize 2 ^ S.Li = X at *
    generalize (c + cD + cT + cQ + cB Z + 1) = T at *
    have hY : 1 ≤ B + 1 := by omega
    generalize B + 1 = Y at *
    have f00 : Y ^ 0 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f0x : Y ^ 0 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f0t : Y ^ 0 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f0xt : Y ^ 0 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 0 ≤ 7)))
    have f10 : Y ^ 1 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f1x : Y ^ 1 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f1t : Y ^ 1 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f1xt : Y ^ 1 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7)))
    have f20 : Y ^ 2 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f2x : Y ^ 2 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f2t : Y ^ 2 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f2xt : Y ^ 2 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 2 ≤ 7)))
    have f30 : Y ^ 3 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f3x : Y ^ 3 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f3t : Y ^ 3 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f3xt : Y ^ 3 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 3 ≤ 7)))
    have f40 : Y ^ 4 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f4x : Y ^ 4 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f4t : Y ^ 4 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f4xt : Y ^ 4 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 4 ≤ 7)))
    have f50 : Y ^ 5 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f5x : Y ^ 5 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f5t : Y ^ 5 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f5xt : Y ^ 5 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 5 ≤ 7)))
    have f60 : Y ^ 6 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f6x : Y ^ 6 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f6t : Y ^ 6 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f6xt : Y ^ 6 * X * T ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc, Nat.mul_comm X T, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hY (by norm_num : 6 ≤ 7)))
    have f70 : Y ^ 7 ≤ Y ^ 7 * T * X :=
      (Nat.pow_le_pow_right hY (by norm_num : 7 ≤ 7)).trans
        (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
    have f7x : Y ^ 7 * X ≤ Y ^ 7 * T * X := by
      rw [Nat.mul_assoc (Y ^ 7)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hY (by norm_num : 7 ≤ 7))
        (Nat.le_mul_of_pos_left _ hT)
    have f7t : Y ^ 7 * T ≤ Y ^ 7 * T * X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hY (by norm_num : 7 ≤ 7))).trans
        (Nat.le_mul_of_pos_right _ hX)
    have f7xt : Y ^ 7 * X * T ≤ Y ^ 7 * T * X := le_of_eq (by ring)
    ring_nf
    ring_nf at f00 f0x f0t f0xt f10 f1x f1t f1xt
    ring_nf at f20 f2x f2t f2xt f30 f3x f3t f3xt
    ring_nf at f40 f4x f4t f4xt f50 f5x f5t f5xt
    ring_nf at f60 f6x f6t f6xt f70 f7x f7t f7xt
    linarith

/-- **A crude bound of the cost bound of an invocation**: `3300000 (B + 1)^7 (c + cD + cT + cQ +
cB Z + 1) 2^{Li}` under the crude bounds `IBase S Z B` of its numbers. -/
theorem invE_le (S : ISz) (Z c cD cT cQ B : ℕ) (hB : IBase S Z B) :
    invE S Z c cD cT cQ ≤ 3300000 * (B + 1) ^ 7 * (c + cD + cT + cQ + cB Z + 1) * 2 ^ S.Li := by
  have h1 := prepC_le S Z c cD cT cQ B hB
  have h2 := supCost_le S Z c cD cT cQ B hB
  have h3 := wordC_le S Z c cD cT cQ B hB
  have h4 := slotLoc_le S Z c cD cT cQ B hB
  have h5 : nodeLocC Z c ≤ 100 * (c + cD + cT + cQ + cB Z + 1) := by unfold nodeLocC; omega
  have hhc := hB.hc
  have hphc := hB.phc
  have h6 : 2 ^ S.hc * slotLoc S.hc S.nw S.cw Z c ≤
      (B + 1) * (47000 * (B + 1) ^ 6 * (c + cD + cT + cQ + cB Z + 1) * 2 ^ S.Li) :=
    Nat.mul_le_mul (by omega) h4
  have h7 : S.hc * cB Z ≤ (B + 1) * (c + cD + cT + cQ + cB Z + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h8 : 2 ^ S.hc * cB Z ≤ (B + 1) * (c + cD + cT + cQ + cB Z + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h9 : 2 ^ S.hc ≤ B + 1 := by omega
  have hc1 : c ≤ (c + cD + cT + cQ + cB Z + 1) := by omega
  have hc2 : cB Z ≤ (c + cD + cT + cQ + cB Z + 1) := by omega
  have hX : 1 ≤ 2 ^ S.Li := Nat.one_le_two_pow
  have hT : 1 ≤ (c + cD + cT + cQ + cB Z + 1) := by omega
  unfold invE
  generalize 2 ^ S.Li = X at *
  generalize (c + cD + cT + cQ + cB Z + 1) = T at *
  have hY : 1 ≤ B + 1 := by omega
  generalize B + 1 = Y at *
  have g1 : Y ≤ Y ^ 7 * T * X := by
    have := Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7)
    rw [Nat.pow_one] at this
    exact this.trans (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT hX))
  have g2 : T ≤ Y ^ 7 * T * X := by
    have : 1 ≤ Y ^ 7 := Nat.one_le_pow _ _ hY
    calc T = 1 * T * 1 := by ring
      _ ≤ Y ^ 7 * T * X := by gcongr
  have g3 : Y * T ≤ Y ^ 7 * T * X := by
    have := Nat.pow_le_pow_right hY (by norm_num : 1 ≤ 7)
    rw [Nat.pow_one] at this
    calc Y * T = Y * T * 1 := by ring
      _ ≤ Y ^ 7 * T * X := by gcongr
  have g4 : 1 ≤ Y ^ 7 * T * X := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hY) hT) hX
  ring_nf
  ring_nf at h1 h2 h3 h5 h6 h7 h8 h9 g1 g2 g3 g4
  linarith

/-- **A crude bound of the fixed part of the cost of an invocation.** -/
theorem invA_le (S : ISz) (Z cR cD cT cQ B : ℕ) (hB : IBase S Z B) :
    invA S Z cR cD cT cQ ≤ 3300000 * (B + 1) ^ 7 * (cR + cD + cT + cQ + cB Z + 1) * 2 ^ S.Li :=
  invE_le S Z cR cD cT cQ B hB

/-- **A crude bound of the number of numbering evaluations of an invocation.** -/
theorem invN_le (S : ISz) (Z cD cT cQ B : ℕ) (hB : IBase S Z B) :
    invN S Z cD cT cQ ≤ 6600000 * (B + 1) ^ 7 * (cD + cT + cQ + cB Z + 1) * 2 ^ S.Li := by
  refine (Nat.sub_le _ _).trans ((invE_le S Z 1 cD cT cQ B hB).trans ?_)
  calc 3300000 * (B + 1) ^ 7 * (1 + cD + cT + cQ + cB Z + 1) * 2 ^ S.Li
      ≤ 3300000 * (B + 1) ^ 7 * (2 * (cD + cT + cQ + cB Z + 1)) * 2 ^ S.Li := by
        gcongr
        omega
    _ = 6600000 * (B + 1) ^ 7 * (cD + cT + cQ + cB Z + 1) * 2 ^ S.Li := by ring

end InvG

end Gen

end Graded
