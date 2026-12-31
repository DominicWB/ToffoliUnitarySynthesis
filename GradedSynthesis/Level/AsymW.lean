import GradedSynthesis.Level.AsymT

/-!
# The wires of the root call (Eq. (42), second bound)

The child calls of an invocation share their scratch, so the wires of the root call are those of
one invocation at every depth `j ≤ k` and of one leaf-level call (`Wn_unroll`). An invocation at
depth `j` has (`locW_le`)

* its outer label, its indicators and those of its full child label, `O((1 + 2^{L_r}) 2^{I_j})`
  (Eq. (220));
* its read scratch, phase registers and the supply's registers, `O((1 + 2^{L_c}) (w' + w))`,
  with the routing ancillas `O(w')` and the decoder registers `O(M + q²)`;
* polynomial registers (persistent wires, words, timestamps, slot registers), `O((1 + 2^{L_c}) n³)`;

and the leaf-level call has its indicators, its two lookups and the leaf circuit's registers.
Summed over the `k + 1 ≤ n + 1` depths this is `O((1 + 2^{L_r} + 2^{L_c}) d)` (`Wn_root_le`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

open Prog Round Depth Pub Supply Bank

section Gen

variable {l : ℕ} (P : Plan l) (h : ℕ)

/-- The routing ancillas: `N_a ≤ 1 + 3 k 2^k + 6 R`. -/
lemma ancN_le (k R : ℕ) : BatchW.ancN k R ≤ 1 + 3 * (k * 2 ^ k) + 6 * R := by
  unfold BatchW.ancN
  have : 2 ^ k ≤ 1 + k * 2 ^ k := by
    rcases k with _ | k
    · simp
    · have : 2 ^ (k + 1) ≤ (k + 1) * 2 ^ (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
  omega

/-- **The supply's registers**: `M + 3 q² + 2 q + 6 H w + 4 nEv w + 2 R w + N_a`. -/
lemma card_SupS : Fintype.card (SupS P h) = (P.sp h).M +
    (3 * ((P.sp h).q * (P.sp h).q) + 2 * (P.sp h).q + 6 * (Hn l h * P.wid h) +
      4 * (nEv (P.sp h).q (Hn l h) * P.wid h) + 2 * ((P.sp h).Rb * P.wid h) +
      BatchW.ancN (P.sp h).rt.k (P.sp h).Rb) := by
  rw [Fintype.card_eq_nat_card]
  show Nat.card (Fin (P.sp h).M ⊕ (((Fin (P.sp h).q × Fin (P.sp h).q) ⊕ Fin (P.sp h).q ⊕
    Fin (P.sp h).q ⊕ (Fin (P.sp h).q × Fin (P.sp h).q) ⊕ (Fin (P.sp h).q × Fin (P.sp h).q) ⊕
    (Fin (Hn l h) × Fin 3 × Fin (P.wid h + P.wid h)) ⊕
    (Fin (Hn l h) × Parity.Enc (P.sp h).q × Fin (P.wid h + P.wid h))) ⊕
    ((Fin (nEv (P.sp h).q (Hn l h)) × Fin (P.wid h)) ⊕
      (Fin (nEv (P.sp h).q (Hn l h)) × Fin (P.wid h)) ⊕ (Fin (P.sp h).Rb × Fin (P.wid h)) ⊕
      (Fin (P.sp h).Rb × Fin (P.wid h)) ⊕ Fin (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb)))) = _
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Parity.Enc, Fintype.card_sum,
    Fintype.card_prod, nEv]
  ring

/-- **The supply's registers are `O(M + q² + w')` with the routing ancillas.** -/
lemma card_SupS_le : Fintype.card (SupS P h) ≤ (P.sp h).M + 5 * ((P.sp h).q * (P.sp h).q) +
    12 * P.wid (h + 1) + BatchW.ancN (P.sp h).rt.k (P.sp h).Rb := by
  rw [card_SupS]
  have h1 := Hn_mul_wid_le P h
  have h2 := nEv_mul_wid_le P h
  have h3 : (P.sp h).Rb * P.wid h = P.wid (h + 1) := rfl
  have hq := one_le_q P h
  have h4 : (P.sp h).q ≤ (P.sp h).q * (P.sp h).q := Nat.le_mul_of_pos_left _ hq
  omega

end Gen

variable {l : ℕ} (hl : 4095 ≤ l) (Lr Lc : ℕ)
include hl

/-- `x ≤ 2^x`. -/
lemma le_two_pow' (x : ℕ) : x ≤ 2 ^ x := (Nat.lt_two_pow_self).le

/-- **The local wires of an invocation at depth `j ≤ k`.** -/
lemma locW_le {j : ℕ} (hj : j ≤ kk l) :
    locW (plan l) (kk l - j) Lr Lc (unL (dLab (plan l)) (kk l) 0 j) ≤
      6 * 2 ^ II l j + 4 * (2 ^ Lr * 2 ^ II l j) + 20 * (1 + 2 ^ Lr + 2 ^ Lc) +
      (23 + 3 * Crt') * (plan l).wid (kk l - j + 1) + 3 * (2 ^ Lc * (plan l).wid (kk l - j + 1)) +
      3 * (plan l).wid (kk l - j) + 3 * (2 ^ Lc * (plan l).wid (kk l - j)) +
      330 * (l + 1) ^ 3 + 68 * (2 ^ Lc * (l + 1) ^ 3) +
      5 * (((plan l).sp (kk l - j)).M + ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q) := by
  set h := kk l - j with hh
  set Li := unL (dLab (plan l)) (kk l) 0 j
  have hhk : h ≤ kk l := Nat.sub_le _ _
  have hLi : Li ≤ 1 + II l j := unL_plan_le hl j (by omega)
  have hLch : Lch (plan l) h Li = 1 + II l j := Lch_unL hl hj
  have hLin : (plan l).Lin (h + 1) ≤ 1 + II l j := by
    have e : Lch (plan l) h Li = Li + (plan l).Lin (h + 1) + 1 := rfl
    rw [← hLch, e]
    omega
  have h2Li : 2 ^ Li ≤ 2 * 2 ^ II l j := by
    calc 2 ^ Li ≤ 2 ^ (1 + II l j) := Nat.pow_le_pow_right (by norm_num) hLi
      _ = 2 * 2 ^ II l j := by rw [pow_add, pow_one]
  have h2Lch : 2 ^ Lch (plan l) h Li = 2 * 2 ^ II l j := by rw [hLch, pow_add, pow_one]
  have hIx : 1 + II l j ≤ 2 * 2 ^ II l j := by
    have := le_two_pow' hl (II l j)
    have := Nat.one_le_two_pow (n := II l j)
    omega
  have hXLi : 2 ^ Lr * 2 ^ Li ≤ 2 * (2 ^ Lr * 2 ^ II l j) := by
    calc 2 ^ Lr * 2 ^ Li ≤ 2 ^ Lr * (2 * 2 ^ II l j) := Nat.mul_le_mul_left _ h2Li
      _ = 2 * (2 ^ Lr * 2 ^ II l j) := by ring
  have hXLch : 2 ^ Lr * 2 ^ Lch (plan l) h Li = 2 * (2 ^ Lr * 2 ^ II l j) := by
    rw [h2Lch]; ring
  have hLr := le_two_pow' hl Lr
  have hLc := le_two_pow' hl Lc
  have hkr1 := kr_le (plan l) (h + 1)
  have hkr0 := kr_le (plan l) h
  have hYkr1 : 2 ^ Lc * (plan l).kr (h + 1) ≤ 3 * (2 ^ Lc * (plan l).wid (h + 1)) := by
    calc 2 ^ Lc * (plan l).kr (h + 1) ≤ 2 ^ Lc * (3 * (plan l).wid (h + 1)) :=
          Nat.mul_le_mul_left _ hkr1
      _ = _ := by ring
  have hYkr0 : 2 ^ Lc * (plan l).kr h ≤ 3 * (2 ^ Lc * (plan l).wid h) := by
    calc 2 ^ Lc * (plan l).kr h ≤ 2 ^ Lc * (3 * (plan l).wid h) := Nat.mul_le_mul_left _ hkr0
      _ = _ := by ring
  have hr := rS_le_cube hl h hhk
  have hYr : 2 ^ Lc * rS l h ≤ 68 * (2 ^ Lc * (l + 1) ^ 3) := by
    calc 2 ^ Lc * rS l h ≤ 2 ^ Lc * (68 * (l + 1) ^ 3) := Nat.mul_le_mul_left _ hr
      _ = _ := by ring
  have hn2 : (l + 1) ^ 2 ≤ (l + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hCX := card_CXh_le hl (h := h + 1) (by omega)
  have hSw := card_SwT_le hl hhk
  have hTs := card_TsA_le hl (h := h) (by omega)
  have hPc := card_PieceR_le hl (h := h) (by omega)
  have hSu := card_SupS_le (plan l) h
  have hA := ancN_le ((plan l).sp h).rt.k ((plan l).sp h).Rb
  have hrt := rt_le_plan hl hhk
  have hR := Rb_le_wid_succ (plan l) h
  have hR' : Crt' * ((plan l).sp h).Rb ≤ Crt' * (plan l).wid (h + 1) := Nat.mul_le_mul_left _ hR
  have hw1 := one_le_wid (plan l) (h + 1)
  have e1 : h + 1 = kk l - j + 1 := rfl
  unfold locW
  rw [h2Lch]
  have e3 : 2 ^ Lr * (2 * 2 ^ II l j) = 2 * (2 ^ Lr * 2 ^ II l j) := by ring
  have e2 : (23 + 3 * Crt') * (plan l).wid (h + 1) =
      23 * (plan l).wid (h + 1) + 3 * (Crt' * (plan l).wid (h + 1)) := by ring
  rw [e2]
  omega

/-- **The wires of a leaf-level call** of the plan below the root:
`O((1 + 2^{L_r} + 2^{L_c}) d)`. -/
lemma leafWn_le :
    leafWn (plan l) Lr Lc (unL (dLab (plan l)) (kk l) 0 (kk l + 1)) ≤
      (20 + 10 * CW2) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) + 22000 * (l + 1) ^ 11 := by
  unfold leafWn
  set Li := unL (dLab (plan l)) (kk l) 0 (kk l + 1)
  have hLi : Li = 1 + II l (kk l) := unL_plan hl (kk l) le_rfl
  have hII := two_pow_II_le_d hl (j := kk l) le_rfl
  have h2Li : 2 ^ Li ≤ 2 * 2 ^ l := by
    rw [hLi, pow_add, pow_one]
    have : 2 ^ II l (kk l) ≤ 2 ^ l := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hII
    omega
  have hLi' : Li ≤ 2 * 2 ^ l := (le_two_pow' hl Li).trans h2Li
  have hLr := le_two_pow' hl Lr
  have hLc := le_two_pow' hl Lc
  have hw0 : (plan l).wid 0 ≤ CW2 * 2 ^ l :=
    le_trans (Nat.le_mul_of_pos_left _ (EE_pos l (kk l + 1))) (EE_leaf_wid_le hl)
  have hkr := kr_le (plan l) 0
  have hal : 2 ^ (plan l).al ≤ (plan l).wid 0 := by
    rw [plan_al hl, plan_wid_zero hl]
    exact (Nat.le_mul_of_pos_right _ (KL_pos l)).trans (le_max_right _ _)
  have hah : (plan l).ah + (plan l).al ≤ 2 * l := by
    rw [plan_ah hl, plan_al hl]
    have h1 := alo_add_ahi hl
    have h2 := fc_add_ae hl (j := kk l) le_rfl
    have h3 := uu_le_l hl (kk l)
    omega
  have hK := KL_le hl
  have ht := tL_le hl
  have hg := Algo.gridExp_le hl
  have hb := bexp_le_l hl
  have hn10 : (l + 1) ^ 10 ≤ (l + 1) ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hn1 : l + 1 ≤ (l + 1) ^ 11 := Nat.le_self_pow (by norm_num) _
  have hd : l ≤ 2 ^ l := le_two_pow' hl l
  have hXLi : 2 ^ Lr * 2 ^ Li ≤ 2 * (2 ^ Lr * 2 ^ l) := by
    calc 2 ^ Lr * 2 ^ Li ≤ 2 ^ Lr * (2 * 2 ^ l) := Nat.mul_le_mul_left _ h2Li
      _ = 2 * (2 ^ Lr * 2 ^ l) := by ring
  have hYkr : 2 ^ Lc * (plan l).kr 0 ≤ 3 * (CW2 * (2 ^ Lc * 2 ^ l)) := by
    calc 2 ^ Lc * (plan l).kr 0 ≤ 2 ^ Lc * (3 * (CW2 * 2 ^ l)) :=
          Nat.mul_le_mul_left _ (hkr.trans (Nat.mul_le_mul_left _ hw0))
      _ = 3 * (CW2 * (2 ^ Lc * 2 ^ l)) := by ring
  have hd1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hXd : 2 ^ Lr ≤ 2 ^ Lr * 2 ^ l := Nat.le_mul_of_pos_right _ hd1
  have hYd : 2 ^ Lc ≤ 2 ^ Lc * 2 ^ l := Nat.le_mul_of_pos_right _ hd1
  have eR : (20 + 10 * CW2) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) =
      20 * 2 ^ l + 20 * (2 ^ Lr * 2 ^ l) + 20 * (2 ^ Lc * 2 ^ l) + 10 * (CW2 * 2 ^ l) +
        10 * (CW2 * (2 ^ Lr * 2 ^ l)) + 10 * (CW2 * (2 ^ Lc * 2 ^ l)) := by ring
  rw [eR]
  omega

end Level

end Graded

namespace Graded

namespace Level

open Prog Round Depth Pub

/-- **The wires of the root call are `O((1 + 2^{L_r} + 2^{L_c}) d)`.** -/
theorem Wn_root_le : ∃ C : ℕ, ∀ l, 4095 ≤ l → ∀ Lr Lc : ℕ,
    Wn (plan l) (kk l + 1) Lr Lc 0 ≤ C * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
  obtain ⟨C4, hC4⟩ := sum_slots_poly_le 4
  obtain ⟨C11, hC11⟩ := sum_slots_poly_le 11
  refine ⟨20 + 20 + (26 + 3 * Crt') * (CW2 + CWroot) + 6 * CW2 + 398 * C4 + (5 * CW5 + 10) +
    (20 + 10 * CW2) + 22000 * C11, fun l hl Lr Lc => ?_⟩
  have hU := Wn_unroll Lr Lc (l := l)
  have hS4 := hC4 l hl
  have hS11 := hC11 l hl
  have hK1 : kk l + 1 ≤ ∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j := by
    have h := sum_le_sum (s := range (kk l + 1)) (f := fun _ => 1)
      (g := fun j => EE l j * 2 ^ fc l j) fun j _ =>
        Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (EE_pos l j).ne' (by positivity))
    simpa using h
  -- the local wires of the invocations, with the multiplicities `E_j ≥ 1` inserted
  have hsum : ∑ j ∈ range (kk l + 1), locW (plan l) (kk l - j) Lr Lc
      (unL (dLab (plan l)) (kk l) 0 j) ≤
      6 * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) +
      4 * (2 ^ Lr * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j)) +
      (kk l + 1) * (20 * (1 + 2 ^ Lr + 2 ^ Lc)) +
      (23 + 3 * Crt') * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j + 1)) +
      3 * (2 ^ Lc * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j + 1))) +
      3 * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j)) +
      3 * (2 ^ Lc * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j))) +
      (kk l + 1) * (330 * (l + 1) ^ 3) + (kk l + 1) * (68 * (2 ^ Lc * (l + 1) ^ 3)) +
      5 * (∑ j ∈ range (kk l + 1), EE l j * (((plan l).sp (kk l - j)).M +
        ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q)) := by
    calc _ ≤ ∑ j ∈ range (kk l + 1), (6 * (EE l j * 2 ^ II l j) +
          4 * (2 ^ Lr * (EE l j * 2 ^ II l j)) + 20 * (1 + 2 ^ Lr + 2 ^ Lc) +
          (23 + 3 * Crt') * (plan l).wid (kk l - j + 1) +
          3 * (2 ^ Lc * (plan l).wid (kk l - j + 1)) +
          3 * (plan l).wid (kk l - j) + 3 * (2 ^ Lc * (plan l).wid (kk l - j)) +
          330 * (l + 1) ^ 3 + 68 * (2 ^ Lc * (l + 1) ^ 3) +
          5 * (EE l j * (((plan l).sp (kk l - j)).M +
            ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q))) := by
          refine sum_le_sum fun j hj => ?_
          have hj' : j ≤ kk l := by have := mem_range.1 hj; omega
          have h := locW_le hl Lr Lc hj'
          have hE := EE_pos l j
          have hI : 2 ^ II l j ≤ EE l j * 2 ^ II l j := Nat.le_mul_of_pos_left _ hE
          have hXI : 2 ^ Lr * 2 ^ II l j ≤ 2 ^ Lr * (EE l j * 2 ^ II l j) :=
            Nat.mul_le_mul_left _ hI
          have hD : ((plan l).sp (kk l - j)).M + ((plan l).sp (kk l - j)).q *
              ((plan l).sp (kk l - j)).q ≤ EE l j * (((plan l).sp (kk l - j)).M +
                ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q) :=
            Nat.le_mul_of_pos_left _ hE
          omega
      _ = _ := by
          simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul]
          ring
  have hI := sum_EE_II_le hl
  have hD := sum_EE_dec_le hl
  have hW1 := sum_wid_le hl
  have hW0 := sum_wid_child_le hl
  have hLf := leafWn_le hl Lr Lc
  have hn3 : (kk l + 1) * (l + 1) ^ 3 ≤ C4 * 2 ^ l := by
    calc (kk l + 1) * (l + 1) ^ 3 ≤ (∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j) *
          ((l + 1) ^ 3 * (l + 1)) := Nat.mul_le_mul hK1 (Nat.le_mul_of_pos_right _ (by omega))
      _ = (∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j) * (l + 1) ^ 4 := by ring
      _ ≤ C4 * 2 ^ l := hS4
  have hn11 : (l + 1) ^ 11 ≤ C11 * 2 ^ l := by
    have h1 : 1 ≤ ∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j := le_trans (by omega) hK1
    calc (l + 1) ^ 11 ≤ (∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j) * (l + 1) ^ 11 :=
          Nat.le_mul_of_pos_left _ h1
      _ ≤ C11 * 2 ^ l := hS11
  have hk : kk l + 1 ≤ 2 ^ l := by
    have h1 : kk l + 1 ≤ (kk l + 1) * (l + 1) ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 := kk_le l
    have h3 : (kk l + 1) * (l + 1) ^ 3 ≤ (l + 1) ^ 4 * 4 ^ LL l := by
      have h4 : 1 ≤ 4 ^ LL l := Nat.one_le_pow _ _ (by norm_num)
      calc (kk l + 1) * (l + 1) ^ 3 ≤ (2 * (l + 1)) * (l + 1) ^ 3 :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (l + 1) ^ 4 := by ring
        _ ≤ (l + 1) ^ 4 * 4 ^ LL l := by
            have : 2 ≤ 4 ^ LL l := by
              have : 1 ≤ LL l := by unfold LL; omega
              calc 2 ≤ 4 ^ 1 := by norm_num
                _ ≤ 4 ^ LL l := Nat.pow_le_pow_right (by norm_num) this
            calc 2 * (l + 1) ^ 4 = (l + 1) ^ 4 * 2 := by ring
              _ ≤ (l + 1) ^ 4 * 4 ^ LL l := Nat.mul_le_mul_left _ this
    exact h1.trans (h3.trans (pow_four_mul_le hl))
  have hd1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  -- every term against `(1 + 2^{L_r} + 2^{L_c}) d`
  have q0 : 2 ^ l ≤ (1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l := Nat.le_mul_of_pos_left _ (by positivity)
  have q1 : 2 ^ Lr * 2 ^ l ≤ (1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l :=
    Nat.mul_le_mul_right _ (le_trans (Nat.le_add_left (2 ^ Lr) 1) (Nat.le_add_right _ _))
  have q2 : 2 ^ Lc * 2 ^ l ≤ (1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have e0 : (1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l = 2 ^ l + 2 ^ Lr * 2 ^ l + 2 ^ Lc * 2 ^ l := by ring
  have t1 : 6 * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) +
      4 * (2 ^ Lr * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j)) ≤
      20 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
    have : 2 ^ Lr * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) ≤ 2 ^ Lr * (2 * 2 ^ l) :=
      Nat.mul_le_mul_left _ hI
    have e : 2 ^ Lr * (2 * 2 ^ l) = 2 * (2 ^ Lr * 2 ^ l) := by ring
    omega
  have t2 : (kk l + 1) * (20 * (1 + 2 ^ Lr + 2 ^ Lc)) ≤ 20 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
    calc (kk l + 1) * (20 * (1 + 2 ^ Lr + 2 ^ Lc)) ≤ 2 ^ l * (20 * (1 + 2 ^ Lr + 2 ^ Lc)) :=
          Nat.mul_le_mul_right _ hk
      _ = _ := by ring
  have t3 : (23 + 3 * Crt') * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j + 1)) +
      3 * (2 ^ Lc * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j + 1))) ≤
      (26 + 3 * Crt') * (CW2 + CWroot) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
    have a1 : (23 + 3 * Crt') * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j + 1)) ≤
        (23 + 3 * Crt') * (CW2 + CWroot) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
      calc _ ≤ (23 + 3 * Crt') * ((CW2 + CWroot) * 2 ^ l) := Nat.mul_le_mul_left _ hW1
        _ = (23 + 3 * Crt') * (CW2 + CWroot) * 2 ^ l := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ q0
    have a2 : 3 * (2 ^ Lc * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j + 1))) ≤
        3 * (CW2 + CWroot) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
      calc _ ≤ 3 * (2 ^ Lc * ((CW2 + CWroot) * 2 ^ l)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW1)
        _ = 3 * (CW2 + CWroot) * (2 ^ Lc * 2 ^ l) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ q2
    calc _ ≤ (23 + 3 * Crt') * (CW2 + CWroot) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
          3 * (CW2 + CWroot) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := Nat.add_le_add a1 a2
      _ = _ := by ring
  have t4 : 3 * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j)) +
      3 * (2 ^ Lc * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j))) ≤
      6 * CW2 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
    have a1 : 3 * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j)) ≤
        3 * CW2 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
      calc _ ≤ 3 * (CW2 * 2 ^ l) := Nat.mul_le_mul_left _ hW0
        _ = 3 * CW2 * 2 ^ l := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ q0
    have a2 : 3 * (2 ^ Lc * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j))) ≤
        3 * CW2 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
      calc _ ≤ 3 * (2 ^ Lc * (CW2 * 2 ^ l)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW0)
        _ = 3 * CW2 * (2 ^ Lc * 2 ^ l) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ q2
    calc _ ≤ 3 * CW2 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
          3 * CW2 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := Nat.add_le_add a1 a2
      _ = _ := by ring
  have t5 : (kk l + 1) * (330 * (l + 1) ^ 3) + (kk l + 1) * (68 * (2 ^ Lc * (l + 1) ^ 3)) ≤
      398 * C4 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
    have a1 : (kk l + 1) * (330 * (l + 1) ^ 3) ≤ 330 * C4 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
      calc (kk l + 1) * (330 * (l + 1) ^ 3) = 330 * ((kk l + 1) * (l + 1) ^ 3) := by ring
        _ ≤ 330 * (C4 * 2 ^ l) := Nat.mul_le_mul_left _ hn3
        _ = 330 * C4 * 2 ^ l := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ q0
    have a2 : (kk l + 1) * (68 * (2 ^ Lc * (l + 1) ^ 3)) ≤
        68 * C4 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
      calc (kk l + 1) * (68 * (2 ^ Lc * (l + 1) ^ 3)) =
          68 * (2 ^ Lc * ((kk l + 1) * (l + 1) ^ 3)) := by ring
        _ ≤ 68 * (2 ^ Lc * (C4 * 2 ^ l)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn3)
        _ = 68 * C4 * (2 ^ Lc * 2 ^ l) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ q2
    calc _ ≤ 330 * C4 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
          68 * C4 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := Nat.add_le_add a1 a2
      _ = _ := by ring
  have t6 : 5 * (∑ j ∈ range (kk l + 1), EE l j * (((plan l).sp (kk l - j)).M +
      ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q)) ≤
      (5 * CW5 + 10) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
    calc _ ≤ 5 * (CW5 * 2 ^ l + 2) := Nat.mul_le_mul_left _ hD
      _ ≤ 5 * (CW5 * 2 ^ l + 2 * 2 ^ l) := by omega
      _ = (5 * CW5 + 10) * 2 ^ l := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ q0
  have t7 : 22000 * (l + 1) ^ 11 ≤ 22000 * C11 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
    calc 22000 * (l + 1) ^ 11 ≤ 22000 * (C11 * 2 ^ l) := Nat.mul_le_mul_left _ hn11
      _ = 22000 * C11 * 2 ^ l := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ q0
  calc Wn (plan l) (kk l + 1) Lr Lc 0 ≤ _ := hU
    _ ≤ 20 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) + 20 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
        (26 + 3 * Crt') * (CW2 + CWroot) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
        6 * CW2 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) + 398 * C4 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
        (5 * CW5 + 10) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
        (20 + 10 * CW2) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
        22000 * C11 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by omega
    _ = _ := by ring

end Level

end Graded
