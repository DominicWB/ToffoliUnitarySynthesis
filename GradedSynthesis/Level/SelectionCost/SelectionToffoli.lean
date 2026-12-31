import GradedSynthesis.Level.SelectionCost.WidthSums

/-!
# The Toffoli gates and qubits of the root call (Sections 7.4 and 7.5)

With the sums over the calls obtained from the phase count of Lemma 7.3 (`exists_sum_bounds`,
`exists_width_bounds`), the unrolled cost recursion bounds the root call. Here `2^{L_r}` and
`2^{L_c}` are the numbers of rows and columns of the square array of programs:

* `toffoli_root_le`: `O((1 + 2^{L_r} + 2^{L_c}) d)` Toffoli gates;
* `leaf_qubits_le`, `qubits_root_le`: `O((1 + 2^{L_r} + 2^{L_c}) d)` qubits.
-/

namespace Graded.Paper.SelectionCost

open Finset Prog Round Depth Level Level.Pub Supply Bank

/-- **The Toffoli gates of the root call are `O((1 + 2^{L_r} + 2^{L_c}) d)`**: the row selection is
paid once per call and the column selection once per lookup. -/
theorem toffoli_root_le : ∃ C : ℕ, ∀ l, 4095 ≤ l → ∀ Lr Lc : ℕ,
    Tn (plan l) (kk l + 1) Lr Lc 0 ≤ C * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
  obtain ⟨C4, hC4⟩ := sum_slots_poly_le 4
  obtain ⟨C11, hC11⟩ := sum_slots_poly_le 11
  obtain ⟨A, hA⟩ := exists_sum_bounds
  refine ⟨8 + 2 * A + (33 + 8 * Crt') * A + 4678 * C4 + 12 * A + 180000 * C11, fun l hl Lr Lc => ?_⟩
  have hU := Tn_unroll Lr Lc hl
  set S := ∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j with hSdef
  have hS4 := hC4 l hl
  have hS11 := hC11 l hl
  set X := 2 ^ Lr
  set Y := 2 ^ Lc
  set d := 2 ^ l
  -- the invocations
  have hsum : ∑ j ∈ range (kk l + 1), EE l j * AT (plan l) Lr Lc (kk l - j)
      (unL (dLab (plan l)) (kk l) 0 j) ≤
      4 * (1 + X) * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) +
      2 * (∑ j ∈ range (kk l + 1), EE l j * (((plan l).sp (kk l - j)).M +
        ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q)) +
      (27 + 8 * Crt' + 6 * Y) * (∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1)) +
      2339 * (1 + Y) * (S * (l + 1) ^ 4) := by
    calc _ ≤ ∑ j ∈ range (kk l + 1), (4 * (1 + X) * (EE l j * 2 ^ II l j) +
          2 * (EE l j * (((plan l).sp (kk l - j)).M +
            ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q)) +
          (27 + 8 * Crt' + 6 * Y) * (EE l j * (plan l).wid (kk l - j + 1)) +
          2339 * (1 + Y) * (l + 1) ^ 4 * (EE l j * 2 ^ fc l j)) := by
          refine sum_le_sum fun j hj => ?_
          have h := AT_le hl Lr Lc (j := j) (by have := mem_range.1 hj; omega)
          calc EE l j * AT (plan l) Lr Lc (kk l - j) (unL (dLab (plan l)) (kk l) 0 j) ≤
              EE l j * (4 * (1 + 2 ^ Lr) * 2 ^ II l j +
                2 * (((plan l).sp (kk l - j)).M +
                  ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q) +
                (27 + 8 * Crt' + 6 * 2 ^ Lc) * (plan l).wid (kk l - j + 1) +
                2339 * ((1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4)) := Nat.mul_le_mul_left _ h
            _ = _ := by ring
      _ = _ := by
          simp only [sum_add_distrib, ← mul_sum]
          ring
  have hI := sum_EE_II_le hl
  obtain ⟨-, hD, hW, hL, -, -⟩ := hA l hl
  have hE := EE_leaf_le_slots l
  have hK := leafKn_le hl
  have hTl := leafTn_le hl Lc
  -- the leaf-level calls
  have hleaf : EE l (kk l + 1) * leafTn (plan l) Lc ≤
      12 * (1 + Y) * (A * d) + 180000 * (S * (l + 1) ^ 11) := by
    calc EE l (kk l + 1) * leafTn (plan l) Lc ≤
        EE l (kk l + 1) * (12 * ((1 + Y) * (plan l).wid 0) + 60000 * (l + 1) ^ 11) :=
          Nat.mul_le_mul_left _ (hTl.trans (Nat.add_le_add_left hK _))
      _ = 12 * (1 + Y) * (EE l (kk l + 1) * (plan l).wid 0) +
          60000 * (EE l (kk l + 1) * (l + 1) ^ 11) := by ring
      _ ≤ 12 * (1 + Y) * (A * d) + 60000 * (3 * S * (l + 1) ^ 11) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hL)
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hE))
      _ = _ := by ring
  -- collect
  have t1 : 4 * (1 + X) * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) ≤
      8 * ((1 + X + Y) * d) := by
    calc 4 * (1 + X) * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) ≤ 4 * (1 + X) * (2 * d) :=
          Nat.mul_le_mul_left _ hI
      _ = 8 * ((1 + X) * d) := by ring
      _ ≤ 8 * ((1 + X + Y) * d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right (1 + X) Y))
  have t2 : 2 * (∑ j ∈ range (kk l + 1), EE l j * (((plan l).sp (kk l - j)).M +
      ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q)) ≤
      2 * A * ((1 + X + Y) * d) := by
    have : d ≤ (1 + X + Y) * d := Nat.le_mul_of_pos_left _ (by positivity : 0 < 1 + X + Y)
    calc _ ≤ 2 * (A * d) := Nat.mul_le_mul_left _ hD
      _ = 2 * A * d := by ring
      _ ≤ 2 * A * ((1 + X + Y) * d) := Nat.mul_le_mul_left _ this
  have t3 : (27 + 8 * Crt' + 6 * Y) *
      (∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1)) ≤
      (33 + 8 * Crt') * A * ((1 + X + Y) * d) := by
    have hY : 27 + 8 * Crt' + 6 * Y ≤ (33 + 8 * Crt') * (1 + X + Y) := by nlinarith
    calc _ ≤ (33 + 8 * Crt') * (1 + X + Y) * (A * d) := Nat.mul_le_mul hY hW
      _ = _ := by ring
  have t4 : 2339 * (1 + Y) * (S * (l + 1) ^ 4) ≤ 4678 * C4 * ((1 + X + Y) * d) := by
    calc 2339 * (1 + Y) * (S * (l + 1) ^ 4) ≤ 2339 * (1 + Y) * (C4 * d) := Nat.mul_le_mul_left _ hS4
      _ = 2339 * C4 * ((1 + Y) * d) := by ring
      _ ≤ 2339 * C4 * (2 * ((1 + X + Y) * d)) := by
          apply Nat.mul_le_mul_left
          have : (1 + Y) * d ≤ (1 + X + Y) * d :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_add_right 1 X) Y)
          omega
      _ = _ := by ring
  have t5 : 12 * (1 + Y) * (A * d) + 180000 * (S * (l + 1) ^ 11) ≤
      (12 * A + 180000 * C11) * ((1 + X + Y) * d) := by
    have h1 : 12 * (1 + Y) * (A * d) ≤ 12 * A * ((1 + X + Y) * d) := by
      calc 12 * (1 + Y) * (A * d) = 12 * A * ((1 + Y) * d) := by ring
        _ ≤ 12 * A * ((1 + X + Y) * d) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_add_right 1 X) Y))
    have h2 : 180000 * (S * (l + 1) ^ 11) ≤ 180000 * C11 * ((1 + X + Y) * d) := by
      calc 180000 * (S * (l + 1) ^ 11) ≤ 180000 * (C11 * d) := Nat.mul_le_mul_left _ hS11
        _ = 180000 * C11 * d := by ring
        _ ≤ 180000 * C11 * ((1 + X + Y) * d) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < 1 + X + Y))
    calc _ ≤ 12 * A * ((1 + X + Y) * d) + 180000 * C11 * ((1 + X + Y) * d) :=
          Nat.add_le_add h1 h2
      _ = _ := by ring
  calc Tn (plan l) (kk l + 1) Lr Lc 0 ≤ _ := hU
    _ ≤ 8 * ((1 + X + Y) * d) + 2 * A * ((1 + X + Y) * d) +
        (33 + 8 * Crt') * A * ((1 + X + Y) * d) +
        4678 * C4 * ((1 + X + Y) * d) +
        (12 * A + 180000 * C11) * ((1 + X + Y) * d) := by
        have := hsum
        omega
    _ = _ := by ring

/-- **The qubits of a leaf-level call below the root** are `O((1 + 2^{L_r} + 2^{L_c}) d)` when its
phase width is at most `A d`. -/
theorem leaf_qubits_le {l : ℕ} (hl : 4095 ≤ l) (Lr Lc : ℕ) {A : ℕ}
    (hw0 : (plan l).wid 0 ≤ A * 2 ^ l) :
    leafWn (plan l) Lr Lc (unL (dLab (plan l)) (kk l) 0 (kk l + 1)) ≤
      (20 + 10 * A) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) + 22000 * (l + 1) ^ 11 := by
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
  have hYkr : 2 ^ Lc * (plan l).kr 0 ≤ 3 * (A * (2 ^ Lc * 2 ^ l)) := by
    calc 2 ^ Lc * (plan l).kr 0 ≤ 2 ^ Lc * (3 * (A * 2 ^ l)) :=
          Nat.mul_le_mul_left _ (hkr.trans (Nat.mul_le_mul_left _ hw0))
      _ = 3 * (A * (2 ^ Lc * 2 ^ l)) := by ring
  have hd1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hXd : 2 ^ Lr ≤ 2 ^ Lr * 2 ^ l := Nat.le_mul_of_pos_right _ hd1
  have hYd : 2 ^ Lc ≤ 2 ^ Lc * 2 ^ l := Nat.le_mul_of_pos_right _ hd1
  have eR : (20 + 10 * A) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) =
      20 * 2 ^ l + 20 * (2 ^ Lr * 2 ^ l) + 20 * (2 ^ Lc * 2 ^ l) + 10 * (A * 2 ^ l) +
        10 * (A * (2 ^ Lr * 2 ^ l)) + 10 * (A * (2 ^ Lc * 2 ^ l)) := by ring
  rw [eR]
  omega

/-- **The qubits of the root call are `O((1 + 2^{L_r} + 2^{L_c}) d)`.** The calls at one depth
share their registers. -/
theorem qubits_root_le : ∃ C : ℕ, ∀ l, 4095 ≤ l → ∀ Lr Lc : ℕ,
    Wn (plan l) (kk l + 1) Lr Lc 0 ≤ C * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
  obtain ⟨C4, hC4⟩ := sum_slots_poly_le 4
  obtain ⟨C11, hC11⟩ := sum_slots_poly_le 11
  obtain ⟨A₁, hA₁⟩ := exists_sum_bounds
  obtain ⟨A₂, hA₂⟩ := exists_width_bounds
  obtain ⟨A, h₁, h₂⟩ : ∃ A : ℕ, A₁ ≤ A ∧ A₂ ≤ A := ⟨max A₁ A₂, le_max_left _ _, le_max_right _ _⟩
  refine ⟨20 + 20 + (26 + 3 * Crt') * A + 6 * A + 398 * C4 + 5 * A +
    (20 + 10 * A) + 22000 * C11, fun l hl Lr Lc => ?_⟩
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
  have hD := (hA₁ l hl).2.1.trans (Nat.mul_le_mul_right _ h₁)
  have hW1 := le_trans (sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (EE_pos l j))
    ((hA₂ l hl).2.1.trans (Nat.mul_le_mul_right _ h₂))
  have hW0 := (hA₂ l hl).2.2.1.trans (Nat.mul_le_mul_right _ h₂)
  have hLf := leaf_qubits_le hl Lr Lc (le_trans (Nat.le_mul_of_pos_left _ (EE_pos l (kk l + 1)))
    ((hA₂ l hl).2.2.2.trans (Nat.mul_le_mul_right _ h₂)))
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
      (26 + 3 * Crt') * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
    have a1 : (23 + 3 * Crt') * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j + 1)) ≤
        (23 + 3 * Crt') * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
      calc _ ≤ (23 + 3 * Crt') * (A * 2 ^ l) := Nat.mul_le_mul_left _ hW1
        _ = (23 + 3 * Crt') * A * 2 ^ l := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ q0
    have a2 : 3 * (2 ^ Lc * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j + 1))) ≤
        3 * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
      calc _ ≤ 3 * (2 ^ Lc * (A * 2 ^ l)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW1)
        _ = 3 * A * (2 ^ Lc * 2 ^ l) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ q2
    calc _ ≤ (23 + 3 * Crt') * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
          3 * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := Nat.add_le_add a1 a2
      _ = _ := by ring
  have t4 : 3 * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j)) +
      3 * (2 ^ Lc * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j))) ≤
      6 * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
    have a1 : 3 * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j)) ≤
        3 * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
      calc _ ≤ 3 * (A * 2 ^ l) := Nat.mul_le_mul_left _ hW0
        _ = 3 * A * 2 ^ l := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ q0
    have a2 : 3 * (2 ^ Lc * (∑ j ∈ range (kk l + 1), (plan l).wid (kk l - j))) ≤
        3 * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
      calc _ ≤ 3 * (2 ^ Lc * (A * 2 ^ l)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW0)
        _ = 3 * A * (2 ^ Lc * 2 ^ l) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ q2
    calc _ ≤ 3 * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
          3 * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := Nat.add_le_add a1 a2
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
      5 * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
    calc _ ≤ 5 * (A * 2 ^ l) := Nat.mul_le_mul_left _ hD
      _ = 5 * A * 2 ^ l := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ q0
  have t7 : 22000 * (l + 1) ^ 11 ≤ 22000 * C11 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
    calc 22000 * (l + 1) ^ 11 ≤ 22000 * (C11 * 2 ^ l) := Nat.mul_le_mul_left _ hn11
      _ = 22000 * C11 * 2 ^ l := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ q0
  calc Wn (plan l) (kk l + 1) Lr Lc 0 ≤ _ := hU
    _ ≤ 20 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) + 20 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
        (26 + 3 * Crt') * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
        6 * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) + 398 * C4 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
        5 * A * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
        (20 + 10 * A) * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) +
        22000 * C11 * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by omega
    _ = _ := by ring

end Graded.Paper.SelectionCost
