import GradedSynthesis.Level.SelectionCost.WidthSums

/-!
# The operations of the root call (Section 7.6)

The Clifford and Toffoli gates of the root call, with the sums over the calls obtained from the
phase count of Lemma 7.3 (`exists_sum_bounds`). Here `d = 2^l`, `n = l + 1`, and `2^{L_r}`,
`2^{L_c}` are the numbers of rows and columns of the square array of programs:

* `operations_split`: all operations except the reads of the routing settings and the instruction
  lookups are `O((1 + 2^{L_r} + 2^{L_c}) d)`;
* `setting_reads_le`: reading the routing settings costs `O(d²/n)`;
* `lookup_products_le`, `lookup_outputs_le`: for the instruction lookups, the sum of the products
  (inputs) × (outputs) is `O(2^{L_r} 2^{L_c} d²/n)` and the sum of the outputs is `O(2^{L_c} d)`,
  the two quantities needed for the linear maps of Lemma 7.5.
-/

namespace Graded.Paper.SelectionCost

open Finset Prog Round Depth Level Level.Pub Supply Bank

/-- **The operations of the root call, split**: `O((1 + 2^{L_r} + 2^{L_c}) d)` operations, the
reads of the routing settings (`anSum`) and the instruction lookups (`rdSum`). -/
theorem operations_split : ∃ C : ℕ, ∀ l, 4095 ≤ l → ∀ Lr Lc : ℕ,
    On (plan l) (kk l + 1) Lr Lc 0 ≤ C * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) + anSum l + rdSum l Lr Lc := by
  obtain ⟨A, hA⟩ := exists_sum_bounds
  refine ⟨16 * A + 16 * A + (60 + 24 * A + 6) * A + 2 * 9054 * A + 54 * A + 540000 * A,
    fun l hl Lr Lc => ?_⟩
  obtain ⟨hI, hD, hW, hL, hS, hR⟩ := hA l hl
  have hU : On (plan l) (kk l + 1) Lr Lc 0 ≤
      ∑ j ∈ range (kk l + 1), EE l j * AO (plan l) Lr Lc (kk l - j) (lab l j) +
        EE l (kk l + 1) * leafOn (plan l) Lr Lc (lab l (kk l + 1)) := On_unroll Lr Lc hl
  have hsum : ∑ j ∈ range (kk l + 1), EE l j * AO (plan l) Lr Lc (kk l - j) (lab l j) ≤
      8 * (2 + 2 ^ Lr) * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) +
      16 * (∑ j ∈ range (kk l + 1), EE l j * (((plan l).sp (kk l - j)).M +
        ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q)) +
      (60 + 24 * A + 6 * 2 ^ Lc) * (∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1)) +
      9054 * (1 + 2 ^ Lc) * ((∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j) * (l + 1) ^ 4) +
      anSum l +
      ∑ j ∈ range (kk l + 1), EE l j *
        (4 * RB (2 ^ Lr * 2 ^ lab l j) (2 ^ Lc * (plan l).kr (kk l - j + 1)) +
          8 * RB (2 ^ Lr * 2 ^ lab l (j + 1)) (2 ^ Lc * rS l (kk l - j))) := by
    calc _ ≤ ∑ j ∈ range (kk l + 1), (8 * (2 + 2 ^ Lr) * (EE l j * 2 ^ II l j) +
          16 * (EE l j * (((plan l).sp (kk l - j)).M +
            ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q)) +
          (60 + 24 * A + 6 * 2 ^ Lc) * (EE l j * (plan l).wid (kk l - j + 1)) +
          9054 * (1 + 2 ^ Lc) * (EE l j * 2 ^ fc l j * (l + 1) ^ 4) +
          EE l j * (2 * (BatchW.ancN ((plan l).sp (kk l - j)).rt.k ((plan l).sp (kk l - j)).Rb *
            ((plan l).sp (kk l - j)).M)) +
          EE l j * (4 * RB (2 ^ Lr * 2 ^ lab l j) (2 ^ Lc * (plan l).kr (kk l - j + 1)) +
            8 * RB (2 ^ Lr * 2 ^ lab l (j + 1)) (2 ^ Lc * rS l (kk l - j)))) := by
          refine sum_le_sum fun j hj => ?_
          have hj' : j ≤ kk l := by have := mem_range.1 hj; omega
          have h := AO_le hl Lr Lc hj' (hR (kk l - j) (Nat.sub_le _ _))
          calc EE l j * AO (plan l) Lr Lc (kk l - j) (lab l j) ≤ EE l j * _ :=
                Nat.mul_le_mul_left _ h
            _ = _ := by ring
      _ = _ := by
          simp only [sum_add_distrib, ← mul_sum, anSum]
          congr 1
          rw [sum_mul]
  have hLf := leafOn_le hl Lr Lc
  have hleaf : EE l (kk l + 1) * leafOn (plan l) Lr Lc (lab l (kk l + 1)) ≤
      (42 + 12 * 2 ^ Lc) * (EE l (kk l + 1) * (plan l).wid 0) +
        180000 * (EE l (kk l + 1) * (l + 1) ^ 11) +
        EE l (kk l + 1) * (8 * RB (2 ^ Lr * 2 ^ lab l (kk l + 1)) (2 ^ Lc * (plan l).kr 0)) := by
    calc EE l (kk l + 1) * leafOn (plan l) Lr Lc (lab l (kk l + 1)) ≤ EE l (kk l + 1) * _ :=
          Nat.mul_le_mul_left _ hLf
      _ = _ := by ring
  have hn4 : (∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j) * (l + 1) ^ 4 ≤ A * 2 ^ l :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))) hS
  have hE11 := EE_leaf_le_poly l
  have hd1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  set X := 2 ^ Lr
  set Y := 2 ^ Lc
  set d := 2 ^ l
  set Q := (1 + X + Y) * d with hQ
  have q0 : d ≤ Q := Nat.le_mul_of_pos_left _ (by positivity)
  have qX : (2 + X) * d ≤ 2 * Q := by
    have : 2 + X ≤ 2 * (1 + X + Y) := by linarith
    calc (2 + X) * d ≤ 2 * (1 + X + Y) * d := Nat.mul_le_mul_right _ this
      _ = 2 * Q := by rw [hQ]; ring
  have qY : (1 + Y) * d ≤ Q :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_add_right 1 X) Y)
  have t1 : 8 * (2 + X) * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) ≤ 16 * A * Q := by
    calc 8 * (2 + X) * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) ≤ 8 * (2 + X) * (A * d) :=
          Nat.mul_le_mul_left _ hI
      _ = 8 * A * ((2 + X) * d) := by ring
      _ ≤ 8 * A * (2 * Q) := Nat.mul_le_mul_left _ qX
      _ = 16 * A * Q := by ring
  have t2 : 16 * (∑ j ∈ range (kk l + 1), EE l j * (((plan l).sp (kk l - j)).M +
      ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q)) ≤ 16 * A * Q := by
    calc _ ≤ 16 * (A * d) := Nat.mul_le_mul_left _ hD
      _ = 16 * A * d := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ q0
  have t3 : (60 + 24 * A + 6 * Y) *
      (∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1)) ≤ (60 + 24 * A + 6) * A * Q := by
    have : 60 + 24 * A + 6 * Y ≤ (60 + 24 * A + 6) * (1 + X + Y) := by nlinarith
    calc _ ≤ (60 + 24 * A + 6) * (1 + X + Y) * (A * d) := Nat.mul_le_mul this hW
      _ = (60 + 24 * A + 6) * A * Q := by rw [hQ]; ring
  have t4 : 9054 * (1 + Y) * ((∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j) * (l + 1) ^ 4) ≤
      2 * 9054 * A * Q := by
    calc _ ≤ 9054 * (1 + Y) * (A * d) := Nat.mul_le_mul_left _ hn4
      _ = 9054 * A * ((1 + Y) * d) := by ring
      _ ≤ 9054 * A * Q := Nat.mul_le_mul_left _ qY
      _ ≤ _ := by nlinarith
  have t5 : (42 + 12 * Y) * (EE l (kk l + 1) * (plan l).wid 0) ≤ 54 * A * Q := by
    calc _ ≤ (42 + 12 * Y) * (A * d) := Nat.mul_le_mul_left _ hL
      _ ≤ 54 * (1 + Y) * (A * d) := Nat.mul_le_mul_right _ (by linarith)
      _ = 54 * A * ((1 + Y) * d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ qY
  have t6 : 180000 * (EE l (kk l + 1) * (l + 1) ^ 11) ≤ 540000 * A * Q := by
    calc _ ≤ 180000 * (3 * (A * d)) := Nat.mul_le_mul_left _ (hE11.trans (Nat.mul_le_mul_left _ hS))
      _ = 540000 * A * d := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ q0
  have hrd : rdSum l Lr Lc = ∑ j ∈ range (kk l + 1), EE l j *
      (4 * RB (X * 2 ^ lab l j) (Y * (plan l).kr (kk l - j + 1)) +
        8 * RB (X * 2 ^ lab l (j + 1)) (Y * rS l (kk l - j))) +
      EE l (kk l + 1) * (8 * RB (X * 2 ^ lab l (kk l + 1)) (Y * (plan l).kr 0)) := rfl
  rw [hrd]
  have eC : (16 * A + 16 * A + (60 + 24 * A + 6) * A + 2 * 9054 * A + 54 * A + 540000 * A) * Q =
      16 * A * Q + 16 * A * Q + (60 + 24 * A + 6) * A * Q + 2 * 9054 * A * Q + 54 * A * Q +
        540000 * A * Q := by ring
  rw [eC]
  clear_value X Y d Q
  omega

/-- **The reads of the routing settings**: `n · anSum ≤ C d²`. A call at depth `j` reads `O(R)`
routing settings for each of `M` groups (the proof uses only the weaker bound `O(R w)`), and the
number of groups is sublinear in `d`. -/
theorem setting_reads_le : ∃ C : ℕ, ∀ l, 4095 ≤ l → (l + 1) * anSum l ≤ C * (2 ^ l * 2 ^ l) := by
  obtain ⟨A, hA⟩ := exists_sum_bounds
  refine ⟨2 * (7 + 3 * A) * A, fun l hl => ?_⟩
  obtain ⟨-, -, hW, -, -, hR⟩ := hA l hl
  unfold anSum
  rw [mul_sum]
  calc ∑ j ∈ range (kk l + 1), (l + 1) * (EE l j * (2 * (BatchW.ancN ((plan l).sp (kk l - j)).rt.k
        ((plan l).sp (kk l - j)).Rb * ((plan l).sp (kk l - j)).M)))
      ≤ ∑ j ∈ range (kk l + 1), 2 * (7 + 3 * A) * 2 ^ l * (EE l j * (plan l).wid (kk l - j + 1)) := by
        refine sum_le_sum fun j hj => ?_
        have hj' : j ≤ kk l := by have := mem_range.1 hj; omega
        set h := kk l - j with hh
        have hhk : h ≤ kk l := Nat.sub_le _ _
        have h1 := Level.ancN_le ((plan l).sp h).rt.k ((plan l).sp h).Rb
        have h2 := hR h hhk
        have hw := one_le_wid (plan l) h
        have hRb := Rb_le_wid_succ (plan l) h
        have hw1 := one_le_wid (plan l) (h + 1)
        have hRw : ((plan l).sp h).Rb * (plan l).wid h = (plan l).wid (h + 1) := rfl
        -- `N_a ≤ w N_a ≤ w + 3 w k 2^k + 6 R_b w ≤ (7 + 3A) w'`
        have hN : BatchW.ancN ((plan l).sp h).rt.k ((plan l).sp h).Rb ≤
            (7 + 3 * A) * (plan l).wid (h + 1) := by
          have a1 : BatchW.ancN ((plan l).sp h).rt.k ((plan l).sp h).Rb ≤
              (plan l).wid h * BatchW.ancN ((plan l).sp h).rt.k ((plan l).sp h).Rb :=
            Nat.le_mul_of_pos_left _ hw
          have a2 : (plan l).wid h * BatchW.ancN ((plan l).sp h).rt.k ((plan l).sp h).Rb ≤
              (plan l).wid h * (1 + 3 * (((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k) +
                6 * ((plan l).sp h).Rb) := Nat.mul_le_mul_left _ h1
          have e : (plan l).wid h * (1 + 3 * (((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k) +
                6 * ((plan l).sp h).Rb) = (plan l).wid h + 3 * ((plan l).wid h *
                  (((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k)) +
                6 * (((plan l).sp h).Rb * (plan l).wid h) := by ring
          have hwl : (plan l).wid h ≤ (plan l).wid (h + 1) := plan_wid_mono _ (Nat.le_succ h)
          have e2 : (7 + 3 * A) * (plan l).wid (h + 1) =
              7 * (plan l).wid (h + 1) + 3 * (A * (plan l).wid (h + 1)) := by ring
          omega
        have hM := M_le_II hl hj'
        have hII := two_pow_II_le_d hl hj'
        have hnM : (l + 1) * ((plan l).sp h).M ≤ 2 ^ l :=
          le_trans (Nat.mul_le_mul_left _ hM) hII
        calc (l + 1) * (EE l j * (2 * (BatchW.ancN ((plan l).sp h).rt.k ((plan l).sp h).Rb *
              ((plan l).sp h).M)))
            = 2 * EE l j * BatchW.ancN ((plan l).sp h).rt.k ((plan l).sp h).Rb *
                ((l + 1) * ((plan l).sp h).M) := by ring
          _ ≤ 2 * EE l j * ((7 + 3 * A) * (plan l).wid (h + 1)) * 2 ^ l :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) hnM
          _ = 2 * (7 + 3 * A) * 2 ^ l * (EE l j * (plan l).wid (h + 1)) := by ring
    _ = 2 * (7 + 3 * A) * 2 ^ l * ∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1) := by
        rw [mul_sum]
    _ ≤ 2 * (7 + 3 * A) * 2 ^ l * (A * 2 ^ l) := Nat.mul_le_mul_left _ hW
    _ = 2 * (7 + 3 * A) * A * (2 ^ l * 2 ^ l) := by ring

/-- **The products of the instruction lookups**: `n · Σ_e a_e b_e ≤ C 2^{L_r} 2^{L_c} d²`, where
lookup `e` has `a_e` indicators and `b_e` output bits. -/
theorem lookup_products_le : ∃ C : ℕ, ∀ l, 4095 ≤ l → ∀ Lr Lc : ℕ,
    (l + 1) * abSum l Lr Lc ≤ C * (2 ^ Lr * 2 ^ Lc) * (2 ^ l * 2 ^ l) := by
  obtain ⟨A, hA⟩ := exists_sum_bounds
  refine ⟨24 * A + 1088 * A + 48 * A, fun l hl Lr Lc => ?_⟩
  obtain ⟨hI, -, hW, hL, -, -⟩ := hA l hl
  have hn4 := pow_four_le_d hl
  set X := 2 ^ Lr
  set Y := 2 ^ Lc
  set d := 2 ^ l
  have hterm : ∀ j ∈ range (kk l + 1), (l + 1) * (EE l j *
      (4 * ((X * 2 ^ lab l j) * (Y * (plan l).kr (kk l - j + 1))) +
        8 * ((X * 2 ^ lab l (j + 1)) * (Y * rS l (kk l - j))))) ≤
      X * Y * (24 * d * (EE l j * (plan l).wid (kk l - j + 1)) +
        1088 * (l + 1) ^ 4 * (EE l j * 2 ^ II l j)) := by
    intro j hj
    have hj' : j ≤ kk l := by have := mem_range.1 hj; omega
    have hlab : 2 ^ lab l j ≤ 2 * 2 ^ II l j := by
      calc 2 ^ lab l j ≤ 2 ^ (1 + II l j) :=
            Nat.pow_le_pow_right (by norm_num) (unL_plan_le hl j (by omega))
        _ = 2 * 2 ^ II l j := by rw [pow_add, pow_one]
    have hlab1 : 2 ^ lab l (j + 1) = 2 * 2 ^ II l j := by
      rw [show lab l (j + 1) = 1 + II l j from unL_plan hl j hj', pow_add, pow_one]
    have hII := two_pow_II_le_d hl hj'
    have hkr := kr_le (plan l) (kk l - j + 1)
    have hr := rS_le_cube hl (kk l - j) (Nat.sub_le _ _)
    have a1 : (l + 1) * (2 ^ lab l j * (plan l).kr (kk l - j + 1)) ≤
        6 * d * (plan l).wid (kk l - j + 1) := by
      calc (l + 1) * (2 ^ lab l j * (plan l).kr (kk l - j + 1)) ≤
          (l + 1) * ((2 * 2 ^ II l j) * (3 * (plan l).wid (kk l - j + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hlab hkr)
        _ = 6 * ((l + 1) * 2 ^ II l j) * (plan l).wid (kk l - j + 1) := by ring
        _ ≤ 6 * d * (plan l).wid (kk l - j + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hII)
    have a2 : (l + 1) * (2 ^ lab l (j + 1) * rS l (kk l - j)) ≤
        136 * (l + 1) ^ 4 * 2 ^ II l j := by
      rw [hlab1]
      calc (l + 1) * (2 * 2 ^ II l j * rS l (kk l - j)) ≤
          (l + 1) * (2 * 2 ^ II l j * (68 * (l + 1) ^ 3)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
        _ = 136 * (l + 1) ^ 4 * 2 ^ II l j := by ring
    calc (l + 1) * (EE l j * (4 * ((X * 2 ^ lab l j) * (Y * (plan l).kr (kk l - j + 1))) +
          8 * ((X * 2 ^ lab l (j + 1)) * (Y * rS l (kk l - j)))))
        = X * Y * EE l j * (4 * ((l + 1) * (2 ^ lab l j * (plan l).kr (kk l - j + 1))) +
            8 * ((l + 1) * (2 ^ lab l (j + 1) * rS l (kk l - j)))) := by ring
      _ ≤ X * Y * EE l j * (4 * (6 * d * (plan l).wid (kk l - j + 1)) +
            8 * (136 * (l + 1) ^ 4 * 2 ^ II l j)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ a1)
            (Nat.mul_le_mul_left _ a2))
      _ = X * Y * (24 * d * (EE l j * (plan l).wid (kk l - j + 1)) +
            1088 * (l + 1) ^ 4 * (EE l j * 2 ^ II l j)) := by ring
  -- the leaf-level calls
  have hleaf : (l + 1) * (EE l (kk l + 1) * (8 * ((X * 2 ^ lab l (kk l + 1)) *
      (Y * (plan l).kr 0)))) ≤ X * Y * (48 * d * (EE l (kk l + 1) * (plan l).wid 0)) := by
    have hlab1 : 2 ^ lab l (kk l + 1) = 2 * 2 ^ II l (kk l) := by
      rw [show lab l (kk l + 1) = 1 + II l (kk l) from unL_plan hl (kk l) le_rfl, pow_add,
        pow_one]
    have hII := two_pow_II_le_d hl (j := kk l) le_rfl
    have hkr := kr_le (plan l) 0
    calc (l + 1) * (EE l (kk l + 1) * (8 * ((X * 2 ^ lab l (kk l + 1)) * (Y * (plan l).kr 0))))
        = X * Y * EE l (kk l + 1) * (16 * ((l + 1) * 2 ^ II l (kk l)) * (plan l).kr 0) := by
          rw [hlab1]; ring
      _ ≤ X * Y * EE l (kk l + 1) * (16 * d * (3 * (plan l).wid 0)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hII) hkr)
      _ = X * Y * (48 * d * (EE l (kk l + 1) * (plan l).wid 0)) := by ring
  have hab : abSum l Lr Lc = ∑ j ∈ range (kk l + 1), EE l j *
      (4 * ((X * 2 ^ lab l j) * (Y * (plan l).kr (kk l - j + 1))) +
        8 * ((X * 2 ^ lab l (j + 1)) * (Y * rS l (kk l - j)))) +
      EE l (kk l + 1) * (8 * ((X * 2 ^ lab l (kk l + 1)) * (Y * (plan l).kr 0))) := rfl
  rw [hab, mul_add]
  have hs : (l + 1) * ∑ j ∈ range (kk l + 1), EE l j *
      (4 * ((X * 2 ^ lab l j) * (Y * (plan l).kr (kk l - j + 1))) +
        8 * ((X * 2 ^ lab l (j + 1)) * (Y * rS l (kk l - j)))) ≤
      X * Y * (24 * d * (∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1)) +
        1088 * (l + 1) ^ 4 * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j)) := by
    rw [mul_sum]
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  have b1 : 24 * d * (∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1)) ≤
      24 * A * (d * d) := by
    calc _ ≤ 24 * d * (A * d) := Nat.mul_le_mul_left _ hW
      _ = 24 * A * (d * d) := by ring
  have b2 : 1088 * (l + 1) ^ 4 * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) ≤
      1088 * A * (d * d) := by
    calc _ ≤ 1088 * d * (A * d) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn4) hI
      _ = 1088 * A * (d * d) := by ring
  have b3 : 48 * d * (EE l (kk l + 1) * (plan l).wid 0) ≤ 48 * A * (d * d) := by
    calc _ ≤ 48 * d * (A * d) := Nat.mul_le_mul_left _ hL
      _ = 48 * A * (d * d) := by ring
  calc _ ≤ X * Y * (24 * d * (∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1)) +
        1088 * (l + 1) ^ 4 * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j)) +
        X * Y * (48 * d * (EE l (kk l + 1) * (plan l).wid 0)) := Nat.add_le_add hs hleaf
    _ ≤ X * Y * (24 * A * (d * d) + 1088 * A * (d * d)) + X * Y * (48 * A * (d * d)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add b1 b2)) (Nat.mul_le_mul_left _ b3)
    _ = (24 * A + 1088 * A + 48 * A) * (X * Y) * (d * d) := by ring

/-- **The outputs of the instruction lookups for the corrections and the seeds**:
`Σ_e b_e ≤ C 2^{L_c} d`. The settings of the routing circuits are not included here. -/
theorem lookup_outputs_le : ∃ C : ℕ, ∀ l, 4095 ≤ l → ∀ Lc : ℕ, bSum l Lc ≤ C * (2 ^ Lc * 2 ^ l) := by
  obtain ⟨A, hA⟩ := exists_sum_bounds
  refine ⟨12 * A + 544 * A + 24 * A, fun l hl Lc => ?_⟩
  obtain ⟨-, -, hW, hL, hS, -⟩ := hA l hl
  have hP := sum_EE_poly_le l 3 (by norm_num)
  set Y := 2 ^ Lc
  set d := 2 ^ l
  have hterm : ∀ j ∈ range (kk l + 1), EE l j *
      (4 * (Y * (plan l).kr (kk l - j + 1)) + 8 * (Y * rS l (kk l - j))) ≤
      Y * (12 * (EE l j * (plan l).wid (kk l - j + 1)) + 544 * (EE l j * (l + 1) ^ 3)) := by
    intro j hj
    have hkr := kr_le (plan l) (kk l - j + 1)
    have hr := rS_le_cube hl (kk l - j) (Nat.sub_le _ _)
    calc EE l j * (4 * (Y * (plan l).kr (kk l - j + 1)) + 8 * (Y * rS l (kk l - j)))
        = Y * (4 * (EE l j * (plan l).kr (kk l - j + 1)) + 8 * (EE l j * rS l (kk l - j))) := by
          ring
      _ ≤ Y * (4 * (EE l j * (3 * (plan l).wid (kk l - j + 1))) +
            8 * (EE l j * (68 * (l + 1) ^ 3))) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkr))
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)))
      _ = Y * (12 * (EE l j * (plan l).wid (kk l - j + 1)) + 544 * (EE l j * (l + 1) ^ 3)) := by
          ring
  have hb : bSum l Lc = ∑ j ∈ range (kk l + 1), EE l j *
      (4 * (Y * (plan l).kr (kk l - j + 1)) + 8 * (Y * rS l (kk l - j))) +
      EE l (kk l + 1) * (8 * (Y * (plan l).kr 0)) := rfl
  rw [hb]
  have hs : ∑ j ∈ range (kk l + 1), EE l j *
      (4 * (Y * (plan l).kr (kk l - j + 1)) + 8 * (Y * rS l (kk l - j))) ≤
      Y * (12 * (∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1)) +
        544 * ((∑ j ∈ range (kk l + 1), EE l j) * (l + 1) ^ 3)) := by
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
  have hk := kr_le (plan l) 0
  have hleaf : EE l (kk l + 1) * (8 * (Y * (plan l).kr 0)) ≤
      Y * (24 * (EE l (kk l + 1) * (plan l).wid 0)) := by
    calc EE l (kk l + 1) * (8 * (Y * (plan l).kr 0)) = Y * (8 * (EE l (kk l + 1) * (plan l).kr 0)) :=
          by ring
      _ ≤ Y * (8 * (EE l (kk l + 1) * (3 * (plan l).wid 0))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk))
      _ = Y * (24 * (EE l (kk l + 1) * (plan l).wid 0)) := by ring
  have b2 : (∑ j ∈ range (kk l + 1), EE l j) * (l + 1) ^ 3 ≤ A * d := hP.trans hS
  calc _ ≤ Y * (12 * (∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1)) +
        544 * ((∑ j ∈ range (kk l + 1), EE l j) * (l + 1) ^ 3)) +
        Y * (24 * (EE l (kk l + 1) * (plan l).wid 0)) := Nat.add_le_add hs hleaf
    _ ≤ Y * (12 * (A * d) + 544 * (A * d)) + Y * (24 * (A * d)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hW)
          (Nat.mul_le_mul_left _ b2))) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL))
    _ = (12 * A + 544 * A + 24 * A) * (Y * d) := by ring

end Graded.Paper.SelectionCost
