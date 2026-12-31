import GradedSynthesis.Level.AsymO2

/-!
# The operations of the root call: the reads (Eqs. (209), (210), (228))

* `n_anSum_le`: the reads of the routing settings, `n · anSum ≤ C d²`: at depth `j` there are
  `N_a = O(w')` routing ancillas and `M ≤ 2^{I_j}` groups, and `n 2^{I_j} ≤ d`.
* `n_abSum_le`: the table reads have `a = 2^{L_r} 2^{L_i}` inputs with `n 2^{L_i} ≤ 2d` and
  `b = 2^{L_c} K` outputs with `Σ E K = O(d)`, so `n Σ a b ≤ C 2^{L_r} 2^{L_c} d²`.
* `bSum_le`: their outputs, `Σ b ≤ C 2^{L_c} d`.
* `RB_le_real`, `rdSum_le_real`: **the Gray-code bound (228)** for every read,
  `RB a b ≤ 9 (a b / log₂(2 + b) + b)` with `log₂(2 + b) ≥ max(1, L_c)` since `b ≥ 2^{L_c}`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

open Prog Round Depth Pub Supply Bank

/-- **The reads of the routing settings**: `n · anSum ≤ C d²`. -/
theorem n_anSum_le : ∃ C : ℕ, ∀ l, 4095 ≤ l → (l + 1) * anSum l ≤ C * (2 ^ l * 2 ^ l) := by
  obtain ⟨A, hA⟩ := ex_sums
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
        have h1 := ancN_le ((plan l).sp h).rt.k ((plan l).sp h).Rb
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

/-- **The products of the table reads**: `n · abSum ≤ C 2^{L_r} 2^{L_c} d²`. -/
theorem n_abSum_le : ∃ C : ℕ, ∀ l, 4095 ≤ l → ∀ Lr Lc : ℕ,
    (l + 1) * abSum l Lr Lc ≤ C * (2 ^ Lr * 2 ^ Lc) * (2 ^ l * 2 ^ l) := by
  obtain ⟨A, hA⟩ := ex_sums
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

/-- **The outputs of the table reads**: `bSum ≤ C 2^{L_c} d`. -/
theorem bSum_le : ∃ C : ℕ, ∀ l, 4095 ≤ l → ∀ Lc : ℕ, bSum l Lc ≤ C * (2 ^ Lc * 2 ^ l) := by
  obtain ⟨A, hA⟩ := ex_sums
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

/-! ### The Gray-code bound of the reads -/

/-- **The Gray-code bound (228) for a read with `b = 2^{L_c} K` outputs**:
`RB a b ≤ 9 (a b / max(1, L_c) + b)`, since `log₂(2 + b) ≥ max(1, L_c)`. -/
lemma RB_le_real (a Lc K : ℕ) :
    (RB a (2 ^ Lc * K) : ℝ) ≤
      9 * ((a : ℝ) * ((2 ^ Lc * K : ℕ) : ℝ) / max 1 (Lc : ℝ) + ((2 ^ Lc * K : ℕ) : ℝ)) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp [RB]
  have h1 := Ext.blockBound_le_logb a (2 ^ Lc * K)
  have hb : ((2 : ℝ) ^ Lc) ≤ ((2 ^ Lc * K : ℕ) : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) Lc]
  have hb0 : (0 : ℝ) ≤ ((2 ^ Lc * K : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (2 + ((2 ^ Lc * K : ℕ) : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simp only [Real.rpow_one]
    linarith
  have hlogc : (Lc : ℝ) ≤ Real.logb 2 (2 + ((2 ^ Lc * K : ℕ) : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    linarith
  have hmax : max 1 (Lc : ℝ) ≤ Real.logb 2 (2 + ((2 ^ Lc * K : ℕ) : ℝ)) := max_le hlog1 hlogc
  have hm0 : (0 : ℝ) < max 1 (Lc : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hab : (0 : ℝ) ≤ (a : ℝ) * ((2 ^ Lc * K : ℕ) : ℝ) := by positivity
  have h2 : (a : ℝ) * ((2 ^ Lc * K : ℕ) : ℝ) / Real.logb 2 (2 + ((2 ^ Lc * K : ℕ) : ℝ)) ≤
      (a : ℝ) * ((2 ^ Lc * K : ℕ) : ℝ) / max 1 (Lc : ℝ) :=
    div_le_div_of_nonneg_left hab hm0 hmax
  unfold RB
  calc _ ≤ 9 * ((a : ℝ) * ((2 ^ Lc * K : ℕ) : ℝ) / Real.logb 2 (2 + ((2 ^ Lc * K : ℕ) : ℝ)) +
        ((2 ^ Lc * K : ℕ) : ℝ)) := h1
    _ ≤ _ := by linarith

lemma sum_rearr (s : Finset ℕ) (x y : ℕ → ℝ) (x' y' Λ : ℝ) :
    ∑ j ∈ s, 9 * (x j / Λ + y j) + 9 * (x' / Λ + y') =
      9 * ((∑ j ∈ s, x j + x') / Λ + (∑ j ∈ s, y j + y')) := by
  simp only [mul_add, add_div, Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  ring

/-- **All table reads with the Gray-code bound (228)**:
`rdSum ≤ 9 (abSum / max(1, L_c) + bSum)`. -/
theorem rdSum_le_real (l Lr Lc : ℕ) :
    (rdSum l Lr Lc : ℝ) ≤ 9 * ((abSum l Lr Lc : ℝ) / max 1 (Lc : ℝ) + bSum l Lc) := by
  have hm0 : (0 : ℝ) < max 1 (Lc : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  set Λ := max 1 (Lc : ℝ)
  have key : ∀ a K : ℕ, (RB a (2 ^ Lc * K) : ℝ) ≤
      9 * (((a * (2 ^ Lc * K) : ℕ) : ℝ) / Λ + ((2 ^ Lc * K : ℕ) : ℝ)) := by
    intro a K
    have := RB_le_real a Lc K
    push_cast at this ⊢
    exact this
  unfold rdSum abSum bSum
  push_cast
  have hterm : ∀ j ∈ range (kk l + 1),
      (EE l j : ℝ) * (4 * (RB (2 ^ Lr * 2 ^ lab l j) (2 ^ Lc * (plan l).kr (kk l - j + 1)) : ℝ) +
        8 * (RB (2 ^ Lr * 2 ^ lab l (j + 1)) (2 ^ Lc * rS l (kk l - j)) : ℝ)) ≤
      9 * ((EE l j : ℝ) * (4 * ((2 : ℝ) ^ Lr * 2 ^ lab l j * (2 ^ Lc * ((plan l).kr (kk l - j + 1) : ℝ))) +
          8 * ((2 : ℝ) ^ Lr * 2 ^ lab l (j + 1) * (2 ^ Lc * (rS l (kk l - j) : ℝ)))) / Λ +
        (EE l j : ℝ) * (4 * ((2 : ℝ) ^ Lc * ((plan l).kr (kk l - j + 1) : ℝ)) +
          8 * ((2 : ℝ) ^ Lc * (rS l (kk l - j) : ℝ)))) := by
    intro j _
    have k1 := key (2 ^ Lr * 2 ^ lab l j) ((plan l).kr (kk l - j + 1))
    have k2 := key (2 ^ Lr * 2 ^ lab l (j + 1)) (rS l (kk l - j))
    push_cast at k1 k2
    have hE : (0 : ℝ) ≤ EE l j := Nat.cast_nonneg _
    have e : 9 * ((EE l j : ℝ) * (4 * ((2 : ℝ) ^ Lr * 2 ^ lab l j * (2 ^ Lc *
        ((plan l).kr (kk l - j + 1) : ℝ))) + 8 * ((2 : ℝ) ^ Lr * 2 ^ lab l (j + 1) * (2 ^ Lc *
          (rS l (kk l - j) : ℝ)))) / Λ + (EE l j : ℝ) * (4 * ((2 : ℝ) ^ Lc *
            ((plan l).kr (kk l - j + 1) : ℝ)) + 8 * ((2 : ℝ) ^ Lc * (rS l (kk l - j) : ℝ)))) =
        (EE l j : ℝ) * (4 * (9 * ((2 : ℝ) ^ Lr * 2 ^ lab l j * (2 ^ Lc *
          ((plan l).kr (kk l - j + 1) : ℝ)) / Λ + 2 ^ Lc * ((plan l).kr (kk l - j + 1) : ℝ))) +
          8 * (9 * ((2 : ℝ) ^ Lr * 2 ^ lab l (j + 1) * (2 ^ Lc * (rS l (kk l - j) : ℝ)) / Λ +
            2 ^ Lc * (rS l (kk l - j) : ℝ)))) := by
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hE
  have hs := sum_le_sum hterm
  have hl0 : (0 : ℝ) ≤ EE l (kk l + 1) := Nat.cast_nonneg _
  have k3 := key (2 ^ Lr * 2 ^ lab l (kk l + 1)) ((plan l).kr 0)
  push_cast at k3
  have hleaf : (EE l (kk l + 1) : ℝ) * (8 * (RB (2 ^ Lr * 2 ^ lab l (kk l + 1))
      (2 ^ Lc * (plan l).kr 0) : ℝ)) ≤
      9 * ((EE l (kk l + 1) : ℝ) * (8 * ((2 : ℝ) ^ Lr * 2 ^ lab l (kk l + 1) *
        (2 ^ Lc * ((plan l).kr 0 : ℝ)))) / Λ +
        (EE l (kk l + 1) : ℝ) * (8 * ((2 : ℝ) ^ Lc * ((plan l).kr 0 : ℝ)))) := by
    have e : 9 * ((EE l (kk l + 1) : ℝ) * (8 * ((2 : ℝ) ^ Lr * 2 ^ lab l (kk l + 1) *
        (2 ^ Lc * ((plan l).kr 0 : ℝ)))) / Λ +
        (EE l (kk l + 1) : ℝ) * (8 * ((2 : ℝ) ^ Lc * ((plan l).kr 0 : ℝ)))) =
        (EE l (kk l + 1) : ℝ) * (8 * (9 * ((2 : ℝ) ^ Lr * 2 ^ lab l (kk l + 1) *
          (2 ^ Lc * ((plan l).kr 0 : ℝ)) / Λ + 2 ^ Lc * ((plan l).kr 0 : ℝ)))) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hl0
  have e2 := sum_rearr (range (kk l + 1))
    (fun j => (EE l j : ℝ) * (4 * ((2 : ℝ) ^ Lr * 2 ^ lab l j *
      (2 ^ Lc * ((plan l).kr (kk l - j + 1) : ℝ))) + 8 * ((2 : ℝ) ^ Lr * 2 ^ lab l (j + 1) *
        (2 ^ Lc * (rS l (kk l - j) : ℝ)))))
    (fun j => (EE l j : ℝ) * (4 * ((2 : ℝ) ^ Lc * ((plan l).kr (kk l - j + 1) : ℝ)) +
      8 * ((2 : ℝ) ^ Lc * (rS l (kk l - j) : ℝ))))
    ((EE l (kk l + 1) : ℝ) * (8 * ((2 : ℝ) ^ Lr * 2 ^ lab l (kk l + 1) *
      (2 ^ Lc * ((plan l).kr 0 : ℝ)))))
    ((EE l (kk l + 1) : ℝ) * (8 * ((2 : ℝ) ^ Lc * ((plan l).kr 0 : ℝ)))) Λ
  rw [← e2]
  linarith

end Level

end Graded
