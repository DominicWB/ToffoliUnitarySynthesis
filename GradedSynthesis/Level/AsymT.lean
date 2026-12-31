import GradedSynthesis.Level.AsymSum

/-!
# The Toffoli count of the root call (Eq. (42), first bound)

For `l ≥ 4095` and the plan of the schedule, the unrolled recursion (`Tn_unroll`) bounds the
Toffoli gates of the root call by the local costs of the `E_j` invocations at every depth `j ≤ k`
and of the `E_{k+1}` leaf-level calls. Each invocation at depth `j` costs (`AT_le`)

* its indicators, `4 (1 + 2^{L_r}) 2^{I_j}` (the full child label has `1 + I_j` bits, Eq. (220));
* its decoders, `2 (M + q²)`;
* its copies, flags, scatters, router and reversal, `O(w')`, and the corrections of its phase
  state, `6 · 2^{L_c} w'`;
* polynomial terms per time slot (words, timestamps, shifts, colour gates), `O((1 + 2^{L_c}) s n⁴)`;

and each leaf-level call `12 (1 + 2^{L_c}) w_0` and the `O(n^{11})` gates of the leaf circuit.
With Eqs. (207)–(209) (`sum_EE_II_le`, `sum_EE_dec_le`, `sum_EE_wid_le`, `sum_slots_poly_le`,
`EE_leaf_wid_le`) the total is `O((1 + 2^{L_r} + 2^{L_c}) d)` (`Tn_root_le`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

open Prog Round Depth Pub

variable {l : ℕ} (hl : 4095 ≤ l) (Lr Lc : ℕ)
include hl

/-- The full child label of an invocation at depth `j ≤ k` has `1 + I_j` bits. -/
lemma Lch_unL {j : ℕ} (hj : j ≤ kk l) :
    Lch (plan l) (kk l - j) (unL (dLab (plan l)) (kk l) 0 j) = 1 + II l j := by
  rw [← unL_plan hl j hj]
  rfl

omit hl in
/-- The number of time slots of an invocation at depth `j ≤ k` is `s_j`. -/
lemma hcL_depth {j : ℕ} (hj : j ≤ kk l) : hcL l (kk l - j) = fc l j := by
  rw [hcL_eq_fc, Nat.sub_sub_self hj]

/-- **The polynomial terms of an invocation**: the enable and the wrapper (`21`), the two words
(`2 wordT`) and the `s` time slots (`slotT`) are at most `2339 (1 + 2^{L_c}) s n⁴`. -/
lemma polyT_le {j : ℕ} (hj : j ≤ kk l) :
    21 + 2 * wordT l (kk l - j) Lc + 2 ^ hcL l (kk l - j) * slotT l (kk l - j) ≤
      2339 * ((1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4) := by
  rw [hcL_depth hj]
  unfold wordT
  have hr := rS_le_cube hl (kk l - j) (Nat.sub_le _ _)
  have hs := slotT_le hl (h := kk l - j) (by omega)
  set X := 2 ^ Lc
  set S := 2 ^ fc l j
  set N := (l + 1) ^ 4
  set B := (1 + X) * S * N
  have hS : 1 ≤ S := Nat.one_le_two_pow
  have hN : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
  have hn3 : (l + 1) ^ 3 ≤ N := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hn2 : (l + 1) ^ 2 ≤ N := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hXB : X * N ≤ B := by
    calc X * N = X * 1 * N := by ring
      _ ≤ (1 + X) * S * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_left X 1) hS)
  have hNB : N ≤ B := by
    calc N = 1 * 1 * N := by ring
      _ ≤ (1 + X) * S * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right 1 X) hS)
  have hSB : S * N ≤ B := by
    calc S * N = 1 * S * N := by ring
      _ ≤ (1 + X) * S * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right 1 X))
  have h1 : X * rS l (kk l - j) ≤ 68 * B := by
    calc X * rS l (kk l - j) ≤ X * (68 * N) :=
          Nat.mul_le_mul_left _ (hr.trans (Nat.mul_le_mul_left _ hn3))
      _ = 68 * (X * N) := by ring
      _ ≤ 68 * B := Nat.mul_le_mul_left _ hXB
  have h2 : S * slotT l (kk l - j) ≤ 1500 * B := by
    calc S * slotT l (kk l - j) ≤ S * (1500 * N) :=
          Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left _ hn2))
      _ = 1500 * (S * N) := by ring
      _ ≤ 1500 * B := Nat.mul_le_mul_left _ hSB
  have h3 : 1 ≤ B := hN.trans hNB
  omega

/-- **The local Toffoli gates of an invocation at depth `j ≤ k`.** -/
lemma AT_le {j : ℕ} (hj : j ≤ kk l) :
    AT (plan l) Lr Lc (kk l - j) (unL (dLab (plan l)) (kk l) 0 j) ≤
      4 * (1 + 2 ^ Lr) * 2 ^ II l j +
      2 * (((plan l).sp (kk l - j)).M + ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q) +
      (27 + 8 * Crt' + 6 * 2 ^ Lc) * (plan l).wid (kk l - j + 1) +
      2339 * ((1 + 2 ^ Lc) * 2 ^ fc l j * (l + 1) ^ 4) := by
  have h1 := locT_le (plan l) (kk l - j) Lr Lc (unL (dLab (plan l)) (kk l) 0 j)
  rw [Lch_unL hl hj, pow_add, pow_one] at h1
  have h2 := wid_rt_le hl (h := kk l - j) (Nat.sub_le _ _)
  have h3 := polyT_le hl Lc hj
  unfold AT
  have e1 : 2 * ((1 + 2 ^ Lr) * (2 * 2 ^ II l j)) = 4 * (1 + 2 ^ Lr) * 2 ^ II l j := by ring
  have e2 : (27 + 8 * Crt' + 6 * 2 ^ Lc) * (plan l).wid (kk l - j + 1) =
      27 * (plan l).wid (kk l - j + 1) + 8 * (Crt' * (plan l).wid (kk l - j + 1)) +
        6 * (2 ^ Lc * (plan l).wid (kk l - j + 1)) := by ring
  rw [e2]
  omega

/-- The leaf-level calls: `leafTn ≤ 12 (1 + 2^{L_c}) w_0 + leafKn`. -/
lemma leafTn_le : leafTn (plan l) Lc ≤ 12 * ((1 + 2 ^ Lc) * (plan l).wid 0) + leafKn l := by
  have hk := kr_le (plan l) 0
  unfold leafTn
  have : 2 * (6 * (plan l).wid 0 + 2 * (2 ^ Lc * (plan l).kr 0)) ≤
      12 * ((1 + 2 ^ Lc) * (plan l).wid 0) := by
    have h1 : 2 ^ Lc * (plan l).kr 0 ≤ 2 ^ Lc * (3 * (plan l).wid 0) := Nat.mul_le_mul_left _ hk
    have e : 12 * ((1 + 2 ^ Lc) * (plan l).wid 0) =
        12 * (plan l).wid 0 + 4 * (2 ^ Lc * (3 * (plan l).wid 0)) := by ring
    omega
  omega

omit hl in
/-- `E_{k+1} ≤ 3 Σ_{j ≤ k} E_j s_j`. -/
lemma EE_leaf_le_slots (l : ℕ) :
    EE l (kk l + 1) ≤ 3 * ∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j := by
  rw [EE_succ, sum_range_succ]
  have : 3 * 2 ^ fc l (kk l) * EE l (kk l) = 3 * (EE l (kk l) * 2 ^ fc l (kk l)) := by ring
  rw [this]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

end Level

end Graded

namespace Graded

namespace Level

open Prog Round Depth Pub

/-- **The Toffoli bound of the root call is `O((1 + 2^{L_r} + 2^{L_c}) d)`.** -/
theorem Tn_root_le : ∃ C : ℕ, ∀ l, 4095 ≤ l → ∀ Lr Lc : ℕ,
    Tn (plan l) (kk l + 1) Lr Lc 0 ≤ C * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
  obtain ⟨C4, hC4⟩ := sum_slots_poly_le 4
  obtain ⟨C11, hC11⟩ := sum_slots_poly_le 11
  refine ⟨8 + 2 * CW5 + 4 + (33 + 8 * Crt') * (CW2 + CWroot) + 4678 * C4 + 12 * CW2 +
    180000 * C11, fun l hl Lr Lc => ?_⟩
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
  have hD := sum_EE_dec_le hl
  have hW := sum_EE_wid_le hl
  have hL := EE_leaf_wid_le hl
  have hE := EE_leaf_le_slots l
  have hK := leafKn_le hl
  have hTl := leafTn_le hl Lc
  -- the leaf-level calls
  have hleaf : EE l (kk l + 1) * leafTn (plan l) Lc ≤
      12 * (1 + Y) * (CW2 * d) + 180000 * (S * (l + 1) ^ 11) := by
    calc EE l (kk l + 1) * leafTn (plan l) Lc ≤
        EE l (kk l + 1) * (12 * ((1 + Y) * (plan l).wid 0) + 60000 * (l + 1) ^ 11) :=
          Nat.mul_le_mul_left _ (hTl.trans (Nat.add_le_add_left hK _))
      _ = 12 * (1 + Y) * (EE l (kk l + 1) * (plan l).wid 0) +
          60000 * (EE l (kk l + 1) * (l + 1) ^ 11) := by ring
      _ ≤ 12 * (1 + Y) * (CW2 * d) + 60000 * (3 * S * (l + 1) ^ 11) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hL)
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hE))
      _ = _ := by ring
  -- collect
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have t1 : 4 * (1 + X) * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) ≤
      8 * ((1 + X + Y) * d) := by
    calc 4 * (1 + X) * (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) ≤ 4 * (1 + X) * (2 * d) :=
          Nat.mul_le_mul_left _ hI
      _ = 8 * ((1 + X) * d) := by ring
      _ ≤ 8 * ((1 + X + Y) * d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right (1 + X) Y))
  have t2 : 2 * (∑ j ∈ range (kk l + 1), EE l j * (((plan l).sp (kk l - j)).M +
      ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q)) ≤
      (2 * CW5 + 4) * ((1 + X + Y) * d) := by
    have : d ≤ (1 + X + Y) * d := Nat.le_mul_of_pos_left _ (by positivity : 0 < 1 + X + Y)
    calc _ ≤ 2 * (CW5 * d + 2) := Nat.mul_le_mul_left _ hD
      _ ≤ 2 * (CW5 * d + 2 * d) := by omega
      _ = (2 * CW5 + 4) * d := by ring
      _ ≤ (2 * CW5 + 4) * ((1 + X + Y) * d) := Nat.mul_le_mul_left _ this
  have t3 : (27 + 8 * Crt' + 6 * Y) *
      (∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1)) ≤
      (33 + 8 * Crt') * (CW2 + CWroot) * ((1 + X + Y) * d) := by
    have hY : 27 + 8 * Crt' + 6 * Y ≤ (33 + 8 * Crt') * (1 + X + Y) := by nlinarith
    calc _ ≤ (33 + 8 * Crt') * (1 + X + Y) * ((CW2 + CWroot) * d) := Nat.mul_le_mul hY hW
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
  have t5 : 12 * (1 + Y) * (CW2 * d) + 180000 * (S * (l + 1) ^ 11) ≤
      (12 * CW2 + 180000 * C11) * ((1 + X + Y) * d) := by
    have h1 : 12 * (1 + Y) * (CW2 * d) ≤ 12 * CW2 * ((1 + X + Y) * d) := by
      calc 12 * (1 + Y) * (CW2 * d) = 12 * CW2 * ((1 + Y) * d) := by ring
        _ ≤ 12 * CW2 * ((1 + X + Y) * d) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_add_right 1 X) Y))
    have h2 : 180000 * (S * (l + 1) ^ 11) ≤ 180000 * C11 * ((1 + X + Y) * d) := by
      calc 180000 * (S * (l + 1) ^ 11) ≤ 180000 * (C11 * d) := Nat.mul_le_mul_left _ hS11
        _ = 180000 * C11 * d := by ring
        _ ≤ 180000 * C11 * ((1 + X + Y) * d) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < 1 + X + Y))
    calc _ ≤ 12 * CW2 * ((1 + X + Y) * d) + 180000 * C11 * ((1 + X + Y) * d) :=
          Nat.add_le_add h1 h2
      _ = _ := by ring
  calc Tn (plan l) (kk l + 1) Lr Lc 0 ≤ _ := hU
    _ ≤ 8 * ((1 + X + Y) * d) + (2 * CW5 + 4) * ((1 + X + Y) * d) +
        (33 + 8 * Crt') * (CW2 + CWroot) * ((1 + X + Y) * d) +
        4678 * C4 * ((1 + X + Y) * d) +
        (12 * CW2 + 180000 * C11) * ((1 + X + Y) * d) := by
        have := hsum
        omega
    _ = _ := by ring

end Level

end Graded
