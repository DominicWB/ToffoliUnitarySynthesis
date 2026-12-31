import GradedSynthesis.Level.AsymO1

/-!
# The operations of the root call: the sums (Eqs. (208)–(210))

The estimates of the operation bound of the root call, with all constants packaged
existentially (`ex_sums`):

* `On_le_split`: `On ≤ C (1 + 2^{L_r} + 2^{L_c}) d + anSum + rdSum`;
* `n_anSum_le`: the reads of the routing settings, `n · anSum ≤ C d²`;
* `n_abSum_le`: the products of the table reads, `n · abSum ≤ C 2^{L_r} 2^{L_c} d²`;
* `bSum_le`: the outputs of the table reads, `bSum ≤ C 2^{L_c} d`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

open Prog Round Depth Pub Supply Bank

/-- **The sums over the invocations, with one constant** (Eqs. (208)–(210)): the indicators, the
decoders, the widths of the invocations and of the leaf-level calls, the polynomial terms of
the time slots, and the routers. -/
theorem ex_sums : ∃ A : ℕ, ∀ l, 4095 ≤ l →
    (∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j) ≤ A * 2 ^ l ∧
    (∑ j ∈ range (kk l + 1), EE l j * (((plan l).sp (kk l - j)).M +
      ((plan l).sp (kk l - j)).q * ((plan l).sp (kk l - j)).q)) ≤ A * 2 ^ l ∧
    (∑ j ∈ range (kk l + 1), EE l j * (plan l).wid (kk l - j + 1)) ≤ A * 2 ^ l ∧
    EE l (kk l + 1) * (plan l).wid 0 ≤ A * 2 ^ l ∧
    (∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j) * (l + 1) ^ 11 ≤ A * 2 ^ l ∧
    (∀ h, h ≤ kk l → (plan l).wid h * (((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k) ≤
      A * (plan l).wid (h + 1)) := by
  obtain ⟨C11, hC11⟩ := sum_slots_poly_le 11
  obtain ⟨A, hA⟩ : ∃ A : ℕ, 2 ≤ A ∧ CW5 + 2 ≤ A ∧ CW2 + CWroot ≤ A ∧ CW2 ≤ A ∧ C11 ≤ A ∧
      Crt' ≤ A :=
    ⟨2 + (CW5 + 2) + (CW2 + CWroot) + C11 + Crt', by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  refine ⟨A, fun l hl => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (sum_EE_II_le hl).trans (Nat.mul_le_mul_right _ hA.1)
  · have h := sum_EE_dec_le hl
    have hd : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    have : CW5 * 2 ^ l + 2 ≤ (CW5 + 2) * 2 ^ l := by nlinarith
    exact h.trans (this.trans (Nat.mul_le_mul_right _ hA.2.1))
  · exact (sum_EE_wid_le hl).trans (Nat.mul_le_mul_right _ hA.2.2.1)
  · exact (EE_leaf_wid_le hl).trans (Nat.mul_le_mul_right _ hA.2.2.2.1)
  · exact (hC11 l hl).trans (Nat.mul_le_mul_right _ hA.2.2.2.2.1)
  · intro h hh
    exact (wid_rt_le hl hh).trans (Nat.mul_le_mul_right _ hA.2.2.2.2.2)

/-- `n⁴ ≤ d`. -/
lemma pow_four_le_d {l : ℕ} (hl : 4095 ≤ l) : (l + 1) ^ 4 ≤ 2 ^ l :=
  le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by norm_num))) (pow_four_mul_le hl)

/-- `E_{k+1} ≤ E_{k+1} n^{11} ≤ 3 Σ_j E_j s_j n^{11}`. -/
lemma EE_leaf_le_poly (l : ℕ) : EE l (kk l + 1) * (l + 1) ^ 11 ≤
    3 * ((∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j) * (l + 1) ^ 11) := by
  have := EE_leaf_le_slots l
  calc EE l (kk l + 1) * (l + 1) ^ 11 ≤
      (3 * ∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j) * (l + 1) ^ 11 := Nat.mul_le_mul_right _ this
    _ = _ := by ring

/-- `Σ_j E_j n⁴ ≤ Σ_j E_j s_j n^{11}`. -/
lemma sum_EE_poly_le (l : ℕ) (p : ℕ) (hp : p ≤ 11) :
    (∑ j ∈ range (kk l + 1), EE l j) * (l + 1) ^ p ≤
      (∑ j ∈ range (kk l + 1), EE l j * 2 ^ fc l j) * (l + 1) ^ 11 := by
  apply Nat.mul_le_mul
  · exact sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (by positivity)
  · exact Nat.pow_le_pow_right (by omega) hp

/-- **The operation bound of the root call, split**: the local operations, the reads of the
routing settings and the table reads. -/
theorem On_le_split : ∃ C : ℕ, ∀ l, 4095 ≤ l → ∀ Lr Lc : ℕ,
    On (plan l) (kk l + 1) Lr Lc 0 ≤ C * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) + anSum l + rdSum l Lr Lc := by
  obtain ⟨A, hA⟩ := ex_sums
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

end Level

end Graded
