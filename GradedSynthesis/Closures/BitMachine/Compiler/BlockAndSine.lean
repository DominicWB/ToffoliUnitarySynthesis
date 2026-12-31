import GradedSynthesis.Round.Work
import GradedSynthesis.Precision.Scale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Section 8.2 bottom-up bit-length bound and computable dyadic enclosure of `2 sin(π/6434)`

Section 8 estimates. The schedule bounds below assume `l ≥ 4095`.
1. **Section 8.2 bottom-up bit-length bound**:
   * `sum_ff_uu_le`: `14 * ∑_{j ≤ k} ff(u_j) ≤ 9 l + 125 (k + 1)`.
   * `bBot`: bottom-up exponent recurrence `b_0 = gridExp l`,
     `b_{h+1} = 3 · 2^{cbS l h} (b_h + C₁ (l + 1)) + C₂ (l + 1)^4`.
   * `bBot_le_rpow`: `b_{k+1} ≤ C₀ · (2^l)^{9/14} · (l + 1)^{16}` (real `d^{9/14} poly(n)` bound).
   * `bBot_le_nat`: `b_{k+1} ≤ C₀ · 2^l · (l + 1)^{16}` (integer bound, independent of input
     precision `p` and `B_in`).
2. **Exact computable dyadic enclosure of `2 * Precision.sAmp = 2 sin(π / 6434)`**:
   * Machin's formula `machin_pi : π = 4 * (4 * arctan(1/5) - arctan(1/239))`.
   * Alternating Taylor bounds for `arctan` and `sin` via `monotoneOn_of_hasDerivWithinAt_nonneg`.
   * Computable `twoSinNum (p : ℕ) : ℤ` and `twoSinExp (p : ℕ) : ℕ` (`O(p)` rational terms),
     proved to satisfy `(1 - 2^{-(p+6)}) (2 sAmp) ≤ twoSinNum p / 2^{twoSinExp p} ≤ 2 sAmp`,
     `twoSinExp p ≤ 4 p + 64`, `0 < twoSinNum p`, and `(twoSinNum p).natAbs < 2^{twoSinExp p}`.
-/

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Graded

namespace CompilerMath

/-! ### Part 1: Section 8.2 bottom-up bit-length bound -/

/-- For `l ≥ 4095`. **Sum of colour exponents**: `14 * ∑_{j ≤ k} ff(u_j) ≤ 9 l + 125 (k + 1)`. -/
theorem sum_ff_uu_le {l : ℕ} (hl : 4095 ≤ l) :
    14 * ∑ j ∈ Finset.range (Depth.kk l + 1), Depth.ff (Depth.uu l j) ≤
      9 * l + 125 * (Depth.kk l + 1) := by
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range (Depth.kk l + 1), 14 * Depth.ff (Depth.uu l j)
      ≤ ∑ j ∈ Finset.range (Depth.kk l + 1), (9 * Depth.uu l j + 125) :=
        Finset.sum_le_sum fun j _ => Depth.ff_lt (Depth.uu l j)
    _ = 9 * (∑ j ∈ Finset.range (Depth.kk l + 1), Depth.uu l j) + 125 * (Depth.kk l + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_comm (Depth.kk l + 1) 125]
    _ ≤ 9 * l + 125 * (Depth.kk l + 1) := by
        have hsum := Depth.sum_uu hl
        omega

/-- Height-indexed `cbS` sums to the same total as depth-indexed `ff ∘ uu`. -/
lemma sum_cbS_eq_sum_ff_uu (l : ℕ) :
    ∑ h ∈ Finset.range (Depth.kk l + 1), Round.cbS l h =
      ∑ j ∈ Finset.range (Depth.kk l + 1), Depth.ff (Depth.uu l j) := by
  have e : ∀ h, Round.cbS l h = Depth.ff (Depth.uu l (Depth.kk l + 1 - 1 - h)) := by
    intro h; simp [Round.cbS]
  simp_rw [e]
  exact Finset.sum_range_reflect (fun j => Depth.ff (Depth.uu l j)) (Depth.kk l + 1)

/-- The Section 8.2 bottom-up exponent recurrence from leaves (`h = 0`) to root (`h = kk l + 1`). -/
noncomputable def bBot (C₁ C₂ l : ℕ) : ℕ → ℕ
  | 0 => Round.gridExp l
  | h + 1 => 3 * 2 ^ Round.cbS l h * (bBot C₁ C₂ l h + C₁ * (l + 1)) + C₂ * (l + 1) ^ 4

/-- Unrolling `bBot` in closed form against the product of amplification factors. -/
lemma bBot_le_prod (C₁ C₂ l : ℕ) :
    ∀ h : ℕ, bBot C₁ C₂ l h ≤
      (∏ i ∈ Finset.range h, (3 * 2 ^ Round.cbS l i)) *
        (Round.gridExp l + h * (C₁ * (l + 1) + C₂ * (l + 1) ^ 4))
  | 0 => by simp [bBot]
  | h + 1 => by
    have ih := bBot_le_prod C₁ C₂ l h
    set P := ∏ i ∈ Finset.range h, (3 * 2 ^ Round.cbS l i)
    set a := 3 * 2 ^ Round.cbS l h
    set R := C₁ * (l + 1) + C₂ * (l + 1) ^ 4
    have hP : 1 ≤ P := Finset.one_le_prod' fun i _ => by
      have : 1 ≤ 2 ^ Round.cbS l i := Nat.one_le_two_pow
      omega
    have ha : 1 ≤ a := by
      have : 1 ≤ 2 ^ Round.cbS l h := Nat.one_le_two_pow
      omega
    have hPa : 1 ≤ P * a := Nat.mul_le_mul hP ha
    rw [Finset.prod_range_succ, bBot]
    calc a * (bBot C₁ C₂ l h + C₁ * (l + 1)) + C₂ * (l + 1) ^ 4
        ≤ a * (P * (Round.gridExp l + h * R) + C₁ * (l + 1)) + C₂ * (l + 1) ^ 4 := by
          gcongr
      _ = P * a * (Round.gridExp l + h * R) + (a * (C₁ * (l + 1)) + C₂ * (l + 1) ^ 4) := by ring
      _ ≤ P * a * (Round.gridExp l + h * R) + P * a * R := by
          have h1 : a * (C₁ * (l + 1)) ≤ P * a * (C₁ * (l + 1)) := by
            have : a ≤ P * a := Nat.le_mul_of_pos_left a hP
            exact Nat.mul_le_mul_right _ this
          have h2 : C₂ * (l + 1) ^ 4 ≤ P * a * (C₂ * (l + 1) ^ 4) :=
            Nat.le_mul_of_pos_left _ hPa
          have : P * a * R = P * a * (C₁ * (l + 1)) + P * a * (C₂ * (l + 1) ^ 4) := by
            dsimp [R]; ring
          omega
      _ = P * a * (Round.gridExp l + (h + 1) * R) := by ring

private lemma gridExp_plus_terms_le {C₁ C₂ l : ℕ} (hl : 4095 ≤ l) :
    Round.gridExp l + (Depth.kk l + 1) * (C₁ * (l + 1) + C₂ * (l + 1) ^ 4) ≤
      (126 + C₁ + C₂) * (l + 1) ^ 5 := by
  have hgrid := Round.gridExp_le hl
  have h2k := Depth.two_pow_kk_le l
  have hkk_lt : Depth.kk l < 2 ^ Depth.kk l := Nat.lt_two_pow_self
  have hkk1 : Depth.kk l + 1 ≤ l + 1 := by omega
  have hgrid_bd : Round.gridExp l ≤ 126 * (l + 1) := by omega
  have hn1 : 1 ≤ l + 1 := by omega
  have hp1 : l + 1 ≤ (l + 1) ^ 5 := by
    calc l + 1 = (l + 1) ^ 1 := (pow_one _).symm
      _ ≤ (l + 1) ^ 5 := Nat.pow_le_pow_right hn1 (by omega)
  have hp4 : l + 1 ≤ (l + 1) ^ 4 := by
    calc l + 1 = (l + 1) ^ 1 := (pow_one _).symm
      _ ≤ (l + 1) ^ 4 := Nat.pow_le_pow_right hn1 (by omega)
  have hR : C₁ * (l + 1) + C₂ * (l + 1) ^ 4 ≤ (C₁ + C₂) * (l + 1) ^ 4 := by
    have : C₁ * (l + 1) ≤ C₁ * (l + 1) ^ 4 := Nat.mul_le_mul_left C₁ hp4
    nlinarith
  have hterm : (Depth.kk l + 1) * (C₁ * (l + 1) + C₂ * (l + 1) ^ 4) ≤
      (C₁ + C₂) * (l + 1) ^ 5 := by
    calc (Depth.kk l + 1) * (C₁ * (l + 1) + C₂ * (l + 1) ^ 4)
        ≤ (l + 1) * ((C₁ + C₂) * (l + 1) ^ 4) := Nat.mul_le_mul hkk1 hR
      _ = (C₁ + C₂) * (l + 1) ^ 5 := by ring
  have hg5 : Round.gridExp l ≤ 126 * (l + 1) ^ 5 :=
    hgrid_bd.trans (Nat.mul_le_mul_left 126 hp1)
  nlinarith

private lemma three_pow_kk_succ_le (l : ℕ) : 3 ^ (Depth.kk l + 1) ≤ 3 * (l + 1) ^ 2 := by
  have h2k := Depth.two_pow_kk_le l
  calc 3 ^ (Depth.kk l + 1) = 3 * 3 ^ Depth.kk l := by rw [pow_succ']
    _ ≤ 3 * (2 ^ 2) ^ Depth.kk l := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (by norm_num) _
    _ = 3 * (2 ^ Depth.kk l) ^ 2 := by rw [← pow_mul, mul_comm 2, pow_mul]
    _ ≤ 3 * (l + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2k 2)

/-- For `l ≥ 4095`, **Section 8.2 real `d^{9/14} poly(n)` bound**:
`bBot C₁ C₂ l (kk l + 1) ≤ 1536 (126 + C₁ + C₂) · (2^l)^{9/14} · (l + 1)^{16}`. -/
theorem bBot_le_rpow {C₁ C₂ l : ℕ} (hl : 4095 ≤ l) :
    (bBot C₁ C₂ l (Depth.kk l + 1) : ℝ) ≤
      (1536 * (126 + C₁ + C₂) : ℝ) * ((2 : ℝ) ^ l) ^ ((9 : ℝ) / 14) * ((l + 1 : ℕ) : ℝ) ^ 16 := by
  have hprod := bBot_le_prod C₁ C₂ l (Depth.kk l + 1)
  set S := ∑ j ∈ Finset.range (Depth.kk l + 1), Depth.ff (Depth.uu l j)
  have hP : ∏ i ∈ Finset.range (Depth.kk l + 1), (3 * 2 ^ Round.cbS l i) =
      3 ^ (Depth.kk l + 1) * 2 ^ S := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
      sum_cbS_eq_sum_ff_uu]
  rw [hP] at hprod
  have hS : 14 * S ≤ 9 * l + 125 * (Depth.kk l + 1) := sum_ff_uu_le hl
  have h3 : (3 ^ (Depth.kk l + 1) : ℝ) ≤ 3 * ((l + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast three_pow_kk_succ_le l
  have hgrid : ((Round.gridExp l + (Depth.kk l + 1) * (C₁ * (l + 1) + C₂ * (l + 1) ^ 4) : ℕ) : ℝ) ≤
      ((126 + C₁ + C₂ : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) ^ 5 := by
    exact_mod_cast gridExp_plus_terms_le (C₁ := C₁) (C₂ := C₂) hl
  have h2S : ((2 : ℝ) ^ S) ≤ ((2 : ℝ) ^ l) ^ ((9 : ℝ) / 14) * (512 * ((l + 1 : ℕ) : ℝ) ^ 9) := by
    have hSr : (S : ℝ) ≤ (9 * (l : ℝ) + 125 * ((Depth.kk l + 1 : ℕ) : ℝ)) / 14 := by
      have hS' : (14 * S : ℝ) ≤ (9 * l + 125 * (Depth.kk l + 1) : ℕ) := by exact_mod_cast hS
      push_cast at hS' ⊢
      linarith
    have hSr2 : (S : ℝ) ≤ (l : ℝ) * (9 / 14) + 9 * ((Depth.kk l + 1 : ℕ) : ℝ) := by
      linarith [show (0 : ℝ) ≤ ((Depth.kk l + 1 : ℕ) : ℝ) by positivity]
    have h2pow : (2 : ℝ) ^ S = (2 : ℝ) ^ (S : ℝ) := (Real.rpow_natCast 2 S).symm
    have h2l : ((2 : ℝ) ^ l) ^ ((9 : ℝ) / 14) = (2 : ℝ) ^ ((l : ℝ) * (9 / 14)) := by
      rw [← Real.rpow_natCast (2 : ℝ) l, ← Real.rpow_mul (by norm_num)]
    have h2k9 : (2 : ℝ) ^ (9 * ((Depth.kk l + 1 : ℕ) : ℝ)) ≤ 512 * ((l + 1 : ℕ) : ℝ) ^ 9 := by
      have hk_nat : 2 ^ (9 * (Depth.kk l + 1)) ≤ 512 * (l + 1) ^ 9 := by
        have h2k := Depth.two_pow_kk_le l
        have h2k1 : 2 ^ (Depth.kk l + 1) = 2 * 2 ^ Depth.kk l := by rw [pow_succ']
        calc 2 ^ (9 * (Depth.kk l + 1)) = (2 ^ (Depth.kk l + 1)) ^ 9 := by
              rw [← pow_mul, mul_comm]
          _ = (2 * 2 ^ Depth.kk l) ^ 9 := by rw [h2k1]
          _ ≤ (2 * (l + 1)) ^ 9 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h2k) 9
          _ = 512 * (l + 1) ^ 9 := by rw [mul_pow]; norm_num
      have hcast : (2 : ℝ) ^ (9 * ((Depth.kk l + 1 : ℕ) : ℝ)) =
          ((2 ^ (9 * (Depth.kk l + 1)) : ℕ) : ℝ) := by
        rw [show (9 : ℝ) * ((Depth.kk l + 1 : ℕ) : ℝ) = ((9 * (Depth.kk l + 1) : ℕ) : ℝ) by
              push_cast; ring,
          Real.rpow_natCast]
        norm_cast
      rw [hcast]
      exact_mod_cast hk_nat
    calc (2 : ℝ) ^ S = (2 : ℝ) ^ (S : ℝ) := h2pow
      _ ≤ (2 : ℝ) ^ ((l : ℝ) * (9 / 14) + 9 * ((Depth.kk l + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hSr2
      _ = (2 : ℝ) ^ ((l : ℝ) * (9 / 14)) * (2 : ℝ) ^ (9 * ((Depth.kk l + 1 : ℕ) : ℝ)) :=
          Real.rpow_add (by norm_num) _ _
      _ = ((2 : ℝ) ^ l) ^ ((9 : ℝ) / 14) * (2 : ℝ) ^ (9 * ((Depth.kk l + 1 : ℕ) : ℝ)) := by
          rw [h2l]
      _ ≤ ((2 : ℝ) ^ l) ^ ((9 : ℝ) / 14) * (512 * ((l + 1 : ℕ) : ℝ) ^ 9) := by
          gcongr
  have hprodR : (bBot C₁ C₂ l (Depth.kk l + 1) : ℝ) ≤
      (3 ^ (Depth.kk l + 1) : ℝ) * (2 : ℝ) ^ S *
        ((Round.gridExp l + (Depth.kk l + 1) * (C₁ * (l + 1) + C₂ * (l + 1) ^ 4) : ℕ) : ℝ) := by
    exact_mod_cast hprod
  calc (bBot C₁ C₂ l (Depth.kk l + 1) : ℝ)
      ≤ (3 ^ (Depth.kk l + 1) : ℝ) * (2 : ℝ) ^ S *
          ((Round.gridExp l + (Depth.kk l + 1) * (C₁ * (l + 1) + C₂ * (l + 1) ^ 4) : ℕ) : ℝ) :=
        hprodR
    _ ≤ (3 * ((l + 1 : ℕ) : ℝ) ^ 2) *
          (((2 : ℝ) ^ l) ^ ((9 : ℝ) / 14) * (512 * ((l + 1 : ℕ) : ℝ) ^ 9)) *
          (((126 + C₁ + C₂ : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) ^ 5) := by
        gcongr
    _ = (1536 * (126 + C₁ + C₂) : ℝ) * ((2 : ℝ) ^ l) ^ ((9 : ℝ) / 14) *
          ((l + 1 : ℕ) : ℝ) ^ 16 := by
        push_cast; ring

/-- For `l ≥ 4095`, **Section 8.2 integer polynomial bound** (completely independent of input precision `p` and `B_in`):
`bBot C₁ C₂ l (kk l + 1) ≤ 1536 * (126 + C₁ + C₂) * 2^l * (l + 1)^16`. -/
theorem bBot_le_nat {C₁ C₂ l : ℕ} (hl : 4095 ≤ l) :
    bBot C₁ C₂ l (Depth.kk l + 1) ≤ 1536 * (126 + C₁ + C₂) * 2 ^ l * (l + 1) ^ 16 := by
  have hprod := bBot_le_prod C₁ C₂ l (Depth.kk l + 1)
  set S := ∑ j ∈ Finset.range (Depth.kk l + 1), Depth.ff (Depth.uu l j)
  have hP : ∏ i ∈ Finset.range (Depth.kk l + 1), (3 * 2 ^ Round.cbS l i) =
      3 ^ (Depth.kk l + 1) * 2 ^ S := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
      sum_cbS_eq_sum_ff_uu]
  rw [hP] at hprod
  have hS : S ≤ l + 9 * (Depth.kk l + 1) := by
    have := sum_ff_uu_le hl
    omega
  have h2S : 2 ^ S ≤ 512 * 2 ^ l * (l + 1) ^ 9 := by
    have h2k := Depth.two_pow_kk_le l
    have h2k1 : 2 ^ (Depth.kk l + 1) = 2 * 2 ^ Depth.kk l := by rw [pow_succ']
    calc 2 ^ S ≤ 2 ^ (l + 9 * (Depth.kk l + 1)) := Nat.pow_le_pow_right (by norm_num) hS
      _ = 2 ^ l * (2 ^ (Depth.kk l + 1)) ^ 9 := by rw [pow_add, ← pow_mul, mul_comm 9]
      _ = 2 ^ l * (2 * 2 ^ Depth.kk l) ^ 9 := by rw [h2k1]
      _ ≤ 2 ^ l * (2 * (l + 1)) ^ 9 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h2k) 9)
      _ = 512 * 2 ^ l * (l + 1) ^ 9 := by rw [mul_pow]; ring
  calc bBot C₁ C₂ l (Depth.kk l + 1)
      ≤ 3 ^ (Depth.kk l + 1) * 2 ^ S *
          (Round.gridExp l + (Depth.kk l + 1) * (C₁ * (l + 1) + C₂ * (l + 1) ^ 4)) := hprod
    _ ≤ (3 * (l + 1) ^ 2) * (512 * 2 ^ l * (l + 1) ^ 9) * ((126 + C₁ + C₂) * (l + 1) ^ 5) :=
        Nat.mul_le_mul (Nat.mul_le_mul (three_pow_kk_succ_le l) h2S) (gridExp_plus_terms_le hl)
    _ = 1536 * (126 + C₁ + C₂) * 2 ^ l * (l + 1) ^ 16 := by ring

/-! ### Part 2: Machin's formula and alternating Taylor bounds -/

/-- Helper: `f 0 = 0` and `f' ≥ 0` on `[0, ∞)` imply `f x ≥ 0` for all `x ≥ 0`. -/
private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0) (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt)
      (fun y hy => hf' y (le_of_lt (by simpa [interior_Ici] using hy)))
  have := hm Set.left_mem_Ici hx hx
  linarith

/-- **Machin's formula**: `π = 4 (4 arctan(1/5) - arctan(1/239))`. -/
theorem machin_pi : Real.pi = 4 * (4 * Real.arctan (1 / 5) - Real.arctan (1 / 239)) := by
  have h1 : Real.arctan (1 / 5) + Real.arctan (1 / 5) = Real.arctan (5 / 12) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h2 : Real.arctan (5 / 12) + Real.arctan (5 / 12) = Real.arctan (120 / 119) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h3 : Real.arctan (120 / 119) + Real.arctan (-(1 / 239)) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h4 : 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) = Real.pi / 4 := by
    rw [← Real.arctan_one, ← h3, Real.arctan_neg, ← h2, ← h1]
    ring
  linarith

/-- Computable `m`-term alternating Taylor sum for `arctan x`. -/
def atanSumQ (x : ℚ) (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range m, (-1 : ℚ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℚ)

/-- Real version of `atanSumQ`. -/
noncomputable def atanSumR (x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)

lemma atanSumQ_cast (x : ℚ) (m : ℕ) : (atanSumQ x m : ℝ) = atanSumR (x : ℝ) m := by
  unfold atanSumQ atanSumR
  push_cast
  rfl

lemma hasDerivAt_atanSumR (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t => atanSumR t m) (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k)) x := by
  induction m with
  | zero =>
    simpa [atanSumR] using hasDerivAt_const x (0 : ℝ)
  | succ m ih =>
    have hfun : (fun t => atanSumR t (m + 1)) =
        fun t => atanSumR t m + (-1 : ℝ) ^ m * t ^ (2 * m + 1) / (2 * (m : ℝ) + 1) := by
      funext t; unfold atanSumR; rw [Finset.sum_range_succ]
    rw [hfun, Finset.sum_range_succ]
    have hp : HasDerivAt (fun t : ℝ => t ^ (2 * m + 1)) (((2 * m + 1 : ℕ) : ℝ) * x ^ (2 * m)) x := by
      simpa using hasDerivAt_pow (2 * m + 1) x
    have hterm : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ m * t ^ (2 * m + 1) / (2 * (m : ℝ) + 1))
        ((-1 : ℝ) ^ m * x ^ (2 * m)) x := by
      refine ((hp.const_mul ((-1 : ℝ) ^ m)).div_const (2 * (m : ℝ) + 1)).congr_deriv ?_
      have hne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have hcast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [hne]
    exact ih.add hterm

lemma geom_alt_sum_identity (m : ℕ) (x : ℝ) :
    (1 + x ^ 2) * (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k)) =
      1 - (-1 : ℝ) ^ m * x ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Alternating Taylor enclosure for `arctan x` at even truncation `2K` (`x ≥ 0`). -/
theorem arctan_enclosure (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    atanSumR x (2 * K) ≤ Real.arctan x ∧
      Real.arctan x ≤ atanSumR x (2 * K) + x ^ (4 * K + 1) / (4 * K + 1 : ℝ) := by
  have hdiff : ∀ t : ℝ, (1 + t ^ 2)⁻¹ - ∑ k ∈ Finset.range (2 * K), (-1 : ℝ) ^ k * t ^ (2 * k) =
      t ^ (4 * K) / (1 + t ^ 2) := by
    intro t
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hg := geom_alt_sum_identity (2 * K) t
    have heven : (-1 : ℝ) ^ (2 * K) = 1 := by rw [pow_mul]; norm_num
    rw [heven, one_mul, show 2 * (2 * K) = 4 * K by ring] at hg
    field_simp [hpos.ne']
    linarith
  constructor
  · have h := nonneg_of_hasDerivAt_nonneg
      (f := fun t => Real.arctan t - atanSumR t (2 * K))
      (f' := fun t => t ^ (4 * K) / (1 + t ^ 2))
      (fun t => by
        rw [← hdiff t]
        exact (Real.hasDerivAt_arctan' t).sub (hasDerivAt_atanSumR (2 * K) t))
      (by simp [atanSumR])
      (fun t ht => by positivity) hx
    linarith
  · have h := nonneg_of_hasDerivAt_nonneg
      (f := fun t => atanSumR t (2 * K) + t ^ (4 * K + 1) / (4 * K + 1 : ℝ) - Real.arctan t)
      (f' := fun t => t ^ (4 * K + 2) / (1 + t ^ 2))
      (fun t => by
        have hp0 : HasDerivAt (fun s : ℝ => s ^ (4 * K + 1)) (((4 * K + 1 : ℕ) : ℝ) * t ^ (4 * K)) t := by
          simpa using hasDerivAt_pow (4 * K + 1) t
        have hp : HasDerivAt (fun s : ℝ => s ^ (4 * K + 1) / (4 * (K : ℝ) + 1)) (t ^ (4 * K)) t := by
          refine (hp0.div_const (4 * (K : ℝ) + 1)).congr_deriv ?_
          have hne : (4 * (K : ℝ) + 1) ≠ 0 := by positivity
          have hcast : ((4 * K + 1 : ℕ) : ℝ) = 4 * (K : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          field_simp [hne]
        refine (((hasDerivAt_atanSumR (2 * K) t).add hp).sub (Real.hasDerivAt_arctan' t)).congr_deriv ?_
        have hpos : 0 < 1 + t ^ 2 := by positivity
        have hdt := hdiff t
        have h1 : (∑ k ∈ Finset.range (2 * K), (-1 : ℝ) ^ k * t ^ (2 * k)) + t ^ (4 * K) -
            (1 + t ^ 2)⁻¹ = t ^ (4 * K) - t ^ (4 * K) / (1 + t ^ 2) := by linarith
        rw [h1, show t ^ (4 * K + 2) = t ^ (4 * K) * t ^ 2 by rw [pow_add]]
        field_simp [hpos.ne']
        ring)
      (by simp [atanSumR])
      (fun t ht => by positivity) hx
    linarith

/-- Computable `m`-term alternating Taylor sum for `sin x`. -/
def sinSumQ (x : ℚ) (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range m, (-1 : ℚ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℚ)

/-- Real `m`-term alternating Taylor sum for `sin x`. -/
noncomputable def sinSumR (x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)

/-- Real `m`-term alternating Taylor sum for `cos x`. -/
noncomputable def cosSumR (x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)

lemma sinSumQ_cast (x : ℚ) (m : ℕ) : (sinSumQ x m : ℝ) = sinSumR (x : ℝ) m := by
  unfold sinSumQ sinSumR
  push_cast
  rfl

lemma hasDerivAt_sinSumR (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t => sinSumR t m) (cosSumR x m) x := by
  induction m with
  | zero =>
    simpa [sinSumR, cosSumR] using hasDerivAt_const x (0 : ℝ)
  | succ m ih =>
    have hfun : (fun t => sinSumR t (m + 1)) =
        fun t => sinSumR t m + (-1 : ℝ) ^ m * t ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := by
      funext t; unfold sinSumR; rw [Finset.sum_range_succ]
    rw [hfun]
    have hcos : cosSumR x (m + 1) =
        cosSumR x m + (-1 : ℝ) ^ m * x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
      unfold cosSumR; rw [Finset.sum_range_succ]
    rw [hcos]
    have hp : HasDerivAt (fun t : ℝ => t ^ (2 * m + 1)) (((2 * m + 1 : ℕ) : ℝ) * x ^ (2 * m)) x := by
      simpa using hasDerivAt_pow (2 * m + 1) x
    have hterm : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ m * t ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ))
        ((-1 : ℝ) ^ m * x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) x := by
      refine ((hp.const_mul ((-1 : ℝ) ^ m)).div_const (Nat.factorial (2 * m + 1) : ℝ)).congr_deriv ?_
      have hfac : (Nat.factorial (2 * m + 1) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * (Nat.factorial (2 * m) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have h1 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : (Nat.factorial (2 * m) : ℝ) ≠ 0 := by positivity
      rw [hfac]
      field_simp [h1, h2]
    exact ih.add hterm

lemma hasDerivAt_cosSumR_succ (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t => cosSumR t (m + 1)) (-sinSumR x m) x := by
  induction m with
  | zero =>
    have hfun : (fun t : ℝ => cosSumR t 1) = fun _ => (1 : ℝ) := by
      funext t; simp [cosSumR]
    rw [hfun]
    simpa [sinSumR] using hasDerivAt_const x (1 : ℝ)
  | succ m ih =>
    have hfun : (fun t => cosSumR t (m + 2)) =
        fun t => cosSumR t (m + 1) +
          (-1 : ℝ) ^ (m + 1) * t ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) := by
      funext t; unfold cosSumR; rw [Finset.sum_range_succ]; rfl
    rw [hfun]
    have hsin : -sinSumR x (m + 1) =
        -sinSumR x m + (-((-1 : ℝ) ^ m * x ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ))) := by
      unfold sinSumR; rw [Finset.sum_range_succ]; ring
    rw [hsin]
    have hp : HasDerivAt (fun t : ℝ => t ^ (2 * m + 2)) (((2 * m + 2 : ℕ) : ℝ) * x ^ (2 * m + 1)) x := by
      simpa using hasDerivAt_pow (2 * m + 2) x
    have hterm : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ (m + 1) * t ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ))
        (-((-1 : ℝ) ^ m * x ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ))) x := by
      refine ((hp.const_mul ((-1 : ℝ) ^ (m + 1))).div_const (Nat.factorial (2 * m + 2) : ℝ)).congr_deriv ?_
      have hfac : (Nat.factorial (2 * m + 2) : ℝ) =
          ((2 * m + 2 : ℕ) : ℝ) * (Nat.factorial (2 * m + 1) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have h1 : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : (Nat.factorial (2 * m + 1) : ℝ) ≠ 0 := by positivity
      rw [hfac, pow_succ]
      field_simp [h1, h2]
    exact ih.add hterm

lemma cosSumR_zero_val (m : ℕ) (hm : 1 ≤ m) : cosSumR 0 m = 1 := by
  unfold cosSumR
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp [zero_pow]

/-- Alternating Taylor inequalities for `cos` and `sin` on `[0, ∞)` at all orders. -/
private theorem sin_cos_taylor_aux :
    ∀ K : ℕ,
      (∀ x, 0 ≤ x → Real.cos x ≤ cosSumR x (2 * K + 1)) ∧
      (∀ x, 0 ≤ x → Real.sin x ≤ sinSumR x (2 * K + 1)) ∧
      (∀ x, 0 ≤ x → cosSumR x (2 * K + 2) ≤ Real.cos x) ∧
      (∀ x, 0 ≤ x → sinSumR x (2 * K + 2) ≤ Real.sin x)
  | 0 => by
    have hc1 : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ cosSumR x 1 := fun x _ => by
      simpa [cosSumR] using Real.cos_le_one x
    have hs1 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ sinSumR x 1 := fun x hx => by
      have h := nonneg_of_hasDerivAt_nonneg
        (f := fun t => sinSumR t 1 - Real.sin t)
        (f' := fun t => cosSumR t 1 - Real.cos t)
        (fun t => (hasDerivAt_sinSumR 1 t).sub (Real.hasDerivAt_sin t))
        (by simp [sinSumR]) (fun t ht => by linarith [hc1 t ht]) hx
      linarith
    have hc2 : ∀ x : ℝ, 0 ≤ x → cosSumR x 2 ≤ Real.cos x := fun x hx => by
      have h := nonneg_of_hasDerivAt_nonneg
        (f := fun t => Real.cos t - cosSumR t 2)
        (f' := fun t => sinSumR t 1 - Real.sin t)
        (fun t => ((Real.hasDerivAt_cos t).sub (hasDerivAt_cosSumR_succ 1 t)).congr_deriv (by ring))
        (by simp [cosSumR_zero_val 2 (by omega)])
        (fun t ht => by linarith [hs1 t ht]) hx
      linarith
    have hs2 : ∀ x : ℝ, 0 ≤ x → sinSumR x 2 ≤ Real.sin x := fun x hx => by
      have h := nonneg_of_hasDerivAt_nonneg
        (f := fun t => Real.sin t - sinSumR t 2)
        (f' := fun t => Real.cos t - cosSumR t 2)
        (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinSumR 2 t))
        (by simp [sinSumR]) (fun t ht => by linarith [hc2 t ht]) hx
      linarith
    exact ⟨hc1, hs1, hc2, hs2⟩
  | K + 1 => by
    obtain ⟨_, _, _, ihs⟩ := sin_cos_taylor_aux K
    have hc1 : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ cosSumR x (2 * (K + 1) + 1) := fun x hx => by
      have h := nonneg_of_hasDerivAt_nonneg
        (f := fun t => cosSumR t (2 * (K + 1) + 1) - Real.cos t)
        (f' := fun t => Real.sin t - sinSumR t (2 * K + 2))
        (fun t => ((hasDerivAt_cosSumR_succ (2 * K + 2) t).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
        (by simp [cosSumR_zero_val (2 * (K + 1) + 1) (by omega)])
        (fun t ht => by linarith [ihs t ht]) hx
      linarith
    have hs1 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ sinSumR x (2 * (K + 1) + 1) := fun x hx => by
      have h := nonneg_of_hasDerivAt_nonneg
        (f := fun t => sinSumR t (2 * (K + 1) + 1) - Real.sin t)
        (f' := fun t => cosSumR t (2 * (K + 1) + 1) - Real.cos t)
        (fun t => (hasDerivAt_sinSumR (2 * (K + 1) + 1) t).sub (Real.hasDerivAt_sin t))
        (by simp [sinSumR]) (fun t ht => by linarith [hc1 t ht]) hx
      linarith
    have hc2 : ∀ x : ℝ, 0 ≤ x → cosSumR x (2 * (K + 1) + 2) ≤ Real.cos x := fun x hx => by
      have h := nonneg_of_hasDerivAt_nonneg
        (f := fun t => Real.cos t - cosSumR t (2 * (K + 1) + 2))
        (f' := fun t => sinSumR t (2 * (K + 1) + 1) - Real.sin t)
        (fun t => ((Real.hasDerivAt_cos t).sub (hasDerivAt_cosSumR_succ (2 * (K + 1) + 1) t)).congr_deriv (by ring))
        (by simp [cosSumR_zero_val (2 * (K + 1) + 2) (by omega)])
        (fun t ht => by linarith [hs1 t ht]) hx
      linarith
    have hs2 : ∀ x : ℝ, 0 ≤ x → sinSumR x (2 * (K + 1) + 2) ≤ Real.sin x := fun x hx => by
      have h := nonneg_of_hasDerivAt_nonneg
        (f := fun t => Real.sin t - sinSumR t (2 * (K + 1) + 2))
        (f' := fun t => Real.cos t - cosSumR t (2 * (K + 1) + 2))
        (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinSumR (2 * (K + 1) + 2) t))
        (by simp [sinSumR]) (fun t ht => by linarith [hc2 t ht]) hx
      linarith
    exact ⟨hc1, hs1, hc2, hs2⟩

/-- Alternating Taylor enclosure for `sin x` at even truncation `2K` (`K ≥ 1`, `x ≥ 0`). -/
theorem sin_enclosure {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    sinSumR x (2 * K) ≤ Real.sin x ∧
      Real.sin x ≤ sinSumR x (2 * K) + x ^ (4 * K + 1) / (Nat.factorial (4 * K + 1) : ℝ) := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hlo := (sin_cos_taylor_aux K').2.2.2 x hx
  have hhi := (sin_cos_taylor_aux (K' + 1)).2.1 x hx
  have hsum : sinSumR x (2 * (K' + 1) + 1) =
      sinSumR x (2 * (K' + 1)) + x ^ (4 * (K' + 1) + 1) / (Nat.factorial (4 * (K' + 1) + 1) : ℝ) := by
    unfold sinSumR
    rw [Finset.sum_range_succ]
    have hev : (-1 : ℝ) ^ (2 * (K' + 1)) = 1 := by rw [pow_mul]; norm_num
    rw [hev, one_mul, show 2 * (2 * (K' + 1)) + 1 = 4 * (K' + 1) + 1 by ring]
  rw [hsum] at hhi
  exact ⟨by simpa [show 2 * K' + 2 = 2 * (K' + 1) by ring] using hlo, hhi⟩

/-! ### Part 3: Computable dyadic enclosure of `2 * Precision.sAmp` -/

/-- Computable lower rational approximation to `π` via Machin's formula truncated at `2K` terms. -/
def piLoQ (K : ℕ) : ℚ :=
  4 * (4 * atanSumQ (1 / 5) (2 * K) -
    (atanSumQ (1 / 239) (2 * K) + (1 / 239 : ℚ) ^ (4 * K + 1) / (4 * K + 1 : ℚ)))

/-- Computable rational lower bound for `2 * sin(π / 6434)` using `O(p)` terms. -/
def twoSinQ (p : ℕ) : ℚ :=
  2 * sinSumQ (piLoQ (p + 6) / 6434) (2 * (p + 6))

/-- Computable dyadic exponent `p + 20`. -/
def twoSinExp (p : ℕ) : ℕ := p + 20

/-- Computable dyadic numerator `⌊twoSinQ p * 2^(p + 20)⌋`. -/
def twoSinNum (p : ℕ) : ℤ :=
  (twoSinQ p * (2 : ℚ) ^ (twoSinExp p)).floor

lemma piLoQ_bounds {K : ℕ} (hK : 1 ≤ K) :
    (piLoQ K : ℝ) ≤ Real.pi ∧
      Real.pi - (piLoQ K : ℝ) ≤ 4 * (2⁻¹ : ℝ) ^ (8 * K) ∧
      0 < (piLoQ K : ℝ) := by
  have h5 := arctan_enclosure K (x := (1 / 5 : ℝ)) (by norm_num)
  have h239 := arctan_enclosure K (x := (1 / 239 : ℝ)) (by norm_num)
  have hcast : (piLoQ K : ℝ) =
      4 * (4 * atanSumR (1 / 5) (2 * K) -
        (atanSumR (1 / 239) (2 * K) + (1 / 239 : ℝ) ^ (4 * K + 1) / (4 * K + 1 : ℝ))) := by
    unfold piLoQ
    push_cast [atanSumQ_cast]
    ring
  have hle : (piLoQ K : ℝ) ≤ Real.pi := by
    rw [hcast, machin_pi]
    linarith [h5.1, h239.2]
  have hdiff : Real.pi - (piLoQ K : ℝ) ≤ 4 * (2⁻¹ : ℝ) ^ (8 * K) := by
    have hd1 : Real.pi - (piLoQ K : ℝ) ≤
        16 * ((1 / 5 : ℝ) ^ (4 * K + 1) / (4 * K + 1 : ℝ)) +
          4 * ((1 / 239 : ℝ) ^ (4 * K + 1) / (4 * K + 1 : ℝ)) := by
      rw [hcast, machin_pi]
      linarith [h5.2, h239.1]
    have h4K1 : (1 : ℝ) ≤ 4 * K + 1 := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      linarith
    have hd2 : (1 / 5 : ℝ) ^ (4 * K + 1) / (4 * K + 1 : ℝ) ≤ (1 / 5 : ℝ) ^ (4 * K + 1) :=
      div_le_self (by positivity) h4K1
    have hd3 : (1 / 239 : ℝ) ^ (4 * K + 1) / (4 * K + 1 : ℝ) ≤ (1 / 5 : ℝ) ^ (4 * K + 1) := by
      refine (div_le_self (by positivity) h4K1).trans ?_
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hd4 : (1 / 5 : ℝ) ^ (4 * K + 1) ≤ (1 / 5 : ℝ) * (2⁻¹ : ℝ) ^ (8 * K) := by
      rw [pow_succ']
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [show (2⁻¹ : ℝ) ^ (8 * K) = ((2⁻¹ : ℝ) ^ 2) ^ (4 * K) by rw [← pow_mul]; congr 1; ring]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 5 : ℝ) ≤ (2⁻¹ : ℝ) ^ 2) (4 * K)
    linarith
  have hpos : 0 < (piLoQ K : ℝ) := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h8K : (2⁻¹ : ℝ) ^ (8 * K) ≤ (2⁻¹ : ℝ) ^ 8 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at h8K
    linarith
  exact ⟨hle, hdiff, hpos⟩

/-- **Main computable dyadic enclosure of `2 * Precision.sAmp`**:
`(1 - 2^{-(p+6)}) (2 sAmp) ≤ twoSinNum p / 2^{twoSinExp p} ≤ 2 sAmp`. -/
theorem twoSin_enclosure (p : ℕ) :
    (1 - (2⁻¹ : ℝ) ^ (p + 6)) * (2 * Precision.sAmp) ≤
        (twoSinNum p : ℝ) / (2 : ℝ) ^ (twoSinExp p) ∧
      (twoSinNum p : ℝ) / (2 : ℝ) ^ (twoSinExp p) ≤ 2 * Precision.sAmp := by
  set K := p + 6
  set x : ℝ := Real.pi / 6434
  set xLo : ℝ := (piLoQ K : ℝ) / 6434
  have hsAmp : Precision.sAmp = Real.sin x := by
    unfold Precision.sAmp x; congr 1; norm_num
  have hpi := piLoQ_bounds (K := K) (by omega)
  have hxLo_pos : 0 < xLo := by unfold xLo; linarith [hpi.2.2]
  have hxLo_le : xLo ≤ x := by unfold xLo x; linarith [hpi.1]
  have hx_le : x ≤ Real.pi / 2 := by
    unfold x; linarith [Real.pi_pos]
  have hx_lt_half : xLo ≤ 1 / 2 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have : x < 4 / 6434 := by unfold x; linarith
    linarith
  have hsin_mono : Real.sin xLo ≤ Real.sin x :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx_le hxLo_le
  have hsin_enc := sin_enclosure (K := K) (by omega) hxLo_pos.le
  have htwoSinQ_cast : (twoSinQ p : ℝ) = 2 * sinSumR xLo (2 * K) := by
    unfold twoSinQ xLo
    push_cast [sinSumQ_cast]
    rfl
  have hQ_le : (twoSinQ p : ℝ) ≤ 2 * Precision.sAmp := by
    rw [htwoSinQ_cast, hsAmp]
    linarith [hsin_enc.1, hsin_mono]
  -- Floor inequalities for `twoSinNum p`
  have h2E_pos : (0 : ℝ) < (2 : ℝ) ^ (twoSinExp p) := by positivity
  have hfl_le : (twoSinNum p : ℝ) ≤ (twoSinQ p : ℝ) * (2 : ℝ) ^ (twoSinExp p) := by
    have hq : ((twoSinNum p : ℤ) : ℚ) ≤ twoSinQ p * (2 : ℚ) ^ (twoSinExp p) :=
      Int.floor_le (twoSinQ p * (2 : ℚ) ^ (twoSinExp p))
    have hr : (((twoSinNum p : ℤ) : ℚ) : ℝ) ≤ ((twoSinQ p * (2 : ℚ) ^ (twoSinExp p) : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa using hr
  have hfl_gt : (twoSinQ p : ℝ) * (2 : ℝ) ^ (twoSinExp p) - 1 < (twoSinNum p : ℝ) := by
    have hq : twoSinQ p * (2 : ℚ) ^ (twoSinExp p) < ((twoSinNum p : ℤ) : ℚ) + 1 :=
      Int.lt_floor_add_one (twoSinQ p * (2 : ℚ) ^ (twoSinExp p))
    have hr : ((twoSinQ p * (2 : ℚ) ^ (twoSinExp p) : ℚ) : ℝ) < (((twoSinNum p : ℤ) : ℚ) : ℝ) + 1 := by
      exact_mod_cast hq
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_intCast] at hr
    linarith
  have hdyad_le : (twoSinNum p : ℝ) / (2 : ℝ) ^ (twoSinExp p) ≤ (twoSinQ p : ℝ) :=
    (div_le_iff₀ h2E_pos).2 hfl_le
  have hdyad_err : (twoSinQ p : ℝ) - (twoSinNum p : ℝ) / (2 : ℝ) ^ (twoSinExp p) ≤
      (2⁻¹ : ℝ) ^ (twoSinExp p) := by
    rw [inv_pow, inv_eq_one_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ h2E_pos]
    linarith
  -- Error between `2 * sAmp` and `twoSinQ p`
  have hlip : Real.sin x - Real.sin xLo ≤ x - xLo := by
    have h1 := Real.abs_sin_sub_sin_le x xLo
    rw [abs_of_nonneg (sub_nonneg.2 hsin_mono), abs_of_nonneg (sub_nonneg.2 hxLo_le)] at h1
    exact h1
  have herr_x : 2 * (x - xLo) ≤ (2⁻¹ : ℝ) ^ (4 * K) := by
    have h1 : x - xLo ≤ 4 * (2⁻¹ : ℝ) ^ (8 * K) / 6434 := by
      unfold x xLo; linarith [hpi.2.1]
    have h2 : (2⁻¹ : ℝ) ^ (8 * K) ≤ (2⁻¹ : ℝ) ^ (4 * K) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (4 * K) := by positivity
    linarith
  have herr_sin : 2 * (xLo ^ (4 * K + 1) / (Nat.factorial (4 * K + 1) : ℝ)) ≤ (2⁻¹ : ℝ) ^ (4 * K) := by
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial (4 * K + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (4 * K + 1)
    have hd1 : xLo ^ (4 * K + 1) / (Nat.factorial (4 * K + 1) : ℝ) ≤ xLo ^ (4 * K + 1) :=
      div_le_self (by positivity) hfac1
    have hd2 : xLo ^ (4 * K + 1) ≤ (2⁻¹ : ℝ) ^ (4 * K + 1) :=
      pow_le_pow_left₀ hxLo_pos.le (by norm_num; linarith) _
    have hd3 : 2 * (2⁻¹ : ℝ) ^ (4 * K + 1) = (2⁻¹ : ℝ) ^ (4 * K) := by
      rw [pow_succ']; ring
    linarith
  have hQ_err : 2 * Precision.sAmp - (twoSinQ p : ℝ) ≤ 2 * (2⁻¹ : ℝ) ^ (4 * K) := by
    rw [htwoSinQ_cast, hsAmp]
    linarith [hsin_enc.2, hlip, herr_x, herr_sin]
  have htot_err : 2 * Precision.sAmp - (twoSinNum p : ℝ) / (2 : ℝ) ^ (twoSinExp p) ≤
      (2⁻¹ : ℝ) ^ (p + 17) := by
    have h4K : 2 * (2⁻¹ : ℝ) ^ (4 * K) ≤ (2⁻¹ : ℝ) ^ (p + 20) := by
      have he : 2 * (2⁻¹ : ℝ) ^ (4 * K) = (2⁻¹ : ℝ) ^ (4 * K - 1) := by
        have hpos : 1 ≤ 4 * K := by omega
        conv_lhs => rw [show 4 * K = (4 * K - 1) + 1 by omega, pow_succ']
        ring
      rw [he]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h20 : 2 * (2⁻¹ : ℝ) ^ (p + 20) ≤ (2⁻¹ : ℝ) ^ (p + 17) := by
      have : (2⁻¹ : ℝ) ^ (p + 20) = (2⁻¹ : ℝ) ^ (p + 17) / 8 := by
        rw [show p + 20 = (p + 17) + 3 by omega, pow_add]; norm_num; ring
      have hpos : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (p + 17) := by positivity
      linarith
    have hexp : twoSinExp p = p + 20 := rfl
    rw [hexp] at hdyad_err ⊢
    linarith
  have hamp_lo : (2⁻¹ : ℝ) ^ 11 < 2 * Precision.sAmp := by
    have hc := Precision.amp_choice.1
    unfold Precision.cRad at hc
    rw [show (2⁻¹ : ℝ) ^ 11 = (2⁻¹ : ℝ) ^ 10 / 2 by rw [pow_succ]; ring]
    exact hc
  have hmul_lo : (2⁻¹ : ℝ) ^ (p + 17) ≤ (2⁻¹ : ℝ) ^ (p + 6) * (2 * Precision.sAmp) := by
    rw [show p + 17 = (p + 6) + 11 by omega, pow_add]
    exact mul_le_mul_of_nonneg_left hamp_lo.le (by positivity)
  constructor
  · linarith
  · exact hdyad_le.trans hQ_le

lemma twoSinExp_le (p : ℕ) : twoSinExp p ≤ 4 * p + 64 := by
  unfold twoSinExp; omega

lemma twoSinNum_pos (p : ℕ) : 0 < twoSinNum p := by
  have h := (twoSin_enclosure p).1
  have h1 : (2⁻¹ : ℝ) ^ (p + 6) < 1 := by
    have : (2⁻¹ : ℝ) ^ (p + 6) ≤ (2⁻¹ : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at this
    linarith
  have hs := Precision.sAmp_pos
  have hpos : (0 : ℝ) < (twoSinNum p : ℝ) / (2 : ℝ) ^ (twoSinExp p) := by
    have : (0 : ℝ) < (1 - (2⁻¹ : ℝ) ^ (p + 6)) * (2 * Precision.sAmp) :=
      mul_pos (by linarith) (by linarith)
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (twoSinExp p) := by positivity
  have hnum : (0 : ℝ) < (twoSinNum p : ℝ) := (div_pos_iff_of_pos_right h2pos).1 hpos
  exact_mod_cast hnum

lemma twoSinNum_natAbs_lt (p : ℕ) : (twoSinNum p).natAbs < 2 ^ (twoSinExp p) := by
  have hpos := twoSinNum_pos p
  have hup := (twoSin_enclosure p).2
  have hs : 2 * Precision.sAmp < 1 := by
    have := Precision.amp_choice.2
    unfold Precision.cRad at this
    norm_num at this
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (twoSinExp p) := by positivity
  generalize twoSinNum p = N at hpos hup ⊢
  generalize twoSinExp p = E at h2pos hup ⊢
  have hlt : (N : ℝ) < (2 : ℝ) ^ E := by
    have := (div_le_iff₀ h2pos).1 hup
    nlinarith
  have hnat : (N.natAbs : ℝ) = (N : ℝ) := by
    have h1 : (N.natAbs : ℤ) = N := Int.natAbs_of_nonneg hpos.le
    have h2 := congrArg (Int.cast : ℤ → ℝ) h1
    simpa only [Int.cast_natCast] using h2
  have hlt' : (N.natAbs : ℝ) < ((2 ^ E : ℕ) : ℝ) := by
    rw [hnat]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlt
  exact_mod_cast hlt'

end CompilerMath

end Graded
