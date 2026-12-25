import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Int.Star

/-!
# Lattice-point counting by exponential moments

Integer vectors with coordinates in the box `{-q, …, q}`; product-form exponential moments give

* `card_bad_le`: Chernoff bound for the number of pairs with a large dot product;
* `card_ball_le`: bound for the number of box vectors of small squared norm;
* `exists_sphere`: some exact sphere `‖x‖² = r` carries a `1/(d q² + 1)` fraction of the cube.
-/

namespace Graded.Bank

open Finset

/-- The box `{-q, …, q} ⊆ ℤ`. -/
noncomputable def box (q : ℕ) : Finset ℤ := Icc (-(q : ℤ)) q

/-- The cube `{-q, …, q}^d`. -/
noncomputable def cube (q d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => box q

/-- Squared Euclidean norm. -/
def sqn {d : ℕ} (x : Fin d → ℤ) : ℤ := ∑ i, x i ^ 2

/-- Dot product. -/
def dot {d : ℕ} (x y : Fin d → ℤ) : ℤ := ∑ i, x i * y i

theorem mem_box {q : ℕ} {a : ℤ} : a ∈ box q ↔ -(q : ℤ) ≤ a ∧ a ≤ q := by
  simp [box]

theorem mem_cube {q d : ℕ} {x : Fin d → ℤ} : x ∈ cube q d ↔ ∀ i, x i ∈ box q := by
  simp [cube, Fintype.mem_piFinset]

theorem card_box (q : ℕ) : #(box q) = 2 * q + 1 := by
  simp only [box, Int.card_Icc]
  omega

theorem card_cube (q d : ℕ) : #(cube q d) = (2 * q + 1) ^ d := by
  simp [cube, card_box]

theorem sqn_sub_comm {d : ℕ} (x y : Fin d → ℤ) : sqn (x - y) = sqn (y - x) := by
  unfold sqn
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

theorem sum_cube_prod (q d : ℕ) (f : ℤ → ℝ) :
    ∑ x ∈ cube q d, ∏ i, f (x i) = (∑ a ∈ box q, f a) ^ d := by
  rw [cube, sum_prod_piFinset (box q) (fun _ a => f a)]
  simp [prod_const, card_univ, Fintype.card_fin]

theorem sum_box_neg (q : ℕ) (f : ℤ → ℝ) : ∑ a ∈ box q, f (-a) = ∑ a ∈ box q, f a := by
  apply sum_nbij' (fun a => -a) (fun a => -a)
  · intro a ha
    rw [mem_box] at ha ⊢
    constructor <;> omega
  · intro a ha
    rw [mem_box] at ha ⊢
    constructor <;> omega
  · intro a _
    simp
  · intro a _
    simp
  · intro a _
    rfl

theorem sq_le_of_mem_box {q : ℕ} {a : ℤ} (ha : a ∈ box q) : (a : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
  rw [mem_box] at ha
  have h1 : (-(q : ℝ)) ≤ (a : ℝ) := by exact_mod_cast ha.1
  have h2 : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast ha.2
  exact sq_le_sq' h1 h2

theorem sum_box_exp_le (q : ℕ) (lam : ℝ) :
    ∑ a ∈ box q, ∑ b ∈ box q, Real.exp (lam * a * b) ≤
      ((2 * q + 1 : ℝ)) ^ 2 * Real.exp (lam ^ 2 * (q : ℝ) ^ 4 / 2) := by
  have hsym : ∑ a ∈ box q, ∑ b ∈ box q, Real.exp (lam * a * b) =
      ∑ a ∈ box q, ∑ b ∈ box q, Real.exp (-(lam * a * b)) := by
    rw [← sum_box_neg q (fun a => ∑ b ∈ box q, Real.exp (lam * a * b))]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    push_cast
    ring_nf
  have hpt : ∀ a ∈ box q, ∀ b ∈ box q,
      Real.exp (lam * a * b) + Real.exp (-(lam * a * b)) ≤
        2 * Real.exp (lam ^ 2 * (q : ℝ) ^ 4 / 2) := by
    intro a ha b hb
    have h1 : Real.exp (lam * a * b) + Real.exp (-(lam * a * b)) =
        2 * Real.cosh (lam * a * b) := by
      rw [Real.cosh_eq]; ring
    rw [h1]
    have h2 := Real.cosh_le_exp_half_sq (lam * a * b)
    have h3 : (lam * a * b) ^ 2 / 2 ≤ lam ^ 2 * (q : ℝ) ^ 4 / 2 := by
      have ha2 := sq_le_of_mem_box ha
      have hb2 := sq_le_of_mem_box hb
      have e : (lam * a * b) ^ 2 = lam ^ 2 * ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) := by ring
      rw [e]
      have h4 : (a : ℝ) ^ 2 * (b : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ 2 :=
        mul_le_mul ha2 hb2 (sq_nonneg _) (sq_nonneg _)
      have h5 : lam ^ 2 * ((a : ℝ) ^ 2 * (b : ℝ) ^ 2) ≤ lam ^ 2 * ((q : ℝ) ^ 2 * (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      have e2 : (q : ℝ) ^ 4 = (q : ℝ) ^ 2 * (q : ℝ) ^ 2 := by ring
      rw [e2]
      linarith
    have h6 := Real.exp_le_exp.mpr h3
    linarith
  have hmain : 2 * ∑ a ∈ box q, ∑ b ∈ box q, Real.exp (lam * a * b) ≤
      2 * (((2 * q + 1 : ℝ)) ^ 2 * Real.exp (lam ^ 2 * (q : ℝ) ^ 4 / 2)) := by
    calc 2 * ∑ a ∈ box q, ∑ b ∈ box q, Real.exp (lam * a * b)
        = ∑ a ∈ box q, ∑ b ∈ box q, (Real.exp (lam * a * b) + Real.exp (-(lam * a * b))) := by
          rw [two_mul]
          nth_rewrite 2 [hsym]
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro a _
          rw [← sum_add_distrib]
      _ ≤ ∑ a ∈ box q, ∑ b ∈ box q, 2 * Real.exp (lam ^ 2 * (q : ℝ) ^ 4 / 2) :=
          sum_le_sum fun a ha => sum_le_sum fun b hb => hpt a ha b hb
      _ = 2 * (((2 * q + 1 : ℝ)) ^ 2 * Real.exp (lam ^ 2 * (q : ℝ) ^ 4 / 2)) := by
          simp only [sum_const, card_box, nsmul_eq_mul]
          push_cast
          ring
  linarith

theorem exp_dot (lam : ℝ) {d : ℕ} (x y : Fin d → ℤ) :
    Real.exp (lam * (dot x y : ℝ)) = ∏ i, Real.exp (lam * (x i : ℝ) * (y i : ℝ)) := by
  rw [← Real.exp_sum]
  congr 1
  simp only [dot]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem sum_cube_exp_dot_le (q d : ℕ) (lam : ℝ) :
    ∑ x ∈ cube q d, ∑ y ∈ cube q d, Real.exp (lam * (dot x y : ℝ)) ≤
      (((2 * q + 1 : ℝ)) ^ 2 * Real.exp (lam ^ 2 * (q : ℝ) ^ 4 / 2)) ^ d := by
  have h1 : ∀ x : Fin d → ℤ, ∑ y ∈ cube q d, Real.exp (lam * (dot x y : ℝ)) =
      ∏ i, ∑ b ∈ box q, Real.exp (lam * (x i : ℝ) * (b : ℝ)) := by
    intro x
    rw [cube, ← sum_prod_piFinset (box q) (fun i b => Real.exp (lam * (x i : ℝ) * (b : ℝ)))]
    apply sum_congr rfl
    intro y _
    exact exp_dot lam x y
  simp_rw [h1]
  rw [sum_cube_prod q d (fun a => ∑ b ∈ box q, Real.exp (lam * (a : ℝ) * (b : ℝ)))]
  exact pow_le_pow_left₀ (sum_nonneg fun a _ => sum_nonneg fun b _ => (Real.exp_pos _).le)
    (sum_box_exp_le q lam) d

/-- Chernoff bound for pairs with a large dot product. -/
theorem card_bad_le (q d : ℕ) (T : ℤ) (lam : ℝ) (hlam : 0 ≤ lam) :
    (#((cube q d ×ˢ cube q d).filter (fun p => T < |dot p.1 p.2|)) : ℝ) ≤
      2 * Real.exp (-(lam * T)) *
        (((2 * q + 1 : ℝ)) ^ 2 * Real.exp (lam ^ 2 * (q : ℝ) ^ 4 / 2)) ^ d := by
  rw [card_filter]
  push_cast
  have hpt : ∀ p ∈ cube q d ×ˢ cube q d, (if T < |dot p.1 p.2| then (1 : ℝ) else 0) ≤
      Real.exp (-(lam * T)) * (Real.exp (lam * (dot p.1 p.2 : ℝ)) +
        Real.exp ((-lam) * (dot p.1 p.2 : ℝ))) := by
    intro p _
    have hA := Real.exp_pos (-(lam * T))
    have hB := Real.exp_pos (lam * (dot p.1 p.2 : ℝ))
    have hC := Real.exp_pos ((-lam) * (dot p.1 p.2 : ℝ))
    split_ifs with hT
    · rcases lt_abs.mp hT with h | h
      · have h' : (T : ℝ) < dot p.1 p.2 := by exact_mod_cast h
        have : (1 : ℝ) ≤ Real.exp (-(lam * T)) * Real.exp (lam * (dot p.1 p.2 : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          nlinarith
        nlinarith
      · have h' : (T : ℝ) < -(dot p.1 p.2 : ℝ) := by exact_mod_cast h
        have : (1 : ℝ) ≤ Real.exp (-(lam * T)) * Real.exp ((-lam) * (dot p.1 p.2 : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          nlinarith
        nlinarith
    · positivity
  have hneg := sum_cube_exp_dot_le q d (-lam)
  rw [neg_sq] at hneg
  calc ∑ p ∈ cube q d ×ˢ cube q d, (if T < |dot p.1 p.2| then (1 : ℝ) else 0)
      ≤ ∑ p ∈ cube q d ×ˢ cube q d, Real.exp (-(lam * T)) *
          (Real.exp (lam * (dot p.1 p.2 : ℝ)) + Real.exp ((-lam) * (dot p.1 p.2 : ℝ))) :=
        sum_le_sum hpt
    _ = Real.exp (-(lam * T)) *
          (∑ x ∈ cube q d, ∑ y ∈ cube q d, Real.exp (lam * (dot x y : ℝ)) +
            ∑ x ∈ cube q d, ∑ y ∈ cube q d, Real.exp ((-lam) * (dot x y : ℝ))) := by
        rw [← mul_sum, sum_add_distrib, sum_product, sum_product]
    _ ≤ Real.exp (-(lam * T)) *
          ((((2 * q + 1 : ℝ)) ^ 2 * Real.exp (lam ^ 2 * (q : ℝ) ^ 4 / 2)) ^ d +
            (((2 * q + 1 : ℝ)) ^ 2 * Real.exp (lam ^ 2 * (q : ℝ) ^ 4 / 2)) ^ d) := by
        gcongr
        · exact sum_cube_exp_dot_le q d lam
    _ = 2 * Real.exp (-(lam * T)) *
          (((2 * q + 1 : ℝ)) ^ 2 * Real.exp (lam ^ 2 * (q : ℝ) ^ 4 / 2)) ^ d := by ring

/-- Number of cube vectors with squared norm at most `ρ`. -/
theorem card_ball_le (q d : ℕ) (ρ : ℤ) (μ : ℝ) (hμ : 0 ≤ μ) :
    (#((cube q d).filter (fun w => sqn w ≤ ρ)) : ℝ) ≤
      Real.exp (μ * ρ) * (1 + (2 * q + 1) * Real.exp (-μ)) ^ d := by
  rw [card_filter]
  push_cast
  have hpt : ∀ w ∈ cube q d, (if sqn w ≤ ρ then (1 : ℝ) else 0) ≤
      Real.exp (μ * ρ) * ∏ i, Real.exp (-μ * (w i : ℝ) ^ 2) := by
    intro w _
    rw [← Real.exp_sum, ← Real.exp_add]
    split_ifs with h
    · apply Real.one_le_exp
      have e : ∑ i, -μ * (w i : ℝ) ^ 2 = -μ * (sqn w : ℝ) := by
        simp only [sqn]
        push_cast
        rw [mul_sum]
      rw [e]
      have : (sqn w : ℝ) ≤ ρ := by exact_mod_cast h
      nlinarith
    · positivity
  have hbox : ∑ a ∈ box q, Real.exp (-μ * (a : ℝ) ^ 2) ≤ 1 + (2 * q + 1) * Real.exp (-μ) := by
    calc ∑ a ∈ box q, Real.exp (-μ * (a : ℝ) ^ 2)
        ≤ ∑ a ∈ box q, ((if a = 0 then (1 : ℝ) else 0) + Real.exp (-μ)) := by
          apply sum_le_sum
          intro a _
          split_ifs with ha
          · subst ha
            simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              mul_zero, Real.exp_zero]
            linarith [Real.exp_pos (-μ)]
          · have h1 : (1 : ℤ) ≤ a ^ 2 := by
              rcases lt_or_gt_of_ne ha with h | h
              · nlinarith
              · nlinarith
            have h2 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast h1
            have : Real.exp (-μ * (a : ℝ) ^ 2) ≤ Real.exp (-μ) :=
              Real.exp_le_exp.mpr (by nlinarith)
            linarith
      _ = 1 + (2 * q + 1) * Real.exp (-μ) := by
          rw [sum_add_distrib, sum_ite_eq' (box q) 0 (fun _ => (1 : ℝ)), sum_const, card_box]
          have h0 : (0 : ℤ) ∈ box q := by rw [mem_box]; constructor <;> omega
          rw [if_pos h0, nsmul_eq_mul]
          push_cast
          ring
  calc ∑ w ∈ cube q d, (if sqn w ≤ ρ then (1 : ℝ) else 0)
      ≤ ∑ w ∈ cube q d, Real.exp (μ * ρ) * ∏ i, Real.exp (-μ * (w i : ℝ) ^ 2) := sum_le_sum hpt
    _ = Real.exp (μ * ρ) * (∑ a ∈ box q, Real.exp (-μ * (a : ℝ) ^ 2)) ^ d := by
        rw [← mul_sum, sum_cube_prod q d (fun a => Real.exp (-μ * (a : ℝ) ^ 2))]
    _ ≤ Real.exp (μ * ρ) * (1 + (2 * q + 1) * Real.exp (-μ)) ^ d := by
        gcongr

theorem sqn_mem_of_mem_cube {q d : ℕ} {x : Fin d → ℤ} (hx : x ∈ cube q d) :
    0 ≤ sqn x ∧ sqn x ≤ d * q ^ 2 := by
  constructor
  · exact sum_nonneg (fun i _ => sq_nonneg _)
  · calc sqn x = ∑ i, x i ^ 2 := rfl
      _ ≤ ∑ _i : Fin d, (q : ℤ) ^ 2 := by
          apply sum_le_sum
          intro i _
          have := mem_cube.mp hx i
          rw [mem_box] at this
          nlinarith [this.1, this.2]
      _ = d * q ^ 2 := by simp

/-- Pigeonhole: some exact sphere carries a `1/(d q² + 1)` fraction of the cube. -/
theorem exists_sphere (q d : ℕ) :
    ∃ r : ℤ, (2 * q + 1) ^ d ≤ (d * q ^ 2 + 1) * #((cube q d).filter (fun x => sqn x = r)) := by
  have hmaps : Set.MapsTo sqn (cube q d : Set (Fin d → ℤ)) (Icc (0 : ℤ) (d * q ^ 2) : Set ℤ) := by
    intro x hx
    have := sqn_mem_of_mem_cube (mem_coe.mp hx)
    rw [mem_coe, mem_Icc]
    exact this
  have hsum := card_eq_sum_card_fiberwise hmaps
  have hne : (Icc (0 : ℤ) (d * q ^ 2)).Nonempty := ⟨0, by rw [mem_Icc]; constructor <;> positivity⟩
  have hcardI : #(Icc (0 : ℤ) (d * q ^ 2)) = d * q ^ 2 + 1 := by
    rw [Int.card_Icc, show ((d : ℤ) * (q : ℤ) ^ 2 + 1 - 0) = ((d * q ^ 2 + 1 : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  obtain ⟨r, _, hle⟩ := exists_le_of_sum_le hne
    (f := fun _ => #(cube q d))
    (g := fun r => (d * q ^ 2 + 1) * #((cube q d).filter (fun x => sqn x = r))) (by
      rw [sum_const, ← mul_sum, ← hsum, hcardI, smul_eq_mul])
  exact ⟨r, by rw [← card_cube]; exact hle⟩

end Graded.Bank
