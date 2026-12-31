import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# An exact positive semidefiniteness test with rational arithmetic (Section 8)

For a symmetric rational matrix `H` the test `psdQ` decides whether its real quadratic form is
nonnegative, by symmetric elimination with exact rational arithmetic:

* if the first diagonal entry `a` is negative, the form is not nonnegative;
* if `a = 0`, the form is nonnegative iff the first row vanishes and the rest is nonnegative;
* if `a > 0`, the form is nonnegative iff the Schur complement `C − b bᵀ/a` is, since
  `xᵀ H x = a (x₀ + bᵀy/a)² + yᵀ (C − b bᵀ/a) y` for `x = (x₀, y)`.

**`psdQ_iff`**: for every symmetric rational matrix, `psdQ n H = true` iff
`∑ᵢⱼ xᵢ Hᵢⱼ xⱼ ≥ 0` for every real vector `x`, equality and singular matrices included.
The bit cost of the test is `psdCost`; its polynomial bound is in `Algo/PsdSize.lean`.
-/

open scoped BigOperators

namespace Graded

namespace Algo

namespace Psd

/-- The real quadratic form of a rational matrix. -/
noncomputable def qf {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * (H i j : ℝ) * x j

/-- **The real quadratic form is nonnegative.** -/
def QN {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) : Prop := ∀ x : Fin n → ℝ, 0 ≤ qf H x

/-- Symmetry. -/
def Symm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) : Prop := ∀ i j, H i j = H j i

/-- The lower-right block. -/
def low {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => H i.succ j.succ

/-- The Schur complement of the first diagonal entry. -/
def schur {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => H i.succ j.succ - H i.succ 0 * H 0 j.succ / H 0 0

/-- **The exact test** by symmetric elimination. -/
def psdQ : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → Bool
  | 0, _ => true
  | n + 1, H =>
    if H 0 0 < 0 then false
    else if H 0 0 = 0 then (decide (∀ j : Fin n, H 0 j.succ = 0)) && psdQ n (low H)
    else psdQ n (schur H)

/-! ### The quadratic form on `x = (x₀, y)` -/

lemma qf_cons {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (hS : Symm H) (x₀ : ℝ)
    (y : Fin n → ℝ) :
    qf H (Fin.cons x₀ y) = (H 0 0 : ℝ) * x₀ ^ 2 + 2 * x₀ * (∑ j, (H 0 j.succ : ℝ) * y j) +
      qf (low H) y := by
  unfold qf low
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Matrix.of_apply]
  have hsym : ∀ j : Fin n, (H j.succ 0 : ℝ) = H 0 j.succ := fun j => by rw [hS]
  simp only [hsym]
  rw [Finset.sum_add_distrib]
  have e1 : ∑ j : Fin n, x₀ * (H 0 j.succ : ℝ) * y j = x₀ * ∑ j, (H 0 j.succ : ℝ) * y j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i : Fin n, y i * (H 0 i.succ : ℝ) * x₀ = x₀ * ∑ j, (H 0 j.succ : ℝ) * y j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  ring

lemma qf_schur {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (hS : Symm H)
    (ha : H 0 0 ≠ 0) (y : Fin n → ℝ) :
    qf (schur H) y = qf (low H) y - (∑ j, (H 0 j.succ : ℝ) * y j) ^ 2 / H 0 0 := by
  have ha' : (H 0 0 : ℝ) ≠ 0 := by exact_mod_cast ha
  unfold qf schur low
  simp only [Matrix.of_apply]
  push_cast
  have hsym : ∀ j : Fin n, (H j.succ 0 : ℝ) = H 0 j.succ := fun j => by rw [hS]
  simp only [hsym]
  rw [sq, Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma symm_low {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} (hS : Symm H) : Symm (low H) :=
  fun i j => by simp only [low, Matrix.of_apply]; exact hS _ _

lemma symm_schur {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} (hS : Symm H) :
    Symm (schur H) := fun i j => by
  simp only [schur, Matrix.of_apply]
  rw [hS i.succ j.succ, hS i.succ 0, hS 0 j.succ]
  ring

/-! ### Correctness -/

/-- **The test decides nonnegativity of the quadratic form** of every symmetric rational
matrix. -/
theorem psdQ_iff : ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℚ), Symm H → (psdQ n H = true ↔ QN H)
  | 0, H, _ => by
    simp only [psdQ, true_iff]
    intro x
    simp [qf]
  | n + 1, H, hS => by
    have ih_low := psdQ_iff n (low H) (symm_low hS)
    have ih_schur := psdQ_iff n (schur H) (symm_schur hS)
    by_cases hneg : H 0 0 < 0
    · simp only [psdQ, if_pos hneg, Bool.false_eq_true, false_iff]
      intro hq
      have := hq (Fin.cons 1 0)
      rw [qf_cons H hS] at this
      have : (H 0 0 : ℝ) < 0 := by exact_mod_cast hneg
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_pow, mul_one] at *
      have h0 : qf (low H) (0 : Fin n → ℝ) = 0 := by simp [qf]
      linarith
    · by_cases hz : H 0 0 = 0
      · simp only [psdQ, if_neg hneg, if_pos hz, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hrow, hlow⟩ x
          have hx := Fin.cons_self_tail x
          rw [← hx, qf_cons H hS]
          have hb : ∑ j, (H 0 j.succ : ℝ) * Fin.tail x j = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [hrow j]; simp
          rw [hb, hz]
          have := (ih_low.1 hlow) (Fin.tail x)
          simpa using this
        · intro hq
          have hrow : ∀ j : Fin n, H 0 j.succ = 0 := by
            by_contra hc
            push Not at hc
            obtain ⟨j₀, hj₀⟩ := hc
            set y : Fin n → ℝ := fun j => (H 0 j.succ : ℝ) with hy
            set s : ℝ := ∑ j, (H 0 j.succ : ℝ) * y j with hs
            have hs0 : 0 < s := by
              rw [hs]
              have hpos : 0 < (H 0 j₀.succ : ℝ) * y j₀ := by
                simp only [hy]
                have : (H 0 j₀.succ : ℝ) ≠ 0 := by exact_mod_cast hj₀
                exact mul_self_pos.2 this
              refine lt_of_lt_of_le hpos ?_
              exact Finset.single_le_sum (f := fun j => (H 0 j.succ : ℝ) * y j)
                (fun j _ => by simp only [hy]; exact mul_self_nonneg _) (Finset.mem_univ j₀)
            have := hq (Fin.cons (-(qf (low H) y + 1) / (2 * s)) y)
            rw [qf_cons H hS, hz, ← hs] at this
            have e : (2 : ℝ) * (-(qf (low H) y + 1) / (2 * s)) * s = -(qf (low H) y + 1) := by
              field_simp
            push_cast at this
            linarith
          refine ⟨hrow, ih_low.2 fun y => ?_⟩
          have := hq (Fin.cons 0 y)
          rw [qf_cons H hS] at this
          simpa using this
      · have hpos : 0 < H 0 0 := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hz)
        have hpos' : (0 : ℝ) < H 0 0 := by exact_mod_cast hpos
        simp only [psdQ, if_neg hneg, if_neg hz]
        rw [ih_schur]
        constructor
        · intro hq x
          have hx := Fin.cons_self_tail x
          rw [← hx, qf_cons H hS]
          have h1 := hq (Fin.tail x)
          rw [qf_schur H hS hz] at h1
          set b := ∑ j, (H 0 j.succ : ℝ) * Fin.tail x j
          have e : (H 0 0 : ℝ) * x 0 ^ 2 + 2 * x 0 * b + qf (low H) (Fin.tail x) =
              (H 0 0 : ℝ) * (x 0 + b / H 0 0) ^ 2 + (qf (low H) (Fin.tail x) - b ^ 2 / H 0 0) := by
            field_simp
            ring
          rw [e]
          have := mul_nonneg hpos'.le (sq_nonneg (x 0 + b / H 0 0))
          linarith
        · intro hq y
          rw [qf_schur H hS hz]
          set b := ∑ j, (H 0 j.succ : ℝ) * y j
          have := hq (Fin.cons (-b / H 0 0) y)
          rw [qf_cons H hS] at this
          have e : (H 0 0 : ℝ) * (-b / H 0 0) ^ 2 + 2 * (-b / H 0 0) * b + qf (low H) y =
              qf (low H) y - b ^ 2 / H 0 0 := by
            field_simp
            ring
          linarith

end Psd

end Algo

end Graded
