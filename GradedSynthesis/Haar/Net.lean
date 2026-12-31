import GradedSynthesis.Haar.Moment
import GradedSynthesis.Prob.RandMat
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nets and block operator norms

These serve the balancing lemma of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md).

* A `1/4`-net of the unit ball of `ℂ^β` with at most `13068^β` points of norm `≤ 5/4`
  (`net_spec`): the rounding of `4s·v` to the integer lattice (`s² ≥ β`), counted with a Chernoff
  bound over the lattice points of the ball of radius `5s`.
* `opNorm_le_net`: `‖Y‖ ≤ 3 max_{x,y ∈ net} |⟨x, Y y⟩|`.
* Frobenius comparisons: `‖A‖ ≤ ‖A‖_F ≤ √β ‖A‖`, and blocks of a matrix have smaller Frobenius
  norm.
-/

open Matrix MeasureTheory WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace

set_option synthInstance.maxSize 2048
set_option linter.unusedSectionVars false

namespace Graded.Net

/-! ### Frobenius comparisons -/

section Frob

variable {J : Type*} [Fintype J] [DecidableEq J]

lemma norm_le_fnorm (A : Matrix J J ℂ) : ‖A‖ ≤ fnorm A := by
  refine opNorm_le_of_sumSq (fnorm_nonneg A) fun v => ?_
  rw [fnorm_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul_le _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖v j‖)
  have h3 : 0 ≤ ∑ j, ‖A i j‖ * ‖v j‖ := Finset.sum_nonneg fun j _ => by positivity
  calc ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := h2

lemma fnorm_sq_le_card (A : Matrix J J ℂ) :
    fnorm A ^ 2 ≤ Fintype.card J * ‖A‖ ^ 2 := by
  rw [fnorm_sq, Finset.sum_comm]
  have hcol : ∀ j, ∑ i, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    intro j
    have h := sumSq_mulVec_le A (Pi.single j 1)
    have e1 : ∀ i, (A *ᵥ Pi.single j 1) i = A i j := fun i => by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have e2 : ∑ j', ‖(Pi.single j (1 : ℂ) : J → ℂ) j'‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Pi.single_apply, hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp only [e1, e2, mul_one] at h
    exact h
  calc ∑ j, ∑ i, ‖A i j‖ ^ 2 ≤ ∑ _j : J, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = Fintype.card J * ‖A‖ ^ 2 := by simp

lemma fnorm_submatrix_le {K : Type*} [Fintype K] [DecidableEq K] (A : Matrix K K ℂ)
    (e₁ e₂ : J → K) (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂) :
    fnorm (A.submatrix e₁ e₂) ≤ fnorm A := by
  classical
  have hsq : fnorm (A.submatrix e₁ e₂) ^ 2 ≤ fnorm A ^ 2 := by
    rw [fnorm_sq, fnorm_sq]
    simp only [Matrix.submatrix_apply]
    calc ∑ i, ∑ j, ‖A (e₁ i) (e₂ j)‖ ^ 2 ≤ ∑ i, ∑ j', ‖A (e₁ i) j'‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_image (f := fun j' => ‖A (e₁ i) j'‖ ^ 2) (fun x _ y _ h => h₂ h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => sq_nonneg _
      _ ≤ ∑ i', ∑ j', ‖A i' j'‖ ^ 2 := by
          rw [← Finset.sum_image (f := fun i' => ∑ j', ‖A i' j'‖ ^ 2) (fun x _ y _ h => h₁ h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (pow_le_pow_iff_left₀ (fnorm_nonneg _) (fnorm_nonneg _) two_ne_zero).1 hsq

end Frob

/-! ### The lattice net -/

section Lattice

variable {J : Type} [Fintype J] [DecidableEq J]

/-- A signed magnitude. -/
def zOf (p : Bool × ℕ) : ℤ := if p.1 then (p.2 : ℤ) else -(p.2 : ℤ)

lemma zOf_rep (t : ℤ) : zOf (decide (0 ≤ t), t.natAbs) = t := by
  unfold zOf
  by_cases ht : 0 ≤ t
  · simp only [ht, decide_true, if_true]; omega
  · simp only [ht, decide_false]; simp only [Bool.false_eq_true, if_false]; omega

lemma zOf_sq (p : Bool × ℕ) : ((zOf p : ℝ)) ^ 2 = (p.2 : ℝ) ^ 2 := by
  unfold zOf; split_ifs <;> push_cast <;> ring

/-- The lattice point `(a + b i)/(4s)` coordinatewise. -/
noncomputable def latPt (s : ℕ) (w : J → (Bool × ℕ) × (Bool × ℕ)) : EuclideanSpace ℂ J :=
  toLp 2 fun j => ((zOf (w j).1 : ℂ) + (zOf (w j).2 : ℂ) * Complex.I) / (4 * (s : ℂ))

lemma norm_coord_sq (a b : ℤ) (s : ℕ) (hs : 0 < s) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I) / (4 * (s : ℂ))‖ ^ 2 =
      ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) / (16 * (s : ℝ) ^ 2) := by
  rw [norm_div, div_pow]
  have h1 : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  have h2 : ‖4 * (s : ℂ)‖ ^ 2 = 16 * (s : ℝ) ^ 2 := by
    rw [norm_mul]; simp; ring
  rw [h1, h2]

lemma norm_sq_latPt (s : ℕ) (hs : 0 < s) (w : J → (Bool × ℕ) × (Bool × ℕ)) :
    ‖latPt s w‖ ^ 2 = (∑ j, (((w j).1.2 : ℝ) ^ 2 + ((w j).2.2 : ℝ) ^ 2)) / (16 * (s : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [latPt]
  rw [norm_coord_sq _ _ s hs]
  rw [show ((zOf (w j).1 : ℤ) : ℝ) ^ 2 = ((w j).1.2 : ℝ) ^ 2 from zOf_sq _,
    show ((zOf (w j).2 : ℤ) : ℝ) ^ 2 = ((w j).2.2 : ℝ) ^ 2 from zOf_sq _]

/-- Lattice points in a box with bounded squared norm. -/
def latSet (R T : ℕ) : Finset (J → (Bool × ℕ) × (Bool × ℕ)) :=
  (Fintype.piFinset fun _ => (Finset.univ ×ˢ Finset.range (R + 1)) ×ˢ
    (Finset.univ ×ˢ Finset.range (R + 1))).filter
    fun w => ∑ j, ((w j).1.2 ^ 2 + (w j).2.2 ^ 2) ≤ T

/-- The net with parameter `s`. -/
noncomputable def net (s : ℕ) : Finset (EuclideanSpace ℂ J) :=
  (latSet (4 * s) (25 * s ^ 2)).image (latPt s)

/-- Chernoff count of lattice points. -/
lemma card_latSet_le (R T : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    ((latSet (J := J) R T).card : ℝ) ≤ Real.exp (lam * T) *
      (2 * ∑ n ∈ Finset.range (R + 1), Real.exp (-(lam * (n : ℝ) ^ 2))) ^ (2 * Fintype.card J) := by
  classical
  set box : Finset ((Bool × ℕ) × (Bool × ℕ)) :=
    ((Finset.univ : Finset Bool) ×ˢ Finset.range (R + 1)) ×ˢ
      ((Finset.univ : Finset Bool) ×ˢ Finset.range (R + 1)) with hbox
  set q : (Bool × ℕ) × (Bool × ℕ) → ℝ := fun p => (p.1.2 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 with hq
  have hcard : ((latSet (J := J) R T).card : ℝ) ≤
      ∑ w ∈ Fintype.piFinset fun _ : J => box, Real.exp (lam * (T - ∑ j, q (w j))) := by
    rw [latSet, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hw
    · rw [Real.one_le_exp_iff]
      refine mul_nonneg hlam (sub_nonneg.mpr ?_)
      have : ((∑ j, ((w j).1.2 ^ 2 + (w j).2.2 ^ 2) : ℕ) : ℝ) ≤ T := by exact_mod_cast hw
      simpa [q] using this
    · exact (Real.exp_pos _).le
  have hfac : ∀ w : J → (Bool × ℕ) × (Bool × ℕ),
      Real.exp (lam * (T - ∑ j, q (w j))) =
        Real.exp (lam * T) * ∏ j, Real.exp (-(lam * q (w j))) := by
    intro w
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  simp only [hfac] at hcard
  rw [← Finset.mul_sum, ← Finset.prod_univ_sum (fun _ : J => box)
    (fun _ p => Real.exp (-(lam * q p)))] at hcard
  rw [Finset.prod_const, Finset.card_univ] at hcard
  set S := ∑ n ∈ Finset.range (R + 1), Real.exp (-(lam * (n : ℝ) ^ 2)) with hS
  have h1 : ∑ a ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (R + 1),
      Real.exp (-(lam * (a.2 : ℝ) ^ 2)) = 2 * S := by
    rw [Finset.sum_product]
    simp [Fintype.sum_bool, hS]
  have hbox_sum : ∑ p ∈ box, Real.exp (-(lam * q p)) = (2 * S) ^ 2 := by
    rw [hbox, Finset.sum_product, sq, ← h1, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Real.exp_add]
    congr 1
    simp only [q]
    ring
  rw [hbox_sum, ← pow_mul] at hcard
  calc ((latSet (J := J) R T).card : ℝ) ≤ Real.exp (lam * T) * (2 * S) ^ (2 * Fintype.card J) := by
        convert hcard using 3
    _ = _ := rfl

lemma gauss_sum_le (R : ℕ) :
    ∑ n ∈ Finset.range (R + 1), Real.exp (-((1 / 100 : ℝ) * (n : ℝ) ^ 2)) ≤ 33 := by
  set r := Real.exp (-(1 / 10 : ℝ)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 10 / 11 := by
    rw [hr, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 / 10 : ℝ)
    linarith
  have hpt : ∀ n : ℕ, Real.exp (-((1 / 100 : ℝ) * (n : ℝ) ^ 2)) ≤ 3 * r ^ n := by
    intro n
    have h1 : Real.exp (-((1 / 100 : ℝ) * (n : ℝ) ^ 2)) ≤ Real.exp (1 / 4 - (1 / 10) * n) := by
      rw [Real.exp_le_exp]
      nlinarith [sq_nonneg ((n : ℝ) / 10 - 1 / 2)]
    have h2 : Real.exp (1 / 4 - (1 / 10) * n) = Real.exp (1 / 4) * r ^ n := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    have h3 : Real.exp (1 / 4 : ℝ) ≤ 3 := by
      have := Real.exp_one_lt_d9
      have h4 : Real.exp (1 / 4 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    rw [h2] at h1
    calc Real.exp (-((1 / 100 : ℝ) * (n : ℝ) ^ 2)) ≤ Real.exp (1 / 4) * r ^ n := h1
      _ ≤ 3 * r ^ n := mul_le_mul_of_nonneg_right h3 (pow_nonneg hr0 n)
  have hgeom : ∑ n ∈ Finset.range (R + 1), r ^ n ≤ 11 := by
    have := geom_sum_mul_neg r (R + 1)
    have hpos : (0 : ℝ) < 1 - r := by linarith
    have hle : (∑ n ∈ Finset.range (R + 1), r ^ n) * (1 - r) ≤ 1 := by
      rw [this]; linarith [pow_nonneg hr0 (R + 1)]
    have : ∑ n ∈ Finset.range (R + 1), r ^ n ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ hpos]; exact hle
    refine this.trans ?_
    rw [div_le_iff₀ hpos]; linarith
  calc ∑ n ∈ Finset.range (R + 1), Real.exp (-((1 / 100 : ℝ) * (n : ℝ) ^ 2))
      ≤ ∑ n ∈ Finset.range (R + 1), 3 * r ^ n := Finset.sum_le_sum fun n _ => hpt n
    _ = 3 * ∑ n ∈ Finset.range (R + 1), r ^ n := by rw [Finset.mul_sum]
    _ ≤ 3 * 11 := by gcongr
    _ = 33 := by norm_num

/-- **The `1/4`-net.** -/
theorem net_spec (hβ : 1 ≤ Fintype.card J) :
    (∀ x ∈ net (J := J) (Nat.sqrt (Fintype.card J) + 1), ‖x‖ ≤ 5 / 4) ∧
    ((net (J := J) (Nat.sqrt (Fintype.card J) + 1)).card : ℝ) ≤ 13068 ^ Fintype.card J ∧
    ∀ v : EuclideanSpace ℂ J, ‖v‖ ≤ 1 →
      ∃ x ∈ net (J := J) (Nat.sqrt (Fintype.card J) + 1), ‖v - x‖ ≤ 1 / 4 := by
  set β := Fintype.card J with hβdef
  set s := Nat.sqrt β + 1 with hsdef
  have hs0 : 0 < s := Nat.succ_pos _
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have hs2 : β ≤ s ^ 2 := (Nat.lt_succ_sqrt' β).le
  have hs4 : s ^ 2 ≤ 4 * β := by
    have h1 : 1 ≤ Nat.sqrt β := Nat.le_sqrt.mpr (by omega)
    have h2 := Nat.sqrt_le' β
    have h3 : s ≤ 2 * Nat.sqrt β := by omega
    calc s ^ 2 ≤ (2 * Nat.sqrt β) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = 4 * Nat.sqrt β ^ 2 := by ring
      _ ≤ 4 * β := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- norms of net points
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    have hT := (Finset.mem_filter.mp hw).2
    have hT' : (∑ j, (((w j).1.2 : ℝ) ^ 2 + ((w j).2.2 : ℝ) ^ 2)) ≤ 25 * (s : ℝ) ^ 2 := by
      exact_mod_cast hT
    have hsq : ‖latPt s w‖ ^ 2 ≤ (5 / 4) ^ 2 := by
      rw [norm_sq_latPt s hs0, div_le_iff₀ (by positivity)]
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hsq
  · -- cardinality
    calc ((net (J := J) s).card : ℝ) ≤ ((latSet (J := J) (4 * s) (25 * s ^ 2)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
      _ ≤ Real.exp ((1 / 100 : ℝ) * ((25 * s ^ 2 : ℕ) : ℝ)) *
          (2 * ∑ n ∈ Finset.range (4 * s + 1), Real.exp (-((1 / 100 : ℝ) * (n : ℝ) ^ 2))) ^
            (2 * β) := card_latSet_le _ _ _ (by norm_num)
      _ ≤ (3 : ℝ) ^ β * (2 * 33) ^ (2 * β) := by
          gcongr
          · calc Real.exp ((1 / 100 : ℝ) * ((25 * s ^ 2 : ℕ) : ℝ)) ≤ Real.exp β := by
                  rw [Real.exp_le_exp]
                  have : ((25 * s ^ 2 : ℕ) : ℝ) ≤ 100 * β := by exact_mod_cast (by omega :
                    25 * s ^ 2 ≤ 100 * β)
                  linarith
              _ = Real.exp 1 ^ β := by rw [← Real.exp_nat_mul, mul_one]
              _ ≤ 3 ^ β := by
                  gcongr
                  have := Real.exp_one_lt_d9
                  linarith
          · exact gauss_sum_le _
      _ = 13068 ^ β := by
          rw [pow_mul, ← mul_pow]; norm_num
  · -- covering
    intro v hv
    set a : J → ℤ := fun j => round (4 * s * (v j).re) with ha
    set b : J → ℤ := fun j => round (4 * s * (v j).im) with hb
    set w : J → (Bool × ℕ) × (Bool × ℕ) := fun j =>
      ((decide (0 ≤ a j), (a j).natAbs), (decide (0 ≤ b j), (b j).natAbs)) with hw
    have hpt : ∀ j, (latPt s w) j = ((a j : ℂ) + (b j : ℂ) * Complex.I) / (4 * (s : ℂ)) := by
      intro j
      simp only [latPt, hw, zOf_rep]
    have hcoord : ∀ j, ‖v j - (latPt s w) j‖ ^ 2 ≤ 1 / (32 * (s : ℝ) ^ 2) := by
      intro j
      rw [hpt]
      have e : v j - ((a j : ℂ) + (b j : ℂ) * Complex.I) / (4 * (s : ℂ)) =
          (((4 * s * (v j).re - a j : ℝ) : ℂ) + ((4 * s * (v j).im - b j : ℝ) : ℂ) * Complex.I) /
            (4 * (s : ℂ)) := by
        have hs' : (4 * (s : ℂ)) ≠ 0 := by
          have : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
          exact mul_ne_zero (by norm_num) this
        rw [eq_div_iff hs', sub_mul, div_mul_cancel₀ _ hs']
        conv_lhs => rw [← Complex.re_add_im (v j)]
        push_cast
        ring
      rw [e, norm_div, div_pow]
      have h1 : ‖((4 * s * (v j).re - a j : ℝ) : ℂ) + ((4 * s * (v j).im - b j : ℝ) : ℂ) *
          Complex.I‖ ^ 2 = (4 * s * (v j).re - a j) ^ 2 + (4 * s * (v j).im - b j) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      have h2 : ‖4 * (s : ℂ)‖ ^ 2 = 16 * (s : ℝ) ^ 2 := by rw [norm_mul]; simp; ring
      rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
      have hra := abs_sub_round (4 * s * (v j).re)
      have hrb := abs_sub_round (4 * s * (v j).im)
      have ha2 : (4 * s * (v j).re - a j) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hra; nlinarith
      have hb2 : (4 * s * (v j).im - b j) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hrb; nlinarith
      nlinarith
    have hdist2 : ‖v - latPt s w‖ ^ 2 ≤ 1 / 32 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j, ‖(v - latPt s w) j‖ ^ 2 ≤ ∑ _j : J, 1 / (32 * (s : ℝ) ^ 2) :=
            Finset.sum_le_sum fun j _ => by
              rw [PiLp.sub_apply]; exact hcoord j
        _ = β / (32 * (s : ℝ) ^ 2) := by simp [hβdef]; ring
        _ ≤ 1 / 32 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (β : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hs2
            linarith
    have hdist : ‖v - latPt s w‖ ≤ 1 / 4 := by
      have : ‖v - latPt s w‖ ^ 2 ≤ (1 / 4) ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 this
    refine ⟨latPt s w, Finset.mem_image.mpr ⟨w, ?_, rfl⟩, hdist⟩
    rw [latSet, Finset.mem_filter]
    have hcoordle : ∀ j, ‖v j‖ ≤ 1 := fun j => (PiLp.norm_apply_le v j).trans hv
    have hnat : ∀ x : ℝ, |x| ≤ 1 → (round (4 * s * x)).natAbs ≤ 4 * s := by
      intro x hx
      have h1 := abs_sub_round (4 * s * x)
      have h2 : |(round (4 * s * x) : ℝ)| ≤ 4 * s + 1 / 2 := by
        have : |4 * (s : ℝ) * x| ≤ 4 * s := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * s)]
          nlinarith [abs_nonneg x]
        calc |(round (4 * s * x) : ℝ)| = |4 * s * x - (4 * s * x - round (4 * s * x))| := by
              ring_nf
          _ ≤ |4 * s * x| + |4 * s * x - round (4 * s * x)| := abs_sub _ _
          _ ≤ 4 * s + 1 / 2 := by linarith
      have h3 : |round (4 * s * x)| ≤ 4 * (s : ℤ) := by
        have : (|round (4 * s * x)| : ℝ) < 4 * s + 1 := by push_cast; linarith
        exact_mod_cast Int.lt_add_one_iff.mp (by exact_mod_cast this)
      have h4 : ((round (4 * s * x)).natAbs : ℤ) = |round (4 * s * x)| := Int.natCast_natAbs _
      omega
    refine ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
    · simp only [hw, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · exact Nat.lt_succ_of_le (hnat (v j).re ((Complex.abs_re_le_norm _).trans (hcoordle j)))
      · exact Nat.lt_succ_of_le (hnat (v j).im ((Complex.abs_im_le_norm _).trans (hcoordle j)))
    · have hnorm : ‖latPt s w‖ ≤ 5 / 4 := by
        calc ‖latPt s w‖ = ‖v - (v - latPt s w)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖v‖ + ‖v - latPt s w‖ := norm_sub_le _ _
          _ ≤ 1 + 1 / 4 := add_le_add hv hdist
          _ = 5 / 4 := by norm_num
      have hsq := norm_sq_latPt s hs0 w
      have : (∑ j, (((w j).1.2 : ℝ) ^ 2 + ((w j).2.2 : ℝ) ^ 2)) ≤ 25 * (s : ℝ) ^ 2 := by
        have h5 : ‖latPt s w‖ ^ 2 ≤ (5 / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        rw [hsq, div_le_iff₀ (by positivity)] at h5
        nlinarith
      exact_mod_cast this

end Lattice

/-! ### Operator norms from the net -/

section OpNorm

variable {J : Type} [Fintype J] [DecidableEq J]

/-- **Operator norm from a `1/4`-net**: `‖Y‖ ≤ 3 max_{x,y} |⟨x, Y y⟩|`. -/
theorem opNorm_le_net {N : Finset (EuclideanSpace ℂ J)} (hN1 : ∀ x ∈ N, ‖x‖ ≤ 5 / 4)
    (hN2 : ∀ v : EuclideanSpace ℂ J, ‖v‖ ≤ 1 → ∃ x ∈ N, ‖v - x‖ ≤ 1 / 4)
    (Y : Matrix J J ℂ) {M : ℝ}
    (hM : ∀ x ∈ N, ∀ y ∈ N, ‖⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) Y y⟫_ℂ‖ ≤ M) :
    ‖Y‖ ≤ 3 * M := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℂ) Y with hT
  have hTY : ‖T‖ = ‖Y‖ := Matrix.l2_opNorm_toEuclideanCLM Y
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx, -⟩ := hN2 0 (by simp)
    exact (norm_nonneg _).trans (hM x hx x hx)
  have hkey : ∀ v : EuclideanSpace ℂ J, ‖v‖ = 1 → ‖T v‖ ≤ M + 9 / 16 * ‖T‖ := by
    intro v hv
    by_cases hTv : T v = 0
    · rw [hTv, norm_zero]; positivity
    have hTvpos : 0 < ‖T v‖ := norm_pos_iff.mpr hTv
    set u : EuclideanSpace ℂ J := ((‖T v‖⁻¹ : ℝ) : ℂ) • T v with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hTvpos.ne']
    have hinner : ⟪u, T v⟫_ℂ = (‖T v‖ : ℂ) := by
      rw [hu, inner_smul_left, inner_self_eq_norm_sq_to_K]
      simp only [Complex.conj_ofReal]
      have hne : ((‖T v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hTvpos.ne'
      push_cast
      rw [sq, ← mul_assoc]
      simp [hne]
    obtain ⟨x, hx, hux⟩ := hN2 u hu1.le
    obtain ⟨y, hy, hvy⟩ := hN2 v hv.le
    have hdec : ⟪u, T v⟫_ℂ = ⟪x, T y⟫_ℂ + ⟪u - x, T v⟫_ℂ + ⟪x, T (v - y)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    have h1 : ‖⟪u - x, T v⟫_ℂ‖ ≤ 1 / 4 * ‖T‖ := by
      calc ‖⟪u - x, T v⟫_ℂ‖ ≤ ‖u - x‖ * ‖T v‖ := norm_inner_le_norm _ _
        _ ≤ 1 / 4 * (‖T‖ * ‖v‖) := mul_le_mul hux (T.le_opNorm v) (norm_nonneg _) (by norm_num)
        _ = 1 / 4 * ‖T‖ := by rw [hv, mul_one]
    have h2 : ‖⟪x, T (v - y)⟫_ℂ‖ ≤ 5 / 16 * ‖T‖ := by
      calc ‖⟪x, T (v - y)⟫_ℂ‖ ≤ ‖x‖ * ‖T (v - y)‖ := norm_inner_le_norm _ _
        _ ≤ 5 / 4 * (‖T‖ * (1 / 4)) := mul_le_mul (hN1 x hx)
            ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hvy (norm_nonneg _)))
            (norm_nonneg _) (by norm_num)
        _ = 5 / 16 * ‖T‖ := by ring
    have h3 := hM x hx y hy
    calc ‖T v‖ = ‖⟪u, T v⟫_ℂ‖ := by rw [hinner]; simp
      _ ≤ ‖⟪x, T y⟫_ℂ‖ + ‖⟪u - x, T v⟫_ℂ‖ + ‖⟪x, T (v - y)⟫_ℂ‖ := by
          rw [hdec]; exact norm_add₃_le
      _ ≤ M + 1 / 4 * ‖T‖ + 5 / 16 * ‖T‖ := by linarith
      _ = M + 9 / 16 * ‖T‖ := by ring
  have hbound : ‖T‖ ≤ M + 9 / 16 * ‖T‖ := by
    refine T.opNorm_le_bound (by positivity) fun v => ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    set v' : EuclideanSpace ℂ J := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hv' : ‖v'‖ = 1 := by
      simp only [v', norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hvpos.ne']
    have := hkey v' hv'
    have e : T v = ((‖v‖ : ℝ) : ℂ) • T v' := by
      simp only [v', map_smul, smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hvpos.ne', Complex.ofReal_one, one_smul]
    rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right this hvpos.le
  rw [← hTY]
  linarith [norm_nonneg T]

end OpNorm

end Graded.Net
