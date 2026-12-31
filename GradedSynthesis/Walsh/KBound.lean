import GradedSynthesis.Walsh.Contract
import GradedSynthesis.Walsh.Word

/-!
# The contraction of `K = Π H^{⊗2t} Π` on the orthogonal complement of the pairing span

With `m = 2t` copies, `K = Π H^{⊗2t} Π` (`Walsh.evenProj`, `Walsh.walshH`, `tensPow`) is real,
and `K_{ij} = [i even] [j even] z^{-t} (-1)^{i·j}` (`K_apply`).

* `compat_evenOcc`: tuples constant on the pairs of a pairing have even multiplicities.
* `real_contraction`: for a real vector `c` with `Σ_{j ∈ E_π} c_j = 0` for every pairing `π`,
  `‖K c‖ ≤ 2η ‖c‖`.
* `contraction_K`: **the same for complex vectors**, `‖K v‖² ≤ (2η)² ‖v‖²` whenever `v` is
  orthogonal to every pairing indicator, with `η = ∏_{a<t} (1 + 2a/√z) - 1`.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

universe u

/-- **Tuples constant on the pairs of a pairing have even multiplicities.** -/
lemma compat_evenOcc {α : Type u} [Fintype α] [DecidableEq α] {V : Type*} [DecidableEq V]
    (π : Pairing α) {x : α → V} (hx : Compat π.1 x) : EvenOcc x := by
  intro y
  have h : ∑ i ∈ Finset.univ.filter (fun i => x i = y), (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun i _ => π.1 i) (fun i _ => by decide)
      (fun i _ _ => (π.2 i).2) (fun i hi => ?_) (fun i _ => (π.2 i).1)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hx i, hi]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact even_iff_two_dvd.2 ((CharP.cast_eq_zero_iff (ZMod 2) 2 _).1 h)

instance decEvenOcc {α : Type u} [Fintype α] [DecidableEq α] {V : Type*} [Fintype V]
    [DecidableEq V] (x : α → V) : Decidable (EvenOcc x) := by
  unfold EvenOcc; infer_instance

lemma sgn_eq_rsgn (a : ZMod 2) : sgn a = (rsgn a : ℂ) := by
  unfold sgn rsgn; split_ifs <;> simp

section K

variable {q t : ℕ}

/-- The pairing positions of `2t` copies are `Fin (2t)`. -/
lemma card_fin_two_mul (t : ℕ) : Fintype.card (Fin (2 * t)) = 2 * t := Fintype.card_fin _

/-- The entries of `H^{⊗2t}`: `z^{-t} (-1)^{i·j}`. -/
lemma tensPow_walshH_apply (i j : Fin (2 * t) → Bits (Fin q)) :
    tensPow (2 * t) (walshH q) i j = (((((2 : ℝ) ^ q) ^ t)⁻¹ * rsgn (ipT i j) : ℝ) : ℂ) := by
  simp only [tensPow, Matrix.of_apply, walshH, walshW, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← sgn_sum, sgn_eq_rsgn]
  have h2 : (0 : ℝ) ≤ 2 ^ q := by positivity
  have hpow : ((((Real.sqrt (2 ^ q))⁻¹ : ℝ) : ℂ) ^ (2 * t)) = ((((2 : ℝ) ^ q) ^ t)⁻¹ : ℝ) := by
    rw [← Complex.ofReal_pow, pow_mul, inv_pow, Real.sq_sqrt h2, inv_pow]
  rw [hpow, ipT]
  push_cast
  rfl

/-- `K = Π H^{⊗2t} Π`. -/
noncomputable def Kmat (q t : ℕ) :
    Matrix (Fin (2 * t) → Bits (Fin q)) (Fin (2 * t) → Bits (Fin q)) ℂ :=
  evenProj q (2 * t) * tensPow (2 * t) (walshH q) * evenProj q (2 * t)

/-- The real entries of `K`. -/
noncomputable def Kr (q t : ℕ) (i j : Fin (2 * t) → Bits (Fin q)) : ℝ :=
  (if EvenOcc i then 1 else 0) * ((((2 : ℝ) ^ q) ^ t)⁻¹ * rsgn (ipT i j)) *
    (if EvenOcc j then 1 else 0)

lemma K_apply (i j : Fin (2 * t) → Bits (Fin q)) : Kmat q t i j = (Kr q t i j : ℂ) := by
  classical
  simp only [Kmat, evenProj, Matrix.diagonal_mul, Matrix.mul_diagonal, tensPow_walshH_apply, Kr]
  have e1 : (EvenMult i) = EvenOcc i := rfl
  have e2 : (EvenMult j) = EvenOcc j := rfl
  simp only [e1, e2]
  split_ifs <;> push_cast <;> ring

/-- **The real contraction.** For a real vector `c` with `Σ_{j ∈ E_π} c_j = 0` for every pairing
`π`, `‖K c‖² ≤ (2η)² ‖c‖²`. -/
theorem real_contraction (c : (Fin (2 * t) → Bits (Fin q)) → ℝ)
    (horth : ∀ π : Pairing (Fin (2 * t)), ∑ j ∈ Eset π.1, c j = 0) :
    ∑ i, (∑ j, Kr q t i j * c j) ^ 2 ≤ (2 * (prodW (2 ^ q) t - 1)) ^ 2 * ∑ i, c i ^ 2 := by
  classical
  set Z : ℝ := ((2 : ℝ) ^ q) ^ t with hZdef
  set η : ℝ := prodW (2 ^ q) t - 1 with hηdef
  set c' : (Fin (2 * t) → Bits (Fin q)) → ℝ := fun j => if EvenOcc j then c j else 0 with hc'
  set y : (Fin (2 * t) → Bits (Fin q)) → ℝ := fun i => ∑ j, Kr q t i j * c j with hydef
  have hc'x : ∀ j, ¬EvenOcc j → c' j = 0 := fun j h => by simp [hc', h]
  have hyx : ∀ i, ¬EvenOcc i → y i = 0 := fun i h => by simp [hydef, Kr, h]
  have horth' : ∀ π : Pairing (Fin (2 * t)), ∑ j ∈ Eset π.1, c' j = 0 := fun π => by
    rw [← horth π]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [hc', compat_evenOcc π (mem_Eset.1 hj)]
  have hy_eq : ∀ i, y i = (if EvenOcc i then 1 else 0) * (Z⁻¹ * ∑ j, rsgn (ipT i j) * c' j) := by
    intro i
    simp only [hydef, Kr, hc', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hη0 : 0 ≤ η := by
    rw [hηdef, prodW, sub_nonneg]
    exact Finset.one_le_prod fun a _ => by
      have : 0 ≤ 2 * (a : ℝ) / Real.sqrt (2 ^ q) := by positivity
      linarith
  -- `‖y‖² = z^{-t} Σ y_i (-1)^{i·j} c'_j`
  have hyy : ∑ i, y i ^ 2 = Z⁻¹ * ∑ i, ∑ j, y i * rsgn (ipT i j) * c' j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : EvenOcc i
    · have e : y i = Z⁻¹ * ∑ j, rsgn (ipT i j) * c' j := by rw [hy_eq i, if_pos hi, one_mul]
      calc y i ^ 2 = y i * (Z⁻¹ * ∑ j, rsgn (ipT i j) * c' j) := by rw [sq]; congr 1
        _ = Z⁻¹ * ∑ j, y i * rsgn (ipT i j) * c' j := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
    · rw [hyx i hi]
      simp
  have hb := bilinear_bound (card_fin_two_mul t) c' y hc'x hyx horth'
  rw [← hZdef, ← hηdef, ← hyy] at hb
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _), ← nrm_sq] at hb
  have hc'le : nrm c' ≤ nrm c := by
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum fun j _ => by
      simp only [hc']
      split_ifs <;> simp [sq_nonneg]
  have hny : nrm y ≤ 2 * η * nrm c := by
    rcases (nrm_nonneg y).lt_or_eq with hpos | hzero
    · have h1 : nrm y * nrm y ≤ (2 * η * nrm c') * nrm y := by nlinarith
      have h2 : nrm y ≤ 2 * η * nrm c' := le_of_mul_le_mul_right h1 hpos
      exact h2.trans (mul_le_mul_of_nonneg_left hc'le (mul_nonneg (by norm_num) hη0))
    · rw [← hzero]; exact mul_nonneg (mul_nonneg (by norm_num) hη0) (nrm_nonneg c)
  have hfin : nrm y ^ 2 ≤ (2 * η) ^ 2 * nrm c ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (nrm_nonneg y) hny 2
  rw [nrm_sq, nrm_sq] at hfin
  exact hfin

/-- **The contraction of `K` on the orthogonal complement of the pairing span.** For a complex
vector `v` orthogonal to every pairing indicator `1_{E_π}`,
`‖K v‖² ≤ (2η)² ‖v‖²` with `η = ∏_{a<t} (1 + 2a/√z) - 1`. -/
theorem contraction_K (v : (Fin (2 * t) → Bits (Fin q)) → ℂ)
    (horth : ∀ π : Pairing (Fin (2 * t)), ∑ j ∈ Eset π.1, v j = 0) :
    ∑ i, Complex.normSq ((Kmat q t *ᵥ v) i) ≤
      (2 * (prodW (2 ^ q) t - 1)) ^ 2 * ∑ i, Complex.normSq (v i) := by
  have hre := real_contraction (q := q) (t := t) (fun j => (v j).re) (fun π => by
    have := congrArg Complex.re (horth π)
    simpa [Complex.re_sum] using this)
  have him := real_contraction (q := q) (t := t) (fun j => (v j).im) (fun π => by
    have := congrArg Complex.im (horth π)
    simpa [Complex.im_sum] using this)
  have hKv : ∀ i, (Kmat q t *ᵥ v) i =
      ((∑ j, Kr q t i j * (v j).re : ℝ) : ℂ) + ((∑ j, Kr q t i j * (v j).im : ℝ) : ℂ) * Complex.I := by
    intro i
    simp only [Matrix.mulVec, dotProduct, K_apply]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (v j)]
    ring
  have hns : ∀ i, Complex.normSq ((Kmat q t *ᵥ v) i) =
      (∑ j, Kr q t i j * (v j).re) ^ 2 + (∑ j, Kr q t i j * (v j).im) ^ 2 := by
    intro i
    rw [hKv i, Complex.normSq_add_mul_I]
  have hnv : ∀ j, Complex.normSq (v j) = (v j).re ^ 2 + (v j).im ^ 2 := by
    intro j; rw [Complex.normSq_apply]; ring
  simp only [hns, hnv, Finset.sum_add_distrib, mul_add]
  exact add_le_add hre him

end K

end Walsh

end Graded
