import GradedSynthesis.Semantics.Channel
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Nat.Log

/-!
# Real symmetric lift, exact PSD characteristic-polynomial criterion, and integer Faddeev–LeVerrier

Section 8 mathematical foundations for exact PSD and operator-norm certification over `ℤ`:
* `realLift`: real symmetric `2m × 2m` lift `[[Re H, -Im H], [Im H, Re H]]` of a Hermitian
  complex matrix `H`, proved to preserve `IsHermitian` and `PosSemidef`.
* `posSemidef_iff_charpoly_neg_coeff_nonneg`: a real symmetric matrix `S` is PSD iff all
  coefficients of `Matrix.charpoly (-S)` are nonnegative (note the sign `-S` so `det(xI + S)`).
* `flState`, `flMat`, `flCoeffs`: exact integer Faddeev–LeVerrier algorithm over `ℤ`, proved via
  `charpoly_derivative_eq_trace_adjugate` and `Matrix.mul_adjugate` to satisfy exact divisibility
  `k ∣ -Matrix.trace (flMat A k)`, `flCoeffs A k = A.charpoly.coeff (n - k)`, and the entry /
  bit-width bound `|flMat A k i j|, |flCoeffs A k| ≤ (n + 1)^(2k) (B + 1)^k`.
* Operator-norm bridge `l2_opNorm_sq_le_iff_posSemidef` (`‖Y‖^2 ≤ a ↔ (a•1 - Yᴴ*Y).PosSemidef`)
  and exact integer dyadic criterion `dyadic_norm_sq_le_iff_flCoeffs_nonneg`.
-/

open Matrix Polynomial
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

set_option linter.unusedSectionVars false

namespace Graded

namespace CompilerMath

/-! ### Real symmetric `2m × 2m` lift of a Hermitian complex matrix -/

/-- The real `2m × 2m` block matrix `[[Re H, -Im H], [Im H, Re H]]`. -/
def realLift {ι : Type*} (H : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (H.map Complex.re) (-(H.map Complex.im)) (H.map Complex.im) (H.map Complex.re)

lemma realLift_isHermitian {ι : Type*} {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (realLift H).IsHermitian := by
  ext a b
  have hij : ∀ i j : ι, star (H j i) = H i j := fun i j => congrFun (congrFun hH i) j
  rcases a with i | i <;> rcases b with j | j
  · simp only [realLift, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁, Matrix.map_apply,
      star_trivial]
    have := congrArg Complex.re (hij i j)
    simpa [Complex.star_def] using this
  · simp only [realLift, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.map_apply, star_trivial]
    have := congrArg Complex.im (hij i j)
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  · simp only [realLift, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.map_apply, star_trivial]
    have := congrArg Complex.im (hij i j)
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  · simp only [realLift, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₂, Matrix.map_apply,
      star_trivial]
    have := congrArg Complex.re (hij i j)
    simpa [Complex.star_def] using this

/-- The quadratic form of `realLift H` on `[u, v]` equals the real part of `zᴴ H z` for
`z = u + i v`. -/
lemma realLift_quad_eq {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (u v : ι → ℝ) :
    Sum.elim u v ⬝ᵥ (realLift H *ᵥ Sum.elim u v) =
      (star (fun i => (⟨u i, v i⟩ : ℂ)) ⬝ᵥ (H *ᵥ fun i => (⟨u i, v i⟩ : ℂ))).re := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    realLift, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.map_apply, Complex.re_sum,
    Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, mul_add, Finset.mul_sum]
  rw [← Finset.sum_add_distrib (s := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib (s := Finset.univ), ← Finset.sum_add_distrib (s := Finset.univ),
    ← Finset.sum_add_distrib (s := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- For a Hermitian complex matrix `H`, `(star z ⬝ᵥ (H *ᵥ z)).im = 0`. -/
lemma herm_quad_im_zero {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (z : ι → ℂ) : (star z ⬝ᵥ (H *ᵥ z)).im = 0 := by
  have hconj : star (star z ⬝ᵥ (H *ᵥ z)) = star z ⬝ᵥ (H *ᵥ z) := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (H j i) = H i j := congrFun (congrFun hH i) j
    rw [hij]; ring
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- **A Hermitian complex matrix is PSD iff its real symmetric `2m × 2m` lift is PSD.** -/
theorem realLift_posSemidef_iff {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H.PosSemidef ↔ (realLift H).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    refine ⟨realLift_isHermitian hH, fun w => ?_⟩
    have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
      funext a; rcases a with i | i <;> rfl
    rw [hw, star_trivial, realLift_quad_eq]
    exact (Complex.le_def.1 (hpos fun i => ⟨w (.inl i), w (.inr i)⟩)).1
  · rintro ⟨_, hpos⟩
    refine ⟨hH, fun z => ?_⟩
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · have hz : z = fun i => (⟨(z i).re, (z i).im⟩ : ℂ) := by
        funext i; exact (Complex.eta (z i)).symm
      have hq := hpos (Sum.elim (fun i => (z i).re) (fun i => (z i).im))
      rw [star_trivial, realLift_quad_eq, ← hz] at hq
      simpa using hq
    · simpa using (herm_quad_im_zero hH z).symm

/-! ### Exact PSD characteristic-polynomial criterion -/

lemma coeff_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, ∀ k, 0 ≤ (f i).coeff k) :
    ∀ k, 0 ≤ (∏ i ∈ s, f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | insert a s ha ih =>
    intro k
    rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    refine Finset.sum_nonneg fun p _ => mul_nonneg (hf a (Finset.mem_insert_self a s) p.1)
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) p.2)

/-- **Exact PSD polynomial criterion**: a real symmetric matrix `S` is PSD iff every coefficient
of `Matrix.charpoly (-S)` is nonnegative. -/
theorem posSemidef_iff_charpoly_neg_coeff_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    S.PosSemidef ↔ ∀ k ≤ Fintype.card ι, 0 ≤ (Matrix.charpoly (-S)).coeff k := by
  have hneg_char : Matrix.charpoly (-S) = ∏ i : ι, (X + C (hS.eigenvalues i)) := by
    have hspec := hS.spectral_theorem
    have hns : -S = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hS.eigenvectorUnitary
        (Matrix.diagonal (fun i => -hS.eigenvalues i)) := by
      conv_lhs => rw [hspec]
      rw [← map_neg]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij]
    conv_lhs => rw [hns, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp only [Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.charpoly_diagonal, map_neg,
      sub_neg_eq_add]
  rw [hS.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro hev k _
    rw [hneg_char]
    apply coeff_prod_nonneg
    intro i _ j
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    have hi : 0 ≤ hS.eigenvalues i := hev i
    split_ifs <;> linarith
  · intro hcoeff i
    by_contra hlt
    push Not at hlt
    simp only [Pi.zero_apply] at hlt
    set r : ℝ := -hS.eigenvalues i
    have hr : 0 < r := by linarith
    have heval0 : (Matrix.charpoly (-S)).eval r = 0 := by
      rw [hneg_char, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [r])
    have hmon : (Matrix.charpoly (-S)).Monic := Matrix.charpoly_monic (-S)
    have hdeg : (Matrix.charpoly (-S)).natDegree = Fintype.card ι :=
      Matrix.charpoly_natDegree_eq_dim (-S)
    have heval_pos : 0 < (Matrix.charpoly (-S)).eval r := by
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (Fintype.card ι),
          (Matrix.charpoly (-S)).coeff k * r ^ k :=
        Finset.sum_nonneg fun k hk => mul_nonneg (hcoeff k (le_of_lt (Finset.mem_range.1 hk)))
          (pow_nonneg hr.le k)
      have hlead : (Matrix.charpoly (-S)).coeff (Fintype.card ι) = 1 := by
        rw [← hdeg]; exact hmon.leadingCoeff
      rw [hlead, one_mul]
      have hrpow : 0 < r ^ Fintype.card ι := pow_pos hr _
      linarith
    linarith

/-! ### Derivative of `charpoly` and adjugate recurrence over any commutative ring -/

section CharpolyAdjugate

variable {R : Type*} [CommRing R]

lemma charmatrix_entry_derivative {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    (A.charmatrix a b).derivative = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- **`(A.charpoly).derivative = trace (adjugate A.charmatrix)`** over any commutative ring. -/
theorem charpoly_derivative_eq_trace_adjugate {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.charpoly.derivative = Matrix.trace (Matrix.adjugate A.charmatrix) := by
  rw [Matrix.charpoly, Matrix.det_apply', map_sum]
  simp_rw [Polynomial.derivative_mul, Polynomial.derivative_intCast, zero_mul, zero_add,
    Polynomial.derivative_prod_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.adjugate_apply, Matrix.det_apply']
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [charmatrix_entry_derivative]
  by_cases hσ : σ i = i
  · rw [if_pos hσ, mul_one]
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : (A.charmatrix.updateRow i (Pi.single i 1)) (σ i) i = 1 := by
      rw [hσ, Matrix.updateRow_self, Pi.single_eq_same]
    rw [hi, one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have hσj : σ j ≠ i := fun h => hji (σ.injective (h.trans hσ.symm))
    rw [Matrix.updateRow_ne hσj]
  · rw [if_neg hσ, mul_zero]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ i))
    have hs : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
    have hne : σ⁻¹ i ≠ i := fun h => hσ (by rwa [h] at hs)
    rw [hs, Matrix.updateRow_self, Pi.single_eq_of_ne hne]

/-- The matrix coefficient of `X^d` in `adjugate A.charmatrix`. -/
noncomputable def adjCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (d : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (Matrix.adjugate A.charmatrix i j).coeff d

lemma charmatrix_entry_degree_le_one {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    (A.charmatrix a b).degree ≤ 1 := by
  by_cases h : a = b
  · subst h
    rw [Matrix.charmatrix_apply_eq]
    exact le_trans (Polynomial.degree_sub_le _ _)
      (max_le Polynomial.degree_X_le (le_trans Polynomial.degree_C_le zero_le_one))
  · rw [Matrix.charmatrix_apply_ne _ _ _ h]
    exact le_trans (by rw [Polynomial.degree_neg]; exact Polynomial.degree_C_le) zero_le_one

lemma adjugate_charmatrix_degree_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Matrix.adjugate A.charmatrix i j).degree < (n : WithBot ℕ) := by
  have hle : (Matrix.adjugate A.charmatrix i j).degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
    rw [Matrix.adjugate_apply, Matrix.det_apply']
    refine le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le fun σ _ => ?_)
    have h1 : ((Equiv.Perm.sign σ : ℤ) : R[X]).degree ≤ 0 := by
      simpa [Polynomial.C_eq_intCast] using
        (Polynomial.degree_C_le (a := ((Equiv.Perm.sign σ : ℤ) : R)))
    have hprod : (∏ k : Fin n, (A.charmatrix.updateRow j (Pi.single i 1)) (σ k) k).degree ≤
        ((n - 1 : ℕ) : WithBot ℕ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ⁻¹ j))]
      have hj0 : ((A.charmatrix.updateRow j (Pi.single i 1)) (σ (σ⁻¹ j)) (σ⁻¹ j)).degree ≤ 0 := by
        have hs : σ (σ⁻¹ j) = j := σ.apply_symm_apply j
        rw [hs, Matrix.updateRow_self]
        by_cases h : σ⁻¹ j = i
        · subst h; rw [Pi.single_eq_same]; exact Polynomial.degree_one_le
        · rw [Pi.single_eq_of_ne h]; simp
      have hrest : (∏ k ∈ Finset.univ.erase (σ⁻¹ j),
          (A.charmatrix.updateRow j (Pi.single i 1)) (σ k) k).degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
        refine le_trans (Polynomial.degree_prod_le _ _) ?_
        calc ∑ k ∈ Finset.univ.erase (σ⁻¹ j),
              ((A.charmatrix.updateRow j (Pi.single i 1)) (σ k) k).degree
            ≤ ∑ _k ∈ Finset.univ.erase (σ⁻¹ j), (1 : WithBot ℕ) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hne : σ k ≠ j := fun h => by
                have hsk : σ⁻¹ (σ k) = k := σ.symm_apply_apply k
                exact (Finset.mem_erase.1 hk).1 (by rw [← hsk, h])
              rw [Matrix.updateRow_ne hne]
              exact charmatrix_entry_degree_le_one A (σ k) k
          _ = (((Finset.univ.erase (σ⁻¹ j)).card : ℕ) : WithBot ℕ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ((n - 1 : ℕ) : WithBot ℕ) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have h2 := le_trans (Polynomial.degree_mul_le _ _) (add_le_add hj0 hrest)
      simpa using h2
    have h3 := le_trans (Polynomial.degree_mul_le _ _) (add_le_add h1 hprod)
    simpa using h3
  have hn : 0 < n := Fin.pos i
  exact lt_of_le_of_lt hle (by exact_mod_cast (show n - 1 < n by omega))

lemma adjCoeff_eq_zero_of_ge {n : ℕ} (A : Matrix (Fin n) (Fin n) R) {d : ℕ} (hd : n ≤ d) :
    adjCoeff A d = 0 := by
  ext i j
  simp only [adjCoeff, Matrix.of_apply, Matrix.zero_apply]
  apply Polynomial.coeff_eq_zero_of_degree_lt
  exact lt_of_lt_of_le (adjugate_charmatrix_degree_lt A i j) (by exact_mod_cast hd)

lemma adjCoeff_recurrence_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    -(A * adjCoeff A 0) = A.charpoly.coeff 0 • (1 : Matrix (Fin n) (Fin n) R) := by
  have hmul := Matrix.mul_adjugate A.charmatrix
  rw [← Matrix.charpoly] at hmul
  ext i j
  have hij := congrArg (fun p : R[X] => p.coeff 0) (congrFun (congrFun hmul i) j)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Polynomial.finset_sum_coeff, Matrix.charmatrix_apply, Matrix.diagonal_apply, sub_mul,
    Polynomial.coeff_sub] at hij
  have h1 : ∀ k : Fin n, ((if i = k then (X : R[X]) else 0) * Matrix.adjugate A.charmatrix k j).coeff 0 = 0 := by
    intro k; split_ifs <;> simp
  simp only [h1, zero_sub, Polynomial.coeff_C_mul, Finset.sum_neg_distrib] at hij
  simp only [Matrix.neg_apply, Matrix.mul_apply, adjCoeff, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [hij]
  by_cases h : i = j <;> simp [h]

lemma adjCoeff_recurrence_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (d : ℕ) :
    adjCoeff A d - A * adjCoeff A (d + 1) =
      A.charpoly.coeff (d + 1) • (1 : Matrix (Fin n) (Fin n) R) := by
  have hmul := Matrix.mul_adjugate A.charmatrix
  rw [← Matrix.charpoly] at hmul
  ext i j
  have hij := congrArg (fun p : R[X] => p.coeff (d + 1)) (congrFun (congrFun hmul i) j)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Polynomial.finset_sum_coeff, Matrix.charmatrix_apply, Matrix.diagonal_apply, sub_mul,
    Polynomial.coeff_sub, Finset.sum_sub_distrib, Polynomial.coeff_C_mul] at hij
  have h1 : ∑ k : Fin n,
      ((if i = k then (X : R[X]) else 0) * Matrix.adjugate A.charmatrix k j).coeff (d + 1) =
      (Matrix.adjugate A.charmatrix i j).coeff d := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · simp
  rw [h1] at hij
  simp only [Matrix.sub_apply, Matrix.mul_apply, adjCoeff, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [hij]
  by_cases h : i = j <;> simp [h]

lemma trace_adjCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (d : ℕ) :
    Matrix.trace (adjCoeff A d) = ((d + 1 : ℕ) : R) * A.charpoly.coeff (d + 1) := by
  have h := congrArg (fun p : R[X] => p.coeff d) (charpoly_derivative_eq_trace_adjugate A)
  rw [Polynomial.coeff_derivative, Matrix.trace, Polynomial.finset_sum_coeff] at h
  simpa [Matrix.trace, Matrix.diag, adjCoeff, mul_comm] using h.symm

end CharpolyAdjugate

/-! ### Exact integer Faddeev–LeVerrier algorithm -/

/-- Exact integer Faddeev–LeVerrier state `(M_k, c_k)`:
* `k = 0`: `(0, 1)` (so `M_0 + c_0 • 1 = 1`),
* `k + 1`: `M_{k+1} = A * (M_k + c_k • 1)`, `c_{k+1} = (-tr M_{k+1}) / (k + 1)`. -/
def flState {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ → Matrix (Fin n) (Fin n) ℤ × ℤ
  | 0 => (0, 1)
  | k + 1 =>
    let prev := flState A k
    let M := A * (prev.1 + prev.2 • (1 : Matrix (Fin n) (Fin n) ℤ))
    (M, (-Matrix.trace M) / ((k + 1 : ℕ) : ℤ))

/-- The `k`-th Faddeev–LeVerrier matrix `M_k` (`M_1 = A`, `M_{k+1} = A * (M_k + c_k • 1)`). -/
def flMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  (flState A k).1

/-- The Faddeev–LeVerrier characteristic polynomial coefficients `c_k = (charpoly A).coeff (n - k)`. -/
def flCoeffs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : Fin (n + 1)) : ℤ :=
  (flState A k.1).2

lemma flMat_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : flMat A 1 = A := by
  simp [flMat, flState]

lemma flMat_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    flMat A (k + 1) = A * (flMat A k + (flState A k).2 • (1 : Matrix (Fin n) (Fin n) ℤ)) := rfl

private theorem flState_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    ∀ k ≤ n,
      (flState A k).2 = A.charpoly.coeff (n - k) ∧
      (∀ hk : k < n, flMat A k + (flState A k).2 • (1 : Matrix (Fin n) (Fin n) ℤ) =
        adjCoeff A (n - 1 - k)) ∧
      (∀ hk : 1 ≤ k, (k : ℤ) * A.charpoly.coeff (n - k) = -Matrix.trace (flMat A k))
  | 0, _ => by
    have hlead : A.charpoly.coeff n = 1 := by
      have h := (Matrix.charpoly_monic A).leadingCoeff
      rw [Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
      exact h
    refine ⟨?_, fun hk => ?_, fun hk => absurd hk (by omega)⟩
    · simp only [flState, Nat.sub_zero, hlead]
    · simp only [flMat, flState, zero_add, one_smul, Nat.sub_zero]
      have hrec := adjCoeff_recurrence_succ A (n - 1)
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub, adjCoeff_eq_zero_of_ge A le_rfl, Matrix.mul_zero, sub_zero, hlead, one_smul] at hrec
      exact hrec.symm
  | k + 1, hk => by
    obtain ⟨ihc, ihB, _⟩ := flState_inv A k (by omega)
    have hB : flMat A k + (flState A k).2 • (1 : Matrix (Fin n) (Fin n) ℤ) = adjCoeff A (n - 1 - k) :=
      ihB (by omega)
    have hM : flMat A (k + 1) = A * adjCoeff A (n - 1 - k) := by
      rw [flMat_succ, hB]
    have htr_eq : ((k + 1 : ℕ) : ℤ) * A.charpoly.coeff (n - (k + 1)) =
        -Matrix.trace (flMat A (k + 1)) := by
      by_cases hkn : k + 1 < n
      · set d := n - 1 - (k + 1)
        have hd1 : d + 1 = n - (k + 1) := by omega
        have hM' : flMat A (k + 1) = A * adjCoeff A (n - (k + 1)) := by
          rwa [show n - 1 - k = n - (k + 1) by omega] at hM
        have hrec := adjCoeff_recurrence_succ A d
        rw [hd1] at hrec
        have htr := congrArg Matrix.trace hrec
        rw [Matrix.trace_sub, trace_adjCoeff A d, hd1, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, smul_eq_mul, ← hM'] at htr
        have hcast : ((n - (k + 1) : ℕ) : ℤ) = (n : ℤ) - ((k + 1 : ℕ) : ℤ) := by omega
        rw [hcast] at htr
        linarith
      · have heq : k + 1 = n := by omega
        have h0 : n - (k + 1) = 0 := by omega
        have h0' : n - 1 - k = 0 := by omega
        rw [h0, hM, h0']
        have hrec := adjCoeff_recurrence_zero A
        have htr := congrArg Matrix.trace hrec
        rw [Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul] at htr
        rw [heq]
        linarith
    have hc : (flState A (k + 1)).2 = A.charpoly.coeff (n - (k + 1)) := by
      show (-Matrix.trace (flMat A (k + 1))) / ((k + 1 : ℕ) : ℤ) = A.charpoly.coeff (n - (k + 1))
      rw [← htr_eq, Int.mul_ediv_cancel_left _ (by positivity)]
    refine ⟨hc, fun hlt => ?_, fun _ => htr_eq⟩
    set d := n - 1 - (k + 1)
    have hd1 : d + 1 = n - (k + 1) := by omega
    have hd1' : n - 1 - k = d + 1 := by omega
    have hrec := adjCoeff_recurrence_succ A d
    rw [hM, hc, hd1', ← hd1, ← hrec]
    abel

/-- **Exact divisibility in Faddeev–LeVerrier**: for `1 ≤ k ≤ n`, `k ∣ -tr(M_k)`. -/
theorem fl_dvd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (k : ℤ) ∣ -Matrix.trace (flMat A k) :=
  ⟨A.charpoly.coeff (n - k), ((flState_inv A k hkn).2.2 hk1).symm⟩

/-- **Exactness of Faddeev–LeVerrier**: `flCoeffs A k = (Matrix.charpoly A).coeff (n - k)`. -/
theorem flCoeffs_eq_charpoly_coeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : Fin (n + 1)) :
    flCoeffs A k = A.charpoly.coeff (n - k.1) :=
  (flState_inv A k.1 (Nat.lt_succ_iff.1 k.2)).1

/-! ### Entry and bit-width bounds for Faddeev–LeVerrier -/

private theorem fl_abs_bounds_aux {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {B : ℤ}
    (hB0 : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) :
    ∀ k : ℕ, 1 ≤ k →
      (∀ i j, |flMat A k i j| ≤ ((n + 1 : ℤ) ^ (2 * k - 1)) * (B + 1) ^ k) ∧
      |(flState A k).2| ≤ ((n + 1 : ℤ) ^ (2 * k)) * (B + 1) ^ k := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    have hn1 : (1 : ℤ) ≤ n + 1 := by omega
    have hB1 : (1 : ℤ) ≤ B + 1 := by linarith
    have hM_bd : ∀ i j, |flMat A (k + 1) i j| ≤ ((n + 1 : ℤ) ^ (2 * (k + 1) - 1)) * (B + 1) ^ (k + 1) := by
      cases k with
      | zero =>
        intro i j
        rw [flMat_one, show 2 * (0 + 1) - 1 = 1 by omega, pow_one, pow_one]
        have : B ≤ (n + 1 : ℤ) * (B + 1) := by nlinarith
        exact (hA i j).trans this
      | succ k' =>
        obtain ⟨ihM, ihc⟩ := ih (by omega)
        set m := k' + 1
        intro i j
        rw [flMat_succ, Matrix.mul_apply]
        have hstep : ∀ r : Fin n,
            |A i r * (flMat A m r j + (flState A m).2 • (1 : Matrix (Fin n) (Fin n) ℤ) r j)| ≤
              B * (((n + 1 : ℤ) ^ (2 * m - 1) + (n + 1 : ℤ) ^ (2 * m)) * (B + 1) ^ m) := by
          intro r
          rw [abs_mul]
          have h2 : |flMat A m r j + (flState A m).2 • (1 : Matrix (Fin n) (Fin n) ℤ) r j| ≤
              ((n + 1 : ℤ) ^ (2 * m - 1) + (n + 1 : ℤ) ^ (2 * m)) * (B + 1) ^ m := by
            refine (abs_add_le _ _).trans ?_
            have h1r : |(flState A m).2 • (1 : Matrix (Fin n) (Fin n) ℤ) r j| ≤
                (n + 1 : ℤ) ^ (2 * m) * (B + 1) ^ m := by
              by_cases hrj : r = j
              · subst hrj; simpa using ihc
              · simp only [Matrix.one_apply_ne hrj, smul_zero, abs_zero]
                positivity
            linarith [ihM r j, h1r]
          exact mul_le_mul (hA i r) h2 (abs_nonneg _) hB0
        calc |∑ r : Fin n, A i r * (flMat A m r j + (flState A m).2 • (1 : Matrix (Fin n) (Fin n) ℤ) r j)|
            ≤ ∑ r : Fin n, |A i r * (flMat A m r j + (flState A m).2 • (1 : Matrix (Fin n) (Fin n) ℤ) r j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : Fin n, B * (((n + 1 : ℤ) ^ (2 * m - 1) + (n + 1 : ℤ) ^ (2 * m)) * (B + 1) ^ m) :=
              Finset.sum_le_sum fun r _ => hstep r
          _ = (n : ℤ) * (B * (((n + 1 : ℤ) ^ (2 * m - 1) + (n + 1 : ℤ) ^ (2 * m)) * (B + 1) ^ m)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((n + 1 : ℤ) ^ (2 * (m + 1) - 1)) * (B + 1) ^ (m + 1) := by
              have hpow1 : (n + 1 : ℤ) ^ (2 * m) = (n + 1 : ℤ) * (n + 1 : ℤ) ^ (2 * m - 1) := by
                have hm : 2 * m = (2 * m - 1) + 1 := by omega
                conv_lhs => rw [hm, pow_succ']
              have hpow2 : (n + 1 : ℤ) ^ (2 * (m + 1) - 1) =
                  (n + 1 : ℤ) ^ 2 * (n + 1 : ℤ) ^ (2 * m - 1) := by
                rw [← pow_add]; congr 1; omega
              have hnn : (0 : ℤ) ≤ (n + 1 : ℤ) ^ (2 * m - 1) * (B + 1) ^ m := by positivity
              have hquad : (n : ℤ) * (1 + (n + 1 : ℤ)) ≤ (n + 1 : ℤ) ^ 2 := by nlinarith
              have hB_le : B ≤ B + 1 := by linarith
              rw [hpow1, hpow2, pow_succ (B + 1) m]
              have h1 : (n : ℤ) * (B * (((n + 1 : ℤ) ^ (2 * m - 1) +
                  (n + 1 : ℤ) * (n + 1 : ℤ) ^ (2 * m - 1)) * (B + 1) ^ m)) =
                  ((n : ℤ) * (1 + (n + 1 : ℤ))) * B * ((n + 1 : ℤ) ^ (2 * m - 1) * (B + 1) ^ m) := by ring
              have h2 : (n + 1 : ℤ) ^ 2 * (n + 1 : ℤ) ^ (2 * m - 1) * ((B + 1) ^ m * (B + 1)) =
                  (n + 1 : ℤ) ^ 2 * (B + 1) * ((n + 1 : ℤ) ^ (2 * m - 1) * (B + 1) ^ m) := by ring
              rw [h1, h2]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hquad hB_le hB0 (by positivity)) hnn
    refine ⟨hM_bd, ?_⟩
    show |(-Matrix.trace (flMat A (k + 1))) / ((k + 1 : ℕ) : ℤ)| ≤
      ((n + 1 : ℤ) ^ (2 * (k + 1))) * (B + 1) ^ (k + 1)
    have htr : |Matrix.trace (flMat A (k + 1))| ≤
        (n : ℤ) * (((n + 1 : ℤ) ^ (2 * (k + 1) - 1)) * (B + 1) ^ (k + 1)) := by
      calc |∑ i : Fin n, flMat A (k + 1) i i|
          ≤ ∑ i : Fin n, |flMat A (k + 1) i i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ((n + 1 : ℤ) ^ (2 * (k + 1) - 1)) * (B + 1) ^ (k + 1) :=
            Finset.sum_le_sum fun i _ => hM_bd i i
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hdiv_le : ∀ x : ℤ, ∀ d : ℕ, 1 ≤ d → |x / (d : ℤ)| ≤ |x| := by
      intro x d hd
      have hdpos : (0 : ℤ) < d := by omega
      rw [abs_le]
      constructor
      · have h1 : -|x| ≤ x := neg_abs_le x
        have h2 : -|x| * (d : ℤ) ≤ x := by nlinarith [abs_nonneg x]
        have := Int.ediv_le_ediv hdpos h2
        rwa [Int.mul_ediv_cancel _ hdpos.ne'] at this
      · have h1 : x ≤ |x| := le_abs_self x
        have h2 : x ≤ |x| * (d : ℤ) := by nlinarith [abs_nonneg x]
        have := Int.ediv_le_ediv hdpos h2
        rwa [Int.mul_ediv_cancel _ hdpos.ne'] at this
    calc |(-Matrix.trace (flMat A (k + 1))) / ((k + 1 : ℕ) : ℤ)|
        ≤ |-Matrix.trace (flMat A (k + 1))| := hdiv_le _ (k + 1) (by omega)
      _ = |Matrix.trace (flMat A (k + 1))| := abs_neg _
      _ ≤ (n : ℤ) * (((n + 1 : ℤ) ^ (2 * (k + 1) - 1)) * (B + 1) ^ (k + 1)) := htr
      _ ≤ (n + 1 : ℤ) * (((n + 1 : ℤ) ^ (2 * (k + 1) - 1)) * (B + 1) ^ (k + 1)) := by
          gcongr; omega
      _ = ((n + 1 : ℤ) ^ (2 * (k + 1))) * (B + 1) ^ (k + 1) := by
          rw [← mul_assoc, ← pow_succ', show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega]

/-- **Entry bound for Faddeev–LeVerrier matrices `M_k`**: `|M_k i j| ≤ (n + 1)^(2k) (B + 1)^k`. -/
theorem flMat_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {B : ℤ}
    (hB0 : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) (k : ℕ) (i j : Fin n) :
    |flMat A k i j| ≤ ((n + 1 : ℤ) ^ (2 * k)) * (B + 1) ^ k := by
  cases k with
  | zero =>
    simp only [flMat, flState, Matrix.zero_apply, abs_zero, mul_zero, pow_zero, mul_one, zero_le_one]
  | succ k =>
    have h := (fl_abs_bounds_aux A hB0 hA (k + 1) (by omega)).1 i j
    refine h.trans ?_
    have hpow : (n + 1 : ℤ) ^ (2 * (k + 1) - 1) ≤ (n + 1 : ℤ) ^ (2 * (k + 1)) :=
      pow_le_pow_right₀ (by omega) (by omega)
    exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- **Coefficient bound for Faddeev–LeVerrier**: `|flCoeffs A k| ≤ (n + 1)^(2k) (B + 1)^k`. -/
theorem flCoeffs_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {B : ℤ}
    (hB0 : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) (k : Fin (n + 1)) :
    |flCoeffs A k| ≤ ((n + 1 : ℤ) ^ (2 * k.1)) * (B + 1) ^ k.1 := by
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · simp [flCoeffs, hk0, flState]
  · exact (fl_abs_bounds_aux A hB0 hA k.1 hkpos).2

/-- **Bit-width bound for Faddeev–LeVerrier** (`1 ≤ n`, `k ≤ n`): every intermediate matrix entry
and coefficient has `natAbs < 2 ^ (2 * n * (Nat.clog 2 (n + 1) + Nat.clog 2 (B + 1) + 2))`. -/
theorem fl_natAbs_lt_two_pow {n B : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, |A i j| ≤ (B : ℤ)) {k : ℕ} (hk : k ≤ n) :
    (∀ i j, (flMat A k i j).natAbs <
      2 ^ (2 * n * (Nat.clog 2 (n + 1) + Nat.clog 2 (B + 1) + 2))) ∧
    (flState A k).2.natAbs <
      2 ^ (2 * n * (Nat.clog 2 (n + 1) + Nat.clog 2 (B + 1) + 2)) := by
  have hbase : (n + 1) ^ (2 * k) * (B + 1) ^ k <
      2 ^ (2 * n * (Nat.clog 2 (n + 1) + Nat.clog 2 (B + 1) + 2)) := by
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) (n + 1)
    have h2 : B + 1 ≤ 2 ^ Nat.clog 2 (B + 1) := Nat.le_pow_clog (by norm_num) (B + 1)
    have h3 : (n + 1) ^ (2 * k) * (B + 1) ^ k ≤
        2 ^ (2 * k * Nat.clog 2 (n + 1) + k * Nat.clog 2 (B + 1)) := by
      calc (n + 1) ^ (2 * k) * (B + 1) ^ k
          ≤ (2 ^ Nat.clog 2 (n + 1)) ^ (2 * k) * (2 ^ Nat.clog 2 (B + 1)) ^ k :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)
        _ = 2 ^ (2 * k * Nat.clog 2 (n + 1) + k * Nat.clog 2 (B + 1)) := by
            rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (Nat.clog 2 (n + 1)),
              mul_comm (Nat.clog 2 (B + 1))]
    have hexp : 2 * k * Nat.clog 2 (n + 1) + k * Nat.clog 2 (B + 1) <
        2 * n * (Nat.clog 2 (n + 1) + Nat.clog 2 (B + 1) + 2) := by
      have ha : 2 * k * Nat.clog 2 (n + 1) ≤ 2 * n * Nat.clog 2 (n + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hb : k * Nat.clog 2 (B + 1) ≤ 2 * n * Nat.clog 2 (B + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    exact lt_of_le_of_lt h3 (Nat.pow_lt_pow_right (by norm_num) hexp)
  have hcast : ∀ z : ℤ, |z| ≤ ((n + 1 : ℤ) ^ (2 * k)) * ((B : ℤ) + 1) ^ k →
      z.natAbs < 2 ^ (2 * n * (Nat.clog 2 (n + 1) + Nat.clog 2 (B + 1) + 2)) := by
    intro z hz
    have hnat : z.natAbs ≤ (n + 1) ^ (2 * k) * (B + 1) ^ k := by
      have hz' : (z.natAbs : ℤ) ≤ (((n + 1) ^ (2 * k) * (B + 1) ^ k : ℕ) : ℤ) := by
        simpa [Int.natCast_natAbs] using hz
      exact_mod_cast hz'
    exact lt_of_le_of_lt hnat hbase
  refine ⟨fun i j => hcast _ (flMat_abs_le A (Nat.cast_nonneg B) hA k i j), ?_⟩
  exact hcast _ (flCoeffs_abs_le A (Nat.cast_nonneg B) hA ⟨k, Nat.lt_succ_of_le hk⟩)

/-! ### Operator-norm bridge and exact integer dyadic criterion -/

/-- **`‖Y‖^2 ≤ a ↔ (a • 1 - Yᴴ * Y).PosSemidef`** for `0 ≤ a : ℝ`. -/
theorem l2_opNorm_sq_le_iff_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    (Y : Matrix m m ℂ) {a : ℝ} (ha : 0 ≤ a) :
    ‖Y‖ ^ 2 ≤ a ↔ (((a : ℂ) • (1 : Matrix m m ℂ) - Yᴴ * Y)).PosSemidef := by
  have hherm : (((a : ℂ) • (1 : Matrix m m ℂ) - Yᴴ * Y)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp [Complex.star_def]
  have hquad : ∀ v : m → ℂ,
      star v ⬝ᵥ ((((a : ℂ) • (1 : Matrix m m ℂ) - Yᴴ * Y)) *ᵥ v) =
        ((a * ∑ j, ‖v j‖ ^ 2 - ∑ i, ‖(Y *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    have hv1 : star v ⬝ᵥ v = ((∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    have hv2 : star v ⬝ᵥ ((Yᴴ * Y) *ᵥ v) = ((∑ i, ‖(Y *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hst : star v ᵥ* Yᴴ = star (Y *ᵥ v) := (Matrix.star_mulVec _ _).symm
      rw [hst]
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hv1, hv2]
    push_cast
    ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hle
    refine ⟨hherm, fun v => ?_⟩
    rw [hquad, Complex.le_def]
    simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true]
    have hs := sum_norm_sq_mulVec_le Y v
    have hnn : 0 ≤ ∑ j, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  · rintro ⟨_, hpos⟩
    have hsqrt : ‖Y‖ ≤ Real.sqrt a := by
      apply l2_opNorm_le_of_sum (Real.sqrt_nonneg a)
      intro v
      have hv := hpos v
      rw [hquad, Complex.le_def] at hv
      simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true] at hv
      rw [Real.sq_sqrt ha]
      linarith
    calc ‖Y‖ ^ 2 ≤ (Real.sqrt a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsqrt 2
      _ = a := Real.sq_sqrt ha

/-- Computable `2m × 2m` integer symmetric lift `[[Hr, -Hi], [Hi, Hr]]` indexed by `Fin (2 * m)`. -/
def intRealLift {m : ℕ} (Hr Hi : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ :=
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)
  Matrix.reindex e e (Matrix.fromBlocks Hr (-Hi) Hi Hr)

/-- Computable integer symmetric matrix representing `(a.den * 2^(2e)) * (a I - Yᴴ Y)` for
`Y = 2^{-e} (Yr + i Yi)`. -/
def dyadicDefectInt {m : ℕ} (a : ℚ) (e : ℕ) (Yr Yi : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ :=
  let Hr : Matrix (Fin m) (Fin m) ℤ :=
    (a.num * (2 : ℤ) ^ (2 * e)) • (1 : Matrix (Fin m) (Fin m) ℤ) -
      (a.den : ℤ) • (Yrᵀ * Yr + Yiᵀ * Yi)
  let Hi : Matrix (Fin m) (Fin m) ℤ :=
    -((a.den : ℤ) • (Yrᵀ * Yi - Yiᵀ * Yr))
  intRealLift Hr Hi

/-- Complex matrix decoded from integer real/imaginary parts with common denominator `2^e`. -/
noncomputable def ofDyadicIntMat {m : ℕ} (e : ℕ) (Yr Yi : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ((2 : ℂ) ^ e)⁻¹ • (Yr.map (Int.cast : ℤ → ℂ) + Complex.I • Yi.map (Int.cast : ℤ → ℂ))

lemma dyadicDefectInt_map_real {m : ℕ} (a : ℚ) (e : ℕ) (Yr Yi : Matrix (Fin m) (Fin m) ℤ) :
    let eqv : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)
    let Y := ofDyadicIntMat e Yr Yi
    let scale : ℝ := (a.den : ℝ) * (2 : ℝ) ^ (2 * e)
    (dyadicDefectInt a e Yr Yi).map (Int.cast : ℤ → ℝ) =
      Matrix.reindex eqv eqv (realLift ((scale : ℂ) • ((a : ℂ) • 1 - Yᴴ * Y))) := by
  intro eqv Y scale
  have hY : Yᴴ * Y = ((2 : ℂ) ^ (2 * e))⁻¹ •
      ((Yrᵀ * Yr + Yiᵀ * Yi).map (Int.cast : ℤ → ℂ) +
        Complex.I • (Yrᵀ * Yi - Yiᵀ * Yr).map (Int.cast : ℤ → ℂ)) := by
    have hYr : (Yr.map (Int.cast : ℤ → ℂ))ᴴ = Yrᵀ.map (Int.cast : ℤ → ℂ) := by
      ext i j; simp
    have hYi : (Yi.map (Int.cast : ℤ → ℂ))ᴴ = Yiᵀ.map (Int.cast : ℤ → ℂ) := by
      ext i j; simp
    have hmul : ∀ A B : Matrix (Fin m) (Fin m) ℤ,
        A.map (Int.cast : ℤ → ℂ) * B.map (Int.cast : ℤ → ℂ) = (A * B).map Int.cast :=
      fun A B => (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
    have hadd : ∀ A B : Matrix (Fin m) (Fin m) ℤ,
        A.map (Int.cast : ℤ → ℂ) + B.map (Int.cast : ℤ → ℂ) = (A + B).map Int.cast := by
      intro A B; ext i j; simp
    have hsub : ∀ A B : Matrix (Fin m) (Fin m) ℤ,
        A.map (Int.cast : ℤ → ℂ) - B.map (Int.cast : ℤ → ℂ) = (A - B).map Int.cast := by
      intro A B; ext i j; simp
    have h2e : ((2 : ℂ) ^ e)⁻¹ * ((2 : ℂ) ^ e)⁻¹ = ((2 : ℂ) ^ (2 * e))⁻¹ := by
      rw [← mul_inv, ← pow_add, two_mul]
    unfold Y ofDyadicIntMat
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hYr, hYi]
    simp only [star_inv₀, star_pow, Complex.star_def, Complex.conj_ofNat, Complex.conj_I]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2e]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, hmul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.map_apply, smul_eq_mul]
    push_cast
    linear_combination -(((Yiᵀ * Yi) i j : ℤ) : ℂ) * Complex.I_sq
  have hscaled : (scale : ℂ) • ((a : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - Yᴴ * Y) =
      (((a.num * (2 : ℤ) ^ (2 * e)) • (1 : Matrix (Fin m) (Fin m) ℤ) -
          (a.den : ℤ) • (Yrᵀ * Yr + Yiᵀ * Yi)).map (Int.cast : ℤ → ℂ)) +
      Complex.I • ((-((a.den : ℤ) • (Yrᵀ * Yi - Yiᵀ * Yr))).map (Int.cast : ℤ → ℂ)) := by
    have h2ne : ((2 : ℂ) ^ (2 * e)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hden : (a.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 a.den_pos.ne'
    have hqa : (a : ℂ) = (a.num : ℂ) / (a.den : ℂ) := Rat.cast_def a
    rw [hY, smul_sub, smul_smul, smul_smul]
    have hs1 : (scale : ℂ) * (a : ℂ) = ((a.num * (2 : ℤ) ^ (2 * e) : ℤ) : ℂ) := by
      unfold scale
      rw [hqa]
      push_cast
      field_simp [hden]
    have hs2 : (scale : ℂ) * ((2 : ℂ) ^ (2 * e))⁻¹ = (a.den : ℂ) := by
      unfold scale
      push_cast
      rw [mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
    rw [hs1, hs2]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.map_apply, Matrix.one_apply_eq, smul_eq_mul]
      push_cast
      ring
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.map_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, zero_sub]
      push_cast
      ring
  rw [hscaled]
  unfold dyadicDefectInt intRealLift realLift
  ext p q
  simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases eqv.symm p with i | i <;> rcases eqv.symm q with j | j <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂]

/-- **Exact integer Faddeev–LeVerrier operator-norm certification for complex dyadic matrices**:
for `0 ≤ a : ℚ` and `Y = 2^{-e}(Yr + i Yi)`, `‖Y‖^2 ≤ a` iff every Faddeev–LeVerrier coefficient
of `-dyadicDefectInt a e Yr Yi` is nonnegative! -/
theorem dyadic_norm_sq_le_iff_flCoeffs_nonneg {m : ℕ} {a : ℚ} (ha : 0 ≤ a) (e : ℕ)
    (Yr Yi : Matrix (Fin m) (Fin m) ℤ) :
    ‖ofDyadicIntMat e Yr Yi‖ ^ 2 ≤ (a : ℝ) ↔
      ∀ k : Fin (2 * m + 1), 0 ≤ flCoeffs (-dyadicDefectInt a e Yr Yi) k := by
  set Y := ofDyadicIntMat e Yr Yi
  set scale : ℝ := (a.den : ℝ) * (2 : ℝ) ^ (2 * e)
  have hscale : 0 < scale := by
    have : 0 < (a.den : ℝ) := by exact_mod_cast a.den_pos
    positivity
  set H : Matrix (Fin m) (Fin m) ℂ := (a : ℂ) • 1 - Yᴴ * Y
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have : star (a : ℂ) = (a : ℂ) := by
      rw [show (a : ℂ) = ((a : ℝ) : ℂ) by norm_cast]; simp
    rw [this]
  have hHs_herm : ((scale : ℂ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH_herm.eq]
    simp
  have h1 : ‖Y‖ ^ 2 ≤ (a : ℝ) ↔ H.PosSemidef := by
    have hha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    simpa [H, show ((a : ℝ) : ℂ) = (a : ℂ) by norm_cast] using
      l2_opNorm_sq_le_iff_posSemidef Y hha
  have h2 : H.PosSemidef ↔ ((scale : ℂ) • H).PosSemidef := by
    constructor
    · intro h
      have := h.smul (a := scale) hscale.le
      simpa [Complex.real_smul] using this
    · intro h
      have := h.smul (a := scale⁻¹) (inv_nonneg.2 hscale.le)
      have hinv : scale⁻¹ * scale = 1 := inv_mul_cancel₀ hscale.ne'
      simpa [Complex.real_smul, smul_smul, hinv] using this
  let eqv : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)
  set S : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    (dyadicDefectInt a e Yr Yi).map (Int.cast : ℤ → ℝ)
  have hS_eq : S = Matrix.reindex eqv eqv (realLift ((scale : ℂ) • H)) :=
    dyadicDefectInt_map_real a e Yr Yi
  have h3 : ((scale : ℂ) • H).PosSemidef ↔ S.PosSemidef := by
    rw [realLift_posSemidef_iff hHs_herm, hS_eq, Matrix.reindex_apply,
      Matrix.posSemidef_submatrix_equiv]
  have hS_herm : S.IsHermitian := by
    rw [hS_eq, Matrix.reindex_apply]
    exact (realLift_isHermitian hHs_herm).submatrix _
  have h4 := posSemidef_iff_charpoly_neg_coeff_nonneg hS_herm
  have hchar : Matrix.charpoly (-S) =
      (Matrix.charpoly (-dyadicDefectInt a e Yr Yi)).map (Int.castRingHom ℝ) := by
    have hneg : -S = (-dyadicDefectInt a e Yr Yi).map (Int.castRingHom ℝ) := by
      ext i j; simp [S]
    rw [hneg, Matrix.charpoly_map]
  rw [h1, h2, h3, h4, Fintype.card_fin]
  constructor
  · intro h k
    have hk := h (2 * m - k.1) (by omega)
    rw [hchar, Polynomial.coeff_map, ← flCoeffs_eq_charpoly_coeff] at hk
    simp only [Int.coe_castRingHom] at hk
    exact_mod_cast hk
  · intro h d hd
    rw [hchar, Polynomial.coeff_map]
    have hfl := flCoeffs_eq_charpoly_coeff (-dyadicDefectInt a e Yr Yi) ⟨2 * m - d, by omega⟩
    have hsub : 2 * m - (2 * m - d) = d := by omega
    rw [hsub] at hfl
    rw [← hfl]
    simp only [Int.coe_castRingHom]
    exact_mod_cast h ⟨2 * m - d, by omega⟩

end CompilerMath

end Graded
