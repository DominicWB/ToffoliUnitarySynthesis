import GradedSynthesis.Closures.BitMachine.Compiler.PSDMath
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# The operator norm test by determinants

The mathematics of the exact operator norm test in the proof of Proposition 8.2.  For a matrix `Y`
and a rational `a` we set `S = a I - Y† Y`.

* `opNorm_sq_le_iff`: `‖Y‖² ≤ a` if and only if `S` is positive semidefinite.
* `det_shift`: `det (t I + S) = ∏ (t + μ_i)`, where the `μ_i` are the eigenvalues of `S`.
* `posSemidef_iff_coeff_nonneg`: `S` is positive semidefinite if and only if all the coefficients
  of this polynomial are nonnegative.
* `factorial_mul_coeff`: the coefficients are obtained from the values at `t = 0, 1, …, z` with the
  Lagrange polynomials for these points, whose denominators divide `z!`.
* `det_elim`: one step of Gaussian elimination with a nonzero pivot.
* `MinorForm`: a common nonzero factor makes every minor of the remaining submatrix a bounded
  Gaussian integer, since its entries are ratios of minors of the original matrix;
  this is preserved by a step of the elimination (`MinorForm.step`), and the determinant expansion
  bounds the minors (`minorForm_init`).
-/

open Matrix Polynomial
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace Graded.Paper.DeterminantTest

/-! ### The criterion -/

section Criterion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `‖Y‖² ≤ a` if and only if `a I - Y† Y` is positive semidefinite. -/
theorem opNorm_sq_le_iff (Y : Matrix ι ι ℂ) {a : ℝ} (ha : 0 ≤ a) :
    ‖Y‖ ^ 2 ≤ a ↔ ((a : ℂ) • (1 : Matrix ι ι ℂ) - Yᴴ * Y).PosSemidef :=
  CompilerMath.l2_opNorm_sq_le_iff_posSemidef Y ha

variable {S : Matrix ι ι ℂ} (hS : S.IsHermitian)

/-- The polynomial `∏ (t + μ_i)` of the eigenvalues `μ_i` of a Hermitian matrix. -/
noncomputable def shiftPoly : ℝ[X] := ∏ i, (X + C (hS.eigenvalues i))

/-- `det (t I + S) = ∏ (t + μ_i)`. -/
theorem det_shift (t : ℝ) :
    ((t : ℂ) • (1 : Matrix ι ι ℂ) + S).det = (((shiftPoly hS).eval t : ℝ) : ℂ) := by
  have h1 : S.charpoly.eval (-(t : ℂ)) = ∏ i, (-(t : ℂ) - (hS.eigenvalues i : ℂ)) := by
    rw [hS.charpoly_eq, Polynomial.eval_prod]
    simp
  have h2 : S.charpoly.eval (-(t : ℂ)) = (-((t : ℂ) • (1 : Matrix ι ι ℂ) + S)).det := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h, sub_eq_add_neg, add_comm]
  have h3 : ∏ i, (-(t : ℂ) - (hS.eigenvalues i : ℂ)) =
      (-1) ^ Fintype.card ι * ∏ i, ((t : ℂ) + hS.eigenvalues i) := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [Matrix.det_neg, h1, h3] at h2
  have h4 := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) h2
  rw [← h4]
  simp [shiftPoly, Polynomial.eval_prod]

omit [DecidableEq ι] in
lemma natDegree_prod_shift (μ : ι → ℝ) :
    (∏ i, (X + C (μ i))).natDegree = Fintype.card ι := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
  simp

lemma natDegree_shiftPoly : (shiftPoly hS).natDegree = Fintype.card ι := natDegree_prod_shift _

/-- **The coefficient criterion**: a Hermitian matrix is positive semidefinite if and only if all
the coefficients of `∏ (t + μ_i)` are nonnegative. -/
theorem posSemidef_iff_coeff_nonneg : S.PosSemidef ↔ ∀ k, 0 ≤ (shiftPoly hS).coeff k := by
  rw [hS.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro hev
    refine CompilerMath.coeff_prod_nonneg _ _ fun i _ j => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    have hi : 0 ≤ hS.eigenvalues i := hev i
    split_ifs <;> linarith
  · intro hc i
    by_contra hlt
    push Not at hlt
    simp only [Pi.zero_apply] at hlt
    have h0 : (shiftPoly hS).eval (-hS.eigenvalues i) = 0 := by
      rw [shiftPoly, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hm : (shiftPoly hS).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_add_C _
    have hpos : 0 < (shiftPoly hS).eval (-hS.eigenvalues i) := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul]
      have h1 : 0 ≤ ∑ k ∈ Finset.range (shiftPoly hS).natDegree,
          (shiftPoly hS).coeff k * (-hS.eigenvalues i) ^ k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (pow_nonneg (by linarith) k)
      have h2 : 0 < (-hS.eigenvalues i) ^ (shiftPoly hS).natDegree := pow_pos (by linarith) _
      linarith
    linarith

end Criterion

/-! ### Interpolation at `0, 1, …, n` -/

/-- The numerator `∏_{j ≠ i} (t - j)` of a Lagrange polynomial, over the points `j < m`. -/
noncomputable def nodeNum (i m : ℕ) : ℤ[X] := ∏ j ∈ (Finset.range m).erase i, (X - C (j : ℤ))

/-- The denominator `∏_{j ≠ i} (i - j)` of a Lagrange polynomial, over the points `j < m`. -/
def nodeDen (i m : ℕ) : ℤ := ∏ j ∈ (Finset.range m).erase i, ((i : ℤ) - j)

lemma erase_range_succ_self (i : ℕ) : (Finset.range (i + 1)).erase i = Finset.range i := by
  ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega

lemma erase_range_succ_ne {i m : ℕ} (h : m ≠ i) :
    (Finset.range (m + 1)).erase i = insert m ((Finset.range m).erase i) := by
  ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega

lemma nodeNum_succ_self (i : ℕ) : nodeNum i (i + 1) = nodeNum i i := by
  unfold nodeNum
  rw [erase_range_succ_self, Finset.erase_eq_of_notMem (by simp)]

lemma nodeDen_succ_self (i : ℕ) : nodeDen i (i + 1) = nodeDen i i := by
  unfold nodeDen
  rw [erase_range_succ_self, Finset.erase_eq_of_notMem (by simp)]

lemma nodeNum_succ {i m : ℕ} (h : m ≠ i) :
    nodeNum i (m + 1) = nodeNum i m * (X - C (m : ℤ)) := by
  unfold nodeNum
  rw [erase_range_succ_ne h, Finset.prod_insert (by simp), mul_comm]

lemma nodeDen_succ {i m : ℕ} (h : m ≠ i) :
    nodeDen i (m + 1) = nodeDen i m * ((i : ℤ) - m) := by
  unfold nodeDen
  rw [erase_range_succ_ne h, Finset.prod_insert (by simp), mul_comm]

/-- The denominator of the Lagrange polynomial at `i` is `± i! (n - i)!`. -/
lemma nodeDen_eq (i k : ℕ) :
    nodeDen i (i + k + 1) = (-1) ^ k * (i.factorial * k.factorial : ℕ) := by
  induction k with
  | zero =>
    unfold nodeDen
    rw [Nat.add_zero, erase_range_succ_self]
    have h : ((i.factorial : ℕ) : ℤ) = ∏ j ∈ Finset.range i, ((i : ℤ) - j) := by
      rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
      push_cast
      exact Finset.prod_congr rfl fun j hj => by
        rw [Nat.cast_sub (Finset.mem_range.1 hj).le]
    rw [← h]; simp
  | succ k ih =>
    rw [show i + (k + 1) + 1 = (i + k + 1) + 1 by ring, nodeDen_succ (by omega), ih,
      Nat.factorial_succ]
    push_cast
    ring

/-- The denominators of the Lagrange polynomials divide `n!`. -/
lemma nodeDen_dvd {i n : ℕ} (hi : i ≤ n) : nodeDen i (n + 1) ∣ (n.factorial : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [nodeDen_eq]
  have h : ((i.factorial * k.factorial : ℕ) : ℤ) ∣ (((i + k).factorial : ℕ) : ℤ) := by
    exact_mod_cast Nat.factorial_mul_factorial_dvd_factorial_add i k
  have hu : IsUnit ((-1 : ℤ) ^ k) := (isUnit_one.neg).pow k
  exact (hu.mul_left_dvd).2 h

lemma nodeDen_ne {i n : ℕ} (hi : i ≤ n) : nodeDen i (n + 1) ≠ 0 := by
  intro h
  have := nodeDen_dvd hi
  rw [h, zero_dvd_iff] at this
  exact absurd this (by exact_mod_cast n.factorial_ne_zero)

/-- **Interpolation**: a real polynomial of degree at most `n` with integer values `v_i` at
`i = 0, …, n` satisfies `n! p = ∑_i (n!/∏_{j≠i} (i - j)) v_i ∏_{j≠i} (t - j)`. -/
theorem factorial_mul_coeff {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (v : ℕ → ℤ)
    (hv : ∀ i ≤ n, p.eval (i : ℝ) = v i) (k : ℕ) :
    (n.factorial : ℝ) * p.coeff k =
      ((∑ i ∈ Finset.range (n + 1), (n.factorial / nodeDen i (n + 1)) * v i *
        (nodeNum i (n + 1)).coeff k : ℤ) : ℝ) := by
  have hinj : Set.InjOn (fun i : ℕ => (i : ℝ)) (Finset.range (n + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective (R := ℝ) h
  have hdeg : p.degree < ((Finset.range (n + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact_mod_cast Nat.lt_succ_of_le hp
  have hL := Lagrange.eq_interpolate_of_eval_eq (r := fun i => (v i : ℝ)) hinj hdeg
    fun i hi => hv i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hb : ∀ i ∈ Finset.range (n + 1), Lagrange.basis (Finset.range (n + 1)) (fun i : ℕ => (i : ℝ)) i =
      C ((nodeDen i (n + 1) : ℝ)⁻¹) * (nodeNum i (n + 1)).map (Int.castRingHom ℝ) := by
    intro i _
    unfold Lagrange.basis Lagrange.basisDivisor nodeNum nodeDen
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib, Polynomial.map_prod]
    push_cast
    congr 1
    exact Finset.prod_congr rfl fun j _ => by simp
  conv_lhs => rw [hL, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hne : (nodeDen i (n + 1) : ℝ) ≠ 0 := by exact_mod_cast nodeDen_ne hi'
  rw [hb i hi, ← mul_assoc, ← C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_map]
  rw [Int.cast_div (nodeDen_dvd hi') hne]
  simp only [eq_intCast, Int.cast_natCast]
  field_simp

/-! ### Gaussian elimination -/

section Elimination

variable {K : Type*} [Field K]

/-- The remaining submatrix after one step of Gaussian elimination with the pivot in row `p` of the
first column. -/
def elim {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (p : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    H (p.succAbove i) j.succ - H (p.succAbove i) 0 * H p j.succ / H p 0

/-- **One step of Gaussian elimination**: `det H = ± H_{p0} det H'`. -/
theorem det_elim {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (p : Fin (n + 1))
    (hp : H p 0 ≠ 0) : H.det = (-1) ^ (p : ℕ) * (H p 0 * (elim H p).det) := by
  set c : Fin (n + 1) → K := fun i => if i = p then 0 else H i 0 / H p 0 with hc
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j => H i j - c i * H p j with hA
  have hAp : ∀ j, A p j = H p j := fun j => by simp [hA, hc]
  have h1 : H.det = A.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c p (by simp [hc]) fun i j => by
      rw [hAp j]; simp [hA]
  have h0 : ∀ i, i ≠ p → A i 0 = 0 := fun i hi => by
    simp only [hA, hc, Matrix.of_apply, if_neg hi]
    field_simp
    ring
  have hsub : A.submatrix p.succAbove Fin.succ = elim H p := by
    ext i j
    simp only [hA, hc, elim, Matrix.submatrix_apply, Matrix.of_apply,
      if_neg (Fin.succAbove_ne p i)]
    ring
  rw [h1, Matrix.det_succ_column_zero, Finset.sum_eq_single p]
  · rw [hAp, hsub, mul_assoc]
  · intro i _ hi
    rw [h0 i hi]; ring
  · intro h; exact absurd (Finset.mem_univ p) h

/-- If the first column vanishes the determinant is zero. -/
lemma det_zero_col {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (h : ∀ i, H i 0 = 0) :
    H.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 h

end Elimination

/-! ### The entries are ratios of minors -/

/-- A complex number with integer real and imaginary parts of magnitude at most `B`. -/
def IntB (B : ℕ) (z : ℂ) : Prop :=
  ∃ a b : ℤ, z = (a : ℂ) + b * Complex.I ∧ |a| ≤ B ∧ |b| ≤ B

lemma IntB.mono {B B' : ℕ} (h : B ≤ B') {z : ℂ} : IntB B z → IntB B' z := fun ⟨a, b, h1, h2, h3⟩ =>
  ⟨a, b, h1, h2.trans (by exact_mod_cast h), h3.trans (by exact_mod_cast h)⟩

lemma intB_of_gaussian {B : ℕ} (g : GaussianInt) (h : ‖GaussianInt.toComplex g‖ ≤ B) :
    IntB B (GaussianInt.toComplex g) := by
  refine ⟨g.re, g.im, GaussianInt.toComplex_def g, ?_, ?_⟩
  · have h1 := (Complex.abs_re_le_norm (GaussianInt.toComplex g)).trans h
    rw [← GaussianInt.intCast_re] at h1
    exact_mod_cast h1
  · have h1 := (Complex.abs_im_le_norm (GaussianInt.toComplex g)).trans h
    rw [← GaussianInt.intCast_im] at h1
    exact_mod_cast h1

/-- The bound `s! M^s` from the determinant expansion of a minor of order `s`. -/
def minorB (M s : ℕ) : ℕ := s.factorial * M ^ s

lemma minorB_mono {M s t : ℕ} (hM : 1 ≤ M) (h : s ≤ t) : minorB M s ≤ minorB M t :=
  Nat.mul_le_mul (Nat.factorial_le h) (Nat.pow_le_pow_right hM h)

/-- **The entries are ratios of minors.**  There is a nonzero number `D` such that the product of `D` with every minor of order `s` of `H` is
a Gaussian integer whose real and imaginary parts have magnitude at most `minorB M (k + s)`; for
`s = 0` this is `D` itself. In the elimination `D` is, up to sign, a minor of order `k` of the
original matrix and the product is, up to sign, a minor of order `k + s`. The definition keeps only
the integrality and the bounds. -/
def MinorForm (M k : ℕ) {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ D : ℂ, D ≠ 0 ∧ ∀ (s : ℕ) (I J : Fin s → Fin n), IntB (minorB M (k + s))
    (D * (H.submatrix I J).det)

/-- The determinant expansion bounds every minor of a Gaussian integer matrix. -/
theorem minorForm_init {n M : ℕ} (G : Matrix (Fin n) (Fin n) GaussianInt)
    (hG : ∀ i j, ‖GaussianInt.toComplex (G i j)‖ ≤ M) :
    MinorForm M 0 (G.map GaussianInt.toComplex) := by
  refine ⟨1, one_ne_zero, fun s I J => ?_⟩
  have hdet : ((G.map GaussianInt.toComplex).submatrix I J).det =
      GaussianInt.toComplex (G.submatrix I J).det := by
    rw [RingHom.map_det]; rfl
  rw [one_mul, hdet]
  refine intB_of_gaussian _ ?_
  have h := Matrix.det_le (A := (G.map GaussianInt.toComplex).submatrix I J)
    (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) (x := (M : ℝ)) fun i j => hG _ _
  rw [hdet] at h
  simpa [minorB] using h

/-- **The remaining submatrix again has ratios of minors as its entries.** -/
theorem MinorForm.step {M k n : ℕ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (h : MinorForm M k H) (p : Fin (n + 1)) (hp : H p 0 ≠ 0) :
    MinorForm M (k + 1) (elim H p) := by
  obtain ⟨D, hD, hm⟩ := h
  refine ⟨D * H p 0, mul_ne_zero hD hp, fun s I J => ?_⟩
  have h1 := hm (s + 1) (Fin.cons p fun i => p.succAbove (I i)) (Fin.cons 0 fun j => (J j).succ)
  set H₀ := H.submatrix (Fin.cons p fun i => p.succAbove (I i) : Fin (s + 1) → Fin (n + 1))
    (Fin.cons 0 fun j => (J j).succ : Fin (s + 1) → Fin (n + 1)) with hH₀
  have h00 : H₀ 0 0 = H p 0 := by simp [hH₀]
  have hdet := det_elim H₀ 0 (by rw [h00]; exact hp)
  have hsub : elim H₀ 0 = (elim H p).submatrix I J := by
    ext i j
    simp [elim, hH₀, Fin.zero_succAbove]
  rw [hdet, hsub, h00, Fin.val_zero, pow_zero, one_mul, ← mul_assoc,
    show k + (s + 1) = k + 1 + s by ring] at h1
  exact h1

/-- The entries and the common denominator of a matrix whose entries are ratios of minors. -/
lemma MinorForm.entry {M k n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (h : MinorForm M k H) (i j : Fin n) :
    ∃ D z : ℂ, D ≠ 0 ∧ IntB (minorB M k) D ∧ IntB (minorB M (k + 1)) z ∧ H i j = z / D := by
  obtain ⟨D, hD, hm⟩ := h
  refine ⟨D, D * H i j, hD, ?_, ?_, by field_simp⟩
  · simpa using hm 0 Fin.elim0 Fin.elim0
  · simpa using hm 1 (fun _ => i) (fun _ => j)

/-- The determinant is such a ratio too. -/
lemma MinorForm.det {M k n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (h : MinorForm M k H) :
    ∃ D z : ℂ, D ≠ 0 ∧ IntB (minorB M k) D ∧ IntB (minorB M (k + n)) z ∧ H.det = z / D := by
  obtain ⟨D, hD, hm⟩ := h
  refine ⟨D, D * H.det, hD, ?_, ?_, by field_simp⟩
  · simpa using hm 0 Fin.elim0 Fin.elim0
  · simpa using hm n id id

end Graded.Paper.DeterminantTest
