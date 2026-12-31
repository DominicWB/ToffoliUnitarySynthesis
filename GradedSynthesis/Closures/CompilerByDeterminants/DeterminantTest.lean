import GradedSynthesis.Closures.CompilerByDeterminants.DeterminantArithmetic

/-!
# The exact positivity test by determinants and interpolation

The test in the proof of Proposition 8.2.  For a Hermitian matrix `S` with Gaussian integer entries
(the denominators are cleared first) we calculate `det (t I + S)` at `t = 0, 1, …, z` by Gaussian
elimination, interpolate with the Lagrange polynomials for these points, and accept if and only if
all the coefficients of `det (t I + S)` are nonnegative.

* `nodeC`: the numerator and the denominator of a Lagrange polynomial.
* `detTestC`: the test, with every operation charged its bit cost.
* `detTestC_iff`: the test accepts if and only if `S` is positive semidefinite, equality included.
* `detTestC_cost_le`: the test takes at most `40 (z + 1)⁴` operations on numbers whose bit length is
  polynomial in `z` and in the bit length of the entries of `S`.
-/

open Matrix Polynomial
open scoped BigOperators ComplexOrder

namespace Graded.Paper.DeterminantTest

open Graded.Algo Graded.Algo.X Graded.Exec

/-- A counted exact division of integers. -/
def quoZ (a b : ℤ) : Cnt ℤ := ⟨a / b, cN a.natAbs b.natAbs⟩

@[simp] lemma quoZ_val (a b : ℤ) : (quoZ a b).val = a / b := rfl
@[simp] lemma quoZ_cost (a b : ℤ) : (quoZ a b).cost = cN a.natAbs b.natAbs := rfl

/-! ### The Lagrange polynomials for `0, 1, …, n` -/

/-- The coefficient before the `k`th in a table of coefficients. -/
def prevCoeff {n : ℕ} (p : Fin (n + 1) → ℤ) (k : Fin (n + 1)) : ℤ :=
  if h : (k : ℕ) = 0 then 0 else p ⟨k - 1, by omega⟩

/-- Multiplication of a polynomial by `t - j`. -/
def linC {n : ℕ} (p : Fin (n + 1) → ℤ) (j : ℕ) : Cnt (Fin (n + 1) → ℤ) :=
  tabC (n + 1) fun k => do
    let t ← mulZ j (p k)
    subZ (prevCoeff p k) t

/-- The coefficients of `∏_{j ≠ i} (t - j)` and the integer `∏_{j ≠ i} (i - j)`, for `j < m`. -/
def nodeC (n i : ℕ) : ℕ → Cnt ((Fin (n + 1) → ℤ) × ℤ)
  | 0 => do
    let p ← tabC (n + 1) fun k => pure (if (k : ℕ) = 0 then 1 else 0)
    pure (p, 1)
  | m + 1 => do
    let r ← nodeC n i m
    let e ← eqN m i
    if e then pure r else do
      let p ← linC r.1 m
      let d ← subZ i m
      let w ← mulZ r.2 d
      pure (p, w)

lemma nodeC_val (n i : ℕ) : ∀ m, (∀ k : Fin (n + 1), (nodeC n i m).val.1 k = (nodeNum i m).coeff k) ∧
    (nodeC n i m).val.2 = nodeDen i m
  | 0 => by
    refine ⟨fun k => ?_, by simp [nodeC, nodeDen]⟩
    simp [nodeC, nodeNum, Polynomial.coeff_one]
  | m + 1 => by
    obtain ⟨h1, h2⟩ := nodeC_val n i m
    by_cases h : m = i
    · subst h
      have hv : (nodeC n m (m + 1)).val = (nodeC n m m).val := by simp [nodeC, eqN]
      rw [hv, nodeNum_succ_self, nodeDen_succ_self]
      exact ⟨h1, h2⟩
    · have hv : (nodeC n i (m + 1)).val = ((linC (nodeC n i m).val.1 m).val,
          (nodeC n i m).val.2 * ((i : ℤ) - m)) := by simp [nodeC, eqN, h]
      rw [hv, nodeNum_succ h, nodeDen_succ h, h2]
      refine ⟨fun k => ?_, rfl⟩
      simp only [linC, tabC_val, val_bind, mulZ_val, subZ_val, prevCoeff]
      rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C, h1 k]
      by_cases hk : (k : ℕ) = 0
      · rw [dif_pos hk, hk, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero]
        ring
      · rw [dif_neg hk, h1]
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
        simp only [hk', Nat.succ_eq_add_one, Nat.add_sub_cancel, Polynomial.coeff_mul_X]
        ring

/-- For `c ≥ 1` and `m ≤ c` the product of the factors `t - j` with `j < m` and `j ≠ i` has
coefficients of magnitude at most `c^m`. -/
lemma abs_nodeNum_le' {c : ℤ} (hc : 1 ≤ c) (i m : ℕ) (hm : (m : ℤ) ≤ c) (k : ℕ) :
    |(nodeNum i m).coeff k| ≤ c ^ m := by
  induction m generalizing k with
  | zero =>
    simp only [nodeNum, Finset.range_zero, Finset.erase_empty, Finset.prod_empty, pow_zero,
      Polynomial.coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    push_cast at hm
    have hc0 : 0 ≤ c := by omega
    have ih' : ∀ k, |(nodeNum i m).coeff k| ≤ c ^ m := ih (by omega)
    have h1 : c ^ m ≤ c ^ (m + 1) := pow_le_pow_right₀ hc (Nat.le_succ m)
    by_cases h : m = i
    · subst h
      rw [nodeNum_succ_self]
      exact (ih' k).trans h1
    · have hX : |(nodeNum i m * X).coeff k| ≤ c ^ m := by
        rcases k with _ | k
        · rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero, abs_zero]
          exact pow_nonneg hc0 m
        · rw [Polynomial.coeff_mul_X]; exact ih' k
      have hm' : |(nodeNum i m).coeff k * (m : ℤ)| ≤ c ^ m * (c - 1) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg m)]
        exact mul_le_mul (ih' k) (by omega) (by omega) (pow_nonneg hc0 m)
      have e : (nodeNum i (m + 1)).coeff k =
          (nodeNum i m * X).coeff k - (nodeNum i m).coeff k * (m : ℤ) := by
        rw [nodeNum_succ h, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
      have h3 := abs_sub ((nodeNum i m * X).coeff k) ((nodeNum i m).coeff k * (m : ℤ))
      have h4 : c ^ (m + 1) = c ^ m + c ^ m * (c - 1) := by ring
      rw [e, h4]
      exact h3.trans (add_le_add hX hm')

lemma abs_nodeNum_le (n i m : ℕ) (hm : m ≤ n + 1) (k : ℕ) :
    |(nodeNum i m).coeff k| ≤ (n + 1 : ℤ) ^ m :=
  abs_nodeNum_le' (by omega) i m (by omega) k

lemma abs_nodeDen_le {n i : ℕ} (hi : i ≤ n) : ∀ m, m ≤ n + 1 → |nodeDen i m| ≤ (n + 1 : ℤ) ^ m
  | 0, _ => by simp [nodeDen]
  | m + 1, hm => by
    have ih := abs_nodeDen_le hi m (by omega)
    have h1 : (n + 1 : ℤ) ^ m ≤ (n + 1 : ℤ) ^ (m + 1) :=
      pow_le_pow_right₀ (by omega) (Nat.le_succ m)
    by_cases h : m = i
    · subst h
      rw [nodeDen_succ_self]
      exact ih.trans h1
    · rw [nodeDen_succ h, abs_mul, pow_succ]
      exact mul_le_mul ih (abs_le.2 ⟨by omega, by omega⟩) (abs_nonneg _) (by positivity)

/-- The factorial, by successive products. -/
def factC : ℕ → Cnt ℤ
  | 0 => pure 1
  | n + 1 => do
    let f ← factC n
    mulZ (n + 1 : ℕ) f

lemma factC_val : ∀ n, (factC n).val = n.factorial
  | 0 => rfl
  | n + 1 => by simp [factC, factC_val n, Nat.factorial_succ]

/-! ### The test -/

/-- The matrix `t I + S`. -/
def shiftC {n : ℕ} (G : DM n n) (t : ℕ) : Cnt (Fin n → Fin n → ℚ × ℚ) :=
  tab2C n n fun i j => do
    let e ← eqN i j
    let r ← addZ (G i j).1 (if e then t else 0)
    pure ((r : ℚ), ((G i j).2 : ℚ))

/-- **The exact positivity test**: `det (t I + S)` at `t = 0, …, n` by Gaussian elimination, then
the coefficients of this polynomial, multiplied by `n!`, by Lagrange interpolation, and their
signs. -/
def detTestC {n : ℕ} (G : DM n n) : Cnt Bool := do
  let f ← factC n
  let s ← tabC (n + 1) fun t => do
    let H ← shiftC G t
    let d ← detC n H
    let b ← nodeC n t (n + 1)
    let u ← quoZ f b.2
    let w ← mulZ u d.1.num
    pure (w, b.1)
  allC (n + 1) fun k => do
    let c ← sumZC (n + 1) fun t => mulZ (s t).1 ((s t).2 k)
    leZ 0 c

/-- The entries of `t I + S` as Gaussian integers. -/
def shiftG {n : ℕ} (G : DM n n) (t : ℕ) : Matrix (Fin n) (Fin n) GaussianInt :=
  Matrix.of fun i j => ⟨(G i j).1 + if i = j then (t : ℤ) else 0, (G i j).2⟩

lemma castM_shiftC {n : ℕ} (G : DM n n) (t : ℕ) :
    castM (shiftC G t).val = (shiftG G t).map GaussianInt.toComplex := by
  ext i j
  simp only [castM, shiftC, tab2C_val, val_bind, val_pure, eqN, addZ_val, Matrix.of_apply,
    Matrix.map_apply, shiftG, GaussianInt.toComplex_def', toCx, decide_eq_true_eq, Fin.val_inj]
  split_ifs <;> push_cast <;> rfl

lemma shiftG_map {n : ℕ} (G : DM n n) (t : ℕ) :
    (shiftG G t).map GaussianInt.toComplex =
      ((t : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + toC 0 G := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [shiftG, GaussianInt.toComplex_def', gdv]; ring
  · simp [shiftG, GaussianInt.toComplex_def', gdv, h]

/-- The bound on the magnitude of the entries of `t I + S`, `t ≤ n`, when the real and imaginary
parts of the entries of `S` are at most `M₀`. -/
def entryB (n M₀ : ℕ) : ℕ := 2 * M₀ + n + 1

lemma norm_shiftG_le {n M₀ : ℕ} {G : DM n n} (hG : ∀ i j, |(G i j).1| ≤ M₀ ∧ |(G i j).2| ≤ M₀)
    {t : ℕ} (ht : t ≤ n) (i j : Fin n) :
    ‖GaussianInt.toComplex (shiftG G t i j)‖ ≤ entryB n M₀ := by
  obtain ⟨h1, h2⟩ := hG i j
  have h1' : |((G i j).1 : ℝ)| ≤ M₀ := by exact_mod_cast h1
  have h2' : |((G i j).2 : ℝ)| ≤ M₀ := by exact_mod_cast h2
  have ht' : (t : ℝ) ≤ n := by exact_mod_cast ht
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [shiftG, Matrix.of_apply, GaussianInt.re_toComplex, GaussianInt.im_toComplex, entryB]
  push_cast
  have h3 : |((G i j).1 : ℝ) + if i = j then (t : ℝ) else 0| ≤ M₀ + n := by
    refine (abs_add_le _ _).trans (add_le_add h1' ?_)
    split_ifs
    · rwa [abs_of_nonneg (Nat.cast_nonneg t)]
    · simp
  linarith

section Correct

variable {n : ℕ} (G : DM n n)

/-- The integer `det (t I + S)`. -/
def detVal (t : ℕ) : ℤ := (detC n (shiftC G t).val).val.1.num

lemma detVal_spec (hS : (toC 0 G).IsHermitian) {M₀ : ℕ}
    (hG : ∀ i j, |(G i j).1| ≤ M₀ ∧ |(G i j).2| ≤ M₀) {t : ℕ} (ht : t ≤ n) :
    (shiftPoly hS).eval (t : ℝ) = detVal G t ∧
      |detVal G t| ≤ minorB (entryB n M₀) n := by
  obtain ⟨D, hD, hm⟩ := minorForm_init (shiftG G t) (norm_shiftG_le hG ht)
  have hdet := detC_val n (shiftC G t).val
  rw [castM_shiftC] at hdet
  have hp := det_shift hS (t : ℝ)
  rw [← shiftG_map, ← hdet] at hp
  have hint : IntB (minorB (entryB n M₀) n) ((shiftG G t).map GaussianInt.toComplex).det := by
    have hd : ((shiftG G t).map GaussianInt.toComplex).det =
        GaussianInt.toComplex (shiftG G t).det := by rw [RingHom.map_det]; rfl
    rw [hd]
    refine intB_of_gaussian _ ?_
    have h := Matrix.det_le (A := (shiftG G t).map GaussianInt.toComplex)
      (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) (x := (entryB n M₀ : ℝ))
      fun i j => norm_shiftG_le hG ht i j
    rw [hd] at h
    simpa [minorB] using h
  obtain ⟨a, b, hab, ha, -⟩ := hint
  rw [← hdet] at hab
  have e1 := congrArg Complex.re hab
  have e2 := congrArg Complex.re hp
  rw [toCx_re] at e1 e2
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.ofReal_re] at e1 e2
  have e3 : (detC n (shiftC G t).val).val.1 = (a : ℚ) := by exact_mod_cast e1
  have e4 : detVal G t = a := by unfold detVal; rw [e3, Rat.num_intCast]
  rw [e4]
  refine ⟨?_, ha⟩
  rw [← e2, e3]
  push_cast
  rfl

/-- The accepted condition of the test. -/
lemma detTestC_val : (detTestC G).val = decide (∀ k : Fin (n + 1),
    0 ≤ ∑ t ∈ Finset.range (n + 1), (n.factorial / nodeDen t (n + 1)) * detVal G t *
      (nodeNum t (n + 1)).coeff k) := by
  simp only [detTestC, val_bind, allC_val, tabC_val, sumZC_val, leZ_val, mulZ_val, val_pure,
    quoZ_val, factC_val, decide_eq_true_eq, (nodeC_val n _ (n + 1)).1, (nodeC_val n _ (n + 1)).2]
  congr 1
  apply propext
  refine forall_congr' fun k => ?_
  rw [Finset.sum_range]
  rfl

/-- **The test decides positive semidefiniteness**, singular matrices included, for a Hermitian matrix
of Gaussian integers. A dyadic matrix is tested after its denominators are cleared. -/
theorem detTestC_iff (hS : (toC 0 G).IsHermitian) :
    (detTestC G).val = true ↔ (toC 0 G).PosSemidef := by
  obtain ⟨w, hw⟩ := exists_bnd G
  have hG : ∀ i j, |(G i j).1| ≤ ((2 ^ w : ℕ) : ℤ) ∧ |(G i j).2| ≤ ((2 ^ w : ℕ) : ℤ) :=
    fun i j => ⟨by push_cast; exact (hw i j).1.le, by push_cast; exact (hw i j).2.le⟩
  have hdeg : (shiftPoly hS).natDegree ≤ n := by
    rw [natDegree_shiftPoly, Fintype.card_fin]
  have hc := factorial_mul_coeff hdeg (detVal G) fun i hi => (detVal_spec G hS hG hi).1
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [detTestC_val, decide_eq_true_iff, posSemidef_iff_coeff_nonneg hS]
  constructor
  · intro h k
    rcases le_or_gt k n with hk | hk
    · have h1 := h ⟨k, by omega⟩
      have h2 : (0 : ℝ) ≤ n.factorial * (shiftPoly hS).coeff k := by
        rw [hc k]; exact_mod_cast h1
      exact nonneg_of_mul_nonneg_right h2 hf
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk)]
  · intro h k
    have h2 := mul_nonneg hf.le (h k)
    rw [hc k] at h2
    exact_mod_cast h2

end Correct

/-! ### The bit cost -/

section Cost

/-- The bound on the terms of the interpolation. -/
def termB (n B : ℕ) : ℕ := n.factorial * B * (n + 1) ^ (n + 1)

/-- The bit length of the numbers in the interpolation. -/
def lenB (n B : ℕ) : ℕ := Nat.size (n + 1) + Nat.size (termB n B)

/-- The charge of one operation of the test. -/
def unitB (n B : ℕ) : ℕ := Psd.cQ (60 * ratSize B + lenB n B)

lemma lt_two_pow_lenB {n B : ℕ} {x : ℕ} (h : x ≤ termB n B ∨ x ≤ n + 1) : x < 2 ^ lenB n B := by
  have h1 := Nat.lt_size_self (n + 1)
  have h2 := Nat.lt_size_self (termB n B)
  unfold lenB
  rcases h with h | h
  · exact lt_of_le_of_lt h (h2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · exact lt_of_le_of_lt h (h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

lemma absZ_lt {n B : ℕ} {a : ℤ} {x : ℕ} (ha : |a| ≤ x) (h : x ≤ termB n B ∨ x ≤ n + 1) :
    |a| < 2 ^ lenB n B :=
  lt_of_le_of_lt ha (by exact_mod_cast lt_two_pow_lenB h)

lemma opZ_le {n B : ℕ} {a b : ℤ} {x y : ℕ} (ha : |a| ≤ x) (hb : |b| ≤ y)
    (hx : x ≤ termB n B ∨ x ≤ n + 1) (hy : y ≤ termB n B ∨ y ≤ n + 1) :
    cN a.natAbs b.natAbs ≤ unitB n B :=
  (cZ_le (absZ_lt ha hx) (absZ_lt hb hy)).trans
    ((cB_le_cQ _).trans (Psd.cQ_mono (by omega)))

lemma opN_le {n B x y : ℕ} (hx : x ≤ n + 1) (hy : y ≤ n + 1) : cN x y ≤ unitB n B :=
  (cN_le_cB (lt_two_pow_lenB (B := B) (Or.inr hx)) (lt_two_pow_lenB (Or.inr hy))).trans
    ((cB_le_cQ _).trans (Psd.cQ_mono (by omega)))

lemma one_le_unitB (n B : ℕ) : 1 ≤ unitB n B := one_le_cQ _

variable {n B : ℕ} (hB : 1 ≤ B)
include hB

lemma pow_le_termB : (n + 1) ^ (n + 1) ≤ termB n B :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos n.factorial_pos hB)

omit hB in
lemma le_termB : B ≤ termB n B := by
  unfold termB
  calc B = 1 * B * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ n.factorial_pos) (Nat.one_le_pow _ _ (by omega))

lemma fact_le_termB : n.factorial ≤ termB n B := by
  unfold termB
  calc n.factorial = n.factorial * 1 * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hB) (Nat.one_le_pow _ _ (by omega))

lemma factC_cost_le : ∀ m, m ≤ n → (factC m).cost ≤ m * unitB n B
  | 0, _ => by simp [factC]
  | m + 1, hm => by
    have ih := factC_cost_le m (by omega)
    have h1 : cN (((m + 1 : ℕ) : ℤ)).natAbs ((m.factorial : ℕ) : ℤ).natAbs ≤ unitB n B :=
      opZ_le (x := m + 1) (y := n.factorial) (abs_of_nonneg (Int.natCast_nonneg _)).le
        (by simpa using Nat.factorial_le (by omega : m ≤ n)) (Or.inr (by omega))
        (Or.inl (fact_le_termB hB))
    simp only [factC, cost_bind, mulZ_cost, factC_val]
    rw [Nat.succ_mul]
    omega

lemma nodeC_cost_le {i : ℕ} (hi : i ≤ n) : ∀ m, m ≤ n + 1 →
    (nodeC n i m).cost ≤ (6 * m + 1) * (n + 1) * unitB n B
  | 0, _ => by
    have hU := one_le_unitB n B
    simp only [nodeC, cost_bind, cost_pure, tabC_cost, Finset.sum_const_zero, zero_add, add_zero,
      mul_zero, one_mul]
    exact Nat.le_mul_of_pos_right _ hU
  | m + 1, hm => by
    have ih := nodeC_cost_le hi m (by omega)
    obtain ⟨hv1, hv2⟩ := nodeC_val n i m
    have hU := one_le_unitB n B
    have hpow : ((n + 1) ^ m : ℕ) ≤ termB n B :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans (pow_le_termB hB)
    have hnum : ∀ k : Fin (n + 1), |(nodeC n i m).val.1 k| ≤ (((n + 1) ^ m : ℕ) : ℤ) := fun k => by
      rw [hv1]; push_cast; exact abs_nodeNum_le n i m (by omega) k
    have hden : |(nodeC n i m).val.2| ≤ (((n + 1) ^ m : ℕ) : ℤ) := by
      rw [hv2]; push_cast; exact abs_nodeDen_le hi m (by omega)
    have hp1 : 1 ≤ (n + 1) ^ m := Nat.one_le_pow _ _ (by omega)
    -- the products `j p_k` are again bounded, since `j ≤ n`
    have hpow' : ((n + 1) ^ (m + 1) : ℕ) ≤ termB n B :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans (pow_le_termB hB)
    have hmul : ∀ k : Fin (n + 1), |(m : ℤ) * (nodeC n i m).val.1 k| ≤
        (((n + 1) ^ (m + 1) : ℕ) : ℤ) := fun k => by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg m), pow_succ, mul_comm]
      have := hnum k
      push_cast at this ⊢
      exact mul_le_mul this (by omega) (by omega) (by positivity)
    have hprev : ∀ k : Fin (n + 1), |prevCoeff (nodeC n i m).val.1 k| ≤ (((n + 1) ^ m : ℕ) : ℤ) :=
      fun k => by
        unfold prevCoeff
        split_ifs
        · rw [abs_zero]; exact Int.natCast_nonneg _
        · exact hnum _
    have c1 : (linC (nodeC n i m).val.1 m).cost ≤ (n + 1) * (2 * unitB n B + 1) := by
      refine tabC_cost_le _ fun k => ?_
      have k1 := opZ_le (a := (m : ℤ)) (x := m) (by simp) (hnum k) (Or.inr (by omega)) (Or.inl hpow)
      have k2 := opZ_le (hprev k) (hmul k) (Or.inl hpow) (Or.inl hpow')
      simp only [cost_bind, mulZ_cost, subZ_cost, mulZ_val]
      omega
    have c2 : cN m i ≤ unitB n B := opN_le (by omega) (by omega)
    have c3 : cN (i : ℤ).natAbs (m : ℤ).natAbs ≤ unitB n B := by
      simp only [Int.natAbs_natCast]; exact opN_le (by omega) (by omega)
    have c4 : cN (nodeC n i m).val.2.natAbs ((i : ℤ) - m).natAbs ≤ unitB n B :=
      opZ_le hden (y := n + 1) (abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩)
        (Or.inl hpow) (Or.inr le_rfl)
    have e : (6 * (m + 1) + 1) * (n + 1) * unitB n B =
        (6 * m + 1) * (n + 1) * unitB n B + 6 * ((n + 1) * unitB n B) := by ring
    have e2 : (n + 1) * (2 * unitB n B + 1) = 2 * ((n + 1) * unitB n B) + (n + 1) := by ring
    have h1 : n + 1 ≤ (n + 1) * unitB n B := Nat.le_mul_of_pos_right _ hU
    have h2 : unitB n B ≤ (n + 1) * unitB n B := Nat.le_mul_of_pos_left _ (by omega)
    simp only [nodeC, cost_bind, eqN]
    split_ifs
    · simp only [cost_pure]; omega
    · simp only [cost_bind, subZ_cost, mulZ_cost, subZ_val, cost_pure]; omega

omit hB in
/-- **The bit cost of the test**: at most `40 (n + 1)⁴` operations, each on numbers whose bit length
is at most a constant multiple of that of the minors of `t I + S`, `t ≤ n`, plus
`O(n log n)` bits for the interpolation. -/
theorem detTestC_cost_le {M₀ : ℕ} (G : DM n n) (hS : (toC 0 G).IsHermitian)
    (hG : ∀ i j, |(G i j).1| ≤ M₀ ∧ |(G i j).2| ≤ M₀) :
    (detTestC G).cost ≤ 40 * (n + 1) ^ 4 * unitB n (minorB (entryB n M₀) n) := by
  set B := minorB (entryB n M₀) n with hBdef
  have hM : 1 ≤ entryB n M₀ := by unfold entryB; omega
  have hB : 1 ≤ B := one_le_minorB hM
  set U := unitB n B with hUdef
  have hU : 1 ≤ U := one_le_unitB n B
  have c1 : (factC n).cost ≤ n * U := factC_cost_le hB n le_rfl
  -- one value of `t`
  have hu : ∀ t : Fin (n + 1), |((n.factorial : ℕ) : ℤ) / nodeDen t (n + 1)| ≤ n.factorial :=
    fun t => by
      refine (Int.abs_ediv_le_abs _ _).trans (le_of_eq ?_)
      exact abs_of_nonneg (Int.natCast_nonneg _)
  have hv : ∀ t : Fin (n + 1), |detVal G t| ≤ B := fun t => (detVal_spec G hS hG (by omega)).2
  have hw : ∀ t : Fin (n + 1), |((n.factorial : ℕ) : ℤ) / nodeDen t (n + 1) * detVal G t| ≤
      ((n.factorial * B : ℕ) : ℤ) := fun t => by
    rw [abs_mul]; push_cast
    exact mul_le_mul (hu t) (hv t) (abs_nonneg _) (by positivity)
  have hfB : n.factorial * B ≤ termB n B := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hstep : ∀ t : Fin (n + 1), (do
      let H ← shiftC G t
      let d ← detC n H
      let b ← nodeC n t (n + 1)
      let u ← quoZ (factC n).val b.2
      let w ← mulZ u d.1.num
      pure (w, b.1) : Cnt (ℤ × (Fin (n + 1) → ℤ))).cost ≤ 34 * (n + 1) ^ 3 * U := by
    intro t
    have ht : (t : ℕ) ≤ n := by omega
    have k1 : (shiftC G t).cost ≤ n * (n * (2 * U + 1) + 1) := by
      refine tab2C_cost_le _ fun i j => ?_
      have hn1 : 1 ≤ n := by have := i.isLt; omega
      have hMB : M₀ ≤ termB n B := by
        have h1 : entryB n M₀ ≤ B := by
          rw [hBdef]; unfold minorB
          exact (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ n.factorial_pos)
        have h2 := le_termB (n := n) (B := B)
        unfold entryB at h1; omega
      have o1 : cN i j ≤ U := opN_le (by omega) (by omega)
      have o2 : ∀ e : Bool, cN (G i j).1.natAbs (if e then ((t : ℕ) : ℤ) else 0).natAbs ≤ U :=
        fun e => opZ_le (hG i j).1 (y := n) (by split_ifs <;> simp [ht]) (Or.inl hMB)
          (Or.inr (by omega))
      have o3 := o2 (decide ((i : ℕ) = j))
      simp only [cost_bind, eqN, addZ_cost, cost_pure]
      omega
    have k2 : (detC n (shiftC G t).val).cost ≤ 21 * n ^ 3 * U := by
      have h1 := minorForm_init (shiftG G t) (norm_shiftG_le hG ht)
      rw [← castM_shiftC] at h1
      have h2 := detC_cost_le hM n 0 _ h1 (by omega : 0 + n ≤ n)
      rw [← hBdef] at h2
      exact h2.trans (Nat.mul_le_mul_left _ (Psd.cQ_mono (by omega)))
    have k3 : (nodeC n t (n + 1)).cost ≤ (6 * (n + 1) + 1) * (n + 1) * U :=
      nodeC_cost_le hB ht (n + 1) le_rfl
    have k4 : cN (factC n).val.natAbs (nodeC n t (n + 1)).val.2.natAbs ≤ U := by
      rw [factC_val, (nodeC_val n t (n + 1)).2]
      refine opZ_le (x := n.factorial) (by simp) (y := (n + 1) ^ (n + 1)) ?_
        (Or.inl (fact_le_termB hB)) (Or.inl (pow_le_termB hB))
      push_cast; exact abs_nodeDen_le ht (n + 1) le_rfl
    have k5 : cN ((factC n).val / (nodeC n t (n + 1)).val.2).natAbs
        (detC n (shiftC G t).val).val.1.num.natAbs ≤ U := by
      rw [factC_val, (nodeC_val n t (n + 1)).2]
      exact opZ_le (hu t) (hv t) (Or.inl (fact_le_termB hB)) (Or.inl le_termB)
    simp only [cost_bind, quoZ_cost, mulZ_cost, quoZ_val, cost_pure]
    have e1 : n * (n * (2 * U + 1) + 1) ≤ 4 * n ^ 2 * U := by
      have a1 : n ^ 2 ≤ n ^ 2 * U := Nat.le_mul_of_pos_right _ hU
      have a2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
      calc n * (n * (2 * U + 1) + 1) = 2 * (n ^ 2 * U) + n ^ 2 + n := by ring
        _ ≤ 4 * (n ^ 2 * U) := by omega
        _ = 4 * n ^ 2 * U := by ring
    have e2 : 4 * n ^ 2 * U + 21 * n ^ 3 * U + (6 * (n + 1) + 1) * (n + 1) * U + 2 * U ≤
        34 * (n + 1) ^ 3 * U := by
      calc _ = (4 * n ^ 2 + 21 * n ^ 3 + (6 * (n + 1) + 1) * (n + 1) + 2) * U := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith [sq_nonneg n, Nat.zero_le (n ^ 3)])
    omega
  have c2 := tabC_cost_le _ hstep
  -- the coefficients
  have c3 : ∀ s : Fin (n + 1) → ℤ × (Fin (n + 1) → ℤ),
      (∀ t, |(s t).1| ≤ ((n.factorial * B : ℕ) : ℤ)) →
      (∀ t k, |(s t).2 k| ≤ (((n + 1) ^ (n + 1) : ℕ) : ℤ)) →
      (allC (n + 1) fun k => do
        let c ← sumZC (n + 1) fun t => mulZ (s t).1 ((s t).2 k)
        leZ 0 c).cost ≤ (n + 1) * ((n + 1) * (2 * U) + U) := by
    intro s h1 h2
    have hterm : ∀ k t, |(mulZ (s t).1 ((s t).2 k)).val| < 2 ^ Nat.size (termB n B) := fun k t => by
      have h3 : |(s t).1 * (s t).2 k| ≤ ((termB n B : ℕ) : ℤ) := by
        rw [abs_mul]; unfold termB; push_cast
        have a := h1 t; have b := h2 t k
        push_cast at a b
        exact mul_le_mul a b (abs_nonneg _) (by positivity)
      exact lt_of_le_of_lt h3 (by exact_mod_cast Nat.lt_size_self (termB n B))
    have hZ : (n + 1) * 2 ^ Nat.size (termB n B) ≤ 2 ^ lenB n B := by
      unfold lenB; rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.lt_size_self (n + 1)).le
    have hcU : cB (lenB n B) ≤ U := (cB_le_cQ _).trans (Psd.cQ_mono (by omega))
    refine (allC_cost_le _ _).trans ?_
    calc _ ≤ ∑ _k : Fin (n + 1), ((n + 1) * (2 * U) + U) := Finset.sum_le_sum fun k _ => ?_
      _ = _ := by simp
    have a1 := sumZC_cost_le (n + 1) (fun t => mulZ (s t).1 ((s t).2 k)) (hterm k) (B := U)
      (fun t => opZ_le (h1 t) (h2 t k) (Or.inl hfB) (Or.inl (pow_le_termB hB))) hZ
    have a2 : cN (0 : ℤ).natAbs (sumZC (n + 1) fun t => mulZ (s t).1 ((s t).2 k)).val.natAbs ≤ U :=
      (cZ_le (by simp) (abs_sumZC_lt _ (hterm k) hZ)).trans hcU
    simp only [cost_bind, leZ_cost]
    have a3 : (n + 1) * (U + cB (lenB n B)) ≤ (n + 1) * (2 * U) := Nat.mul_le_mul_left _ (by omega)
    omega
  have c4 := c3 (fun t : Fin (n + 1) => (((n.factorial : ℕ) : ℤ) / nodeDen t (n + 1) * detVal G t,
    (nodeC n t (n + 1)).val.1)) hw fun t k => by
      show |(nodeC n t (n + 1)).val.1 k| ≤ _
      rw [(nodeC_val n t (n + 1)).1 k]; push_cast
      exact abs_nodeNum_le n t (n + 1) le_rfl k
  have hs : (tabC (n + 1) fun t => do
      let H ← shiftC G t
      let d ← detC n H
      let b ← nodeC n t (n + 1)
      let u ← quoZ (factC n).val b.2
      let w ← mulZ u d.1.num
      pure (w, b.1) : Cnt (Fin (n + 1) → ℤ × (Fin (n + 1) → ℤ))).val = fun t : Fin (n + 1) =>
      (((n.factorial : ℕ) : ℤ) / nodeDen t (n + 1) * detVal G t, (nodeC n t (n + 1)).val.1) := by
    funext t
    simp only [tabC_val, val_bind, val_pure, quoZ_val, mulZ_val, factC_val,
      (nodeC_val n t (n + 1)).2]
    rfl
  have htot : (detTestC G).cost ≤ n * U + ((n + 1) * (34 * (n + 1) ^ 3 * U + 1) +
      (n + 1) * ((n + 1) * (2 * U) + U)) := by
    unfold detTestC
    rw [cost_bind, cost_bind, hs]
    exact Nat.add_le_add c1 (Nat.add_le_add c2 c4)
  refine htot.trans ?_
  have h1 : n + 1 ≤ (n + 1) * U := Nat.le_mul_of_pos_right _ hU
  calc n * U + ((n + 1) * (34 * (n + 1) ^ 3 * U + 1) + (n + 1) * ((n + 1) * (2 * U) + U))
      = (n + 34 * (n + 1) ^ 4 + 2 * (n + 1) ^ 2 + (n + 1)) * U + (n + 1) := by ring
    _ ≤ (n + 34 * (n + 1) ^ 4 + 2 * (n + 1) ^ 2 + (n + 1)) * U + (n + 1) * U := by omega
    _ = (n + 34 * (n + 1) ^ 4 + 2 * (n + 1) ^ 2 + 2 * (n + 1)) * U := by ring
    _ ≤ 40 * (n + 1) ^ 4 * U := Nat.mul_le_mul_right _ (by
        have a1 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
        have a2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega)

end Cost

end Graded.Paper.DeterminantTest
