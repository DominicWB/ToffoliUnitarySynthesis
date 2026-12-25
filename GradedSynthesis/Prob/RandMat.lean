import GradedSynthesis.Prob.FinLaw
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Random matrices on finite laws: covariances and the two-sided variance norm

For a finite law `μ` and a matrix-valued random variable `Z : Ω → Matrix m n ℂ`:

* `covL μ Z = 𝔼 Z Zᴴ`, `covR μ Z = 𝔼 Zᴴ Z` (left and right covariances);
* `nu μ Z = max ‖𝔼 ZZᴴ‖^{1/2} ‖𝔼 ZᴴZ‖^{1/2}`, the two-sided variance norm `ν`;
* `covV μ Z = 𝔼 vec(Z) vec(Z)ᴴ` (the entry covariance, a `(m×n) × (m×n)` matrix) and
  `vH μ Z = ‖covV μ Z‖^{1/2}`, the covariance parameter `v` of Brailovskaya–van Handel.

All norms are `L2` operator norms (`Matrix.Norms.L2Operator`).

The lemmas below give properties of `ν`, including the triangle inequality, deterministic
multipliers, adjoints, independent centred sums (cross terms vanish), and the matrix
Cauchy–Schwarz inequality with an arbitrarily dependent middle factor.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

variable {Ω : Type*} [Fintype Ω] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- Left covariance `𝔼 Z Zᴴ`. -/
noncomputable def covL (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) : Matrix m m ℂ :=
  μ.EM fun ω => Z ω * (Z ω)ᴴ

/-- Right covariance `𝔼 Zᴴ Z`. -/
noncomputable def covR (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) : Matrix n n ℂ :=
  μ.EM fun ω => (Z ω)ᴴ * Z ω

/-- The two-sided variance norm `ν(Z) = max(‖𝔼ZZᴴ‖^{1/2}, ‖𝔼ZᴴZ‖^{1/2})`. -/
noncomputable def nu (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) : ℝ :=
  max (Real.sqrt ‖covL μ Z‖) (Real.sqrt ‖covR μ Z‖)

/-- Vectorisation of a matrix as a column. -/
def vecM (A : Matrix m n ℂ) : Matrix (m × n) Unit ℂ := Matrix.of fun p _ => A p.1 p.2

/-- The entry covariance `𝔼 vec(Z) vec(Z)ᴴ`. -/
noncomputable def covV (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) : Matrix (m × n) (m × n) ℂ :=
  μ.EM fun ω => vecM (Z ω) * (vecM (Z ω))ᴴ

/-- The covariance parameter `v(Z) = ‖Cov(vec Z)‖^{1/2}`. -/
noncomputable def vH (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) : ℝ := Real.sqrt ‖covV μ Z‖

/-- `Z` is centred under `μ`. -/
def Centred (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) : Prop := μ.EM Z = 0

/-- `Z` is bounded by `R` on the support of `μ`. -/
def BddOn (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) (R : ℝ) : Prop :=
  ∀ ω, μ.w ω ≠ 0 → ‖Z ω‖ ≤ R

/-! ### Operator-norm tools and stacking

The variance norm is computed by *stacking*: with `R = [√w_ω Z_ω]_ω` (a `m × (Ω × n)` matrix),
`𝔼 ZZᴴ = R Rᴴ`, so `‖𝔼 ZZᴴ‖^{1/2} = ‖R‖` (C*-identity). Stacking is linear in `Z`, deterministic
multipliers act on `R` by left multiplication and by a block-diagonal right factor, and
`𝔼 Z B Z' = R_Z · diag(B_ω) · R_{Z'ᴴ}ᴴ`; all calculus rules then reduce to submultiplicativity and
the bound `‖diag(B_ω)‖ ≤ max ‖B_ω‖`. -/

section Stack

variable {p q k l : Type*}

/-- An operator-norm bound from a bound on squared Euclidean norms. -/
lemma opNorm_le_of_sumSq [Fintype p] [Fintype q] [DecidableEq q] {A : Matrix p q ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : q → ℂ, ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖v j‖ ^ 2) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have h1 : ‖(toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x‖ ^ 2 ≤
      (c * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact h (WithLp.ofLp x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

lemma sumSq_mulVec_le [Fintype p] [Fintype q] [DecidableEq q] (A : Matrix p q ℂ) (v : q → ℂ) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- C*-identity in the form `‖R Rᴴ‖ = ‖R‖²`. -/
lemma norm_mul_conjTranspose_self [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (R : Matrix p q ℂ) : ‖R * Rᴴ‖ = ‖R‖ * ‖R‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Rᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
  exact h

lemma opNorm_one_le [Fintype p] [DecidableEq p] : ‖(1 : Matrix p p ℂ)‖ ≤ 1 :=
  opNorm_le_of_sumSq zero_le_one fun v => by simp

lemma opNorm_le_one_of_unitary [Fintype p] [DecidableEq p] {U : Matrix p p ℂ} (hU : U ∈ Matrix.unitaryGroup p ℂ) :
    ‖U‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').1 hU] at h1
  have h2 : ‖U‖ * ‖U‖ ≤ 1 := h1 ▸ opNorm_one_le
  nlinarith [norm_nonneg U]

/-- Block-diagonal matrix with blocks `B ω`. -/
def bdiag [DecidableEq Ω] (B : Ω → Matrix k l ℂ) : Matrix (Ω × k) (Ω × l) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then B x.1 x.2 y.2 else 0

lemma bdiag_mulVec [DecidableEq Ω] [Fintype l] (B : Ω → Matrix k l ℂ) (v : Ω × l → ℂ) (ω : Ω) (a : k) :
    (bdiag B *ᵥ v) (ω, a) = (B ω *ᵥ fun b => v (ω, b)) a := by
  simp only [Matrix.mulVec, dotProduct, bdiag, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ω]
  · simp
  · intro ω' _ h
    simp [Ne.symm h]
  · intro h
    exact absurd (Finset.mem_univ ω) h

/-- A block-diagonal matrix has norm at most the largest block norm. -/
lemma norm_bdiag_le [DecidableEq Ω] [Fintype k] [Fintype l] [DecidableEq l] (B : Ω → Matrix k l ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hB : ∀ ω, ‖B ω‖ ≤ L) : ‖bdiag B‖ ≤ L := by
  apply opNorm_le_of_sumSq hL
  intro v
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  simp only [bdiag_mulVec]
  calc ∑ a, ‖(B ω *ᵥ fun b => v (ω, b)) a‖ ^ 2 ≤ ‖B ω‖ ^ 2 * ∑ b, ‖v (ω, b)‖ ^ 2 :=
        sumSq_mulVec_le _ _
    _ ≤ L ^ 2 * ∑ b, ‖v (ω, b)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2)
          (Finset.sum_nonneg fun b _ => by positivity)

/-- Row stacking `[√w_ω Z_ω]_ω`. -/
noncomputable def rowSt (μ : FinLaw Ω) (Z : Ω → Matrix p k ℂ) : Matrix p (Ω × k) ℂ :=
  Matrix.of fun i x => ((Real.sqrt (μ.w x.1) : ℝ) : ℂ) * Z x.1 i x.2

lemma sqrtw_mul_self (μ : FinLaw Ω) (ω : Ω) :
    ((Real.sqrt (μ.w ω) : ℝ) : ℂ) * ((Real.sqrt (μ.w ω) : ℝ) : ℂ) = ((μ.w ω : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (μ.nonneg ω)]

/-- The basic identity: `𝔼[Y W] = R_Y R_{Wᴴ}ᴴ`. -/
lemma EM_mul_eq_rowSt [Fintype k] (μ : FinLaw Ω) (Y : Ω → Matrix p k ℂ) (W : Ω → Matrix k q ℂ) :
    μ.EM (fun ω => Y ω * W ω) = rowSt μ Y * (rowSt μ (fun ω => (W ω)ᴴ))ᴴ := by
  ext i j
  rw [FinLaw.EM_apply]
  simp only [FinLaw.EC, Matrix.mul_apply, rowSt, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
  linear_combination (-(Y ω i b * W ω b j)) * sqrtw_mul_self μ ω

lemma rowSt_add (μ : FinLaw Ω) (Z₁ Z₂ : Ω → Matrix p k ℂ) :
    rowSt μ (fun ω => Z₁ ω + Z₂ ω) = rowSt μ Z₁ + rowSt μ Z₂ := by
  ext i x
  simp [rowSt, mul_add]

lemma rowSt_sum {ι : Type*} (μ : FinLaw Ω) (s : Finset ι) (Z : ι → Ω → Matrix p k ℂ) :
    rowSt μ (fun ω => ∑ i ∈ s, Z i ω) = ∑ i ∈ s, rowSt μ (Z i) := by
  ext i x
  simp [rowSt, Matrix.sum_apply, Finset.mul_sum]

lemma rowSt_smul (μ : FinLaw Ω) (c : ℂ) (Z : Ω → Matrix p k ℂ) :
    rowSt μ (fun ω => c • Z ω) = c • rowSt μ Z := by
  ext i x
  simp only [rowSt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma rowSt_mul_left [Fintype p] (μ : FinLaw Ω) (A : Matrix l p ℂ) (Z : Ω → Matrix p k ℂ) :
    rowSt μ (fun ω => A * Z ω) = A * rowSt μ Z := by
  ext i x
  simp only [rowSt, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma rowSt_mul_bdiag [DecidableEq Ω] [Fintype k] (μ : FinLaw Ω) (Y : Ω → Matrix p k ℂ)
    (C : Ω → Matrix k q ℂ) : rowSt μ (fun ω => Y ω * C ω) = rowSt μ Y * bdiag C := by
  ext i x
  obtain ⟨ω, c⟩ := x
  simp only [rowSt, bdiag, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ω]
  · simp only [if_true]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  · intro ω' _ h
    simp [h]
  · intro h
    exact absurd (Finset.mem_univ ω) h

lemma norm_rowSt_mul_le [DecidableEq Ω] [Fintype l] [Fintype p] [DecidableEq p] [Fintype k]
    [DecidableEq k] [Fintype q] [DecidableEq q] (μ : FinLaw Ω) (A : Matrix l p ℂ)
    (Z : Ω → Matrix p k ℂ) (B : Matrix k q ℂ) :
    ‖rowSt μ (fun ω => A * Z ω * B)‖ ≤ ‖A‖ * ‖B‖ * ‖rowSt μ Z‖ := by
  rw [rowSt_mul_bdiag μ (fun ω => A * Z ω) (fun _ => B), rowSt_mul_left]
  calc ‖A * rowSt μ Z * bdiag (fun _ : Ω => B)‖
        ≤ ‖A * rowSt μ Z‖ * ‖bdiag (fun _ : Ω => B)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖A‖ * ‖rowSt μ Z‖ * ‖B‖ := by
        gcongr
        · exact Matrix.l2_opNorm_mul _ _
        · exact norm_bdiag_le _ (norm_nonneg B) fun _ => le_rfl
    _ = ‖A‖ * ‖B‖ * ‖rowSt μ Z‖ := by ring

end Stack

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
lemma covL_eq_rowSt (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) :
    covL μ Z = rowSt μ Z * (rowSt μ Z)ᴴ := by
  unfold covL
  rw [EM_mul_eq_rowSt]
  simp only [Matrix.conjTranspose_conjTranspose]

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
lemma covR_eq_covL (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) :
    covR μ Z = covL μ (fun ω => (Z ω)ᴴ) := by
  simp [covR, covL]

lemma sqrt_norm_covL [DecidableEq Ω] (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) :
    Real.sqrt ‖covL μ Z‖ = ‖rowSt μ Z‖ := by
  rw [covL_eq_rowSt, norm_mul_conjTranspose_self, Real.sqrt_mul_self (norm_nonneg _)]

lemma nu_eq_rowSt [DecidableEq Ω] (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) :
    nu μ Z = max ‖rowSt μ Z‖ ‖rowSt μ (fun ω => (Z ω)ᴴ)‖ := by
  rw [nu, covR_eq_covL, sqrt_norm_covL, sqrt_norm_covL]

/-- Expectation is a contraction in operator norm. -/
lemma norm_EM_le {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q] (μ : FinLaw Ω)
    (f : Ω → Matrix p q ℂ) {c : ℝ} (h : ∀ ω, μ.w ω ≠ 0 → ‖f ω‖ ≤ c) : ‖μ.EM f‖ ≤ c := by
  unfold FinLaw.EM
  calc ‖∑ ω, ((μ.w ω : ℝ) : ℂ) • f ω‖ ≤ ∑ ω, ‖((μ.w ω : ℝ) : ℂ) • f ω‖ := norm_sum_le _ _
    _ ≤ ∑ ω, μ.w ω * c := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (μ.nonneg ω)]
        by_cases hw : μ.w ω = 0
        · simp [hw]
        · exact mul_le_mul_of_nonneg_left (h ω hw) (μ.nonneg ω)
    _ = c := by rw [← Finset.sum_mul, μ.sum_one, one_mul]

/-! ### The calculus of `ν` -/

lemma nu_nonneg (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) : 0 ≤ nu μ Z :=
  le_max_of_le_left (Real.sqrt_nonneg _)

/-- `ν` is subadditive. (`‖𝔼ZZᴴ‖^{1/2} = sup_{|x|=1} (𝔼‖Zᴴx‖²)^{1/2}` is a supremum of `L²` norms.) -/
lemma nu_add_le (μ : FinLaw Ω) (Z₁ Z₂ : Ω → Matrix m n ℂ) :
    nu μ (Z₁ + Z₂) ≤ nu μ Z₁ + nu μ Z₂ := by
  classical
  rw [nu_eq_rowSt, nu_eq_rowSt, nu_eq_rowSt]
  have h1 : rowSt μ (Z₁ + Z₂) = rowSt μ Z₁ + rowSt μ Z₂ := rowSt_add μ Z₁ Z₂
  have h2 : rowSt μ (fun ω => ((Z₁ + Z₂) ω)ᴴ) =
      rowSt μ (fun ω => (Z₁ ω)ᴴ) + rowSt μ (fun ω => (Z₂ ω)ᴴ) := by
    rw [← rowSt_add]
    congr 1
    funext ω
    simp [Matrix.conjTranspose_add]
  rw [h1, h2]
  apply max_le
  · exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

lemma nu_sum_le {ι : Type*} (s : Finset ι) (μ : FinLaw Ω) (Z : ι → Ω → Matrix m n ℂ) :
    nu μ (fun ω => ∑ i ∈ s, Z i ω) ≤ ∑ i ∈ s, nu μ (Z i) := by
  classical
  simp only [nu_eq_rowSt]
  rw [rowSt_sum]
  have h2 : rowSt μ (fun ω => (∑ i ∈ s, Z i ω)ᴴ) = ∑ i ∈ s, rowSt μ (fun ω => (Z i ω)ᴴ) := by
    rw [← rowSt_sum]
    congr 1
    funext ω
    rw [Matrix.conjTranspose_sum]
  rw [h2]
  apply max_le
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => le_max_left _ _)
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => le_max_right _ _)

lemma nu_smul (μ : FinLaw Ω) (c : ℂ) (Z : Ω → Matrix m n ℂ) :
    nu μ (fun ω => c • Z ω) = ‖c‖ * nu μ Z := by
  classical
  rw [nu_eq_rowSt, nu_eq_rowSt, rowSt_smul]
  have h2 : rowSt μ (fun ω => (c • Z ω)ᴴ) = (star c) • rowSt μ (fun ω => (Z ω)ᴴ) := by
    rw [← rowSt_smul]
    congr 1
    funext ω
    rw [Matrix.conjTranspose_smul]
  rw [h2, norm_smul, norm_smul, norm_star, mul_max_of_nonneg _ _ (norm_nonneg c)]

/-- Deterministic multipliers cost their operator norms. -/
lemma nu_mul_le {l p : Type*} [Fintype l] [DecidableEq l] [Fintype p] [DecidableEq p]
    (μ : FinLaw Ω) (A : Matrix l m ℂ) (Z : Ω → Matrix m n ℂ) (B : Matrix n p ℂ) :
    nu μ (fun ω => A * Z ω * B) ≤ ‖A‖ * ‖B‖ * nu μ Z := by
  classical
  rw [nu_eq_rowSt, nu_eq_rowSt]
  have e : (fun ω => (A * Z ω * B)ᴴ) = fun ω => Bᴴ * (Z ω)ᴴ * Aᴴ := by
    funext ω
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e]
  have h1 := norm_rowSt_mul_le μ A Z B
  have h2 := norm_rowSt_mul_le μ Bᴴ (fun ω => (Z ω)ᴴ) Aᴴ
  rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h2
  have hAB : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply max_le
  · exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hAB)
  · calc _ ≤ ‖B‖ * ‖A‖ * ‖rowSt μ (fun ω => (Z ω)ᴴ)‖ := h2
      _ ≤ ‖A‖ * ‖B‖ * max ‖rowSt μ Z‖ ‖rowSt μ (fun ω => (Z ω)ᴴ)‖ := by
        rw [mul_comm ‖B‖ ‖A‖]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hAB

/-- Unitary conjugation preserves `ν`. -/
lemma nu_unitary_conj (μ : FinLaw Ω) (V : Matrix n n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ)
    (Z : Ω → Matrix n n ℂ) : nu μ (fun ω => Vᴴ * Z ω * V) = nu μ Z := by
  have hV1 : ‖V‖ ≤ 1 := opNorm_le_one_of_unitary hV
  have hV2 : ‖Vᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hV1
  have hVV : V * Vᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff).1 hV
  have key : ∀ (Y : Ω → Matrix n n ℂ) (P Q : Matrix n n ℂ), ‖P‖ ≤ 1 → ‖Q‖ ≤ 1 →
      nu μ (fun ω => P * Y ω * Q) ≤ nu μ Y := by
    intro Y P Q hP hQ
    have h := nu_mul_le μ P Y Q
    have h1 : ‖P‖ * ‖Q‖ ≤ 1 := mul_le_one₀ hP (norm_nonneg _) hQ
    have h2 := nu_nonneg μ Y
    nlinarith
  apply le_antisymm (key Z Vᴴ V hV2 hV1)
  have e : Z = fun ω => V * (Vᴴ * Z ω * V) * Vᴴ := by
    funext ω
    rw [show V * (Vᴴ * Z ω * V) * Vᴴ = (V * Vᴴ) * Z ω * (V * Vᴴ) by
      simp only [Matrix.mul_assoc], hVV, Matrix.one_mul, Matrix.mul_one]
  calc nu μ Z = nu μ (fun ω => V * (Vᴴ * Z ω * V) * Vᴴ) := congrArg (nu μ) e
    _ ≤ nu μ (fun ω => Vᴴ * Z ω * V) := key (fun ω => Vᴴ * Z ω * V) V Vᴴ hV1 hV2

lemma nu_conjTranspose (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) :
    nu μ (fun ω => (Z ω)ᴴ) = nu μ Z := by
  have h1 : covL μ (fun ω => (Z ω)ᴴ) = covR μ Z := by simp [covL, covR]
  have h2 : covR μ (fun ω => (Z ω)ᴴ) = covL μ Z := by simp [covL, covR]
  rw [nu, nu, h1, h2, max_comm]

/-- Diagonal Hermitianisation contracts `ν`: `ν(i(Z − Zᴴ)/2) ≤ ν(Z)`. -/
lemma nu_herm_le (μ : FinLaw Ω) (Z : Ω → Matrix n n ℂ) :
    nu μ (fun ω => (Complex.I / 2) • (Z ω - (Z ω)ᴴ)) ≤ nu μ Z := by
  rw [nu_smul]
  have e : (fun ω => Z ω - (Z ω)ᴴ) = Z + fun ω => (-1 : ℂ) • (Z ω)ᴴ := by
    funext ω
    simp [sub_eq_add_neg]
  rw [e]
  have h1 := nu_add_le μ Z (fun ω => (-1 : ℂ) • (Z ω)ᴴ)
  rw [nu_smul, nu_conjTranspose] at h1
  have hI : ‖Complex.I / 2‖ = 1 / 2 := by simp
  have h1' : ‖(-1 : ℂ)‖ = 1 := by simp
  rw [hI]
  rw [h1'] at h1
  linarith

/-- Pointwise bound gives a variance bound. -/
lemma nu_le_of_bdd (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) {R : ℝ} (hR : BddOn μ Z R) (h0 : 0 ≤ R) :
    nu μ Z ≤ R := by
  have hsq : ∀ x : ℝ, x ≤ R ^ 2 → Real.sqrt x ≤ R := fun x hx => by
    calc Real.sqrt x ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hx
      _ = R := Real.sqrt_sq h0
  apply max_le
  · apply hsq
    apply norm_EM_le
    intro ω hw
    have h1 := hR ω hw
    have h2 := norm_nonneg (Z ω)
    calc ‖Z ω * (Z ω)ᴴ‖ ≤ ‖Z ω‖ * ‖(Z ω)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖Z ω‖ * ‖Z ω‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ R ^ 2 := by nlinarith
  · apply hsq
    apply norm_EM_le
    intro ω hw
    have h1 := hR ω hw
    have h2 := norm_nonneg (Z ω)
    calc ‖(Z ω)ᴴ * Z ω‖ = ‖Z ω‖ * ‖Z ω‖ := Matrix.l2_opNorm_conjTranspose_mul_self _
      _ ≤ R ^ 2 := by nlinarith

/-- **Matrix Cauchy–Schwarz with a dependent middle factor**. For arbitrary
random matrices `Z, Z'` and an arbitrarily dependent `B` with `‖B‖ ≤ L` on the support,
`‖𝔼 Z B Z'‖ ≤ L ‖𝔼 ZZᴴ‖^{1/2} ‖𝔼 Z'ᴴZ'‖^{1/2}`. Events are handled by putting the indicator
into `B`. -/
lemma norm_EM_mul_mul_le {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (μ : FinLaw Ω) (Z : Ω → Matrix m k ℂ) (B : Ω → Matrix k l ℂ) (Z' : Ω → Matrix l n ℂ) {L : ℝ}
    (hB : BddOn μ B L) :
    ‖μ.EM (fun ω => Z ω * B ω * Z' ω)‖ ≤ L * Real.sqrt ‖covL μ Z‖ * Real.sqrt ‖covR μ Z'‖ := by
  classical
  obtain ⟨ω₀, hω₀⟩ := μ.exists_w_ne_zero
  have hL : 0 ≤ L := (norm_nonneg _).trans (hB ω₀ hω₀)
  let B' : Ω → Matrix k l ℂ := fun ω => if μ.w ω = 0 then 0 else B ω
  have hB'L : ∀ ω, ‖B' ω‖ ≤ L := by
    intro ω
    by_cases hw : μ.w ω = 0
    · simp [B', hw, hL]
    · simp only [B', if_neg hw]
      exact hB ω hw
  have hE : μ.EM (fun ω => Z ω * B ω * Z' ω) = μ.EM (fun ω => Z ω * B' ω * Z' ω) := by
    unfold FinLaw.EM
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hw : μ.w ω = 0
    · simp [hw]
    · simp [B', hw]
  rw [hE, EM_mul_eq_rowSt μ (fun ω => Z ω * B' ω) Z', rowSt_mul_bdiag, sqrt_norm_covL,
    covR_eq_covL, sqrt_norm_covL]
  calc ‖rowSt μ Z * bdiag B' * (rowSt μ fun ω => (Z' ω)ᴴ)ᴴ‖
        ≤ ‖rowSt μ Z * bdiag B'‖ * ‖(rowSt μ fun ω => (Z' ω)ᴴ)ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖rowSt μ Z‖ * ‖bdiag B'‖ * ‖rowSt μ fun ω => (Z' ω)ᴴ‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ ‖rowSt μ Z‖ * L * ‖rowSt μ fun ω => (Z' ω)ᴴ‖ := by
        gcongr
        exact norm_bdiag_le B' hL hB'L
    _ = L * ‖rowSt μ Z‖ * ‖rowSt μ fun ω => (Z' ω)ᴴ‖ := by ring

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
lemma vecM_sum {ι : Type*} (s : Finset ι) (Z : ι → Matrix m n ℂ) :
    vecM (∑ i ∈ s, Z i) = ∑ i ∈ s, vecM (Z i) := by
  ext x u
  simp [vecM, Matrix.sum_apply]

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
lemma vecM_zero : vecM (0 : Matrix m n ℂ) = 0 := by
  ext x u
  simp [vecM]

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
lemma EM_vecM (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) :
    μ.EM (fun ω => vecM (Z ω)) = vecM (μ.EM Z) := by
  ext x u
  simp [vecM, FinLaw.EM, Matrix.sum_apply, Matrix.smul_apply]

/-- Cross terms of independent centred summands vanish: the second moment of a sum of
independent centred matrices `∑ᵢ Zᵢ` against itself only keeps the diagonal terms. -/
lemma EM_indep_sum_mul_sum {ι p q r : Type*} [Fintype ι] [Fintype q] {S : Type*}
    (μ : FinLaw Ω) (X : ι → Ω → S) (hind : μ.Indep X) (F : S → Matrix p q ℂ)
    (G : S → Matrix q r ℂ)
    (hcen : ∀ i, μ.EM (fun ω => F (X i ω)) = 0 ∨ ∀ j, j ≠ i → μ.EM (fun ω => G (X j ω)) = 0) :
    μ.EM (fun ω => (∑ i, F (X i ω)) * ∑ j, G (X j ω)) =
      ∑ i, μ.EM (fun ω => F (X i ω) * G (X i ω)) := by
  classical
  have h : ∀ ω, (∑ i, F (X i ω)) * (∑ j, G (X j ω)) = ∑ i, ∑ j, F (X i ω) * G (X j ω) := by
    intro ω
    rw [Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
  simp_rw [h]
  rw [FinLaw.EM_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FinLaw.EM_sum, Finset.sum_eq_single i]
  · intro j _ hji
    rw [hind.EM_mul (S := fun _ => S) (Ne.symm hji) F G]
    rcases hcen i with h0 | h0
    · rw [h0, Matrix.zero_mul]
    · rw [h0 j hji, Matrix.mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Covariances of independent centred sums add (cross terms vanish). -/
lemma covL_indep_sum {ι : Type*} [Fintype ι] (μ : FinLaw Ω) (Z : ι → Ω → Matrix m n ℂ)
    (hind : μ.Indep Z) (hcen : ∀ i, Centred μ (Z i)) :
    covL μ (fun ω => ∑ i, Z i ω) = ∑ i, covL μ (Z i) := by
  unfold covL
  have h := EM_indep_sum_mul_sum μ Z hind (fun s => s) (fun s => sᴴ)
    (fun i => Or.inl (hcen i))
  simp only [Matrix.conjTranspose_sum] at h ⊢
  exact h

lemma covR_indep_sum {ι : Type*} [Fintype ι] (μ : FinLaw Ω) (Z : ι → Ω → Matrix m n ℂ)
    (hind : μ.Indep Z) (hcen : ∀ i, Centred μ (Z i)) :
    covR μ (fun ω => ∑ i, Z i ω) = ∑ i, covR μ (Z i) := by
  unfold covR
  have h := EM_indep_sum_mul_sum μ Z hind (fun s => sᴴ) (fun s => s)
    (fun i => Or.inr fun j _ => hcen j)
  simp only [Matrix.conjTranspose_sum] at h ⊢
  exact h

lemma covV_indep_sum {ι : Type*} [Fintype ι] (μ : FinLaw Ω) (Z : ι → Ω → Matrix m n ℂ)
    (hind : μ.Indep Z) (hcen : ∀ i, Centred μ (Z i)) :
    covV μ (fun ω => ∑ i, Z i ω) = ∑ i, covV μ (Z i) := by
  unfold covV
  have h0 : ∀ i, μ.EM (fun ω => vecM (Z i ω)) = 0 := by
    intro i
    rw [EM_vecM]
    have hc : μ.EM (Z i) = 0 := hcen i
    rw [hc, vecM_zero]
  have h := EM_indep_sum_mul_sum μ Z hind (fun s => vecM s) (fun s => (vecM s)ᴴ)
    (fun i => Or.inl (h0 i))
  simp only [vecM_sum, Matrix.conjTranspose_sum] at h ⊢
  exact h

/-- The weak variance is dominated by `v`: `𝔼|⟨x, Z y⟩|² ≤ v(Z)²` for unit `x, y`; also
`ν`'s ingredients are dominated: `‖𝔼 ZZᴴ‖ ≤ (card n) · v(Z)²` is *not* used; only this weak bound. -/
lemma weak_le_vH (μ : FinLaw Ω) (Z : Ω → Matrix m n ℂ) (x : m → ℂ) (y : n → ℂ)
    (hx : ∑ i, Complex.normSq (x i) = 1) (hy : ∑ j, Complex.normSq (y j) = 1) :
    μ.E (fun ω => Complex.normSq (∑ i, ∑ j, star (x i) * Z ω i j * y j)) ≤ vH μ Z ^ 2 := by
  classical
  set R : Matrix (m × n) (Ω × Unit) ℂ := rowSt μ (fun ω => vecM (Z ω)) with hR
  have hcov : covV μ Z = R * Rᴴ := by
    unfold covV
    rw [EM_mul_eq_rowSt]
    simp only [Matrix.conjTranspose_conjTranspose, hR]
  have hv : vH μ Z ^ 2 = ‖R‖ ^ 2 := by
    rw [vH, Real.sq_sqrt (norm_nonneg _), hcov, norm_mul_conjTranspose_self, sq]
  rw [hv]
  let u : m × n → ℂ := fun x' => x x'.1 * star (y x'.2)
  have hu : ∑ x', ‖u x'‖ ^ 2 = 1 := by
    simp only [u, norm_mul, norm_star, mul_pow, Fintype.sum_prod_type]
    rw [← Finset.sum_mul_sum]
    simp only [← Complex.normSq_eq_norm_sq, hx, hy, one_mul]
  have h1 := sumSq_mulVec_le Rᴴ u
  rw [hu, mul_one, Matrix.l2_opNorm_conjTranspose] at h1
  refine le_trans (le_of_eq ?_) h1
  have hcomp : ∀ ω, (Rᴴ *ᵥ u) (ω, ()) = ((Real.sqrt (μ.w ω) : ℝ) : ℂ) *
      star (∑ i, ∑ j, star (x i) * Z ω i j * y j) := by
    intro ω
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hR, rowSt, vecM,
      Matrix.of_apply, Fintype.sum_prod_type, u]
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring
  unfold FinLaw.E
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  rw [hcomp, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (μ.nonneg ω), norm_star, Complex.normSq_eq_norm_sq]

end Graded
