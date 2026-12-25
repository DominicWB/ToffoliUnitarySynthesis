import GradedSynthesis.Semantics.Implements
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Operator norms, trace-norm duality and the diamond norm

The matrix norm is the induced Euclidean operator norm (`Matrix.Norms.L2Operator`).

The trace norm is used through its standard duality with the operator norm,
`‖Y‖₁ = max {|Tr(Z Y)| : ‖Z‖ ≤ 1}`. We state bounds pointwise, which avoids any supremum:

* `TraceNormLE Y t` means `|Tr(Z Y)| ≤ t` for every contraction `Z`, i.e. `‖Y‖₁ ≤ t`.
* `DiamondLE A B ε` means that the channels `ρ ↦ A ρ Aᴴ` and `ρ ↦ B ρ Bᴴ` are within diamond
  distance `ε`: for every finite reference system `Fin k` and every input `X` on
  `n × Fin k` with `‖X‖₁ ≤ 1`, the outputs of the two channels tensored with the identity on the
  reference satisfy `‖(A⊗1) X (A⊗1)ᴴ - (B⊗1) X (B⊗1)ᴴ‖₁ ≤ ε`.

The main result is `diamondLE_of_norm_sub_le`: for contractions `A, B`,
`‖A - B‖ ≤ δ` implies diamond distance at most `2δ`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace Graded

section Norms

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

lemma l2_opNorm_le_of_sum {A : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : n → ℂ, ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖v j‖ ^ 2) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have h1 : ‖(toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x‖ ^ 2 ≤
      (c * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact h (WithLp.ofLp x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

lemma sum_norm_sq_mulVec_le (A : Matrix m n ℂ) (v : n → ℂ) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

lemma l2_opNorm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 :=
  l2_opNorm_le_of_sum zero_le_one fun v => by simp

lemma l2_opNorm_le_one_of_isometry {E : Matrix m n ℂ} (h : Eᴴ * E = 1) : ‖E‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self E
  rw [h] at h1
  have h2 : ‖E‖ * ‖E‖ ≤ 1 := h1 ▸ l2_opNorm_one_le
  nlinarith [norm_nonneg E]

lemma l2_opNorm_le_one_of_unitary {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖U‖ ≤ 1 :=
  l2_opNorm_le_one_of_isometry ((Matrix.mem_unitaryGroup_iff').1 hU)

lemma l2_opNorm_conjTranspose_le_one_of_unitary {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖Uᴴ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_conjTranspose]
  exact l2_opNorm_le_one_of_unitary hU

lemma l2_opNorm_kronecker_one_le (A : Matrix m n ℂ) (k : ℕ) :
    ‖A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)‖ ≤ ‖A‖ := by
  apply l2_opNorm_le_of_sum (norm_nonneg A)
  intro v
  have hcol : ∀ (i : m) (a : Fin k), ((A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ v) (i, a) =
      (A *ᵥ fun j => v (j, a)) i := by
    intro i a
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  calc ∑ x : m × Fin k, ‖((A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ v) x‖ ^ 2
      = ∑ a : Fin k, ∑ i : m, ‖(A *ᵥ fun j => v (j, a)) i‖ ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [hcol]
    _ ≤ ∑ a : Fin k, ‖A‖ ^ 2 * ∑ j : n, ‖v (j, a)‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => sum_norm_sq_mulVec_le A _
    _ = ‖A‖ ^ 2 * ∑ x : n × Fin k, ‖v x‖ ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]

lemma kronecker_one_sub (A B : Matrix m n ℂ) (k : ℕ) :
    A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) - B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) =
      (A - B) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [sub_mul]

end Norms

/-! ### Trace norm by duality and the diamond norm -/

section Diamond

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `TraceNormLE Y t`: the trace norm of `Y` is at most `t`, stated by duality with the operator
norm: `|Tr(Z Y)| ≤ t` for every contraction `Z`. -/
def TraceNormLE (Y : Matrix n n ℂ) (t : ℝ) : Prop :=
  ∀ Z : Matrix n n ℂ, ‖Z‖ ≤ 1 → ‖(Z * Y).trace‖ ≤ t

/-- `DiamondLE A B ε`: the channels `ρ ↦ A ρ Aᴴ` and `ρ ↦ B ρ Bᴴ` are within diamond distance
`ε`. The input may be entangled with an arbitrary finite reference system `Fin k`. -/
def DiamondLE (A B : Matrix m n ℂ) (ε : ℝ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (n × Fin k) (n × Fin k) ℂ), TraceNormLE X 1 →
    TraceNormLE ((A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X * (A ⊗ₖ 1)ᴴ -
      (B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X * (B ⊗ₖ 1)ᴴ) ε

lemma TraceNormLE.trace_mul_le {X : Matrix n n ℂ} (hX : TraceNormLE X 1) (M : Matrix n n ℂ) :
    ‖(M * X).trace‖ ≤ ‖M‖ := by
  by_cases hM : ‖M‖ = 0
  · rw [norm_eq_zero.1 hM]; simp
  · have hpos : 0 < ‖M‖ := lt_of_le_of_ne (norm_nonneg M) (Ne.symm hM)
    have h1 : ‖((‖M‖⁻¹ : ℝ) : ℂ) • M‖ ≤ 1 := by
      rw [norm_smul]
      simp [hpos.ne']
    have h2 := hX _ h1
    rw [Matrix.smul_mul, Matrix.trace_smul, norm_smul] at h2
    simp only [Complex.norm_real, norm_inv, Real.norm_eq_abs, abs_norm] at h2
    rw [inv_mul_le_iff₀ hpos] at h2
    simpa using h2

lemma DiamondLE.mono {A B : Matrix m n ℂ} {ε ε' : ℝ} (h : DiamondLE A B ε) (hε : ε ≤ ε') :
    DiamondLE A B ε' :=
  fun k X hX Z hZ => (h k X hX Z hZ).trans hε

/-- Operator-norm closeness of two contractions bounds the diamond distance of the induced
channels by twice the operator-norm distance. -/
theorem diamondLE_of_norm_sub_le {A B : Matrix m n ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {δ : ℝ}
    (h : ‖A - B‖ ≤ δ) : DiamondLE A B (2 * δ) := by
  intro k X hX Z hZ
  set A' := A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) with hA'
  set B' := B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) with hB'
  have hD : ‖A' - B'‖ ≤ δ := by
    rw [hA', hB', kronecker_one_sub]
    exact (l2_opNorm_kronecker_one_le _ k).trans h
  have hA1 : ‖A'‖ ≤ 1 := (l2_opNorm_kronecker_one_le A k).trans hA
  have hB1 : ‖B'‖ ≤ 1 := (l2_opNorm_kronecker_one_le B k).trans hB
  have key : A' * X * A'ᴴ - B' * X * B'ᴴ = (A' - B') * X * A'ᴴ + B' * X * (A' - B')ᴴ := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [key, Matrix.mul_add, Matrix.trace_add]
  have t1 : (Z * ((A' - B') * X * A'ᴴ)).trace = ((A'ᴴ * Z * (A' - B')) * X).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  have t2 : (Z * (B' * X * (A' - B')ᴴ)).trace = (((A' - B')ᴴ * Z * B') * X).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  rw [t1, t2]
  have b1 : ‖((A'ᴴ * Z * (A' - B')) * X).trace‖ ≤ δ := by
    refine (hX.trace_mul_le _).trans ?_
    calc ‖A'ᴴ * Z * (A' - B')‖ ≤ ‖A'ᴴ‖ * ‖Z‖ * ‖A' - B'‖ := by
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          gcongr
          exact Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 * δ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          gcongr
      _ = δ := by ring
  have b2 : ‖(((A' - B')ᴴ * Z * B') * X).trace‖ ≤ δ := by
    refine (hX.trace_mul_le _).trans ?_
    calc ‖(A' - B')ᴴ * Z * B'‖ ≤ ‖(A' - B')ᴴ‖ * ‖Z‖ * ‖B'‖ := by
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          gcongr
          exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(A' - B')ᴴ‖ * 1 * 1 := by gcongr
      _ = ‖A' - B'‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring
      _ ≤ δ := hD
  calc ‖((A'ᴴ * Z * (A' - B')) * X).trace + (((A' - B')ᴴ * Z * B') * X).trace‖
      ≤ ‖((A'ᴴ * Z * (A' - B')) * X).trace‖ + ‖(((A' - B')ᴴ * Z * B') * X).trace‖ :=
        norm_add_le _ _
    _ ≤ δ + δ := add_le_add b1 b2
    _ = 2 * δ := by ring

end Diamond

end Graded
