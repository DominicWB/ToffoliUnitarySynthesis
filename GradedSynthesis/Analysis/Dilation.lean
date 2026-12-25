import GradedSynthesis.Semantics.Channel
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Unitary dilations of contractions and compression of actual blocks

Every contraction `X` is the upper-left block of a unitary on twice the dimension.
Section 11 combines actual blocks directly, without a separate unitary dilation of
each residual. The dilation result here is an auxiliary matrix fact.

Set `H = [[0, X], [Xᴴ, 0]]` and `G = (I - H²)^{1/2}`. Then `H + iG` is unitary and
`G` is block diagonal, so the upper-right block of `H + iG` is `X`. Swapping the
two column blocks moves it to the upper-left corner.

We also record the compression facts used for actual blocks:
`(bemb g)ᴴ M (bemb g)` is the submatrix of `M` on the image of `g`, and has norm at most `‖M‖`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

namespace Graded

section Compression

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

lemma conjTranspose_bemb_mul_apply {p : Type*} (g : n → m) (M : Matrix m p ℂ) (a : n) (b : p) :
    ((bemb g)ᴴ * M) a b = M (g a) b := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, bemb_apply]
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro c _ hc; simp [hc]
  · simp

lemma compress_apply (g : n → m) (M : Matrix m m ℂ) (a b : n) :
    ((bemb g)ᴴ * M * bemb g) a b = M (g a) (g b) := by
  rw [mul_bemb_apply, conjTranspose_bemb_mul_apply]

lemma norm_bemb_le_one {g : n → m} (hg : Function.Injective g) : ‖(bemb g : Matrix m n ℂ)‖ ≤ 1 :=
  l2_opNorm_le_one_of_isometry (conjTranspose_bemb_mul_bemb hg)

lemma norm_compress_le {g : n → m} (hg : Function.Injective g) (M : Matrix m m ℂ) :
    ‖(bemb g)ᴴ * M * bemb g‖ ≤ ‖M‖ := by
  calc ‖(bemb g)ᴴ * M * bemb g‖ ≤ ‖(bemb g)ᴴ‖ * ‖M‖ * ‖(bemb g : Matrix m n ℂ)‖ := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖M‖ * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
        · exact norm_bemb_le_one hg
        · exact norm_bemb_le_one hg
    _ = ‖M‖ := by ring

end Compression

section Dilation

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma fromBlocks_offdiag_mulVec (X : Matrix n n ℂ) (v : n ⊕ n → ℂ) (i : n) :
    ((fromBlocks 0 X Xᴴ 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ) *ᵥ v) (Sum.inl i) =
      (X *ᵥ (v ∘ Sum.inr)) i ∧
    ((fromBlocks 0 X Xᴴ 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ) *ᵥ v) (Sum.inr i) =
      (Xᴴ *ᵥ (v ∘ Sum.inl)) i := by
  constructor <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]

lemma norm_offdiag_le (X : Matrix n n ℂ) (hX : ‖X‖ ≤ 1) :
    ‖(fromBlocks 0 X Xᴴ 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ)‖ ≤ 1 := by
  apply l2_opNorm_le_of_sum zero_le_one
  intro v
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [(fromBlocks_offdiag_mulVec X v _).1, (fromBlocks_offdiag_mulVec X v _).2]
  have h1 := sum_norm_sq_mulVec_le X (v ∘ Sum.inr)
  have h2 := sum_norm_sq_mulVec_le Xᴴ (v ∘ Sum.inl)
  rw [Matrix.l2_opNorm_conjTranspose] at h2
  have hX2 : ‖X‖ ^ 2 ≤ 1 := by
    have := norm_nonneg X
    nlinarith
  have s1 : 0 ≤ ∑ j, ‖(v ∘ Sum.inr) j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have s2 : 0 ≤ ∑ j, ‖(v ∘ Sum.inl) j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  simp only [Function.comp] at h1 h2 s1 s2
  nlinarith

/-- Every contraction is the upper-left block of a unitary on twice the dimension. -/
theorem exists_unitary_dilation (X : Matrix n n ℂ) (hX : ‖X‖ ≤ 1) :
    ∃ D : Matrix (n ⊕ n) (n ⊕ n) ℂ, D ∈ Matrix.unitaryGroup (n ⊕ n) ℂ ∧
      ∀ i j, D (Sum.inl i) (Sum.inl j) = X i j := by
  set H : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 0 X Xᴴ 0 with hHdef
  have hHs : star H = H := by
    rw [hHdef, star_eq_conjTranspose, fromBlocks_conjTranspose]
    simp
  have hH : IsSelfAdjoint H := hHs
  have hHnorm : ‖H‖ ≤ 1 := norm_offdiag_le X hX
  set A : Matrix (n ⊕ n) (n ⊕ n) ℂ := H * H with hAdef
  have hA : IsSelfAdjoint A := by
    rw [hAdef]
    have := IsSelfAdjoint.star_mul_self H
    rwa [hHs] at this
  have hspec : ∀ s ∈ spectrum ℝ A, s ≤ 1 := by
    intro s hs
    have h1 := spectrum.subset_closedBall_norm_mul (𝕜 := ℝ) A hs
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : ‖A‖ ≤ 1 := by
      calc ‖A‖ ≤ ‖H‖ * ‖H‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := by gcongr
        _ = 1 := by ring
    have h3 : ‖(1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)‖ ≤ 1 := l2_opNorm_one_le
    have h4 : ‖s‖ ≤ 1 := by
      calc ‖s‖ ≤ ‖A‖ * ‖(1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)‖ := h1
        _ ≤ 1 * 1 := by gcongr
        _ = 1 := by ring
    exact (le_abs_self s).trans (by simpa using h4)
  set G : Matrix (n ⊕ n) (n ⊕ n) ℂ := cfc (fun s : ℝ => Real.sqrt (1 - s)) A with hGdef
  have hG : IsSelfAdjoint G := cfc_predicate _ _
  have hGs : star G = G := hG
  have hGG : G * G = 1 - A := by
    rw [hGdef, ← cfc_mul (fun s : ℝ => Real.sqrt (1 - s)) (fun s : ℝ => Real.sqrt (1 - s)) A]
    rw [cfc_congr (g := fun s : ℝ => 1 - s)]
    · rw [cfc_sub (fun _ => (1 : ℝ)) (fun s => s) A, cfc_const_one ℝ A, cfc_id' ℝ A]
    · intro s hs
      exact Real.mul_self_sqrt (sub_nonneg.2 (hspec s hs))
  have hGH : Commute G H := by
    have : Commute A H := Commute.mul_left (Commute.refl H) (Commute.refl H)
    exact this.cfc_real _
  -- `A` and hence `G` commute with the block-diagonal sign `Z`.
  set Z : Matrix (n ⊕ n) (n ⊕ n) ℂ := diagonal (Sum.elim (fun _ => 1) (fun _ => -1)) with hZdef
  have hAoff1 : ∀ i j, A (Sum.inl i) (Sum.inr j) = 0 := by
    intro i j
    simp [hAdef, hHdef, Matrix.mul_apply, Fintype.sum_sum_type]
  have hAoff2 : ∀ i j, A (Sum.inr i) (Sum.inl j) = 0 := by
    intro i j
    simp [hAdef, hHdef, Matrix.mul_apply, Fintype.sum_sum_type]
  have hAZ : Commute A Z := by
    show A * Z = Z * A
    ext a b
    rw [hZdef, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases a with i | i <;> rcases b with j | j <;> simp [hAoff1, hAoff2]
  have hGZ : Commute G Z := hAZ.cfc_real _
  have hG12 : ∀ i j, G (Sum.inl i) (Sum.inr j) = 0 := by
    intro i j
    have h := congrFun (congrFun hGZ.eq (Sum.inl i)) (Sum.inr j)
    rw [hZdef, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    simp only [Sum.elim_inl, Sum.elim_inr, mul_neg, mul_one, one_mul] at h
    have h2 : (2 : ℂ) * G (Sum.inl i) (Sum.inr j) = 0 := by linear_combination -h
    simpa using h2
  -- The unitary `J = H + i G` and its block structure.
  set J : Matrix (n ⊕ n) (n ⊕ n) ℂ := H + Complex.I • G with hJdef
  have hJ : star J * J = 1 := by
    have hsJ : star J = H - Complex.I • G := by
      rw [hJdef, star_add, star_smul, hHs, hGs]
      simp [sub_eq_add_neg]
    rw [hsJ]
    have e1 : (H - Complex.I • G) * (H + Complex.I • G) =
        H * H + Complex.I • (H * G - G * H) + (-(Complex.I * Complex.I)) • (G * G) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
      module
    rw [e1, hGH.eq, sub_self, smul_zero, add_zero, Complex.I_mul_I, neg_neg, one_smul, hGG,
      hAdef]
    abel
  set Sw : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 0 1 1 0 with hSwdef
  have hSw : star Sw * Sw = 1 := by
    rw [hSwdef, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [fromBlocks_one]
  refine ⟨J * Sw, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star J), hJ, Matrix.one_mul, hSw]
  · intro i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [hSwdef, fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, Matrix.one_apply, mul_ite, mul_one]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    simp [hJdef, hHdef, hG12]

/-- A unitary on any index type `m` identified with `n ⊕ n` whose compression to the first
summand is a given contraction. -/
theorem exists_unitary_corner {m : Type*} [Fintype m] [DecidableEq m] (e : n ⊕ n ≃ m)
    (X : Matrix n n ℂ) (hX : ‖X‖ ≤ 1) :
    ∃ V ∈ Matrix.unitaryGroup m ℂ, (bemb (e ∘ Sum.inl))ᴴ * V * bemb (e ∘ Sum.inl) = X := by
  obtain ⟨D, hD, hDX⟩ := exists_unitary_dilation X hX
  refine ⟨D.submatrix e.symm e.symm, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff'] at hD ⊢
    rw [star_eq_conjTranspose] at hD ⊢
    rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hD, Matrix.submatrix_one_equiv]
  · ext a b
    rw [compress_apply]
    simp [hDX]

end Dilation

end Graded
