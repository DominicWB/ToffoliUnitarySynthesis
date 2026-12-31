import GradedSynthesis.Prob.RandMat
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Block

/-!
# Published input: Tropp's matrix Hoeffding inequality, and its rectangular corollary

**Published input** (the only probabilistic axiom of Section 5):
J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Found. Comput. Math. 12
(2012) 389–434; arXiv:1004.4389v7, **Theorem 1.3 (Matrix Hoeffding)**:

> Consider a finite sequence `{X_k}` of independent, random, self-adjoint matrices with dimension
> `d`, and let `{A_k}` be a sequence of fixed self-adjoint matrices. Assume that each random matrix
> satisfies `𝔼 X_k = 0` and `X_k² ≼ A_k²` almost surely. Then, for all `t ≥ 0`,
> `ℙ{λ_max(∑_k X_k) ≥ t} ≤ d · e^{-t²/8σ²}` where `σ² := ‖∑_k A_k²‖`.

The Lean statement `tropp_hoeffding` is the special case of finite laws (`FinLaw`): independence
is `FinLaw.Indep` (for finite laws equivalent to the product-law hypothesis), "almost surely"
means on the support of the law, `≼` is `Matrix.PosSemidef` of the difference, `‖·‖` is the
spectral norm, and the event `λ_max(Y) ≥ t` is written in Rayleigh form `LamMaxGe Y t`
(some nonzero `v` has `Re v*Yv ≥ t‖v‖²`), which is equivalent for self-adjoint `Y` (Rayleigh–Ritz).
Degenerate cases: for `σ² = 0` Lean's `x/0 = 0` makes the right side `d`, a weaker bound; for
`d = 0` the event is empty. In every case the Lean statement is implied by the published one.

Section 5 proves Eq. (20) by a Gaussian trace-moment computation. The Lean proof applies
Tropp's theorem after establishing conditional independence (in `Sec5/Split.lean`), centring and the
matrix-square bound `H_v² ≼ A_v²` with `∑ A_v² = a² I` (here, `tropp_rect`, from
`∑ L_v L_vᴴ = m₀ I`).

`tropp_rect` is the rectangular corollary via the Hermitian dilation
`dil M = [[0, M], [Mᴴ, 0]]`, whose largest eigenvalue is `‖M‖`.

Section, lemma and equation numbers in this module refer to the description of the construction
with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md), not to the paper.
-/

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Graded

section LamMax

variable {d : Type*} [Fintype d]

/-- `λ_max(Y) ≥ t`, in Rayleigh form: some nonzero vector `v` has `Re(v* Y v) ≥ t ‖v‖²`.
For self-adjoint `Y` this is equivalent to `t ≤ λ_max(Y)` (Rayleigh–Ritz). -/
def LamMaxGe (Y : Matrix d d ℂ) (t : ℝ) : Prop :=
  ∃ v : d → ℂ, v ≠ 0 ∧ t * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re

end LamMax

/-- **Published input [Tropp, Found. Comput. Math. 12 (2012), Theorem 1.3 (Matrix
Hoeffding)]**, for finite laws. See the module docstring for the correspondence. -/
axiom tropp_hoeffding {Ω : Type} [Fintype Ω] (μ : FinLaw Ω) {ι : Type} [Fintype ι]
    {d : Type} [Fintype d] [DecidableEq d]
    (X : ι → Ω → Matrix d d ℂ) (hind : μ.Indep X)
    (hsa : ∀ i ω, (X i ω).IsHermitian) (hcen : ∀ i, Centred μ (X i))
    (A : ι → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian)
    (hsq : ∀ i ω, μ.w ω ≠ 0 → (A i ^ 2 - X i ω ^ 2).PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    μ.P {ω | LamMaxGe (∑ i, X i ω) t} ≤
      (Fintype.card d : ℝ) * Real.exp (-(t ^ 2) / (8 * ‖∑ i, A i ^ 2‖))

/-! ### Quadratic forms -/

section Quad

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- `v* H² v = ‖H v‖²` for Hermitian `H`. -/
lemma quad_sq_of_herm {H : Matrix d d ℂ} (hH : H.IsHermitian) (v : d → ℂ) :
    star v ⬝ᵥ ((H ^ 2) *ᵥ v) = ((∑ i, ‖(H *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
  rw [pow_two, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h1 : star v ᵥ* H = star (H *ᵥ v) := by
    rw [Matrix.star_mulVec, hH.eq]
  rw [h1]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  rfl

/-- `B² - X² ≽ 0` from the quadratic-form inequality `‖X v‖² ≤ ‖B v‖²` (Hermitian `X, B`). -/
lemma posSemidef_sq_sub_sq {X B : Matrix d d ℂ} (hX : X.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ v : d → ℂ, ∑ i, ‖(X *ᵥ v) i‖ ^ 2 ≤ ∑ i, ‖(B *ᵥ v) i‖ ^ 2) :
    (B ^ 2 - X ^ 2).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact (hB.pow 2).sub (hX.pow 2)
  · intro v
    rw [Matrix.sub_mulVec, dotProduct_sub, quad_sq_of_herm hB, quad_sq_of_herm hX,
      ← Complex.ofReal_sub]
    exact Complex.zero_le_real.2 (sub_nonneg.2 (h v))

end Quad

/-! ### The Hermitian dilation -/

section Dil

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The Hermitian dilation `[[0, M], [Mᴴ, 0]]`. -/
def dil (M : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ := fromBlocks 0 M Mᴴ 0

lemma dil_isHermitian (M : Matrix m n ℂ) : (dil M).IsHermitian := by
  unfold dil IsHermitian
  rw [fromBlocks_conjTranspose]
  simp

/-- The dilation as an additive map. -/
def dilHom : Matrix m n ℂ →+ Matrix (m ⊕ n) (m ⊕ n) ℂ where
  toFun := dil
  map_zero' := by simp [dil]
  map_add' M N := by
    simp only [dil, conjTranspose_add, fromBlocks_add, add_zero]

lemma dil_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix m n ℂ) :
    dil (∑ i ∈ s, M i) = ∑ i ∈ s, dil (M i) :=
  map_sum (dilHom (m := m) (n := n)) M s

lemma dil_real_smul (r : ℝ) (M : Matrix m n ℂ) :
    dil (((r : ℝ) : ℂ) • M) = ((r : ℝ) : ℂ) • dil M := by
  simp only [dil, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, fromBlocks_smul,
    smul_zero]

lemma EM_dil {Ω : Type*} [Fintype Ω] (μ : FinLaw Ω) (M : Ω → Matrix m n ℂ) :
    μ.EM (fun ω => dil (M ω)) = dil (μ.EM M) := by
  unfold FinLaw.EM
  rw [dil_sum]
  exact Finset.sum_congr rfl fun ω _ => (dil_real_smul _ _).symm

lemma dil_mulVec (M : Matrix m n ℂ) (v : m ⊕ n → ℂ) :
    dil M *ᵥ v = Sum.elim (M *ᵥ (v ∘ Sum.inr)) (Mᴴ *ᵥ (v ∘ Sum.inl)) := by
  unfold dil
  rw [fromBlocks_mulVec]
  simp

/-- The squared norm of `dil M v`. -/
lemma sumSq_dil_mulVec (M : Matrix m n ℂ) (v : m ⊕ n → ℂ) :
    ∑ i, ‖(dil M *ᵥ v) i‖ ^ 2 =
      ∑ i, ‖(M *ᵥ (v ∘ Sum.inr)) i‖ ^ 2 + ∑ j, ‖(Mᴴ *ᵥ (v ∘ Sum.inl)) j‖ ^ 2 := by
  rw [dil_mulVec, Fintype.sum_sum_type]
  simp

/-- **The largest eigenvalue of the dilation is the norm**: `‖M‖ > t ≥ 0` gives
`λ_max(dil M) ≥ t`. -/
lemma lamMaxGe_dil {M : Matrix m n ℂ} {t : ℝ} (ht : 0 ≤ t) (hM : t < ‖M‖) :
    LamMaxGe (dil M) t := by
  -- a vector stretched by more than `t`
  obtain ⟨y, hy⟩ : ∃ y : n → ℂ, t ^ 2 * ∑ j, ‖y j‖ ^ 2 < ∑ i, ‖(M *ᵥ y) i‖ ^ 2 := by
    by_contra hcon
    push_neg at hcon
    exact absurd (opNorm_le_of_sumSq ht hcon) (not_le.2 hM)
  set a := Real.sqrt (∑ j, ‖y j‖ ^ 2) with ha
  set u := M *ᵥ y with hu
  set b := Real.sqrt (∑ i, ‖u i‖ ^ 2) with hb
  have hA0 : 0 ≤ ∑ j, ‖y j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hB0 : 0 ≤ ∑ i, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have ha2 : a ^ 2 = ∑ j, ‖y j‖ ^ 2 := Real.sq_sqrt hA0
  have hb2 : b ^ 2 = ∑ i, ‖u i‖ ^ 2 := Real.sq_sqrt hB0
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hab : t * a < b := by
    have h1 : (t * a) ^ 2 < b ^ 2 := by rw [mul_pow, ha2, hb2]; exact hy
    exact lt_of_pow_lt_pow_left₀ 2 hb0 h1
  have hbpos : 0 < b := lt_of_le_of_lt (mul_nonneg ht ha0) hab
  have hapos : 0 < a := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hy0 : ∑ j, ‖y j‖ ^ 2 = 0 := by rw [← ha2, ← h]; ring
      have hyz : y = 0 := by
        funext j
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hy0 j
          (Finset.mem_univ _)
        simpa using this
      have : u = 0 := by rw [hu, hyz, Matrix.mulVec_zero]
      have hb00 : ∑ i, ‖u i‖ ^ 2 = 0 := by rw [this]; simp
      rw [hb2.symm] at hb00
      have : b = 0 := by nlinarith
      linarith
  set β : ℝ := b / a with hβ
  have hβpos : 0 < β := div_pos hbpos hapos
  set v : m ⊕ n → ℂ := Sum.elim u (((β : ℝ) : ℂ) • y) with hv
  refine ⟨v, ?_, ?_⟩
  · intro h0
    have : u = 0 := by
      funext i
      have := congrFun h0 (Sum.inl i)
      simpa [hv] using this
    have hb00 : ∑ i, ‖u i‖ ^ 2 = 0 := by rw [this]; simp
    rw [hb2.symm] at hb00
    nlinarith
  · -- the quadratic form is `2 β b²`, the squared norm `b² + β² a²`
    have hnorm : ∑ i, ‖v i‖ ^ 2 = b ^ 2 + β ^ 2 * a ^ 2 := by
      rw [Fintype.sum_sum_type, hb2, ha2, Finset.mul_sum]
      simp only [hv, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβpos, mul_pow]
    have hq : star v ⬝ᵥ (dil M *ᵥ v) = (((2 * β * b ^ 2 : ℝ)) : ℂ) := by
      rw [dil_mulVec]
      have e1 : v ∘ Sum.inr = ((β : ℝ) : ℂ) • y := by funext j; simp [hv]
      have e2 : v ∘ Sum.inl = u := by funext i; simp [hv]
      rw [e1, e2, Matrix.mulVec_smul]
      simp only [dotProduct, Fintype.sum_sum_type, hv, Sum.elim_inl, Sum.elim_inr,
        Pi.star_apply, Pi.smul_apply, smul_eq_mul]
      -- second sum: `∑_j conj(β y_j) (Mᴴ u)_j = β ∑_i conj(u_i)... = β b²`
      have h2 : ∑ j, star (((β : ℝ) : ℂ) * y j) * (Mᴴ *ᵥ u) j =
          ((β : ℝ) : ℂ) * ∑ i, star (u i) * u i := by
        have : ∑ j, star (y j) * (Mᴴ *ᵥ u) j = ∑ i, star (u i) * u i := by
          have h3 := Matrix.dotProduct_mulVec (star y) Mᴴ u
          have h4 : star y ᵥ* Mᴴ = star (M *ᵥ y) := by
            rw [Matrix.star_mulVec]
          rw [h4] at h3
          simpa [dotProduct, hu] using h3
        rw [← this, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      rw [h2]
      have h5 : ∑ i, star (u i) * (((β : ℝ) : ℂ) * (M *ᵥ y) i) =
          ((β : ℝ) : ℂ) * ∑ i, star (u i) * u i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hu]; ring
      rw [h5]
      have h6 : ∑ i, star (u i) * u i = ((b ^ 2 : ℝ) : ℂ) := by
        rw [hb2, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.ofReal_pow, ← Complex.conj_mul']
        rfl
      rw [h6]
      push_cast
      ring
    rw [hq, Complex.ofReal_re, hnorm]
    -- `t (b² + β² a²) ≤ 2 β b²` with `β = b/a` and `t a < b`
    have hβa : β * a = b := by rw [hβ]; field_simp
    have key : t * (b ^ 2 + β ^ 2 * a ^ 2) = 2 * t * b ^ 2 := by
      have : β ^ 2 * a ^ 2 = b ^ 2 := by rw [← mul_pow, hβa]
      rw [this]; ring
    rw [key]
    have : t * b ≤ β * b := by
      have h7 : t ≤ β := by
        rw [hβ, le_div_iff₀ hapos]; linarith
      exact mul_le_mul_of_nonneg_right h7 hb0
    nlinarith [sq_nonneg b]

end Dil

/-! ### Block-diagonal norms -/

section BlockNorm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

lemma norm_fromBlocks_diag_le (P : Matrix m m ℂ) (Q : Matrix n n ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hP : ‖P‖ ≤ c) (hQ : ‖Q‖ ≤ c) : ‖fromBlocks P 0 0 Q‖ ≤ c := by
  apply opNorm_le_of_sumSq hc
  intro v
  rw [fromBlocks_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add]
  refine add_le_add ?_ ?_
  · exact (sumSq_mulVec_le P _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hP 2)
        (Finset.sum_nonneg fun _ _ => by positivity))
  · exact (sumSq_mulVec_le Q _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hQ 2)
        (Finset.sum_nonneg fun _ _ => by positivity))

end BlockNorm

/-! ### The rectangular corollary used in Section 5 -/

section Rect

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Matrix Hoeffding for rectangular sums with projection envelopes.** Let `M_i` be independent
centred random `m × n` matrices, `P_i, Q_i` orthogonal projections and `c_i ≥ 0` with
`‖M_iᴴ x‖ ≤ c_i ‖P_i x‖` and `‖M_i y‖ ≤ c_i ‖Q_i y‖` on the support, and
`∑ c_i² P_i = s I`, `∑ c_i² Q_i = s I` with `s > 0`. Then
`ℙ{‖∑ M_i‖ > t} ≤ (|m| + |n|) e^{-t²/(8s)}`.

The dilations `H_i = dil M_i` satisfy `H_i² ≼ A_i²` with `A_i = c_i diag(P_i, Q_i)`, and
`∑ A_i² = s I`. -/
theorem tropp_rect {Ω : Type} [Fintype Ω] (μ : FinLaw Ω) {ι : Type} [Fintype ι]
    (M : ι → Ω → Matrix m n ℂ) (hind : μ.Indep M) (hcen : ∀ i, Centred μ (M i))
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (P : ι → Matrix m m ℂ) (Q : ι → Matrix n n ℂ)
    (hPh : ∀ i, (P i).IsHermitian) (hPp : ∀ i, P i * P i = P i)
    (hQh : ∀ i, (Q i).IsHermitian) (hQp : ∀ i, Q i * Q i = Q i)
    (hMl : ∀ i ω, μ.w ω ≠ 0 → ∀ x : m → ℂ,
      ∑ j, ‖((M i ω)ᴴ *ᵥ x) j‖ ^ 2 ≤ c i ^ 2 * ∑ j, ‖(P i *ᵥ x) j‖ ^ 2)
    (hMr : ∀ i ω, μ.w ω ≠ 0 → ∀ y : n → ℂ,
      ∑ j, ‖(M i ω *ᵥ y) j‖ ^ 2 ≤ c i ^ 2 * ∑ j, ‖(Q i *ᵥ y) j‖ ^ 2)
    {s : ℝ} (hs : 0 < s) (hsP : ∑ i, ((c i ^ 2 : ℝ) : ℂ) • P i = ((s : ℝ) : ℂ) • 1)
    (hsQ : ∑ i, ((c i ^ 2 : ℝ) : ℂ) • Q i = ((s : ℝ) : ℂ) • 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.P {ω | t < ‖∑ i, M i ω‖} ≤
      ((Fintype.card m : ℝ) + Fintype.card n) * Real.exp (-(t ^ 2) / (8 * s)) := by
  set X : ι → Ω → Matrix (m ⊕ n) (m ⊕ n) ℂ := fun i ω => dil (M i ω) with hX
  set A : ι → Matrix (m ⊕ n) (m ⊕ n) ℂ := fun i => ((c i : ℝ) : ℂ) • fromBlocks (P i) 0 0 (Q i)
    with hA
  have hAh : ∀ i, (A i).IsHermitian := by
    intro i
    simp only [hA, IsHermitian, conjTranspose_smul, fromBlocks_conjTranspose, (hPh i).eq,
      (hQh i).eq, conjTranspose_zero, Complex.star_def, Complex.conj_ofReal]
  have hA2 : ∀ i, A i ^ 2 = ((c i ^ 2 : ℝ) : ℂ) • fromBlocks (P i) 0 0 (Q i) := by
    intro i
    simp only [hA, pow_two, smul_mul_smul_comm, fromBlocks_multiply, hPp, hQp, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    push_cast; rfl
  have hsum : ∑ i, A i ^ 2 = ((s : ℝ) : ℂ) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) := by
    simp only [hA2]
    have : ∑ i, ((c i ^ 2 : ℝ) : ℂ) • fromBlocks (P i) 0 0 (Q i) =
        fromBlocks (∑ i, ((c i ^ 2 : ℝ) : ℂ) • P i) 0 0 (∑ i, ((c i ^ 2 : ℝ) : ℂ) • Q i) := by
      ext (x | x) (y | y) <;> simp [Matrix.sum_apply]
    rw [this, hsP, hsQ, ← fromBlocks_one, fromBlocks_smul]
    simp
  rcases isEmpty_or_nonempty (m ⊕ n) with hE | hN
  · -- no coordinates: all matrices vanish
    have hz : ∀ ω, ‖∑ i, M i ω‖ = 0 := by
      intro ω
      have hm : IsEmpty m := ⟨fun x => hE.false (Sum.inl x)⟩
      have : ∑ i, M i ω = 0 := by ext x; exact hm.elim x
      rw [this, norm_zero]
    have hS : {ω | t < ‖∑ i, M i ω‖} = ∅ := by
      ext ω; simp [hz ω, not_lt.2 ht]
    rw [hS]
    have h0 : μ.P (∅ : Set Ω) = 0 := by
      classical
      rw [FinLaw.P_eq_sum]; simp
    rw [h0]; positivity
  · have hone : ‖(1 : Matrix (m ⊕ n) (m ⊕ n) ℂ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
    have hnorm : ‖∑ i, A i ^ 2‖ = s := by
      rw [hsum, norm_smul, hone, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hind' : μ.Indep X := hind.comp (fun _ => dil)
    have hcen' : ∀ i, Centred μ (X i) := by
      intro i
      unfold Centred
      simp only [hX]
      rw [EM_dil, show μ.EM (M i) = 0 from hcen i]
      simp [dil]
    have hsq : ∀ i ω, μ.w ω ≠ 0 → (A i ^ 2 - X i ω ^ 2).PosSemidef := by
      intro i ω hω
      refine posSemidef_sq_sub_sq (dil_isHermitian _) (hAh i) fun v => ?_
      rw [sumSq_dil_mulVec]
      have hAv : A i *ᵥ v = ((c i : ℝ) : ℂ) • Sum.elim (P i *ᵥ (v ∘ Sum.inl))
          (Q i *ᵥ (v ∘ Sum.inr)) := by
        simp only [hA, Matrix.smul_mulVec, fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
          zero_add]
      rw [hAv, Fintype.sum_sum_type]
      simp only [Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc i), mul_pow, ← Finset.mul_sum]
      have h1 := hMr i ω hω (v ∘ Sum.inr)
      have h2 := hMl i ω hω (v ∘ Sum.inl)
      linarith
    have key := tropp_hoeffding μ X hind' (fun i ω => dil_isHermitian _) hcen' A hAh hsq t ht
    rw [hnorm, Fintype.card_sum, Nat.cast_add] at key
    refine le_trans (FinLaw.P_mono μ ?_) key
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have : ∑ i, X i ω = dil (∑ i, M i ω) := by
      simp only [hX]; rw [dil_sum]
    rw [this]
    exact lamMaxGe_dil ht hω

end Rect

end Graded
