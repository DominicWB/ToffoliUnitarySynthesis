import GradedSynthesis.Closures.Concentration.BasisProjection
import GradedSynthesis.Closures.Elementary.BalancingCommon

/-!
# The change of basis from the projected norms (Lemma 5.2, Appendix A.4)

For two independent changes of basis `Q_L` and `Q_R`, Lemma A.3 controls all the blocks of
`Q_L A Q_R†` at once.

* First choose `Q_R` and test the real and imaginary parts of every row of `A` on every block of
  `D` coordinates. The `j`th block of columns `A_j = A Q_R† Π_j` then satisfies
  `‖A_j‖_F² ≤ (1 + 1/n_d) μ ‖A‖_F²`.
* Conditional on `Q_R`, test the real and imaginary parts of the columns of each `A_j`, which gives
  `‖Π_i Q_L A_j‖_F² ≤ (1 + 1/n_d)² μ² ‖A‖_F²`.
* Let `Π'_j` project onto the real span of the real and imaginary parts of the `m` columns in block
  `j` of `A_j`. Its rank is at most `2m` and `Π'_j A_j = A_j`, so
  `‖Π_i Q_L A_j‖ ≤ ‖Π_i Q_L Π'_j‖ ‖A_j‖ ≤ 16 √μ ‖A‖`.

All the estimates hold together with probability at least `1 - 5/16 = 11/16`.

* `block_bounds`: the deterministic consequences of the tests.
* `cells_prob`: both bounds of Lemma 5.2 for all blocks with probability at least `11/16`.
* `balancingStatementFull`, `balancingStatement`: **Lemma 5.2** with the circuit, the seed length
  and the common denominator.
-/

open Matrix Module
open scoped Matrix.Norms.L2Operator

namespace Graded.Paper.BasisBalance

open BasisProjection

/-! ### The projection onto the real span of finitely many vectors -/

section Span

variable {X ι : Type*} [Fintype X] [DecidableEq X]

/-- The orthogonal projection onto the real span of the vectors `v i`, as a matrix. -/
noncomputable def spanProj (v : ι → X → ℝ) : Matrix X X ℝ :=
  (Matrix.toEuclideanCLM (n := X) (𝕜 := ℝ)).symm
    (Submodule.span ℝ (Set.range fun i => WithLp.toLp 2 (v i))).starProjection

lemma toEuclideanCLM_spanProj (v : ι → X → ℝ) :
    Matrix.toEuclideanCLM (n := X) (𝕜 := ℝ) (spanProj v) =
      (Submodule.span ℝ (Set.range fun i => WithLp.toLp 2 (v i))).starProjection :=
  StarAlgEquiv.apply_symm_apply _ _

lemma spanProj_transpose (v : ι → X → ℝ) : (spanProj v)ᵀ = spanProj v := by
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, spanProj, ← map_star]
  congr 1
  exact isStarProjection_starProjection.isSelfAdjoint

lemma spanProj_mul_self (v : ι → X → ℝ) : spanProj v * spanProj v = spanProj v := by
  rw [spanProj, ← map_mul]
  congr 1
  exact isStarProjection_starProjection.isIdempotentElem

lemma rank_spanProj_le [Fintype ι] (v : ι → X → ℝ) : (spanProj v).rank ≤ Fintype.card ι := by
  have h1 : (spanProj v).rank =
      finrank ℝ (LinearMap.range (Matrix.toLpLin 2 2 (spanProj v))) := by
    rw [Matrix.toLpLin_eq_toLin]
    exact Matrix.rank_eq_finrank_range_toLin _ _ _
  have h2 : Matrix.toLpLin 2 2 (spanProj v) =
      ((Submodule.span ℝ (Set.range fun i => WithLp.toLp 2 (v i))).starProjection :
        EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X) := by
    rw [← toEuclideanCLM_spanProj]; rfl
  rw [h1, h2]
  have h3 := Submodule.range_starProjection
    (Submodule.span ℝ (Set.range fun i => (WithLp.toLp 2 (v i) : EuclideanSpace ℝ X)))
  rw [h3]
  exact finrank_range_le_card _

lemma spanProj_mulVec (v : ι → X → ℝ) (i : ι) : spanProj v *ᵥ v i = v i := by
  have h : Matrix.toEuclideanCLM (n := X) (𝕜 := ℝ) (spanProj v) (WithLp.toLp 2 (v i)) =
      WithLp.toLp 2 (v i) := by
    rw [toEuclideanCLM_spanProj]
    exact Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span ⟨i, rfl⟩)
  exact congrArg WithLp.ofLp h

end Span

/-! ### The tests and their consequences -/

section Tests

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The real (`false`) or imaginary (`true`) part of a complex vector. -/
def part (b : Bool) (v : X → ℂ) : X → ℝ := fun k => if b then (v k).im else (v k).re

/-- The test of a real vector `r` of any length: `‖Π Q r‖² ≤ s ‖r‖²`. -/
def VecTest (S : Finset X) (Q : Matrix X X ℝ) (s : ℝ) (r : X → ℝ) : Prop :=
  ∑ k, ((coordProj S * Q) *ᵥ r) k ^ 2 ≤ s * ∑ k, r k ^ 2

/-- If the real and imaginary parts of the columns of `C` pass the test, then
`‖Π Q C‖_F² ≤ s ‖C‖_F²`: the squared lengths of the two parts add because `Q` is real. -/
lemma fnorm_sq_proj_mul_le {S : Finset X} {Q : Matrix X X ℝ} {s : ℝ} (C : Matrix X X ℂ)
    (h : ∀ (c : X) (b : Bool), VecTest S Q s (part b fun k => C k c)) :
    fnorm (toC (coordProj S * Q) * C) ^ 2 ≤ s * fnorm C ^ 2 := by
  have e : ∀ c : ℂ, ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := fun c => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [fnorm_sq, fnorm_sq, Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖C i j‖ ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have h1 := h c false
  have h2 := h c true
  simp only [VecTest, part, if_true, Bool.false_eq_true, if_false] at h1 h2
  have hcol : ∀ k, ‖(toC (coordProj S * Q) * C) k c‖ ^ 2 =
      ((coordProj S * Q) *ᵥ fun k => (C k c).re) k ^ 2 +
        ((coordProj S * Q) *ᵥ fun k => (C k c).im) k ^ 2 := fun k => by
    have h3 : (toC (coordProj S * Q) * C) k c = (toC (coordProj S * Q) *ᵥ fun k => C k c) k := rfl
    rw [h3, toC_mulVec, Complex.sq_norm, Complex.normSq_add_mul_I]
  simp_rw [hcol, e, Finset.sum_add_distrib]
  rw [mul_add]
  exact add_le_add h1 h2

/-- `A_j = A Q_R† Π_j`: the block `S` of columns of `A Q_R†`, with zeros in the other columns. -/
noncomputable def colBlock (A : Matrix X X ℂ) (Q : Matrix X X ℝ) (S : Finset X) : Matrix X X ℂ :=
  A * (toC Q)ᴴ * Sec3.dproj S

lemma colBlock_apply (A : Matrix X X ℂ) (Q : Matrix X X ℝ) (S : Finset X) (k c : X) :
    colBlock A Q S k c = if c ∈ S then (A * (toC Q)ᴴ) k c else 0 := by
  rw [colBlock, Sec3.dproj, Matrix.mul_diagonal]
  split_ifs <;> simp

/-- `Π'_j`: the projection onto the real span of the real and imaginary parts of the columns in
block `S` of `A Q_R†`. -/
noncomputable def colProj (A : Matrix X X ℂ) (Q : Matrix X X ℝ) (S : Finset X) : Matrix X X ℝ :=
  spanProj fun p : S × Bool => part p.2 fun k => (A * (toC Q)ᴴ) k p.1

lemma rank_colProj_le (A : Matrix X X ℂ) (Q : Matrix X X ℝ) (S : Finset X) :
    (colProj A Q S).rank ≤ 2 * S.card := by
  refine (rank_spanProj_le _).trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]

/-- `Π'_j A_j = A_j`. -/
lemma colProj_mul_colBlock (A : Matrix X X ℂ) (Q : Matrix X X ℝ) (S : Finset X) :
    toC (colProj A Q S) * colBlock A Q S = colBlock A Q S := by
  ext k c
  have h3 : (toC (colProj A Q S) * colBlock A Q S) k c =
      (toC (colProj A Q S) *ᵥ fun k => colBlock A Q S k c) k := rfl
  rw [h3]
  by_cases hc : c ∈ S
  · simp_rw [colBlock_apply, if_pos hc]
    rw [toC_mulVec]
    have h1 : (colProj A Q S *ᵥ fun k => ((A * (toC Q)ᴴ) k c).re) k = ((A * (toC Q)ᴴ) k c).re :=
      congrFun (spanProj_mulVec
        (fun p : S × Bool => part p.2 fun k => (A * (toC Q)ᴴ) k p.1) (⟨c, hc⟩, false)) k
    have h2 : (colProj A Q S *ᵥ fun k => ((A * (toC Q)ᴴ) k c).im) k = ((A * (toC Q)ᴴ) k c).im :=
      congrFun (spanProj_mulVec
        (fun p : S × Bool => part p.2 fun k => (A * (toC Q)ᴴ) k p.1) (⟨c, hc⟩, true)) k
    rw [h1, h2, Complex.re_add_im]
  · simp_rw [colBlock_apply, if_neg hc]
    simp [Matrix.mulVec, dotProduct]

/-- **The deterministic part of Lemma 5.2**: if the rows of `A` pass the vector test for `Q_R` on
the block `S_j`, the columns of `A Q_R†` pass it for `Q_L` on the block `S_i`, and
`‖Π_i Q_L Π'_j‖ ≤ κ`, then the block `Π_i Q_L A Q_R† Π_j` satisfies both norm bounds. -/
theorem block_bounds {A : Matrix X X ℂ} {QL QR : Matrix X X ℝ} (hQR : ‖QR‖ ≤ 1)
    {Si Sj : Finset X} {s κ : ℝ} (hs : 0 ≤ s)
    (hR : ∀ (c : X) (b : Bool), VecTest Sj QR s (part b fun k => Aᴴ k c))
    (hL : ∀ (c : X) (b : Bool), VecTest Si QL s (part b fun k => (A * (toC QR)ᴴ) k c))
    (hO : ‖coordProj Si * QL * colProj A QR Sj‖ ≤ κ) :
    ‖Sec3.dproj Si * (toC QL * A * (toC QR)ᴴ) * Sec3.dproj Sj‖ ≤ κ * ‖A‖ ∧
      fnorm (Sec3.dproj Si * (toC QL * A * (toC QR)ᴴ) * Sec3.dproj Sj) ^ 2 ≤
        s ^ 2 * fnorm A ^ 2 := by
  have e : Sec3.dproj Si * (toC QL * A * (toC QR)ᴴ) * Sec3.dproj Sj =
      toC (coordProj Si * QL) * colBlock A QR Sj := by
    rw [toC_mul, toC_coordProj, colBlock]
    simp only [Matrix.mul_assoc]
  have hP : ‖Sec3.dproj Sj‖ ≤ 1 := by
    rw [← toC_coordProj, norm_toC]
    refine norm_proj_le_one (by rw [coordProj, Matrix.diagonal_transpose]) ?_
    rw [coordProj, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    split_ifs <;> simp
  rw [e]
  constructor
  · -- the operator norm
    have h1 : ‖colBlock A QR Sj‖ ≤ ‖A‖ := by
      have h2 : ‖(toC QR)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose, norm_toC]; exact hQR
      calc ‖colBlock A QR Sj‖ ≤ ‖A * (toC QR)ᴴ‖ * ‖Sec3.dproj Sj‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖A‖ * ‖(toC QR)ᴴ‖ * ‖Sec3.dproj Sj‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ ‖A‖ * 1 * 1 := by gcongr
        _ = ‖A‖ := by ring
    calc ‖toC (coordProj Si * QL) * colBlock A QR Sj‖
        = ‖toC (coordProj Si * QL * colProj A QR Sj) * colBlock A QR Sj‖ := by
          rw [toC_mul _ (colProj A QR Sj), Matrix.mul_assoc, colProj_mul_colBlock]
      _ ≤ ‖coordProj Si * QL * colProj A QR Sj‖ * ‖colBlock A QR Sj‖ := by
          rw [← norm_toC (coordProj Si * QL * colProj A QR Sj)]
          exact Matrix.l2_opNorm_mul _ _
      _ ≤ κ * ‖A‖ := mul_le_mul hO h1 (norm_nonneg _) ((norm_nonneg _).trans hO)
  · -- the Frobenius norm: first the rows, then the columns
    have h1 : fnorm (colBlock A QR Sj) ^ 2 ≤ s * fnorm A ^ 2 := by
      have e1 : (colBlock A QR Sj)ᴴ = toC (coordProj Sj * QR) * Aᴴ := by
        rw [colBlock, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          Sec3.dproj_conjTranspose, toC_mul, toC_coordProj, Matrix.mul_assoc]
      rw [← fnorm_conjTranspose (colBlock A QR Sj), e1, ← fnorm_conjTranspose A]
      exact fnorm_sq_proj_mul_le _ hR
    have h2 : fnorm (toC (coordProj Si * QL) * colBlock A QR Sj) ^ 2 ≤
        s * fnorm (colBlock A QR Sj) ^ 2 := by
      refine fnorm_sq_proj_mul_le _ fun c b => ?_
      by_cases hc : c ∈ Sj
      · simp_rw [colBlock_apply, if_pos hc]
        exact hL c b
      · simp_rw [colBlock_apply, if_neg hc]
        have h0 : part b (fun _ : X => (0 : ℂ)) = 0 := by
          funext k; simp [part]
        rw [h0, VecTest, Matrix.mulVec_zero]
        simp
    calc _ ≤ s * fnorm (colBlock A QR Sj) ^ 2 := h2
      _ ≤ s * (s * fnorm A ^ 2) := by gcongr
      _ = s ^ 2 * fnorm A ^ 2 := by ring

end Tests

/-! ### The probability of the tests -/

section Prob

variable {l u β : ℕ}

/-- The law of the seed of one change of basis, with `t = 2 n_d`. -/
noncomputable abbrev seedLaw (l q : ℕ) :
    FinLaw (Bits (Fin (Walsh.seedLen (8 * (2 * (l + 1))) (2 * (2 * (l + 1))) q))) :=
  bitsLaw (Walsh.seedLen (8 * (2 * (l + 1))) (2 * (2 * (l + 1))) q)

/-- `(1 + 1/n_d) μ` with `μ = m/z`. -/
noncomputable abbrev vecScale (l u β : ℕ) : ℝ :=
  (1 + 1 / ((l : ℝ) + 1)) * (2 ^ β / 2 ^ (u + β))

/-- The vector test for a real vector of any length fails with probability at most `1/(16 d²)`:
normalise a nonzero vector and use Lemma A.3. -/
theorem P_not_vecTest (hl : 4095 ≤ l) (hb : (l + 1) ^ 5 ≤ 2 ^ β) (hlo : l ≤ 2 * (u + β))
    (hhi : u + β ≤ l) (hq : u + β ≠ 0) {S : Finset (Bits (Fin (u + β)))} (hS : S.card = 2 ^ β)
    (r : Bits (Fin (u + β)) → ℝ) :
    (seedLaw l (u + β)).P
      {ω | ¬ VecTest S (basisMatrix (u + β) hq (l + 1) ω) (vecScale l u β) r} ≤
        1 / (16 * (2 ^ l) ^ 2) := by
  set N : ℝ := ∑ k, r k ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hN0.eq_or_lt with h0 | hpos
  · have hr : r = 0 := by
      funext k
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (r k)).1
        (hN.symm.trans h0.symm) k (Finset.mem_univ k)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hempty : {ω | ¬ VecTest S (basisMatrix (u + β) hq (l + 1) ω) (vecScale l u β) r} = ∅ := by
      ext ω
      simp [hr, VecTest]
    rw [hempty]
    simp only [FinLaw.P_eq_sum, Set.mem_empty_iff_false, if_false, Finset.sum_const_zero]
    positivity
  · have hsq : (Real.sqrt N)⁻¹ ^ 2 = N⁻¹ := by rw [inv_pow, Real.sq_sqrt hN0]
    have hx : ∑ k, ((Real.sqrt N)⁻¹ • r) k ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsq]
      exact inv_mul_cancel₀ hpos.ne'
    refine (FinLaw.P_mono _ fun ω hω => ?_).trans
      ((basis_projections hl hb hlo hhi hq S hS).1 _ hx)
    simp only [Set.mem_setOf_eq, VecTest, not_le] at hω ⊢
    have e : ∑ i, ((coordProj S * basisMatrix (u + β) hq (l + 1) ω) *ᵥ
        ((Real.sqrt N)⁻¹ • r)) i ^ 2 =
        N⁻¹ * ∑ i, ((coordProj S * basisMatrix (u + β) hq (l + 1) ω) *ᵥ r) i ^ 2 := by
      simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsq]
    rw [e, ← div_eq_inv_mul, lt_div_iff₀ hpos]
    exact hω

/-- The union bound for a finite family of tests that each fail with probability at most `p`. -/
lemma P_not_forall_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (ν : FinLaw Ω) {R : ι → Ω → Prop}
    {p : ℝ} (h : ∀ x, ν.P {ω | ¬ R x ω} ≤ p) :
    ν.P {ω | ¬ ∀ x, R x ω} ≤ Fintype.card ι * p := by
  have hsub : {ω | ¬ ∀ x, R x ω} ⊆ ⋃ x, {ω | ¬ R x ω} := fun ω hω => by
    simpa only [Set.mem_setOf_eq, not_forall, Set.mem_iUnion] using hω
  refine (FinLaw.P_mono _ hsub).trans ((FinLaw.P_union_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun x _ => h x).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Both norm bounds for all blocks**: let `S_j`, `j < D = 2^u`, be blocks of `m = 2^β`
coordinates and let `A` be any complex matrix. With probability at least `11/16` over two
independent changes of basis, every block `Π_i Q_L A Q_R† Π_j` satisfies
`‖·‖ ≤ 16 √μ ‖A‖` and `‖·‖_F² ≤ ((1 + 1/n_d) μ)² ‖A‖_F²`. -/
theorem blocks_prob (hl : 4095 ≤ l) (hb : (l + 1) ^ 5 ≤ 2 ^ β) (hlo : l ≤ 2 * (u + β))
    (hhi : u + β ≤ l) (hq : u + β ≠ 0) (S : Fin (2 ^ u) → Finset (Bits (Fin (u + β))))
    (hS : ∀ j, (S j).card = 2 ^ β) (A : Matrix (Bits (Fin (u + β))) (Bits (Fin (u + β))) ℂ) :
    11 / 16 ≤ ((seedLaw l (u + β)).prod (seedLaw l (u + β))).P
      {ω | ∀ i j, ‖Sec3.dproj (S i) * (Walsh.walshWord (u + β) hq (2 * (l + 1)) ω.1 * A *
            (Walsh.walshWord (u + β) hq (2 * (l + 1)) ω.2)ᴴ) * Sec3.dproj (S j)‖ ≤
          16 * Real.sqrt (2 ^ β / 2 ^ (u + β)) * ‖A‖ ∧
        fnorm (Sec3.dproj (S i) * (Walsh.walshWord (u + β) hq (2 * (l + 1)) ω.1 * A *
            (Walsh.walshWord (u + β) hq (2 * (l + 1)) ω.2)ᴴ) * Sec3.dproj (S j)) ^ 2 ≤
          vecScale l u β ^ 2 * fnorm A ^ 2} := by
  set ν := seedLaw l (u + β) with hν
  set Q := fun ω => basisMatrix (u + β) hq (l + 1) ω with hQ
  set s := vecScale l u β with hs
  set p : ℝ := 1 / (16 * (2 ^ l) ^ 2) with hp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  -- the tests of the rows for `Q_R`, and of the columns and the spans for `Q_L`
  let TR := fun ωR => ∀ x : Fin (2 ^ u) × Bits (Fin (u + β)) × Bool,
    VecTest (S x.1) (Q ωR) s (part x.2.2 fun k => Aᴴ k x.2.1)
  let TL := fun ωL ωR => ∀ x : Fin (2 ^ u) × Bits (Fin (u + β)) × Bool,
    VecTest (S x.1) (Q ωL) s (part x.2.2 fun k => (A * (toC (Q ωR))ᴴ) k x.2.1)
  let TO := fun ωL ωR => ∀ x : Fin (2 ^ u) × Fin (2 ^ u),
    ‖coordProj (S x.1) * Q ωL * colProj A (Q ωR) (S x.2)‖ ≤
      16 * Real.sqrt (2 ^ β / 2 ^ (u + β))
  have hz : (Fintype.card (Fin (2 ^ u) × Bits (Fin (u + β)) × Bool) : ℝ) =
      2 * (2 ^ u * 2 ^ (u + β)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    push_cast; ring
  -- `2 z D / (16 d²) ≤ 1/8`
  have hcount : (Fintype.card (Fin (2 ^ u) × Bits (Fin (u + β)) × Bool) : ℝ) * p ≤ 1 / 8 := by
    rw [hz, hp, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (2 : ℝ) ^ u * 2 ^ (u + β) ≤ (2 ^ l) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hR : ν.P {ωR | ¬ TR ωR} ≤ 1 / 8 :=
    le_trans (P_not_forall_le ν
      (R := fun (x : Fin (2 ^ u) × Bits (Fin (u + β)) × Bool) ωR =>
        VecTest (S x.1) (Q ωR) s (part x.2.2 fun k => Aᴴ k x.2.1))
      fun x => P_not_vecTest hl hb hlo hhi hq (hS x.1) (part x.2.2 fun k => Aᴴ k x.2.1)) hcount
  have hL : ∀ ωR, ν.P {ωL | ¬ TL ωL ωR} ≤ 1 / 8 := fun ωR =>
    le_trans (P_not_forall_le ν
      (R := fun (x : Fin (2 ^ u) × Bits (Fin (u + β)) × Bool) ωL =>
        VecTest (S x.1) (Q ωL) s (part x.2.2 fun k => (A * (toC (Q ωR))ᴴ) k x.2.1))
      fun x => P_not_vecTest hl hb hlo hhi hq (hS x.1)
        (part x.2.2 fun k => (A * (toC (Q ωR))ᴴ) k x.2.1)) hcount
  have hO : ∀ ωR, ν.P {ωL | ¬ TO ωL ωR} ≤ 1 / 16 := fun ωR => by
    refine le_trans (P_not_forall_le ν (p := 1 / (16 * (2 ^ u) ^ 2))
      (R := fun (x : Fin (2 ^ u) × Fin (2 ^ u)) ωL =>
        ‖coordProj (S x.1) * Q ωL * colProj A (Q ωR) (S x.2)‖ ≤
          16 * Real.sqrt (2 ^ β / 2 ^ (u + β))) fun x => ?_) (le_of_eq ?_)
    · simp only [not_le]
      exact (basis_projections hl hb hlo hhi hq (S x.1) (hS x.1)).2
        (colProj A (Q ωR) (S x.2)) (spanProj_transpose _) (spanProj_mul_self _)
        (by rw [← hS x.2]; exact rank_colProj_le _ _ _)
    · rw [Fintype.card_prod, Fintype.card_fin]
      push_cast
      field_simp
  -- the bounds for `Q_L` hold conditionally on every choice of `Q_R`
  set G := {ω : _ × _ | TR ω.2 ∧ TL ω.1 ω.2 ∧ TO ω.1 ω.2} with hG
  have hGc : (ν.prod ν).P {ω : _ × _ | ¬ (TR ω.2 ∧ TL ω.1 ω.2 ∧ TO ω.1 ω.2)} ≤ 5 / 16 := by
    have hsub : {ω : _ × _ | ¬ (TR ω.2 ∧ TL ω.1 ω.2 ∧ TO ω.1 ω.2)} ⊆
        {ω | ¬ TR ω.2} ∪ ({ω | ¬ TL ω.1 ω.2} ∪ {ω | ¬ TO ω.1 ω.2}) := by
      intro ω hω
      simp only [Set.mem_setOf_eq, not_and_or] at hω
      exact hω
    have h1 : (ν.prod ν).P {ω | ¬ TR ω.2} ≤ 1 / 8 := by
      rw [Walsh.P_prod_snd ν ν fun b => ¬ TR b]; exact hR
    have h2 : (ν.prod ν).P {ω | ¬ TL ω.1 ω.2} ≤ 1 / 8 := Walsh.P_prod_le_of_snd ν ν _ hL
    have h3 : (ν.prod ν).P {ω | ¬ TO ω.1 ω.2} ≤ 1 / 16 := Walsh.P_prod_le_of_snd ν ν _ hO
    have h4 := FinLaw.P_union_two (ν.prod ν) {ω | ¬ TL ω.1 ω.2} {ω | ¬ TO ω.1 ω.2}
    have h5 := FinLaw.P_union_two (ν.prod ν) {ω | ¬ TR ω.2}
      ({ω | ¬ TL ω.1 ω.2} ∪ {ω | ¬ TO ω.1 ω.2})
    exact (FinLaw.P_mono _ hsub).trans (by linarith)
  have hcomp := FinLaw.P_compl_eq (ν.prod ν)
    (fun ω : _ × _ => TR ω.2 ∧ TL ω.1 ω.2 ∧ TO ω.1 ω.2)
  have hGP : 11 / 16 ≤ (ν.prod ν).P G := by rw [hG]; linarith
  refine hGP.trans (FinLaw.P_mono _ fun ω hω i j => ?_)
  obtain ⟨h1, h2, h3⟩ := hω
  have hn : ‖Q ω.2‖ ≤ 1 := by
    rw [← norm_toC, toC_basisMatrix]
    exact opNorm_le_one_of_unitary (Walsh.walshWord_mem_unitary hq _ _)
  have t1 : ∀ c b, VecTest (S j) (Q ω.2) s (part b fun k => Aᴴ k c) := fun c b => h1 (j, c, b)
  have t2 : ∀ c b, VecTest (S i) (Q ω.1) s (part b fun k => (A * (toC (Q ω.2))ᴴ) k c) :=
    fun c b => h2 (i, c, b)
  have t3 : ‖coordProj (S i) * Q ω.1 * colProj A (Q ω.2) (S j)‖ ≤
      16 * Real.sqrt (2 ^ β / 2 ^ (u + β)) := h3 (i, j)
  have e1 : toC (Q ω.1) = Walsh.walshWord (u + β) hq (2 * (l + 1)) ω.1 := toC_basisMatrix hq _ _
  have e2 : toC (Q ω.2) = Walsh.walshWord (u + β) hq (2 * (l + 1)) ω.2 := toC_basisMatrix hq _ _
  have h := block_bounds hn hs0 t1 t2 t3
  rw [e1, e2] at h
  exact h

end Prob

/-! ### The blocks of Lemma 5.2 -/

section Cells

open Walsh

variable {l u β : ℕ}

/-- **Lemma 5.2, the norm bounds** (Eqs. (91) and (92)): for every complex matrix `A`, two
independent changes of basis give a block array in which every block satisfies
`‖Ã_ij‖ ≤ (16/√D) ‖A‖` and `τ(Ã_ij) ≤ ((1 + 1/n_d)/√D) τ(A)` with probability at least `11/16`,
where `τ` is the Frobenius norm divided by the square root of the dimension. -/
theorem cells_prob (hl : 4095 ≤ l) (hb : (l + 1) ^ 5 ≤ 2 ^ β) (hlo : l ≤ 2 * (u + β))
    (hhi : u + β ≤ l) (hq : u + β ≠ 0) (A : Op (Fin u ⊕ Fin β)) :
    (11 / 16 : ℝ) ≤ ((seedLaw l (u + β)).prod (seedLaw l (u + β))).P
      {ω | ∀ i j : Bits (Fin u),
        ‖cell (walshUB u β hq (2 * (l + 1)) ω.1 * A * (walshUB u β hq (2 * (l + 1)) ω.2)ᴴ) i j‖ ≤
            16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
        tauNorm (cell (walshUB u β hq (2 * (l + 1)) ω.1 * A *
            (walshUB u β hq (2 * (l + 1)) ω.2)ᴴ) i j) ≤
          (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ u) * tauNorm A} := by
  set σ := sigUB u β
  set ρ := rhoUB u β
  set A' := Matrix.reindex ρ.symm ρ.symm (Matrix.reindex σ σ A) with hA'
  have hAn : ‖A'‖ = ‖A‖ := by rw [hA', Round.normB_reindex, Round.normB_reindex]
  have hAf : fnorm A' = fnorm A := by rw [hA', Round.fnorm_reindex, Round.fnorm_reindex]
  have hAA : Matrix.reindex ρ ρ A' = Matrix.reindex σ σ A := by
    ext a b; simp [hA', Matrix.reindex_apply]
  let S : Fin (2 ^ u) → Finset (Bits (Fin (u + β))) := fun j =>
    (Sec3.bset (Y := Bits (Fin β)) j).map ρ.symm.toEmbedding
  have hS : ∀ j, (S j).card = 2 ^ β := fun j => by
    simp only [S, Finset.card_map, Sec3.card_bset]; simp
  refine (blocks_prob hl hb hlo hhi hq S hS A').trans (FinLaw.P_mono _ fun ω hω i j => ?_)
  obtain ⟨h1, h2⟩ := hω (eBlk u i) (eBlk u j)
  set M := walshWord (u + β) hq (2 * (l + 1)) ω.1 * A' *
    (walshWord (u + β) hq (2 * (l + 1)) ω.2)ᴴ with hM
  have hcell : cell (walshUB u β hq (2 * (l + 1)) ω.1 * A *
      (walshUB u β hq (2 * (l + 1)) ω.2)ᴴ) i j =
      Sec3.cell (Matrix.reindex ρ ρ M) (eBlk u i) (eBlk u j) := by
    rw [cell_eq_sec3, reindex_prod_conj, reindex_walshUB, reindex_walshUB, hM, reindex_prod_conj,
      hAA]
  clear_value M
  have hblk : Sec3.dproj (Sec3.bset (Y := Bits (Fin β)) (eBlk u i)) * Matrix.reindex ρ ρ M *
      Sec3.dproj (Sec3.bset (eBlk u j)) =
      Matrix.reindex ρ ρ (Sec3.dproj (S (eBlk u i)) * M * Sec3.dproj (S (eBlk u j))) := by
    change _ = Matrix.reindex ρ ρ (Sec3.dproj ((Sec3.bset (eBlk u i)).map ρ.symm.toEmbedding) * M *
      Sec3.dproj ((Sec3.bset (eBlk u j)).map ρ.symm.toEmbedding))
    rw [← dproj_reindex ρ, ← dproj_reindex ρ, ← Matrix.coe_reindexRingEquiv ℂ ρ, map_mul, map_mul]
  have g1 := Sec3.norm_cell_le (Matrix.reindex ρ ρ M) (eBlk u i) (eBlk u j)
  have g2 := Sec3.fnorm_cell_le (Matrix.reindex ρ ρ M) (eBlk u i) (eBlk u j)
  rw [hblk, Round.normB_reindex] at g1
  rw [hblk, Round.fnorm_reindex] at g2
  rw [hcell]
  have k1 := g1.trans h1
  have k2 := g2.trans h2
  rw [hAn] at k1
  rw [hAf] at k2
  have hD0 : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  have hb0 : (0 : ℝ) < (2 : ℝ) ^ β := by positivity
  have e1 : (2 : ℝ) ^ β / 2 ^ (u + β) = 1 / (2 : ℝ) ^ u := by
    rw [pow_add]; field_simp
  simp only [vecScale] at k2
  rw [e1] at k1 k2
  constructor
  · rw [Real.sqrt_div' 1 hD0.le, Real.sqrt_one] at k1
    calc _ ≤ _ := k1
      _ = 16 / Real.sqrt (2 ^ u) * ‖A‖ := by ring
  · have h3 := Real.sqrt_le_sqrt k2
    rw [Real.sqrt_sq (fnorm_nonneg _), ← mul_pow,
      Real.sqrt_sq (mul_nonneg (by positivity) (fnorm_nonneg A) :
        (0 : ℝ) ≤ (1 + 1 / ((l : ℝ) + 1)) * (1 / (2 : ℝ) ^ u) * fnorm A)] at h3
    have hy : (Fintype.card (Bits (Fin β)) : ℝ) = (2 : ℝ) ^ β := by simp
    have hz : (Fintype.card (Bits (Fin u ⊕ Fin β)) : ℝ) = (2 : ℝ) ^ u * (2 : ℝ) ^ β := by
      simp [pow_add]
    unfold tauNorm
    rw [hy, hz, Real.sqrt_mul hD0.le]
    have hsD := Real.sqrt_pos.2 hD0
    have hsb := Real.sqrt_pos.2 hb0
    have hDD : Real.sqrt ((2 : ℝ) ^ u) * Real.sqrt ((2 : ℝ) ^ u) = (2 : ℝ) ^ u :=
      Real.mul_self_sqrt hD0.le
    rw [div_le_iff₀ hsb]
    calc _ ≤ (1 + 1 / ((l : ℝ) + 1)) * (1 / (2 : ℝ) ^ u) * fnorm A := h3
      _ = (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt ((2 : ℝ) ^ u) *
            (fnorm A / (Real.sqrt ((2 : ℝ) ^ u) * Real.sqrt ((2 : ℝ) ^ β))) *
            Real.sqrt ((2 : ℝ) ^ β) := by
          conv_lhs => rw [← hDD]
          field_simp

/-- **Lemma 5.2**, with the probability from Lemma A.3 and the circuit from Lemma A.1: a common
elementary circuit applies the seeded change of basis, the seed has `O(n_d³)` bits, the circuit has
`O(n_d⁴)` operations, every basis matrix alternates `16 n_d` Walsh–Hadamard transforms with sign
matrices and has entries in `z^{-8 n_d} ℤ`, and both norm bounds hold for all blocks of any complex
matrix with probability at least `1/2`. -/
theorem balancingStatementFull : BalancingStatementFull := by
  refine ⟨4096, 3, by norm_num, ?_⟩
  intro l u β hl hb hlo hhi
  have hq : u + β ≠ 0 := by omega
  obtain ⟨gs, hElem, hMul, hLen⟩ := Round.walsh_coherent_unitary_gates u β (Round.tW l) hq
  refine ⟨seedLen (8 * Round.tW l) (2 * Round.tW l) (u + β), (6 * Round.tW l + 1) * (u + β) + 2,
    walshUB u β hq (Round.tW l), gs, ?_, ?_, ?_, hElem, hMul, ?_, ?_⟩
  · have hr := seedLen_le (n := l + 1) (q := u + β) (by omega)
    have hr' : ((seedLen (8 * Round.tW l) (2 * Round.tW l) (u + β) : ℕ) : ℝ) ≤
        68 * ((l : ℝ) + 1) ^ 3 := by
      unfold Round.tW
      exact_mod_cast hr
    have hnn : (0 : ℝ) ≤ ((l : ℝ) + 1) ^ 3 := by positivity
    linarith
  · unfold Round.tW
    set n := l + 1
    have hn : 4096 ≤ n := by omega
    have hq' : u + β ≤ n := by omega
    have h1 : (6 * (2 * n) + 1) * (u + β) + 2 ≤ 13 * (n * n) := by nlinarith
    have h2 : 13 * (n * n) ≤ n * (n * n) := by nlinarith
    have e3 : n ^ 3 = n * (n * n) := by ring
    omega
  · exact fun ω =>
      ⟨walshUB_mem_unitary hq _ ω, walshUB_real hq _ ω,
        walshUB_eq_alternatingWHT hq ω, walshUB_dyadic_denom hq ω⟩
  · rw [Circ.opCount_ofList]
    have hnat : ((6 * Round.tW l + 1) * (u + β) + 2) + gs.length ≤ 4096 * (l + 1) ^ 4 := by
      unfold Round.tW
      exact (Nat.add_le_add_left hLen _).trans
        (Round.coherent_prep_add_ops_le (n := l + 1) (q := u + β) (by omega) (by omega))
    exact_mod_cast hnat
  · intro A
    exact le_trans (by norm_num) (cells_prob hl hb hlo hhi hq A)

/-- The form of Lemma 5.2 with a separate circuit for every seed. -/
theorem balancingStatement : BalancingStatement :=
  Round.balancingStatement_of_full balancingStatementFull

end Cells

end Graded.Paper.BasisBalance
