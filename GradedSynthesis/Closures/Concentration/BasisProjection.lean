import GradedSynthesis.Closures.Concentration.SphereNet
import GradedSynthesis.Walsh.Tests
import GradedSynthesis.Walsh.Lemma41

/-!
# Concentration of the projected norms (Lemma A.3)

Let `Q` be the real orthogonal change of basis of Eq. (A4) with `t = 2 n_d`, let `Π` project onto
`m = z / D` coordinates and let `μ = m / z`.

* For a fixed real unit vector `x`, `Pr{‖Π Q x‖² > (1 + 1/n_d) μ} ≤ 1/(16 d²)`.
* For a fixed real orthogonal projection `Π'` of rank at most `2m`,
  `Pr{‖Π Q Π'‖ > 16 √μ} ≤ 1/(16 D²)`.

The proof of the second part follows the paper. For a Haar orthogonal matrix `O` the raw moment of
order `4m` gives `E ‖Π O x‖^{8m} ≤ (9μ)^{4m}`. A `1/2`-net of the unit sphere of the range of `Π'`
with at most `5^{2m}` points gives `E ‖Π O Π'‖^{8m} ≤ (81μ)^{4m}`, and comparing powers of the mean
gives `E Tr[(Π O Π' Oᵀ Π)^t] ≤ m (81μ)^t` (Eq. (A27)). The comparison of `Q` with `O` changes this
expectation by at most `z^{-2t}`, and Markov's inequality finishes the proof.

* `exists_range_net`: the net of the range of a projection.
* `haar_trace_moment`: Eq. (A27).
* `basis_projections`: **Lemma A.3**.
-/

open Matrix MeasureTheory Module
open scoped Matrix.Norms.L2Operator

namespace Graded.Paper.BasisProjection

/-! ### Operator norms of real matrices -/

section Norms

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq n]
  [DecidableEq k]

omit [DecidableEq m] in
lemma sum_sq_mulVec_le {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) (x : n → 𝕜) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (WithLp.toLp 2 x)) 2
  rwa [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h

omit [DecidableEq m] in
lemma opNorm_le_of_sum_sq {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : n → 𝕜, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖x j‖ ^ 2) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h x

/-- A real matrix regarded as a complex one. -/
def toC (A : Matrix m n ℝ) : Matrix m n ℂ := A.map Complex.ofRealHom

omit [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k] in
lemma toC_mul (A : Matrix m n ℝ) (B : Matrix n k ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
lemma toC_mulVec (A : Matrix m n ℝ) (x : n → ℂ) (i : m) :
    (toC A *ᵥ x) i =
      ((A *ᵥ fun j => (x j).re) i : ℂ) + ((A *ᵥ fun j => (x j).im) i : ℂ) * Complex.I := by
  simp only [Matrix.mulVec, dotProduct, toC, Matrix.map_apply, Complex.ofReal_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib, Complex.ofRealHom_eq_coe, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← Complex.re_add_im (x j)]
  ring

omit [DecidableEq m] in
/-- Regarding a real matrix as a complex one does not change its operator norm. -/
lemma norm_toC (A : Matrix m n ℝ) : ‖toC A‖ = ‖A‖ := by
  refine le_antisymm (opNorm_le_of_sum_sq _ (norm_nonneg _) fun x => ?_)
    (opNorm_le_of_sum_sq _ (norm_nonneg _) fun x => ?_)
  · have h1 := sum_sq_mulVec_le A fun j => (x j).re
    have h2 := sum_sq_mulVec_le A fun j => (x j).im
    have e : ∀ a b : ℝ, ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := fun a b => by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs]
    have e2 : ∀ c : ℂ, ‖c‖ ^ 2 = ‖c.re‖ ^ 2 + ‖c.im‖ ^ 2 := fun c => by
      rw [← e, Complex.re_add_im]
    simp_rw [toC_mulVec, e]
    rw [Finset.sum_congr rfl fun j _ => e2 (x j)]
    simp only [Finset.sum_add_distrib, mul_add]
    exact add_le_add h1 h2
  · have h := sum_sq_mulVec_le (toC A) fun j => (x j : ℂ)
    simp only [Complex.norm_real] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
    rw [toC_mulVec]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    have h0 : (A *ᵥ fun _ => (0 : ℝ)) i = 0 := by simp [Matrix.mulVec, dotProduct]
    rw [h0, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real]

omit [Fintype m] [DecidableEq m] in
/-- An orthogonal projection has norm at most one. -/
lemma norm_proj_le_one {T : Matrix n n ℝ} (hTs : Tᵀ = T) (hT : T * T = T) : ‖T‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self T
  rw [conjTranspose_eq_transpose_of_trivial, hTs, hT] at h
  nlinarith [norm_nonneg T, sq_nonneg (‖T‖ - 1)]

omit [DecidableEq m] in
/-- **A `1/2`-net of the unit sphere of the range of a projection** `T`, with at most `5^{rank T}`
points: every `A` satisfies `‖A T‖ ≤ 2 max ‖A x‖` over the points `x` of the net. -/
theorem exists_range_net {T : Matrix n n ℝ} (hTs : Tᵀ = T) (hT : T * T = T) :
    ∃ N : Finset (n → ℝ), (N.card : ℝ) ≤ 5 ^ T.rank ∧ (∀ x ∈ N, ∑ j, x j ^ 2 = 1) ∧
      ∀ (A : Matrix m n ℝ) {τ : ℝ}, 0 ≤ τ → (∀ x ∈ N, ∑ i, (A *ᵥ x) i ^ 2 ≤ τ ^ 2) →
        ‖A * T‖ ≤ 2 * τ := by
  classical
  let R : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.range (Matrix.toEuclideanLin T)
  have hrank : finrank ℝ R = T.rank := by
    change finrank ℝ (LinearMap.range (Matrix.toLpLin 2 2 T)) = T.rank
    rw [Matrix.toLpLin_eq_toLin]
    exact (Matrix.rank_eq_finrank_range_toLin T _ _).symm
  obtain ⟨N, h1, h2, h3⟩ := SphereNet.exists_sphere_net R (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨N.image fun r : R => (r : EuclideanSpace ℝ n).ofLp, ?_, ?_, ?_⟩
  · calc ((N.image fun r : R => (r : EuclideanSpace ℝ n).ofLp).card : ℝ) ≤ N.card := by
          exact_mod_cast Finset.card_image_le
      _ ≤ (1 + 2 / (1 / 2)) ^ finrank ℝ R := h2
      _ = 5 ^ T.rank := by rw [hrank]; norm_num
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
    have h := EuclideanSpace.norm_sq_eq (r : EuclideanSpace ℝ n)
    have hr1 : ‖(r : EuclideanSpace ℝ n)‖ = 1 := h1 r hr
    rw [hr1, one_pow] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  · intro A τ hτ hA
    let L : R →L[ℝ] EuclideanSpace ℝ m :=
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).comp R.subtypeL
    have hL : ∀ r : R, ‖L r‖ ^ 2 = ∑ i, (A *ᵥ (r : EuclideanSpace ℝ n).ofLp) i ^ 2 := fun r => by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    have hLn : ‖L‖ ≤ 2 * τ := by
      refine SphereNet.opNorm_le_two_mul_of_half_net L h3 hτ fun r hr => ?_
      refine abs_le_of_sq_le_sq' ?_ hτ |>.2
      rw [hL]
      exact hA _ (Finset.mem_image_of_mem _ hr)
    refine opNorm_le_of_sum_sq _ (by positivity) fun x => ?_
    let r : R := ⟨Matrix.toEuclideanLin T (WithLp.toLp 2 x), LinearMap.mem_range_self _ _⟩
    have e1 : ∑ i, ‖((A * T) *ᵥ x) i‖ ^ 2 = ‖L r‖ ^ 2 := by
      rw [hL, ← Matrix.mulVec_mulVec]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    have e2 : ‖r‖ ^ 2 ≤ ∑ j, ‖x j‖ ^ 2 := by
      have e3 : ‖r‖ ^ 2 = ∑ j, ‖(T *ᵥ x) j‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      rw [e3]
      refine (sum_sq_mulVec_le T x).trans ?_
      have := norm_proj_le_one hTs hT
      have h0 : (0 : ℝ) ≤ ∑ j, ‖x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ‖T‖ ^ 2 * ∑ j, ‖x j‖ ^ 2 ≤ 1 * ∑ j, ‖x j‖ ^ 2 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) this
        _ = _ := one_mul _
    rw [e1]
    calc ‖L r‖ ^ 2 ≤ (2 * τ * ‖r‖) ^ 2 := by
          gcongr; exact (L.le_opNorm r).trans (by gcongr)
      _ = (2 * τ) ^ 2 * ‖r‖ ^ 2 := mul_pow _ _ _
      _ ≤ (2 * τ) ^ 2 * ∑ j, ‖x j‖ ^ 2 := by gcongr

end Norms

/-- The projection onto the coordinates in `S`. -/
def coordProj {X : Type*} [DecidableEq X] (S : Finset X) : Matrix X X ℝ :=
  Matrix.diagonal fun a => if a ∈ S then 1 else 0

lemma toC_coordProj {X : Type} [DecidableEq X] (S : Finset X) :
    toC (coordProj S) = Sec3.dproj S := by
  ext i j
  by_cases h : i = j
  · subst h
    by_cases hi : i ∈ S <;> simp [toC, coordProj, Sec3.dproj, hi]
  · simp [toC, coordProj, Sec3.dproj, Matrix.diagonal_apply_ne _ h]

lemma sum_coordProj_mulVec_sq {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X)
    (M : Matrix X X ℝ) (x : X → ℝ) :
    ∑ i, ((coordProj S * M) *ᵥ x) i ^ 2 = ∑ i ∈ S, (M *ᵥ x) i ^ 2 := by
  have h : ∀ i, ((coordProj S * M) *ᵥ x) i ^ 2 = if i ∈ S then (M *ᵥ x) i ^ 2 else 0 := fun i => by
    rw [← Matrix.mulVec_mulVec, coordProj, Matrix.mulVec_diagonal]
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-! ### The trace moment for a Haar orthogonal matrix -/

/-- Comparison of powers of a mean: `Y^t ≤ a^t ((1 - t/K) + (t/K) (Y/a)^K)` for `t ≤ K`. -/
lemma pow_le_mean {Y a : ℝ} (hY : 0 ≤ Y) (ha : 0 < a) {t K : ℕ} (htK : t ≤ K) (hK : 0 < K) :
    Y ^ t ≤ a ^ t * ((1 - (t : ℝ) / K) + (t : ℝ) / K * (Y ^ K / a ^ K)) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hs0 : 0 ≤ (t : ℝ) / K := by positivity
  have hs1 : (t : ℝ) / K ≤ 1 := (div_le_one hKr).2 (by exact_mod_cast htK)
  have hu : 0 ≤ Y / a := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted hs0 (sub_nonneg.2 hs1) (pow_nonneg hu K)
    zero_le_one (by ring)
  have e : ((Y / a) ^ K) ^ ((t : ℝ) / K) = (Y / a) ^ t := by
    rw [← Real.rpow_natCast (Y / a) K, ← Real.rpow_mul hu, mul_div_cancel₀ _ hKr.ne',
      Real.rpow_natCast]
  rw [e, Real.one_rpow, mul_one, mul_one] at h
  calc Y ^ t = a ^ t * (Y / a) ^ t := by rw [div_pow]; field_simp
    _ ≤ a ^ t * ((t : ℝ) / K * (Y / a) ^ K + (1 - (t : ℝ) / K)) := by gcongr
    _ = _ := by rw [div_pow]; ring

open Walsh in
/-- **Eq. (A27)**: for a Haar orthogonal matrix `O`, a projection `Π` onto `m` coordinates and a
real orthogonal projection `T` of rank at most `2m`,
`E Tr[(Π O T Oᵀ Π)^t] ≤ m (81 m/z)^t` for `t = 2n ≤ 4m`. -/
theorem haar_trace_moment {z : Type} [Fintype z] [DecidableEq z] (μ : Measure (OGrp z))
    (hμ : IsOHaar μ) (S : Finset z) (hS : 0 < S.card) {T : Matrix z z ℝ} (hTs : Tᵀ = T)
    (hT : T * T = T) (hr : T.rank ≤ 2 * S.card) {n : ℕ} (hn : 0 < n) (hnS : 2 * n ≤ 4 * S.card) :
    ∫ O, trStat S (toC T) n (cplx O) ∂μ ≤
      S.card * (81 * (S.card / Fintype.card z)) ^ (2 * n) := by
  haveI := hμ.prob
  set m := S.card with hm
  have hmr : (0 : ℝ) < m := by exact_mod_cast hS
  have hz : (0 : ℝ) < Fintype.card z := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨(S.card_pos.1 hS).choose⟩
  set ν : ℝ := (m : ℝ) / Fintype.card z with hν
  have hν0 : 0 < ν := by positivity
  set a : ℝ := 81 * ν with ha
  have ha0 : 0 < a := by positivity
  set K := 4 * m with hK
  have hK0 : 0 < K := by omega
  set s : ℝ := ((2 * n : ℕ) : ℝ) / K with hs
  have hs0 : 0 ≤ s := by positivity
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_range_net (m := z) hTs hT
  have hTc : toC T * toC T = toC T := by rw [← toC_mul, hT]
  have hTh : (toC T)ᴴ = toC T := by
    ext i j
    simp only [toC, conjTranspose_apply, map_apply, Complex.ofRealHom_eq_coe, RCLike.star_def,
      Complex.conj_ofReal]
    rw [← Matrix.transpose_apply T, hTs]
  -- the raw moment of order `4m` of a point of the net
  have hmom : ∀ x ∈ N, ∫ O, blk S (sY x O) ^ K ∂μ ≤ (9 * ν) ^ K := by
    intro x hx
    refine (sphere_raw_le μ hμ (hN2 x hx) S K).trans (le_of_eq ?_)
    congr 1
    rw [hν, hK, ← hm]; push_cast; ring
  have hint : ∀ x, Integrable (fun O : OGrp z => blk S (sY x O) ^ K) μ := fun x =>
    integrable_ogrp μ ((continuous_blk S x).pow K)
  -- the pointwise bound by the net
  have hnet : ∀ O : OGrp z, (‖coordProj S * (O : Matrix z z ℝ) * T‖ ^ 2) ^ K ≤
      4 ^ K * ∑ x ∈ N, blk S (sY x O) ^ K := by
    intro O
    have hb0 : ∀ x, 0 ≤ blk S (sY x O) := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
    set M := ∑ x ∈ N, blk S (sY x O) ^ K with hM
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun x _ => pow_nonneg (hb0 x) _
    -- `τ² = M^{1/K}`
    set τ : ℝ := Real.sqrt (M ^ ((K : ℝ)⁻¹)) with hτ
    have hτK : (τ ^ 2) ^ K = M := by
      rw [hτ, Real.sq_sqrt (by positivity), Real.rpow_inv_natCast_pow hM0 hK0.ne']
    have hle := hN3 (coordProj S * (O : Matrix z z ℝ)) (Real.sqrt_nonneg _ : 0 ≤ τ) fun x hx => by
      rw [sum_coordProj_mulVec_sq]
      refine le_of_pow_le_pow_left₀ hK0.ne' (sq_nonneg _) ?_
      rw [hτK]
      exact Finset.single_le_sum (f := fun x => blk S (sY x O) ^ K)
        (fun x _ => pow_nonneg (hb0 x) _) hx
    calc (‖coordProj S * (O : Matrix z z ℝ) * T‖ ^ 2) ^ K ≤ ((2 * τ) ^ 2) ^ K := by gcongr
      _ = 4 ^ K * M := by rw [mul_pow, mul_pow, hτK]; norm_num
  -- the trace is bounded by the power of the norm
  have hpt : ∀ O : OGrp z, trStat S (toC T) n (cplx O) ≤
      m * a ^ (2 * n) * (1 - s) +
        m * a ^ (2 * n) * s * (4 ^ K / a ^ K) * ∑ x ∈ N, blk S (sY x O) ^ K := by
    intro O
    have h1 := trStat_le S hTc hTh (cplx O) hn
    have e : Sec3.dproj S * cplx O * toC T = toC (coordProj S * (O : Matrix z z ℝ) * T) := by
      rw [toC_mul, toC_mul, toC_coordProj]; rfl
    rw [e, norm_toC, show 4 * n = 2 * (2 * n) by ring, pow_mul] at h1
    set Y := ‖coordProj S * (O : Matrix z z ℝ) * T‖ ^ 2 with hY
    have h2 := pow_le_mean (sq_nonneg _ : 0 ≤ Y) ha0 hnS hK0
    calc trStat S (toC T) n (cplx O) ≤ m * Y ^ (2 * n) := h1
      _ ≤ m * (a ^ (2 * n) * ((1 - s) +
            s * ((4 ^ K * ∑ x ∈ N, blk S (sY x O) ^ K) / a ^ K))) := by
          gcongr
          refine h2.trans ?_
          gcongr
          exact hnet O
      _ = _ := by ring
  have hc0 : 0 ≤ m * a ^ (2 * n) * s * (4 ^ K / a ^ K) := by positivity
  have hsumint : Integrable (fun O : OGrp z => ∑ x ∈ N, blk S (sY x O) ^ K) μ :=
    integrable_finsetSum N fun x _ => hint x
  -- `4^{4m} 5^{2m} (9μ)^{4m} ≤ (81μ)^{4m}`
  have hnum : (4 : ℝ) ^ K * (5 ^ (2 * m) * (9 * ν) ^ K) ≤ a ^ K := by
    have e1 : (4 : ℝ) ^ K * (5 ^ (2 * m) * (9 * ν) ^ K) = (6400 * (9 * ν) ^ 4) ^ m := by
      rw [hK, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]; norm_num; ring_nf
    have e2 : a ^ K = (6561 * (9 * ν) ^ 4) ^ m := by
      rw [hK, pow_mul, ha]; congr 1; ring
    rw [e1, e2]
    gcongr
    norm_num
  have hsum : ∑ x ∈ N, ∫ O, blk S (sY x O) ^ K ∂μ ≤ 5 ^ (2 * m) * (9 * ν) ^ K :=
    calc ∑ x ∈ N, ∫ O, blk S (sY x O) ^ K ∂μ ≤ ∑ _x ∈ N, (9 * ν) ^ K := Finset.sum_le_sum hmom
      _ = N.card * (9 * ν) ^ K := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 ^ (2 * m) * (9 * ν) ^ K := by
          gcongr
          exact hN1.trans (pow_le_pow_right₀ (by norm_num) hr)
  calc ∫ O, trStat S (toC T) n (cplx O) ∂μ
      ≤ ∫ O, (m * a ^ (2 * n) * (1 - s) +
          m * a ^ (2 * n) * s * (4 ^ K / a ^ K) * ∑ x ∈ N, blk S (sY x O) ^ K) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun O => sq_nonneg _)
          ((integrable_const _).add (hsumint.const_mul _)) (Filter.Eventually.of_forall hpt)
    _ = m * a ^ (2 * n) * (1 - s) +
          m * a ^ (2 * n) * s * (4 ^ K / a ^ K) * ∑ x ∈ N, ∫ O, blk S (sY x O) ^ K ∂μ := by
        rw [integral_add (integrable_const _) (hsumint.const_mul _), integral_const,
          integral_const_mul, integral_finsetSum N fun x _ => hint x]
        simp
    _ ≤ m * a ^ (2 * n) * (1 - s) +
          m * a ^ (2 * n) * s * (4 ^ K / a ^ K) * (5 ^ (2 * m) * (9 * ν) ^ K) := by gcongr
    _ = m * a ^ (2 * n) * (1 - s) +
          m * a ^ (2 * n) * s * ((4 ^ K * (5 ^ (2 * m) * (9 * ν) ^ K)) / a ^ K) := by ring
    _ ≤ m * a ^ (2 * n) * (1 - s) + m * a ^ (2 * n) * s * 1 := by
        gcongr
        exact (div_le_one (by positivity)).2 hnum
    _ = m * a ^ (2 * n) := by ring

/-! ### The projected norms of the change of basis -/

/-- The change of basis of Eq. (A4) with `t = 2 n`, as a real matrix. -/
noncomputable def basisMatrix (q : ℕ) (hq : q ≠ 0) (n : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q))) :
    Matrix (Bits (Fin q)) (Bits (Fin q)) ℝ :=
  (Walsh.walshWord q hq (2 * n) ω).map Complex.re

lemma toC_basisMatrix {q : ℕ} (hq : q ≠ 0) (n : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q))) :
    toC (basisMatrix q hq n ω) = Walsh.walshWord q hq (2 * n) ω := by
  ext x y
  apply Complex.ext
  · simp [toC, basisMatrix]
  · simp [toC, basisMatrix, Walsh.walshWord_real hq]

/-- `Tr Π' ≤ z` for an orthogonal projection of a space of dimension `z`. -/
lemma fnorm_toC_proj_sq_le {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}
    (hTs : Tᵀ = T) (hT : T * T = T) : fnorm (toC T) ^ 2 ≤ Fintype.card X := by
  rw [fnorm_sq, Finset.sum_comm]
  calc ∑ j, ∑ i, ‖toC T i j‖ ^ 2 ≤ ∑ _j : X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h := sum_sq_mulVec_le (toC T) (Pi.single j 1)
        rw [norm_toC] at h
        have e : ∑ k, ‖(Pi.single j 1 : X → ℂ) k‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single j] <;> simp +contextual
        rw [e, mul_one, mulVec_single_one] at h
        exact h.trans (pow_le_one₀ (norm_nonneg _) (norm_proj_le_one hTs hT))
    _ = Fintype.card X := by simp

/-- `2 r^{l+1} ≤ 1/(16 · 4^l)` for `0 ≤ r ≤ 1/8`, used in both failure probabilities. -/
private lemma tail_numeric {l : ℕ} (hl : 4095 ≤ l) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 8) :
    2 * r ^ (l + 1) ≤ 1 / (16 * (2 ^ l) ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : r ^ (l + 1) ≤ (1 / 8) ^ (l + 1) := by gcongr
  have h2 : (4 : ℝ) ≤ 2 ^ l := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (1 / 8 : ℝ) ^ (l + 1) * (2 ^ l) ^ 3 = 1 / 8 := by
    rw [← pow_mul, mul_comm l 3, pow_mul, pow_succ, mul_right_comm, ← mul_pow]
    norm_num
  have h4 : (0 : ℝ) < 2 ^ l := by positivity
  have h5 : (1 / 8 : ℝ) ^ (l + 1) * (2 ^ l) ^ 2 * 4 ≤ 1 / 8 := by
    calc (1 / 8 : ℝ) ^ (l + 1) * (2 ^ l) ^ 2 * 4 ≤ (1 / 8) ^ (l + 1) * (2 ^ l) ^ 2 * 2 ^ l := by
          gcongr
      _ = (1 / 8) ^ (l + 1) * (2 ^ l) ^ 3 := by ring
      _ = 1 / 8 := h3
  calc 2 * r ^ (l + 1) * (16 * (2 ^ l) ^ 2) ≤ 2 * (1 / 8) ^ (l + 1) * (16 * (2 ^ l) ^ 2) := by
        gcongr
    _ = 8 * ((1 / 8 : ℝ) ^ (l + 1) * (2 ^ l) ^ 2 * 4) := by ring
    _ ≤ 1 := by linarith

open Walsh in
/-- **Lemma A.3** (concentration of the projected norms). Let `d = 2^l ≥ 2^4095`, `n_d = l + 1`,
`z = 2^{u+β}` and `D = 2^u` with `√d ≤ z ≤ d` and `m = z/D = 2^β ≥ n_d^5`. Let `Q` be the change of
basis of Eq. (A4) with `t = 2 n_d`, let `Π` project onto a fixed set `S` of `m` coordinates, and
let `μ = m/z = 1/D`. For a fixed real unit vector `x`,
`Pr{‖Π Q x‖² > (1 + 1/n_d) μ} ≤ 1/(16 d²)`, and for a fixed real orthogonal projection `T` of rank
at most `2m`, `Pr{‖Π Q T‖ > 16 √μ} ≤ 1/(16 D²)`. -/
theorem basis_projections {l u β : ℕ} (hl : 4095 ≤ l) (hb : (l + 1) ^ 5 ≤ 2 ^ β)
    (hlo : l ≤ 2 * (u + β)) (hhi : u + β ≤ l) (hq : u + β ≠ 0)
    (S : Finset (Bits (Fin (u + β)))) (hS : S.card = 2 ^ β) :
    (∀ x : Bits (Fin (u + β)) → ℝ, ∑ j, x j ^ 2 = 1 →
      (bitsLaw (Walsh.seedLen (8 * (2 * (l + 1))) (2 * (2 * (l + 1))) (u + β))).P
        {ω | (1 + 1 / ((l : ℝ) + 1)) * (2 ^ β / 2 ^ (u + β)) <
          ∑ i, ((coordProj S * basisMatrix (u + β) hq (l + 1) ω) *ᵥ x) i ^ 2} ≤
        1 / (16 * (2 ^ l) ^ 2)) ∧
    (∀ T : Matrix (Bits (Fin (u + β))) (Bits (Fin (u + β))) ℝ, Tᵀ = T → T * T = T →
      T.rank ≤ 2 * 2 ^ β →
      (bitsLaw (Walsh.seedLen (8 * (2 * (l + 1))) (2 * (2 * (l + 1))) (u + β))).P
        {ω | 16 * Real.sqrt (2 ^ β / 2 ^ (u + β)) <
          ‖coordProj S * basisMatrix (u + β) hq (l + 1) ω * T‖} ≤
        1 / (16 * (2 ^ u) ^ 2)) := by
  have hdim := Round.walsh_numeric_dim hl hlo
  change (4 * ((2 * (l + 1) : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ (u + β) at hdim
  have hSr : (S.card : ℝ) = 2 ^ β := by rw [hS]; push_cast; ring
  have hZ : (Fintype.card (Bits (Fin (u + β))) : ℝ) = 2 ^ (u + β) := by simp
  have hbr : ((l + 1 : ℕ) : ℝ) ^ 5 ≤ S.card := by rw [hS]; exact_mod_cast hb
  constructor
  · intro x hx
    have hx' : ∑ j, ‖((x j : ℝ) : ℂ)‖ ^ 2 = 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hx
    have h := vec_fail hq (n := l + 1) (by omega) hdim (Equiv.refl _) S hbr hx'
    rw [hSr, hZ] at h
    have hset : {ω | (1 + 1 / ((l : ℝ) + 1)) * (2 ^ β / 2 ^ (u + β)) <
          ∑ i, ((coordProj S * basisMatrix (u + β) hq (l + 1) ω) *ᵥ x) i ^ 2} =
        {ω | (1 + 1 / ((l + 1 : ℕ) : ℝ)) * (2 ^ β / 2 ^ (u + β)) <
          Sec3.vstat S (fun j => ((x j : ℝ) : ℂ))
            (Matrix.reindex (Equiv.refl _) (Equiv.refl _)
              (walshWord (u + β) hq (2 * (l + 1)) ω))} := by
      ext ω
      have e : Sec3.vstat S (fun j => ((x j : ℝ) : ℂ))
          (Matrix.reindex (Equiv.refl _) (Equiv.refl _) (walshWord (u + β) hq (2 * (l + 1)) ω)) =
          ∑ i, ((coordProj S * basisMatrix (u + β) hq (l + 1) ω) *ᵥ x) i ^ 2 := by
        rw [sum_coordProj_mulVec_sq, Matrix.reindex_refl_refl, ← toC_basisMatrix hq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [toC_mulVec]
        simp only [Complex.ofReal_re, Complex.ofReal_im]
        have h0 : (basisMatrix (u + β) hq (l + 1) ω *ᵥ fun _ => (0 : ℝ)) i = 0 := by
          simp [Matrix.mulVec, dotProduct]
        rw [h0, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
          sq_abs]
      simp only [Set.mem_setOf_eq, e, Nat.cast_add, Nat.cast_one]
    rw [hset]
    refine h.trans (tail_numeric hl (by positivity) ?_)
    have h1 : (4096 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hl
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · intro T hTs hT hr
    obtain ⟨μ, hμ⟩ := ohaar_exists (Bits (Fin (u + β)))
    set t := 2 * (l + 1) with ht
    set Z : ℝ := 2 ^ (u + β) with hZdef
    set m : ℝ := 2 ^ β with hmdef
    have hZ1 : 1 ≤ Z := one_le_pow₀ (by norm_num)
    have hZ0 : 0 < Z := by positivity
    have hm1 : 1 ≤ m := one_le_pow₀ (by norm_num)
    have hm0 : 0 < m := by positivity
    have hmZ : m ≤ Z := pow_le_pow_right₀ (by norm_num) (by omega)
    set ν : ℝ := m / Z with hν
    have hν0 : 0 < ν := by positivity
    set f := fun ω => trStat S (toC T) (l + 1) (walshWord (u + β) hq (2 * (l + 1)) ω) with hf
    have hf0 : ∀ ω, 0 ≤ f ω := fun ω => sq_nonneg _
    have hTc : toC T * toC T = toC T := by rw [← toC_mul, hT]
    have hTh : (toC T)ᴴ = toC T := by
      ext i j
      simp only [toC, conjTranspose_apply, map_apply, Complex.ofRealHom_eq_coe, RCLike.star_def,
        Complex.conj_ofReal]
      rw [← Matrix.transpose_apply T, hTs]
    have hsub : {ω | 16 * Real.sqrt ν < ‖coordProj S * basisMatrix (u + β) hq (l + 1) ω * T‖} ⊆
        {ω | (256 * ν) ^ t ≤ f ω} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      rw [← norm_toC, toC_mul, toC_mul, toC_coordProj, toC_basisMatrix] at hω
      refine le_trans ?_ (norm_pow_le_trStat S hTc hTh _ (Nat.succ_pos l))
      calc (256 * ν) ^ t = (16 * Real.sqrt ν) ^ (4 * (l + 1)) := by
            have e : (16 * Real.sqrt ν) ^ 2 = 256 * ν := by
              rw [mul_pow, Real.sq_sqrt hν0.le]; norm_num
            rw [ht, show 4 * (l + 1) = 2 * (2 * (l + 1)) by ring, pow_mul _ 2 (2 * (l + 1)), e]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hω.le _
    have hτ0 : 0 < (256 * ν) ^ t := by positivity
    refine (FinLaw.P_mono _ hsub).trans ((FinLaw.markov _ f hf0 hτ0).trans ?_)
    -- the comparison with a Haar orthogonal matrix changes the expectation by at most `z^{-2t}`
    have htr := walsh_trStat_transfer hq (Nat.succ_pos l) hdim S hTh μ hμ
    have hS4 : 2 * (l + 1) ≤ 4 * S.card := by
      have : l + 1 ≤ (l + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
      rw [hS]; omega
    have hhaar := haar_trace_moment μ hμ S (by rw [hS]; positivity) hTs hT (by rw [hS]; exact hr)
      (Nat.succ_pos l) hS4
    rw [hSr, hZ] at hhaar
    have herr : Real.sqrt ((S.card : ℝ) ^ (2 * (l + 1))) *
        (((2 : ℝ) ^ (u + β)) ^ (2 * (l + 1)))⁻¹ ^ 3 *
          Real.sqrt ((fnorm (toC T) ^ 2) ^ (2 * (l + 1))) ≤ (Z ^ t)⁻¹ ^ 2 := by
      have h1 : Real.sqrt ((S.card : ℝ) ^ (2 * (l + 1))) ≤ Real.sqrt (Z ^ t) := by
        apply Real.sqrt_le_sqrt; rw [hSr]; gcongr
      have h2 : Real.sqrt ((fnorm (toC T) ^ 2) ^ (2 * (l + 1))) ≤ Real.sqrt (Z ^ t) := by
        apply Real.sqrt_le_sqrt
        have := fnorm_toC_proj_sq_le hTs hT
        rw [hZ] at this
        gcongr
      have h3 : 0 < Z ^ t := by positivity
      calc _ ≤ Real.sqrt (Z ^ t) * (Z ^ t)⁻¹ ^ 3 * Real.sqrt (Z ^ t) := by gcongr
        _ = (Real.sqrt (Z ^ t) * Real.sqrt (Z ^ t)) * (Z ^ t)⁻¹ ^ 3 := by ring
        _ = (Z ^ t)⁻¹ ^ 2 := by rw [Real.mul_self_sqrt h3.le]; field_simp
    have hEf : (bitsLaw (seedLen (8 * (2 * (l + 1))) (2 * (2 * (l + 1))) (u + β))).E f ≤
        m * (81 * ν) ^ t + (Z ^ t)⁻¹ ^ 2 := htr.trans (add_le_add hhaar herr)
    -- the two terms of Markov's inequality
    have hr1 : (Z ^ t)⁻¹ ^ 2 ≤ (81 * ν) ^ t := by
      have h1 : Z⁻¹ ≤ 81 * ν := by
        rw [hν, inv_eq_one_div, ← mul_div_assoc]; gcongr; linarith
      have h2 : (Z ^ t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hZ1)
      have h3 : 0 ≤ (Z ^ t)⁻¹ := by positivity
      calc (Z ^ t)⁻¹ ^ 2 ≤ (Z ^ t)⁻¹ := by nlinarith
        _ = (Z⁻¹) ^ t := (inv_pow _ _).symm
        _ ≤ (81 * ν) ^ t := by gcongr
    have hratio : (81 * ν) ^ t = ((81 / 256) ^ 2) ^ (l + 1) * (256 * ν) ^ t := by
      rw [← pow_mul, ← ht, ← mul_pow]; congr 1; ring
    rw [div_le_iff₀ hτ0]
    calc _ ≤ m * (81 * ν) ^ t + (Z ^ t)⁻¹ ^ 2 := hEf
      _ ≤ m * (81 * ν) ^ t + m * (81 * ν) ^ t := by
          gcongr
          exact hr1.trans (le_mul_of_one_le_left (by positivity) hm1)
      _ = m * (2 * ((81 / 256 : ℝ) ^ 2) ^ (l + 1)) * (256 * ν) ^ t := by rw [hratio]; ring
      _ ≤ m * (1 / (16 * (2 ^ l) ^ 2)) * (256 * ν) ^ t := by
          gcongr
          exact tail_numeric hl (by positivity) (by norm_num)
      _ ≤ 1 / (16 * (2 ^ u) ^ 2) * (256 * ν) ^ t := by
          gcongr
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have h1 : m * (2 ^ u) ^ 2 ≤ ((2 : ℝ) ^ l) ^ 2 := by
            rw [hmdef, ← pow_mul, ← pow_mul, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          linarith

end Graded.Paper.BasisProjection
