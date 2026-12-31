import GradedSynthesis.Haar.Net

/-!
# Haar moments of block operator norms

These serve the balancing lemma of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md).

For a random matrix `G(V)` on `U(z)` with Haar-mean zero entries that is `L`-Lipschitz for the
Frobenius distance, and a `β × β` block `Y = G[e₁, e₂]`:
`𝔼 ‖Y‖^{2ν} ≤ 7 (C L² (β + ν)/z)^ν` (`haar_block_moment`). Proof: `‖Y‖ ≤ 3 max_{x,y ∈ net} |⟨x,Yy⟩|`
(`opNorm_le_net`), the sub-Gaussian moments of order `q = β + ν` of each `⟨x, Y y⟩`
(`haar_moment_le` for the real and imaginary parts), the net size `≤ 13068^β ≤ 13068^q`, and the
comparison `g^{2ν} ≤ T^{2ν} + g^{2q}/T^{2q-2ν}`.
-/

open Matrix MeasureTheory WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace

set_option synthInstance.maxSize 2048
set_option linter.unusedSectionVars false

namespace Graded.Net

variable {I : Type} [Fintype I] [DecidableEq I] {J : Type} [Fintype J] [DecidableEq J]

/-- The net constant. -/
noncomputable def Cnet : ℝ := 10 ^ 12

lemma inner_toEuclideanCLM_eq (A : Matrix J J ℂ) (x y : EuclideanSpace ℂ J) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) A y⟫_ℂ = ∑ i, ∑ j, star (x i) * y j * A i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma norm_inner_toEuclideanCLM_le (A : Matrix J J ℂ) (x y : EuclideanSpace ℂ J) :
    ‖⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) A y⟫_ℂ‖ ≤ ‖x‖ * fnorm A * ‖y‖ := by
  calc ‖⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) A y⟫_ℂ‖
      ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖y‖) := by
        gcongr
        rw [← Matrix.l2_opNorm_toEuclideanCLM A]
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖x‖ * (fnorm A * ‖y‖) := by gcongr; exact norm_le_fnorm A
    _ = ‖x‖ * fnorm A * ‖y‖ := by ring

/-- `|w|^{2q} ≤ 2^q (|Re w|^{2q} + |Im w|^{2q})`. -/
lemma norm_pow_le_re_im (w : ℂ) (q : ℕ) :
    ‖w‖ ^ (2 * q) ≤ 2 ^ q * (|w.re| ^ (2 * q) + |w.im| ^ (2 * q)) := by
  have h1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [pow_mul, h1, pow_mul, pow_mul, sq_abs, sq_abs]
  set a := w.re ^ 2
  set b := w.im ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  rcases le_total a b with hab | hab
  · calc (a + b) ^ q ≤ (2 * b) ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q
      _ = 2 ^ q * b ^ q := by rw [mul_pow]
      _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
          gcongr; linarith [pow_nonneg ha q]
  · calc (a + b) ^ q ≤ (2 * a) ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q
      _ = 2 ^ q * a ^ q := by rw [mul_pow]
      _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
          gcongr; linarith [pow_nonneg hb q]

/-- `g^p ≤ T^p + g^{p'} / T^{p' - p}` for `p ≤ p'`. -/
lemma pow_le_add_pow_div {g T : ℝ} (hg : 0 ≤ g) (hT : 0 < T) {p p' : ℕ} (hp : p ≤ p') :
    g ^ p ≤ T ^ p + g ^ p' / T ^ (p' - p) := by
  rcases le_total g T with hgT | hgT
  · have := pow_le_pow_left₀ hg hgT p
    have : 0 ≤ g ^ p' / T ^ (p' - p) := by positivity
    linarith
  · have h1 : g ^ p * T ^ (p' - p) ≤ g ^ p' := by
      calc g ^ p * T ^ (p' - p) ≤ g ^ p * g ^ (p' - p) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hgT _) (pow_nonneg hg _)
        _ = g ^ p' := by rw [← pow_add]; congr 1; omega
    have h2 : g ^ p ≤ g ^ p' / T ^ (p' - p) := by
      rw [le_div_iff₀ (pow_pos hT _)]; exact h1
    linarith [pow_nonneg hT.le p]

/-- **Haar moments of a block operator norm.** -/
theorem haar_block_moment (μ : Measure (UGrp I)) (hμ : IsHaarProb μ) (hz : 4 ≤ Fintype.card I)
    (hJ : 1 ≤ Fintype.card J) (e₁ e₂ : J → I) (h₁ : Function.Injective e₁)
    (h₂ : Function.Injective e₂) (G : UGrp I → Matrix I I ℂ)
    (hmean : ∀ x y, ∫ V, G V x y ∂μ = 0) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ U V : UGrp I,
      fnorm (G U - G V) ≤ L * fnorm ((U : Matrix I I ℂ) - (V : Matrix I I ℂ)))
    (ν : ℕ) (hν : 1 ≤ ν) :
    ∫ V, ‖(G V).submatrix e₁ e₂‖ ^ (2 * ν) ∂μ ≤
      7 * (Cnet * L ^ 2 * (Fintype.card J + ν) / Fintype.card I) ^ ν := by
  haveI := hμ.prob
  set β := Fintype.card J with hβ
  set z : ℝ := (Fintype.card I : ℝ) with hzdef
  have hz0 : 0 < z := by rw [hzdef]; exact_mod_cast (show 0 < Fintype.card I by omega)
  set Y : UGrp I → Matrix J J ℂ := fun V => (G V).submatrix e₁ e₂ with hY
  -- continuity
  have hGcont : ∀ x y, Continuous fun V => G V x y := fun x y =>
    HaarM.continuous_of_lipE (L := L) fun U V => by
      rw [← Matrix.sub_apply]
      exact (HaarM.norm_entry_le_fnorm _ x y).trans (hlip U V)
  have hYcont : Continuous Y := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact hGcont (e₁ i) (e₂ j)
  have hYnorm : Continuous fun V => ‖Y V‖ := continuous_norm.comp hYcont
  -- the degenerate case
  rcases eq_or_lt_of_le hL with hL0 | hLpos
  · subst hL0
    have hzero : ∀ V, Y V = 0 := by
      intro V
      have hconst : ∀ U x y, G U x y = G V x y := fun U x y => by
        have h1 := hlip U V
        rw [zero_mul] at h1
        have h2 := HaarM.norm_entry_le_fnorm (G U - G V) x y
        rw [Matrix.sub_apply] at h2
        exact sub_eq_zero.mp (norm_le_zero_iff.mp (h2.trans h1))
      ext i j
      have := hmean (e₁ i) (e₂ j)
      have e : ∫ U, G U (e₁ i) (e₂ j) ∂μ = G V (e₁ i) (e₂ j) := by
        rw [integral_congr_ae (Filter.Eventually.of_forall fun U => hconst U (e₁ i) (e₂ j)),
          integral_const, probReal_univ, one_smul]
      rw [e] at this
      simp [Y, this]
    have h0 : ∀ V, ‖(G V).submatrix e₁ e₂‖ ^ (2 * ν) = 0 := fun V => by
      rw [show (G V).submatrix e₁ e₂ = Y V from rfl, hzero, norm_zero,
        zero_pow (show 2 * ν ≠ 0 by omega)]
    simp only [h0, integral_zero]
    have hC : (0 : ℝ) ≤ Cnet := by unfold Cnet; positivity
    positivity
  -- nets
  obtain ⟨hN1, hNcard, hN2⟩ := net_spec (J := J) hJ
  set N := net (J := J) (Nat.sqrt β + 1) with hN
  set q := β + ν with hq
  have hqpos : 1 ≤ q := by omega
  set L' : ℝ := 25 / 16 * L with hL'
  set φ : EuclideanSpace ℂ J → EuclideanSpace ℂ J → UGrp I → ℂ :=
    fun x y V => ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) (Y V) y⟫_ℂ with hφ
  have hφlip : ∀ x ∈ N, ∀ y ∈ N, ∀ U V : UGrp I,
      ‖φ x y U - φ x y V‖ ≤ L' * fnorm ((U : Matrix I I ℂ) - (V : Matrix I I ℂ)) := by
    intro x hx y hy U V
    have e : φ x y U - φ x y V =
        ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) (Y U - Y V) y⟫_ℂ := by
      simp only [φ, map_sub, ContinuousLinearMap.sub_apply, inner_sub_right]
    rw [e]
    refine (norm_inner_toEuclideanCLM_le _ x y).trans ?_
    have hsub : Y U - Y V = (G U - G V).submatrix e₁ e₂ := by
      ext i j; simp [Y]
    rw [hsub]
    have h1 := fnorm_submatrix_le (G U - G V) e₁ e₂ h₁ h₂
    have h2 := hlip U V
    have hx' := hN1 x hx
    have hy' := hN1 y hy
    calc ‖x‖ * fnorm ((G U - G V).submatrix e₁ e₂) * ‖y‖
        ≤ 5 / 4 * (L * fnorm ((U : Matrix I I ℂ) - (V : Matrix I I ℂ))) * (5 / 4) :=
          mul_le_mul (mul_le_mul hx' (h1.trans h2) (fnorm_nonneg _) (by norm_num)) hy'
            (norm_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hL (fnorm_nonneg _)))
      _ = L' * fnorm ((U : Matrix I I ℂ) - (V : Matrix I I ℂ)) := by rw [hL']; ring
  have hφcont : ∀ x y, Continuous (φ x y) := fun x y => by
    have : φ x y = fun V => ∑ i, ∑ j, star (x i) * y j * G V (e₁ i) (e₂ j) := by
      funext V; simp only [φ]; rw [inner_toEuclideanCLM_eq]; rfl
    rw [this]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (hGcont _ _)
  have hφmean : ∀ x y, ∫ V, φ x y V ∂μ = 0 := fun x y => by
    have : ∀ V, φ x y V = ∑ i, ∑ j, star (x i) * y j * G V (e₁ i) (e₂ j) := by
      intro V; simp only [φ]; rw [inner_toEuclideanCLM_eq]; rfl
    rw [integral_congr_ae (Filter.Eventually.of_forall this)]
    show ∫ V, ∑ i, ∑ j, star (x i) * y j * G V (e₁ i) (e₂ j) ∂μ = 0
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      HaarM.integrable_of_cont (f := fun V => star (x i) * y j * G V (e₁ i) (e₂ j))
        (continuous_const.mul (hGcont _ _)) μ]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finset_sum _ fun j _ =>
      HaarM.integrable_of_cont (f := fun V => star (x i) * y j * G V (e₁ i) (e₂ j))
        (continuous_const.mul (hGcont _ _)) μ]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, hmean, mul_zero]
  -- moments of a single matrix coefficient
  have hφmom : ∀ x ∈ N, ∀ y ∈ N, ∫ V, ‖φ x y V‖ ^ (2 * q) ∂μ ≤
      2 ^ q * (6 * (96 * q * L' ^ 2 / z) ^ q) := by
    intro x hx y hy
    have hint : Integrable (φ x y) μ := HaarM.integrable_of_cont (hφcont x y) μ
    have hre : ∫ V, (φ x y V).re ∂μ = 0 := by
      have := integral_re (𝕜 := ℂ) hint
      simp only [RCLike.re_to_complex] at this
      rw [this, hφmean]; simp
    have him : ∫ V, (φ x y V).im ∂μ = 0 := by
      have := integral_im (𝕜 := ℂ) hint
      simp only [RCLike.im_to_complex] at this
      rw [this, hφmean]; simp
    have hlre : ∀ U V : UGrp I, |(φ x y U).re - (φ x y V).re| ≤
        L' * fnorm ((U : Matrix I I ℂ) - (V : Matrix I I ℂ)) := fun U V => by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hφlip x hx y hy U V)
    have hlim : ∀ U V : UGrp I, |(φ x y U).im - (φ x y V).im| ≤
        L' * fnorm ((U : Matrix I I ℂ) - (V : Matrix I I ℂ)) := fun U V => by
      rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (hφlip x hx y hy U V)
    have hL'0 : 0 ≤ L' := by rw [hL']; positivity
    have m1 := HaarM.haar_moment_le μ hμ hz (fun V => (φ x y V).re) L' hL'0 hlre q hqpos
    have m2 := HaarM.haar_moment_le μ hμ hz (fun V => (φ x y V).im) L' hL'0 hlim q hqpos
    simp only [hre, him, sub_zero] at m1 m2
    have hcre : Continuous fun V => |(φ x y V).re| ^ (2 * q) :=
      ((Complex.continuous_re.comp (hφcont x y)).abs).pow _
    have hcim : Continuous fun V => |(φ x y V).im| ^ (2 * q) :=
      ((Complex.continuous_im.comp (hφcont x y)).abs).pow _
    calc ∫ V, ‖φ x y V‖ ^ (2 * q) ∂μ
        ≤ ∫ V, 2 ^ q * (|(φ x y V).re| ^ (2 * q) + |(φ x y V).im| ^ (2 * q)) ∂μ :=
          integral_mono (HaarM.integrable_of_cont ((hφcont x y).norm.pow _) μ)
            (HaarM.integrable_of_cont (continuous_const.mul (hcre.add hcim)) μ)
            fun V => norm_pow_le_re_im _ q
      _ = 2 ^ q * (∫ V, |(φ x y V).re| ^ (2 * q) ∂μ + ∫ V, |(φ x y V).im| ^ (2 * q) ∂μ) := by
          rw [integral_const_mul, integral_add (HaarM.integrable_of_cont hcre μ)
            (HaarM.integrable_of_cont hcim μ)]
      _ ≤ 2 ^ q * (3 * (96 * q * L' ^ 2 / z) ^ q + 3 * (96 * q * L' ^ 2 / z) ^ q) := by
          gcongr
      _ = 2 ^ q * (6 * (96 * q * L' ^ 2 / z) ^ q) := by ring
  -- the net bound, pointwise
  have hNne : N.Nonempty := by
    obtain ⟨x, hx, -⟩ := hN2 0 (by simp)
    exact ⟨x, hx⟩
  have hpt : ∀ V, ‖Y V‖ ^ (2 * q) ≤ 9 ^ q * ∑ x ∈ N, ∑ y ∈ N, ‖φ x y V‖ ^ (2 * q) := by
    intro V
    obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image (N ×ˢ N)
      (fun p : EuclideanSpace ℂ J × EuclideanSpace ℂ J => ‖φ p.1 p.2 V‖) (hNne.product hNne)
    have hop : ‖Y V‖ ≤ 3 * ‖φ p.1 p.2 V‖ :=
      opNorm_le_net hN1 hN2 (Y V) fun x hx y hy =>
        hpmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
    have hp' := Finset.mem_product.mp hp
    calc ‖Y V‖ ^ (2 * q) ≤ (3 * ‖φ p.1 p.2 V‖) ^ (2 * q) :=
          pow_le_pow_left₀ (norm_nonneg _) hop _
      _ = 9 ^ q * ‖φ p.1 p.2 V‖ ^ (2 * q) := by rw [mul_pow, pow_mul]; norm_num
      _ ≤ 9 ^ q * ∑ x ∈ N, ∑ y ∈ N, ‖φ x y V‖ ^ (2 * q) := by
          gcongr
          calc ‖φ p.1 p.2 V‖ ^ (2 * q) ≤ ∑ y ∈ N, ‖φ p.1 y V‖ ^ (2 * q) :=
                Finset.single_le_sum (f := fun y => ‖φ p.1 y V‖ ^ (2 * q))
                  (fun _ _ => by positivity) hp'.2
            _ ≤ ∑ x ∈ N, ∑ y ∈ N, ‖φ x y V‖ ^ (2 * q) :=
                Finset.single_le_sum (f := fun x => ∑ y ∈ N, ‖φ x y V‖ ^ (2 * q))
                  (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hp'.1
  -- the moment of order `q`
  set A : ℝ := Cnet * L ^ 2 / z with hA
  have hApos : 0 < A := by rw [hA]; unfold Cnet; positivity
  have hcN : ∀ x y, Continuous fun V => ‖φ x y V‖ ^ (2 * q) := fun x y =>
    ((hφcont x y).norm).pow _
  have hYq : ∫ V, ‖Y V‖ ^ (2 * q) ∂μ ≤ 6 * (A * q) ^ q := by
    have hint_sum : Integrable (fun V => 9 ^ q * ∑ x ∈ N, ∑ y ∈ N, ‖φ x y V‖ ^ (2 * q)) μ :=
      HaarM.integrable_of_cont (continuous_const.mul (continuous_finsetSum _ fun x _ =>
        continuous_finsetSum _ fun y _ => hcN x y)) μ
    calc ∫ V, ‖Y V‖ ^ (2 * q) ∂μ ≤ ∫ V, 9 ^ q * ∑ x ∈ N, ∑ y ∈ N, ‖φ x y V‖ ^ (2 * q) ∂μ :=
          integral_mono (HaarM.integrable_of_cont (hYnorm.pow _) μ) hint_sum hpt
      _ = 9 ^ q * ∑ x ∈ N, ∑ y ∈ N, ∫ V, ‖φ x y V‖ ^ (2 * q) ∂μ := by
          rw [integral_const_mul, integral_finset_sum _ fun x _ => integrable_finset_sum _
            fun y _ => HaarM.integrable_of_cont (hcN x y) μ]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [integral_finset_sum _ fun y _ => HaarM.integrable_of_cont (hcN x y) μ]
      _ ≤ 9 ^ q * ∑ x ∈ N, ∑ y ∈ N, 2 ^ q * (6 * (96 * q * L' ^ 2 / z) ^ q) := by
          gcongr with x hx y hy
          exact hφmom x hx y hy
      _ = 9 ^ q * ((N.card : ℝ) ^ 2 * (2 ^ q * (6 * (96 * q * L' ^ 2 / z) ^ q))) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 9 ^ q * (((13068 : ℝ) ^ 2) ^ q * (2 ^ q * (6 * (96 * q * L' ^ 2 / z) ^ q))) := by
          gcongr
          calc (N.card : ℝ) ^ 2 ≤ ((13068 : ℝ) ^ β) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hNcard 2
            _ = ((13068 : ℝ) ^ 2) ^ β := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ ((13068 : ℝ) ^ 2) ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 6 * (9 * 13068 ^ 2 * 2 * (96 * q * L' ^ 2 / z)) ^ q := by
          rw [mul_pow (9 * 13068 ^ 2 * 2 : ℝ), mul_pow (9 * 13068 ^ 2 : ℝ), mul_pow (9 : ℝ)]
          ring
      _ ≤ 6 * (A * q) ^ q := by
          have e1 : (9 : ℝ) * 13068 ^ 2 * 2 * (96 * q * L' ^ 2 / z) =
              (9 * 13068 ^ 2 * 2 * 96 * (25 / 16) ^ 2) * (L ^ 2 * q / z) := by
            rw [hL']; ring
          have e2 : A * q = 10 ^ 12 * (L ^ 2 * q / z) := by rw [hA]; unfold Cnet; ring
          have key : (9 : ℝ) * 13068 ^ 2 * 2 * (96 * q * L' ^ 2 / z) ≤ A * q := by
            rw [e1, e2]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) key q) (by norm_num)
  -- the moment of order `ν`
  set Tq : ℝ := Real.sqrt (A * q) with hTq
  have hTq2 : Tq ^ 2 = A * q := Real.sq_sqrt (by positivity)
  have hTqpos : 0 < Tq := Real.sqrt_pos.mpr (by
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity)
  have hpt2 : ∀ V, ‖Y V‖ ^ (2 * ν) ≤ Tq ^ (2 * ν) + ‖Y V‖ ^ (2 * q) / Tq ^ (2 * q - 2 * ν) :=
    fun V => pow_le_add_pow_div (norm_nonneg _) hTqpos (by omega)
  calc ∫ V, ‖(G V).submatrix e₁ e₂‖ ^ (2 * ν) ∂μ = ∫ V, ‖Y V‖ ^ (2 * ν) ∂μ := rfl
    _ ≤ ∫ V, (Tq ^ (2 * ν) + ‖Y V‖ ^ (2 * q) / Tq ^ (2 * q - 2 * ν)) ∂μ :=
        integral_mono (HaarM.integrable_of_cont (hYnorm.pow _) μ)
          (HaarM.integrable_of_cont (continuous_const.add ((hYnorm.pow _).div_const _)) μ) hpt2
    _ = Tq ^ (2 * ν) + (∫ V, ‖Y V‖ ^ (2 * q) ∂μ) / Tq ^ (2 * q - 2 * ν) := by
        have h1 := integral_add (μ := μ) (integrable_const (Tq ^ (2 * ν)))
          ((HaarM.integrable_of_cont (f := fun V => ‖Y V‖ ^ (2 * q)) (hYnorm.pow (2 * q))
            μ).div_const (Tq ^ (2 * q - 2 * ν)))
        rw [h1, integral_const, probReal_univ, one_smul, integral_div]
    _ ≤ Tq ^ (2 * ν) + 6 * (A * q) ^ q / Tq ^ (2 * q - 2 * ν) := by gcongr
    _ = (A * q) ^ ν + 6 * (A * q) ^ q / (A * q) ^ (q - ν) := by
        rw [pow_mul, hTq2, show 2 * q - 2 * ν = 2 * (q - ν) by omega, pow_mul, hTq2]
    _ = 7 * (A * q) ^ ν := by
        have hAq : (0 : ℝ) < A * q := by
          have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
          positivity
        have hsplit : (A * q) ^ q = (A * q) ^ ν * (A * q) ^ (q - ν) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit]
        have hne : (A * q) ^ (q - ν) ≠ 0 := (pow_pos hAq _).ne'
        field_simp
        ring
    _ = 7 * (Cnet * L ^ 2 * (Fintype.card J + ν) / Fintype.card I) ^ ν := by
        congr 2
        rw [hA, hzdef, hq]
        push_cast
        ring

end Graded.Net
