import GradedSynthesis.Walsh.Sphere
import GradedSynthesis.Sec3.Haar

/-!
# Transfer of the vector statistic to the words (Appendix A)

For a matrix `V` and vectors `w₁ : I → ℂ`, `X : I → I → ℂ`, the `t`-th power of
`Σ_κ w₁(κ) Σ_{α,β} V_{κα} V_{κβ} X_{αβ}` is the bilinear form `⟨w, V^{⊗2t} v⟩` with the product
vectors `w = testW w₁`, `v = testV X` on `2t`-tuples (`bilin_testW_testV`), the first `t` and the
last `t` coordinates being paired. For a real orthogonal `V`, `X = x x^†` and
`w₁ = 1_S - |S|/|I|`, this is `(vstat S x V - |S|/|I|)^t` (`vstat_pow_eq`).

* `haar_vstat_centred`: (A24) for a complex unit vector under the Haar orthogonal measure, by
  convexity from the real and imaginary parts.
* `walsh_vstat_moment`: with `t = 2n`, the moment comparison (A6) transfers the centred moment to
  the words (A4): it exceeds `(12 n b / z²)^n` by at most `z^n z^{-6n}`.
-/

open Matrix MeasureTheory

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

/-! ### Pairing the two halves of `2t` coordinates -/

section Halves

variable {I : Type} [Fintype I] [DecidableEq I] {t : ℕ}

/-- The two halves of `Fin (2t)`. -/
def eT (t : ℕ) : Fin t ⊕ Fin t ≃ Fin (2 * t) :=
  finSumFinEquiv.trans (finCongr (two_mul t).symm)

/-- The tuple with halves `k₁`, `k₂`. -/
def joinT (k₁ k₂ : Fin t → I) : Fin (2 * t) → I := fun s => Sum.elim k₁ k₂ ((eT t).symm s)

@[simp] lemma joinT_inl (k₁ k₂ : Fin t → I) (l : Fin t) : joinT k₁ k₂ (eT t (.inl l)) = k₁ l := by
  simp [joinT]

@[simp] lemma joinT_inr (k₁ k₂ : Fin t → I) (l : Fin t) : joinT k₁ k₂ (eT t (.inr l)) = k₂ l := by
  simp [joinT]

/-- `2t`-tuples are pairs of `t`-tuples. -/
def joinEquiv (I : Type) (t : ℕ) : (Fin t → I) × (Fin t → I) ≃ (Fin (2 * t) → I) :=
  (Equiv.sumArrowEquivProdArrow (Fin t) (Fin t) I).symm.trans
    (Equiv.arrowCongr (eT t) (Equiv.refl I))

lemma joinEquiv_apply (k : (Fin t → I) × (Fin t → I)) : joinEquiv I t k = joinT k.1 k.2 := by
  funext s
  simp [joinEquiv, joinT, Equiv.arrowCongr_apply]
  rfl

lemma prod_two_mul {M : Type*} [CommMonoid M] (f : Fin (2 * t) → M) :
    ∏ s, f s = (∏ l : Fin t, f (eT t (.inl l))) * ∏ l : Fin t, f (eT t (.inr l)) := by
  rw [← Fintype.prod_sum_type (fun p => f (eT t p))]
  exact (Fintype.prod_equiv (eT t) _ _ (fun _ => rfl)).symm

lemma sum_two_mul {M : Type*} [AddCommMonoid M] (F : (Fin (2 * t) → I) → M) :
    ∑ K, F K = ∑ k₁ : Fin t → I, ∑ k₂ : Fin t → I, F (joinT k₁ k₂) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv (joinEquiv I t) _ F
    (fun k => by rw [joinEquiv_apply])]

/-- Products of single-coordinate sums. -/
lemma sum_prod_eq_pow {M : Type*} [CommSemiring M] (g : I → M) :
    ∑ k : Fin t → I, ∏ l, g (k l) = (∑ κ, g κ) ^ t := by
  rw [← Fin.prod_const, Fintype.prod_sum]

lemma sum_sum_prod_eq_prod {M : Type*} [CommSemiring M] (F : Fin t → I → I → M) :
    ∑ a : Fin t → I, ∑ b : Fin t → I, ∏ l, F l (a l) (b l) =
      ∏ l, ∑ α, ∑ β, F l α β := by
  rw [Fintype.prod_sum (fun l α => ∑ β, F l α β)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_sum (fun l β => F l (a l) β)]

end Halves

/-! ### The product vectors and the bilinear form -/

section Bilin

variable {I : Type} [Fintype I] [DecidableEq I] {t : ℕ}

/-- The output weights: `w(K) = Π_l w₁(K_l)` if the two halves of `K` agree, else `0`. -/
def testW (t : ℕ) (w₁ : I → ℂ) (K : Fin (2 * t) → I) : ℂ :=
  if (∀ l : Fin t, K (eT t (.inl l)) = K (eT t (.inr l))) then
    ∏ l : Fin t, w₁ (K (eT t (.inl l))) else 0

/-- The input vector: `v(A) = Π_l X(A_l, A_{t+l})`. -/
def testV (t : ℕ) (X : I → I → ℂ) (A : Fin (2 * t) → I) : ℂ :=
  ∏ l : Fin t, X (A (eT t (.inl l))) (A (eT t (.inr l)))

lemma testW_joinT (w₁ : I → ℂ) (k₁ k₂ : Fin t → I) :
    testW t w₁ (joinT k₁ k₂) = if k₁ = k₂ then ∏ l, w₁ (k₁ l) else 0 := by
  simp only [testW, joinT_inl, joinT_inr]
  congr 1
  exact propext ⟨fun h => funext h, fun h l => congrFun h l⟩

lemma testV_joinT (X : I → I → ℂ) (a b : Fin t → I) :
    testV t X (joinT a b) = ∏ l, X (a l) (b l) := by
  simp [testV]

/-- **The bilinear form of the product vectors.** -/
theorem bilin_testW_testV (w₁ : I → ℂ) (X : I → I → ℂ) (V : Matrix I I ℂ) :
    testW t w₁ ⬝ᵥ (tensPow (2 * t) V *ᵥ testV t X) =
      (∑ κ, w₁ κ * ∑ α, ∑ β, V κ α * V κ β * X α β) ^ t := by
  simp only [dotProduct, Matrix.mulVec, tensPow, Matrix.of_apply]
  rw [sum_two_mul]
  simp_rw [testW_joinT]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e : ∀ k : Fin t → I, (∏ l, w₁ (k l)) * ∑ A, (∏ s, V (joinT k k s) (A s)) * testV t X A =
      ∏ l, (w₁ (k l) * ∑ α, ∑ β, V (k l) α * V (k l) β * X α β) := by
    intro k
    rw [sum_two_mul]
    simp_rw [testV_joinT, prod_two_mul, joinT_inl, joinT_inr]
    have : ∀ a b : Fin t → I, (∏ l, V (k l) (a l)) * (∏ l, V (k l) (b l)) * ∏ l, X (a l) (b l) =
        ∏ l, (V (k l) (a l) * V (k l) (b l) * X (a l) (b l)) := by
      intro a b; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [this]
    rw [sum_sum_prod_eq_prod (fun l α β => V (k l) α * V (k l) β * X α β),
      ← Finset.prod_mul_distrib]
  simp_rw [e]
  exact sum_prod_eq_pow (M := ℂ) (fun κ => w₁ κ * ∑ α, ∑ β, V κ α * V κ β * X α β)

/-- The Euclidean square norm of the output weights: `(Σ_κ |w₁(κ)|²)^t`. -/
theorem nsq_testW (w₁ : I → ℂ) : nsq (testW t w₁) = (∑ κ, Complex.normSq (w₁ κ)) ^ t := by
  unfold nsq
  rw [sum_two_mul]
  simp_rw [testW_joinT]
  have e : ∀ k₁ : Fin t → I, ∑ k₂ : Fin t → I,
      Complex.normSq (if k₁ = k₂ then ∏ l, w₁ (k₁ l) else 0) =
        ∏ l, Complex.normSq (w₁ (k₁ l)) := by
    intro k₁
    rw [Finset.sum_eq_single k₁ (fun k₂ _ h => by rw [if_neg (Ne.symm h), map_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, map_prod]
  simp_rw [e]
  exact sum_prod_eq_pow (M := ℝ) (fun κ => Complex.normSq (w₁ κ))

/-- The Euclidean square norm of the input vector: `(Σ_{α,β} |X_{αβ}|²)^t`. -/
theorem nsq_testV (X : I → I → ℂ) :
    nsq (testV t X) = (∑ α, ∑ β, Complex.normSq (X α β)) ^ t := by
  unfold nsq
  rw [sum_two_mul]
  simp_rw [testV_joinT, map_prod]
  rw [sum_sum_prod_eq_prod (fun _ α β => Complex.normSq (X α β)), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

end Bilin

/-! ### The vector statistic -/

section Stat

variable {I : Type} [Fintype I] [DecidableEq I] {t : ℕ}

/-- The weights `1_S - |S|/|I|`. -/
noncomputable def wS (S : Finset I) (κ : I) : ℂ :=
  (if κ ∈ S then 1 else 0) - ((S.card : ℝ) / Fintype.card I : ℝ)

/-- The rank-one input `X = x x^†`. -/
def xX (x : I → ℂ) (α β : I) : ℂ := x α * star (x β)

/-- **The vector statistic as a bilinear form**: for a real unitary `V` and a unit vector `x`,
`(Σ_{i ∈ S} |(Vx)_i|² - |S|/|I|)^t = ⟨w, V^{⊗2t} v⟩`. -/
theorem vstat_pow_eq (S : Finset I) {x : I → ℂ} (hx : ∑ j, ‖x j‖ ^ 2 = 1) {V : Matrix I I ℂ}
    (hV : V ∈ Matrix.unitaryGroup I ℂ) (hre : ∀ a b, (V a b).im = 0) :
    ((Sec3.vstat S x V - (S.card : ℝ) / Fintype.card I : ℝ) : ℂ) ^ t =
      testW t (wS S) ⬝ᵥ (tensPow (2 * t) V *ᵥ testV t (xX x)) := by
  rw [bilin_testW_testV]
  congr 1
  have hc : ∀ κ, ∑ α, ∑ β, V κ α * V κ β * xX x α β = ((‖(V *ᵥ x) κ‖ ^ 2 : ℝ) : ℂ) := by
    intro κ
    have hVs : ∀ β, (starRingEnd ℂ) (V κ β) = V κ β := fun β => by
      apply Complex.ext <;> simp [hre]
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hVs, xX]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Complex.star_def]
    ring
  simp_rw [hc]
  have hu := Sec3.sumSq_mulVec_unitary hV x
  rw [hx] at hu
  simp only [wS, Sec3.vstat, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, ← Complex.ofReal_sum, hu]
  push_cast
  ring

end Stat

/-! ### Averages of bilinear forms -/

section Avg

variable {I : Type} [Fintype I] [DecidableEq I] {Ω : Type} [Fintype Ω]

lemma EC_mul_left' (ν : FinLaw Ω) (c : ℂ) (f : Ω → ℂ) :
    ν.EC (fun ω => c * f ω) = c * ν.EC f := by
  simp only [FinLaw.EC, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

lemma EC_mul_right' (ν : FinLaw Ω) (c : ℂ) (f : Ω → ℂ) :
    ν.EC (fun ω => f ω * c) = ν.EC f * c := by
  simp only [FinLaw.EC, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ => by ring

lemma EC_dot_mulVec {J : Type} [Fintype J] (ν : FinLaw Ω) (F : Ω → Matrix J J ℂ)
    (w v : J → ℂ) : ν.EC (fun ω => w ⬝ᵥ (F ω *ᵥ v)) = w ⬝ᵥ (ν.EM F *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, FinLaw.EM_apply]
  rw [FinLaw.EC_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EC_mul_left', FinLaw.EC_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => EC_mul_right' ν _ _

lemma integral_dot_mulVec {z : Type} [Fintype z] [DecidableEq z] (μ : Measure (OGrp z))
    [IsFiniteMeasure μ] (m : ℕ) (w v : (Fin m → z) → ℂ) :
    ∫ O, w ⬝ᵥ (tensPow m (cplx O) *ᵥ v) ∂μ = w ⬝ᵥ (oMom μ m *ᵥ v) := by
  simp only [dotProduct]
  rw [integral_finsetSum _ (fun i _ => (integrable_tensPow_mulVec μ m v i).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, oMom_mulVec_apply]

/-- **Cauchy–Schwarz** for complex dot products. -/
lemma norm_dot_le (w u : I → ℂ) : ‖w ⬝ᵥ u‖ ≤ Real.sqrt (nsq w) * Real.sqrt (nsq u) := by
  calc ‖w ⬝ᵥ u‖ ≤ ∑ i, ‖w i‖ * ‖u i‖ := by
        simp only [dotProduct]
        refine (norm_sum_le Finset.univ fun i => w i * u i).trans (le_of_eq ?_)
        simp
    _ ≤ Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ i, ‖u i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by simp only [nsq, Complex.sq_norm]

end Avg

/-! ### The Haar bound for a complex unit vector -/

section HaarVec

variable {z : Type} [Fintype z] [DecidableEq z]

lemma vstat_cplx (S : Finset z) (x : z → ℂ) (O : OGrp z) :
    Sec3.vstat S x (cplx O) =
      blk S (sY (fun j => (x j).re) O) + blk S (sY (fun j => (x j).im) O) := by
  simp only [Sec3.vstat, blk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hre : ((cplx O *ᵥ x) k).re = sY (fun j => (x j).re) O k := by
    simp [Matrix.mulVec, dotProduct, cplx, sY, Complex.re_sum]
  have him : ((cplx O *ᵥ x) k).im = sY (fun j => (x j).im) O k := by
    simp [Matrix.mulVec, dotProduct, cplx, sY, Complex.im_sum]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  ring

lemma sY_smul (c : ℝ) (a : z → ℝ) (O : OGrp z) : sY (c • a) O = c • sY a O := by
  simp [sY, Matrix.mulVec_smul]

lemma blk_smul (S : Finset z) (c : ℝ) (y : z → ℝ) : blk S (c • y) = c ^ 2 * blk S y := by
  simp only [blk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A real vector as its square norm times the block statistic of a unit vector (or zero). -/
lemma blk_normalise (S : Finset z) (a : z → ℝ) (O : OGrp z) {p : ℝ} (hp : p = ∑ j, a j ^ 2) :
    blk S (sY a O) = p * blk S (sY ((Real.sqrt p)⁻¹ • a) O) := by
  have hp0 : 0 ≤ p := hp ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hp0.lt_or_eq with hpos | hzero
  · rw [sY_smul, blk_smul, inv_pow, Real.sq_sqrt hp0, ← mul_assoc, mul_inv_cancel₀ hpos.ne',
      one_mul]
  · have ha : a = 0 := by
      funext j
      have : a j ^ 2 = 0 := by
        have := Finset.single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
        rw [← hp, ← hzero] at this
        exact le_antisymm this (sq_nonneg _)
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this
    rw [← hzero, zero_mul]
    subst ha
    simp [blk, sY]

lemma sum_sq_normalise (a : z → ℝ) (hp : 0 < ∑ j, a j ^ 2) :
    ∑ j, ((Real.sqrt (∑ j, a j ^ 2))⁻¹ • a) j ^ 2 = 1 := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
    Real.sq_sqrt hp.le]
  exact inv_mul_cancel₀ hp.ne'

/-- **(A24) for a complex unit vector**: `𝔼 (vstat_S(x) - b/z)^{2n} ≤ (12 n b / z²)^n` under the
Haar orthogonal measure, if `4n ≤ b`. -/
theorem haar_vstat_centred (μ : Measure (OGrp z)) (hμ : IsOHaar μ) (S : Finset z)
    {x : z → ℂ} (hx : ∑ j, ‖x j‖ ^ 2 = 1) (n : ℕ) (hn : 4 * n ≤ S.card) :
    ∫ O, (Sec3.vstat S x (cplx O) - S.card / Fintype.card z) ^ (2 * n) ∂μ ≤
      (12 * n * S.card / (Fintype.card z : ℝ) ^ 2) ^ n := by
  haveI := hμ.prob
  obtain ⟨a, ha⟩ : ∃ a : z → ℝ, a = fun j => (x j).re := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : z → ℝ, b = fun j => (x j).im := ⟨_, rfl⟩
  obtain ⟨pa, hpa⟩ : ∃ p : ℝ, p = ∑ j, a j ^ 2 := ⟨_, rfl⟩
  obtain ⟨pb, hpb⟩ : ∃ p : ℝ, p = ∑ j, b j ^ 2 := ⟨_, rfl⟩
  have hpa0 : 0 ≤ pa := hpa ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpb0 : 0 ≤ pb := hpb ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpab : pa + pb = 1 := by
    rw [hpa, hpb, ← hx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha, hb, Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = S.card / Fintype.card z := ⟨_, rfl⟩
  rw [← hm]
  have hpt : ∀ O : OGrp z, (Sec3.vstat S x (cplx O) - m) ^ (2 * n) ≤
      pa * (blk S (sY ((Real.sqrt pa)⁻¹ • a) O) - m) ^ (2 * n) +
        pb * (blk S (sY ((Real.sqrt pb)⁻¹ • b) O) - m) ^ (2 * n) := by
    intro O
    have e : Sec3.vstat S x (cplx O) - m =
        pa * (blk S (sY ((Real.sqrt pa)⁻¹ • a) O) - m) +
          pb * (blk S (sY ((Real.sqrt pb)⁻¹ • b) O) - m) := by
      rw [vstat_cplx, ← ha, ← hb, blk_normalise S a O hpa, blk_normalise S b O hpb]
      linear_combination m * hpab
    rw [e]
    have hconv := (Even.convexOn_pow (𝕜 := ℝ) (n := 2 * n) (even_two_mul n)).2
      (Set.mem_univ (blk S (sY ((Real.sqrt pa)⁻¹ • a) O) - m))
      (Set.mem_univ (blk S (sY ((Real.sqrt pb)⁻¹ • b) O) - m)) hpa0 hpb0 hpab
    simpa [smul_eq_mul] using hconv
  have hcont : ∀ y : z → ℝ, Continuous fun O : OGrp z => (blk S (sY y O) - m) ^ (2 * n) :=
    fun y => ((continuous_blk S y).sub continuous_const).pow _
  have hI : ∀ y : z → ℝ, Integrable (fun O : OGrp z => (blk S (sY y O) - m) ^ (2 * n)) μ :=
    fun y => integrable_ogrp μ (hcont y)
  have hterm : ∀ (p : ℝ) (y : z → ℝ), 0 ≤ p → p = ∑ j, y j ^ 2 →
      p * ∫ O, (blk S (sY ((Real.sqrt p)⁻¹ • y) O) - m) ^ (2 * n) ∂μ ≤
        p * (12 * n * S.card / (Fintype.card z : ℝ) ^ 2) ^ n := by
    intro p y hp0 hpy
    rcases hp0.lt_or_eq with hpos | hzero
    · apply mul_le_mul_of_nonneg_left _ hp0
      have hunit := sum_sq_normalise y (hpy ▸ hpos)
      rw [← hpy] at hunit
      rw [hm]
      exact sphere_centred μ hμ hunit S n hn
    · rw [← hzero, zero_mul, zero_mul]
  have hvc : Continuous fun O : OGrp z => (Sec3.vstat S x (cplx O) - m) ^ (2 * n) := by
    simp_rw [vstat_cplx]
    exact (((continuous_blk S _).add (continuous_blk S _)).sub continuous_const).pow _
  calc ∫ O, (Sec3.vstat S x (cplx O) - m) ^ (2 * n) ∂μ
      ≤ ∫ O, (pa * (blk S (sY ((Real.sqrt pa)⁻¹ • a) O) - m) ^ (2 * n) +
          pb * (blk S (sY ((Real.sqrt pb)⁻¹ • b) O) - m) ^ (2 * n)) ∂μ :=
        integral_mono (integrable_ogrp μ hvc) (((hI _).const_mul pa).add ((hI _).const_mul pb))
          hpt
    _ = pa * ∫ O, (blk S (sY ((Real.sqrt pa)⁻¹ • a) O) - m) ^ (2 * n) ∂μ +
          pb * ∫ O, (blk S (sY ((Real.sqrt pb)⁻¹ • b) O) - m) ^ (2 * n) ∂μ := by
        rw [integral_add ((hI _).const_mul pa) ((hI _).const_mul pb), integral_const_mul,
          integral_const_mul]
    _ ≤ pa * (12 * n * S.card / (Fintype.card z : ℝ) ^ 2) ^ n +
          pb * (12 * n * S.card / (Fintype.card z : ℝ) ^ 2) ^ n :=
        add_le_add (hterm pa a hpa0 hpa) (hterm pb b hpb0 hpb)
    _ = _ := by rw [← add_mul, hpab, one_mul]

end HaarVec

/-! ### The vector statistic of the words -/

section WordVec

variable {q : ℕ}

lemma normSq_wS_le (S : Finset (Bits (Fin q))) (κ : Bits (Fin q)) :
    Complex.normSq (wS S κ) ≤ 1 := by
  have hm0 : (0 : ℝ) ≤ (S.card : ℝ) / Fintype.card (Bits (Fin q)) := by positivity
  have hm1 : (S.card : ℝ) / Fintype.card (Bits (Fin q)) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
    exact_mod_cast Finset.card_le_univ S
  unfold wS
  split_ifs
  · rw [show (1 : ℂ) - ((S.card : ℝ) / Fintype.card (Bits (Fin q)) : ℝ) =
      ((1 - (S.card : ℝ) / Fintype.card (Bits (Fin q)) : ℝ) : ℂ) by push_cast; ring,
      Complex.normSq_ofReal]
    nlinarith
  · rw [show (0 : ℂ) - ((S.card : ℝ) / Fintype.card (Bits (Fin q)) : ℝ) =
      ((-((S.card : ℝ) / Fintype.card (Bits (Fin q))) : ℝ) : ℂ) by push_cast; ring,
      Complex.normSq_ofReal]
    nlinarith

lemma nsq_testW_wS_le (t : ℕ) (S : Finset (Bits (Fin q))) :
    nsq (testW t (wS S)) ≤ ((2 : ℝ) ^ q) ^ t := by
  rw [nsq_testW]
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  calc ∑ κ, Complex.normSq (wS S κ) ≤ ∑ _κ : Bits (Fin q), (1 : ℝ) :=
        Finset.sum_le_sum fun κ _ => normSq_wS_le S κ
    _ = (2 : ℝ) ^ q := by simp [Fintype.card_bool]

lemma nsq_testV_xX (t : ℕ) {I : Type} [Fintype I] [DecidableEq I] {x : I → ℂ}
    (hx : ∑ j, ‖x j‖ ^ 2 = 1) : nsq (testV t (xX x)) = 1 := by
  rw [nsq_testV]
  have : ∑ α, ∑ β, Complex.normSq (xX x α β) = 1 := by
    simp only [xX, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, ← Finset.mul_sum,
      ← Finset.sum_mul]
    simp only [Complex.normSq_eq_norm_sq, hx, one_mul]
  rw [this, one_pow]

/-- **The vector statistic of the words**: for `t = 2n`, `(4t²)^8 ≤ 2^q` and `4n ≤ |S|`, the
`t`-th moment of `vstat_S(x) - |S|/z` under the words (A4) exceeds the Haar bound
`(12nb/z²)^n` by at most `z^{t/2} z^{-3t}`. -/
theorem walsh_vstat_moment (hq : q ≠ 0) {n : ℕ} (hn0 : 0 < n)
    (hz : (4 * ((2 * n : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q) (S : Finset (Bits (Fin q)))
    (hS : 4 * n ≤ S.card) {x : Bits (Fin q) → ℂ} (hx : ∑ j, ‖x j‖ ^ 2 = 1) :
    (bitsLaw (seedLen (8 * (2 * n)) (2 * (2 * n)) q)).E
        (fun ω => (Sec3.vstat S x (walshWord q hq (2 * n) ω) -
          S.card / Fintype.card (Bits (Fin q))) ^ (2 * n)) ≤
      (12 * n * S.card / (Fintype.card (Bits (Fin q)) : ℝ) ^ 2) ^ n +
        Real.sqrt (((2 : ℝ) ^ q) ^ (2 * n)) * (((2 : ℝ) ^ q) ^ (2 * n))⁻¹ ^ 3 := by
  obtain ⟨μ, hμ⟩ := ohaar_exists (Bits (Fin q))
  haveI := hμ.prob
  set t := 2 * n with ht
  set m : ℝ := S.card / Fintype.card (Bits (Fin q))
  set w := testW t (wS S)
  set v := testV t (xX x)
  -- the words
  have hword : ∀ ω, (((Sec3.vstat S x (walshWord q hq t ω) - m) ^ t : ℝ) : ℂ) =
      w ⬝ᵥ (tensPow (2 * t) (walshWord q hq t ω) *ᵥ v) := fun ω => by
    rw [Complex.ofReal_pow]
    exact vstat_pow_eq S hx (walshWord_mem_unitary hq t ω) (walshWord_real hq t ω)
  have hE : ((bitsLaw (seedLen (8 * t) (2 * t) q)).E
      (fun ω => (Sec3.vstat S x (walshWord q hq t ω) - m) ^ t) : ℂ) =
      w ⬝ᵥ (basisMoment hq t *ᵥ v) := by
    rw [basisMoment, ← EC_dot_mulVec]
    have e : (fun ω => w ⬝ᵥ (tensPow (2 * t) (walshWord q hq t ω) *ᵥ v)) =
        fun ω => (((Sec3.vstat S x (walshWord q hq t ω) - m) ^ t : ℝ) : ℂ) :=
      funext fun ω => (hword ω).symm
    rw [e]
    simp only [FinLaw.E, FinLaw.EC]
    push_cast
    rfl
  -- the Haar measure
  have hhaar : ∀ O : OGrp (Bits (Fin q)), (((Sec3.vstat S x (cplx O) - m) ^ t : ℝ) : ℂ) =
      w ⬝ᵥ (tensPow (2 * t) (cplx O) *ᵥ v) := fun O => by
    rw [Complex.ofReal_pow]
    exact vstat_pow_eq S hx (cplx_mem_unitary O) (fun a b => by simp [cplx])
  have hH : ((∫ O, (Sec3.vstat S x (cplx O) - m) ^ t ∂μ : ℝ) : ℂ) =
      w ⬝ᵥ (oMom μ (2 * t) *ᵥ v) := by
    rw [← integral_dot_mulVec, ← integral_complex_ofReal]
    simp_rw [hhaar]
  -- the comparison
  have hdiff : (bitsLaw (seedLen (8 * t) (2 * t) q)).E
      (fun ω => (Sec3.vstat S x (walshWord q hq t ω) - m) ^ t) -
        ∫ O, (Sec3.vstat S x (cplx O) - m) ^ t ∂μ ≤
      Real.sqrt (((2 : ℝ) ^ q) ^ t) * (((2 : ℝ) ^ q) ^ t)⁻¹ ^ 3 := by
    have h1 : ‖w ⬝ᵥ (basisMoment hq t *ᵥ v) - w ⬝ᵥ (oMom μ (2 * t) *ᵥ v)‖ ≤
        Real.sqrt (((2 : ℝ) ^ q) ^ t) * (((2 : ℝ) ^ q) ^ t)⁻¹ ^ 3 := by
      rw [← dotProduct_sub]
      refine (norm_dot_le _ _).trans ?_
      have hA := walsh_haar_A2 hq (by omega) hz μ hμ v
      have hw := nsq_testW_wS_le (q := q) t S
      have hv := nsq_testV_xX t hx
      rw [hv, mul_one] at hA
      calc Real.sqrt (nsq w) * Real.sqrt (nsq (basisMoment hq t *ᵥ v - oMom μ (2 * t) *ᵥ v))
          ≤ Real.sqrt (((2 : ℝ) ^ q) ^ t) * Real.sqrt (((((2 : ℝ) ^ q) ^ t)⁻¹ ^ 3) ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt hw) (Real.sqrt_le_sqrt hA) (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _)
        _ = _ := by rw [Real.sqrt_sq (by positivity)]
    have h2 := (Complex.abs_re_le_norm _).trans h1
    rw [← hE, ← hH, ← Complex.ofReal_sub, Complex.ofReal_re] at h2
    exact (le_abs_self _).trans h2
  have hhaarb := haar_vstat_centred μ hμ S hx n hS
  linarith

end WordVec

end Walsh

end Graded
