import GradedSynthesis.Walsh.SubTest
import GradedSynthesis.Prob.Net

/-!
# The subspace statistic under the Haar measure (Appendix A.3, (A25)–(A27))

For a Hermitian projection `T = U P_E U^†` of rank `r = |E|` and a coordinate set `S` of size `b`,
`Y = P_S O T` with Haar orthogonal `O`:

* `opNorm_le_of_net_one`: a one-sided `1/8`-net bound `‖A‖ ≤ (8/7) max_t ‖A v_t‖` over the
  explicit net of the unit ball of `ℂ^E` (at most `2^{20r}` points);
* `haar_vstat_raw`: `𝔼 vstat_S(y)^m ≤ ((b + 2m)/z)^m` for every complex `y` with `‖y‖ ≤ 1`;
* `normSq_projT_le_net`: `‖P_S V T‖² ≤ (64/49) max_t vstat_S(B v_t)`, with `B` the columns of
  `U` in `E` and `v_t` the net points;
* `haar_trStat_le`: with `m = 20 b`, `Y^{2n} ≤ a^{2n} + Y^m / a^{m-2n}` for `a = c₀ b/z`, and the
  net bound give `𝔼 trStat ≤ 2 b (c₀ b/z)^{2n}`, `c₀ = 5248/49`, for `|E| ≤ b` and `2n ≤ 20 b`.
-/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

/-! ### A one-sided net bound -/

section NetOne

variable {m κ : Type} [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]

lemma euclid_norm_eq (x : κ → ℂ) : ‖WithLp.toLp 2 x‖ = Real.sqrt (∑ i, Complex.normSq (x i)) := by
  rw [← DAux.euclid_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **A one-sided net bound**: if `‖A v_t‖ ≤ τ` on the `1/8`-net of the unit ball, then
`‖A‖ ≤ (8/7) τ`. -/
theorem opNorm_le_of_net_one (hd : 0 < Fintype.card κ) (A : Matrix m κ ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ t ∈ DAux.netSet κ, ∑ i, Complex.normSq ((A *ᵥ DAux.netVec κ t) i) ≤ τ ^ 2) :
    ‖A‖ ≤ 8 / 7 * τ := by
  set N := ‖A‖
  have hN0 : 0 ≤ N := norm_nonneg _
  have hsq : ∀ x : κ → ℂ, ∑ i, Complex.normSq ((A *ᵥ x) i) ≤ N ^ 2 * ∑ j, Complex.normSq (x j) := by
    intro x
    have := sum_norm_sq_mulVec_le A x
    simpa only [Complex.sq_norm] using this
  -- for every vector in the unit ball, `‖A v‖ ≤ τ + N/8`
  have key : ∀ v : κ → ℂ, ∑ i, Complex.normSq (v i) ≤ 1 →
      Real.sqrt (∑ i, Complex.normSq ((A *ᵥ v) i)) ≤ τ + N / 8 := by
    intro v hv
    obtain ⟨t, ht, hc⟩ := DAux.netSet_cover κ hd v hv
    have h1 : Real.sqrt (∑ i, Complex.normSq ((A *ᵥ DAux.netVec κ t) i)) ≤ τ := by
      rw [Real.sqrt_le_left hτ]
      exact h t ht
    have h2 : Real.sqrt (∑ i, Complex.normSq ((A *ᵥ (v - DAux.netVec κ t)) i)) ≤ N / 8 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc ∑ i, Complex.normSq ((A *ᵥ (v - DAux.netVec κ t)) i)
          ≤ N ^ 2 * ∑ j, Complex.normSq ((v - DAux.netVec κ t) j) := hsq _
        _ ≤ N ^ 2 * (1 / 64) := mul_le_mul_of_nonneg_left (by simpa using hc) (sq_nonneg _)
        _ = (N / 8) ^ 2 := by ring
    have e : A *ᵥ v = A *ᵥ DAux.netVec κ t + A *ᵥ (v - DAux.netVec κ t) := by
      rw [← Matrix.mulVec_add, add_sub_cancel]
    rw [← euclid_norm_eq, e, WithLp.toLp_add]
    refine (norm_add_le _ _).trans ?_
    rw [euclid_norm_eq, euclid_norm_eq]
    linarith
  have hb : ∀ v : κ → ℂ, ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ (τ + N / 8) ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
    intro v
    simp only [Complex.sq_norm]
    set s := Real.sqrt (∑ j, Complex.normSq (v j))
    have hs0 : 0 ≤ ∑ j, Complex.normSq (v j) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    rcases hs0.lt_or_eq with hpos | hzero
    · have hspos : 0 < s := Real.sqrt_pos.2 hpos
      have hu : ∑ i, Complex.normSq ((((s⁻¹ : ℝ) : ℂ) • v) i) ≤ 1 := by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
          ← Finset.mul_sum]
        rw [show s⁻¹ * s⁻¹ = (s ^ 2)⁻¹ by ring, Real.sq_sqrt hs0, inv_mul_cancel₀ hpos.ne']
      have hk := key _ hu
      rw [Real.sqrt_le_left (by positivity)] at hk
      simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
        Complex.normSq_ofReal, ← Finset.mul_sum] at hk
      rw [show s⁻¹ * s⁻¹ = (s ^ 2)⁻¹ by ring, Real.sq_sqrt hs0] at hk
      have := mul_le_mul_of_nonneg_left hk hs0
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at this
    · have hv : ∀ j, v j = 0 := by
        intro j
        have := Finset.single_le_sum (f := fun j => Complex.normSq (v j))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
        rw [← hzero] at this
        exact Complex.normSq_eq_zero.1 (le_antisymm this (Complex.normSq_nonneg _))
      have : v = 0 := funext hv
      subst this
      simp
  have hle := l2_opNorm_le_of_sum (by positivity) hb
  linarith

end NetOne

/-! ### Raw moments for complex vectors in the unit ball -/

section Raw

variable {z : Type} [Fintype z] [DecidableEq z]

lemma continuous_vstat_cplx (S : Finset z) (x : z → ℂ) :
    Continuous fun O : OGrp z => Sec3.vstat S x (cplx O) := by
  simp_rw [vstat_cplx]
  exact (continuous_blk S _).add (continuous_blk S _)

/-- **Raw moments under the Haar measure**: `𝔼 vstat_S(x)^k ≤ ((b + 2k)/z)^k` for every complex
`x` with `‖x‖ ≤ 1`. -/
theorem haar_vstat_raw (μ : Measure (OGrp z)) (hμ : IsOHaar μ) (S : Finset z)
    {x : z → ℂ} (hx : ∑ j, ‖x j‖ ^ 2 ≤ 1) (k : ℕ) :
    ∫ O, Sec3.vstat S x (cplx O) ^ k ∂μ ≤ (((S.card : ℝ) + 2 * k) / Fintype.card z) ^ k := by
  haveI := hμ.prob
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨a, ha⟩ : ∃ a : z → ℝ, a = fun j => (x j).re := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : z → ℝ, b = fun j => (x j).im := ⟨_, rfl⟩
  obtain ⟨pa, hpa⟩ : ∃ p : ℝ, p = ∑ j, a j ^ 2 := ⟨_, rfl⟩
  obtain ⟨pb, hpb⟩ : ∃ p : ℝ, p = ∑ j, b j ^ 2 := ⟨_, rfl⟩
  have hpa0 : 0 ≤ pa := hpa ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpb0 : 0 ≤ pb := hpb ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpab : pa + pb ≤ 1 := by
    rw [hpa, hpb, ← Finset.sum_add_distrib]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hx
    rw [ha, hb, Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (((S.card : ℝ) + 2 * k) / Fintype.card z) ^ k := ⟨_, rfl⟩
  rw [← hR]
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hpt : ∀ O : OGrp z, Sec3.vstat S x (cplx O) ^ k ≤
      pa * blk S (sY ((Real.sqrt pa)⁻¹ • a) O) ^ k +
        pb * blk S (sY ((Real.sqrt pb)⁻¹ • b) O) ^ k := by
    intro O
    have e : Sec3.vstat S x (cplx O) =
        pa * blk S (sY ((Real.sqrt pa)⁻¹ • a) O) + pb * blk S (sY ((Real.sqrt pb)⁻¹ • b) O) := by
      rw [vstat_cplx, ← ha, ← hb, blk_normalise S a O hpa, blk_normalise S b O hpb]
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ ![pa, pb, 1 - (pa + pb)] i := by
      intro i _
      fin_cases i
      · exact hpa0
      · exact hpb0
      · show 0 ≤ 1 - (pa + pb); linarith
    have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![pa, pb, 1 - (pa + pb)] i = 1 := by
      simp [Fin.sum_univ_three]
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ ![blk S (sY ((Real.sqrt pa)⁻¹ • a) O), blk S (sY ((Real.sqrt pb)⁻¹ • b) O), 0] i := by
      intro i _
      fin_cases i
      · exact blk_nonneg _ _
      · exact blk_nonneg _ _
      · exact le_rfl
    have hconv := Real.pow_arith_mean_le_arith_mean_pow Finset.univ _ _ hw hw1 hz k
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero,
      zero_pow hk.ne'] at hconv
    rw [e]; exact hconv
  have hI : ∀ y : z → ℝ, Integrable (fun O : OGrp z => blk S (sY y O) ^ k) μ :=
    fun y => integrable_ogrp μ ((continuous_blk S y).pow _)
  have hterm : ∀ (p : ℝ) (y : z → ℝ), 0 ≤ p → p = ∑ j, y j ^ 2 →
      p * ∫ O, blk S (sY ((Real.sqrt p)⁻¹ • y) O) ^ k ∂μ ≤ p * R := by
    intro p y hp0 hpy
    rcases hp0.lt_or_eq with hpos | hzero
    · apply mul_le_mul_of_nonneg_left _ hp0
      have hunit := sum_sq_normalise y (hpy ▸ hpos)
      rw [← hpy] at hunit
      rw [hR]
      exact sphere_raw_le μ hμ hunit S k
    · rw [← hzero, zero_mul, zero_mul]
  calc ∫ O, Sec3.vstat S x (cplx O) ^ k ∂μ
      ≤ ∫ O, (pa * blk S (sY ((Real.sqrt pa)⁻¹ • a) O) ^ k +
          pb * blk S (sY ((Real.sqrt pb)⁻¹ • b) O) ^ k) ∂μ :=
        integral_mono (integrable_ogrp μ ((continuous_vstat_cplx S x).pow _))
          (((hI _).const_mul pa).add ((hI _).const_mul pb)) hpt
    _ = pa * ∫ O, blk S (sY ((Real.sqrt pa)⁻¹ • a) O) ^ k ∂μ +
          pb * ∫ O, blk S (sY ((Real.sqrt pb)⁻¹ • b) O) ^ k ∂μ := by
        rw [integral_add ((hI _).const_mul pa) ((hI _).const_mul pb), integral_const_mul,
          integral_const_mul]
    _ ≤ pa * R + pb * R := add_le_add (hterm pa a hpa0 hpa) (hterm pb b hpb0 hpb)
    _ ≤ R := by nlinarith

end Raw

/-! ### The subspace statistic under the Haar measure -/

section SubHaar

variable {z : Type} [Fintype z] [DecidableEq z]

lemma pow_le_split {Y a : ℝ} (hY : 0 ≤ Y) (ha : 0 < a) {k m : ℕ} (hkm : k ≤ m) :
    Y ^ k ≤ a ^ k + Y ^ m / a ^ (m - k) := by
  rcases le_or_gt Y a with h | h
  · have h1 := pow_le_pow_left₀ hY h k
    have h2 : 0 ≤ Y ^ m / a ^ (m - k) := by positivity
    linarith
  · have e : Y ^ m = Y ^ k * Y ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hkm]
    have h2 : a ^ (m - k) ≤ Y ^ (m - k) := pow_le_pow_left₀ ha.le h.le _
    have h3 : Y ^ k ≤ Y ^ m / a ^ (m - k) := by
      rw [le_div_iff₀ (by positivity), e]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have : 0 ≤ a ^ k := by positivity
    linarith

/-- The columns in `E` of a matrix. -/
def colsE (U : Matrix z z ℂ) (E : Finset z) : Matrix z E ℂ := Matrix.of fun i e => U i e

lemma colsE_isometry {U : Matrix z z ℂ} (hU : U ∈ Matrix.unitaryGroup z ℂ) (E : Finset z) :
    (colsE U E)ᴴ * colsE U E = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.1 hU
  rw [Matrix.star_eq_conjTranspose] at h
  ext e e'
  have h1 := congrFun (congrFun h e) e'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colsE, Matrix.of_apply, h1,
    Matrix.one_apply, Subtype.ext_iff]

lemma dproj_mulVec_eq (E : Finset z) (y : z → ℂ) :
    Sec3.dproj E *ᵥ y = fun j => (if j ∈ E then 1 else 0) * y j :=
  funext fun _ => Matrix.mulVec_diagonal _ _ _

lemma mulVec_projT_eq (U : Matrix z z ℂ) (E : Finset z) (y : z → ℂ) :
    U *ᵥ (Sec3.dproj E *ᵥ y) = colsE U E *ᵥ (fun e : E => y e) := by
  funext i
  rw [dproj_mulVec_eq]
  simp only [Matrix.mulVec, dotProduct, colsE, Matrix.of_apply]
  have h : ∀ j, U i j * ((if j ∈ E then 1 else 0) * y j) = if j ∈ E then U i j * y j else 0 := by
    intro j; split_ifs <;> ring
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort E]

lemma sum_normSq_dproj (S : Finset z) (y : z → ℂ) :
    ∑ i, Complex.normSq ((Sec3.dproj S *ᵥ y) i) = ∑ i ∈ S, ‖y i‖ ^ 2 := by
  rw [dproj_mulVec_eq]
  have h : ∀ i, Complex.normSq ((if i ∈ S then 1 else 0) * y i) =
      if i ∈ S then ‖y i‖ ^ 2 else 0 := by
    intro i; split_ifs <;> simp [Complex.sq_norm]
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma projT_mul_self {U : Matrix z z ℂ} (hU : U ∈ Matrix.unitaryGroup z ℂ) (E : Finset z) :
    (U * Sec3.dproj E * Uᴴ) * (U * Sec3.dproj E * Uᴴ) = U * Sec3.dproj E * Uᴴ := by
  have h := Matrix.mem_unitaryGroup_iff'.1 hU
  rw [Matrix.star_eq_conjTranspose] at h
  calc (U * Sec3.dproj E * Uᴴ) * (U * Sec3.dproj E * Uᴴ)
      = U * Sec3.dproj E * (Uᴴ * U) * Sec3.dproj E * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Sec3.dproj E * Sec3.dproj E) * Uᴴ := by
        rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Sec3.dproj_mul_self]

lemma projT_conjTranspose (U : Matrix z z ℂ) (E : Finset z) :
    (U * Sec3.dproj E * Uᴴ)ᴴ = U * Sec3.dproj E * Uᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Sec3.dproj_conjTranspose, Matrix.mul_assoc]

lemma norm_projT_le (S E : Finset z) (V : Matrix z z ℂ) {U : Matrix z z ℂ}
    (hU : U ∈ Matrix.unitaryGroup z ℂ) :
    ‖Sec3.dproj S * V * (U * Sec3.dproj E * Uᴴ)‖ ≤ ‖Sec3.dproj S * V * colsE U E‖ := by
  have hUh : Uᴴ ∈ Matrix.unitaryGroup z ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
  apply l2_opNorm_le_of_sum (norm_nonneg _)
  intro v
  have e : (Sec3.dproj S * V * (U * Sec3.dproj E * Uᴴ)) *ᵥ v =
      (Sec3.dproj S * V * colsE U E) *ᵥ (fun e : E => (Uᴴ *ᵥ v) e) := by
    simp only [← Matrix.mulVec_mulVec]
    rw [mulVec_projT_eq]
  rw [e]
  refine (sum_norm_sq_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [← Sec3.sumSq_mulVec_unitary hUh v, Finset.sum_coe_sort E (fun j => ‖(Uᴴ *ᵥ v) j‖ ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun _ _ _ => sq_nonneg _

lemma netSet_nonempty {ι : Type} [Fintype ι] [DecidableEq ι] (hd : 0 < Fintype.card ι) :
    (DAux.netSet ι).Nonempty := by
  obtain ⟨t, ht, -⟩ := DAux.netSet_cover ι hd 0 (by simp)
  exact ⟨t, ht⟩

lemma sum_normSq_netVec_le {ι : Type} [Fintype ι] [DecidableEq ι] {t} (ht : t ∈ DAux.netSet ι) :
    ∑ i, ‖DAux.netVec ι t i‖ ^ 2 ≤ 1 := by
  have h := (Finset.mem_filter.1 ht).2.2
  simpa only [Complex.sq_norm] using h

/-- **The net bound for the subspace test**: `‖P_S V Π‖² ≤ (64/49) max_t vstat_S(B v_t)` with
`Π = U P_E U^†`, `B` the columns of `U` in `E` and `v_t` the net of the unit ball of `ℂ^E`. -/
lemma normSq_projT_le_net (S E : Finset z) (V : Matrix z z ℂ) {U : Matrix z z ℂ}
    (hU : U ∈ Matrix.unitaryGroup z ℂ) (hE : 0 < Fintype.card E) :
    ‖Sec3.dproj S * V * (U * Sec3.dproj E * Uᴴ)‖ ^ 2 ≤
      64 / 49 * (DAux.netSet E).sup' (netSet_nonempty hE)
        (fun t => Sec3.vstat S (colsE U E *ᵥ DAux.netVec E t) V) := by
  set τ2 := (DAux.netSet E).sup' (netSet_nonempty hE)
    (fun t => Sec3.vstat S (colsE U E *ᵥ DAux.netVec E t) V) with hτ2
  have hτ0 : 0 ≤ τ2 := by
    obtain ⟨t, ht⟩ := netSet_nonempty hE
    exact (Sec3.vstat_nonneg S (colsE U E *ᵥ DAux.netVec E t) V).trans
      (Finset.le_sup' (fun t => Sec3.vstat S (colsE U E *ᵥ DAux.netVec E t) V) ht)
  have hA : ‖Sec3.dproj S * V * colsE U E‖ ≤ 8 / 7 * Real.sqrt τ2 := by
    apply opNorm_le_of_net_one hE _ (Real.sqrt_nonneg _)
    intro t ht
    rw [Real.sq_sqrt hτ0]
    have e : (Sec3.dproj S * V * colsE U E) *ᵥ DAux.netVec E t =
        Sec3.dproj S *ᵥ (V *ᵥ (colsE U E *ᵥ DAux.netVec E t)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e, sum_normSq_dproj]
    exact Finset.le_sup' (fun t => Sec3.vstat S (colsE U E *ᵥ DAux.netVec E t) V) ht
  have h1 := (norm_projT_le S E V hU).trans hA
  calc ‖Sec3.dproj S * V * (U * Sec3.dproj E * Uᴴ)‖ ^ 2 ≤ (8 / 7 * Real.sqrt τ2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = 64 / 49 * τ2 := by rw [mul_pow, Real.sq_sqrt hτ0]; norm_num

/-- The constant `c₀ = (64/49) · 2 · 41` of the subspace estimate. -/
noncomputable def cSub : ℝ := 5248 / 49

/-- **The subspace estimate under the Haar measure** ((A25)–(A27)). For `Π = U P_E U^†` with
`|E| ≤ b = |S|`, `0 < n` and `2n ≤ 20 b`,
`𝔼_O trStat_n(P_S O Π) ≤ 2 b (c₀ b/z)^{2n}`. -/
theorem haar_trStat_le (μ : Measure (OGrp z)) (hμ : IsOHaar μ) (S : Finset z)
    (hS : 0 < S.card) {U : Matrix z z ℂ} (hU : U ∈ Matrix.unitaryGroup z ℂ) (E : Finset z)
    (hE : E.card ≤ S.card) {n : ℕ} (hn : 0 < n) (hnS : 2 * n ≤ 20 * S.card) :
    ∫ O, trStat S (U * Sec3.dproj E * Uᴴ) n (cplx O) ∂μ ≤
      2 * S.card * (cSub * (S.card / Fintype.card z)) ^ (2 * n) := by
  haveI := hμ.prob
  obtain ⟨T, hTdef⟩ : ∃ T, T = U * Sec3.dproj E * Uᴴ := ⟨_, rfl⟩
  rw [← hTdef]
  have hT : T * T = T := hTdef ▸ projT_mul_self hU E
  have hTh : Tᴴ = T := hTdef ▸ projT_conjTranspose U E
  have hz : (0 : ℝ) < Fintype.card z := by
    have : 0 < Fintype.card z := Fintype.card_pos_iff.2 ⟨(S.card_pos.1 hS).choose⟩
    exact_mod_cast this
  set a : ℝ := cSub * (S.card / Fintype.card z) with ha
  have ha0 : 0 < a := by rw [ha, cSub]; have : (0 : ℝ) < S.card := by exact_mod_cast hS
                         positivity
  have hRHS : 0 ≤ 2 * (S.card : ℝ) * a ^ (2 * n) := by positivity
  have htr0 : ∀ O : OGrp z, 0 ≤ trStat S T n (cplx O) := fun O => sq_nonneg _
  rcases Nat.eq_zero_or_pos (Fintype.card E) with hE0 | hEpos
  · -- `E = ∅`: the statistic vanishes
    have hE' : E = ∅ := by
      rw [Fintype.card_coe] at hE0; exact Finset.card_eq_zero.1 hE0
    have hzero : ∀ O : OGrp z, trStat S T n (cplx O) = 0 := by
      intro O
      have h1 := trStat_le S hT hTh (cplx O) hn
      have hT0 : T = 0 := by
        rw [hTdef, hE']
        have : Sec3.dproj (∅ : Finset z) = 0 := by
          ext i j; simp [Sec3.dproj, Matrix.diagonal]
        rw [this, Matrix.mul_zero, Matrix.zero_mul]
      have hn0 : ‖Sec3.dproj S * cplx O * T‖ = 0 := by rw [hT0, Matrix.mul_zero, norm_zero]
      rw [hn0, zero_pow (by omega), mul_zero] at h1
      exact le_antisymm h1 (htr0 O)
    simp_rw [hzero, integral_zero]
    exact hRHS
  set m := 20 * S.card with hm
  set N := DAux.netSet E with hN
  have hNne : N.Nonempty := netSet_nonempty hEpos
  set f : ((E → (Bool × ℕ) × (Bool × ℕ))) → OGrp z → ℝ :=
    fun t O => Sec3.vstat S (colsE U E *ᵥ DAux.netVec E t) (cplx O) with hf
  set c1 : ℝ := S.card * a ^ (2 * n) with hc1
  set c2 : ℝ := S.card * ((64 / 49 : ℝ) ^ m / a ^ (m - 2 * n)) with hc2
  -- pointwise bound
  have hpt : ∀ O : OGrp z, trStat S T n (cplx O) ≤ c1 + c2 * ∑ t ∈ N, f t O ^ m := by
    intro O
    set Y := ‖Sec3.dproj S * cplx O * T‖ ^ 2 with hY
    have hY0 : 0 ≤ Y := sq_nonneg _
    have h1 : trStat S T n (cplx O) ≤ S.card * Y ^ (2 * n) := by
      have := trStat_le S hT hTh (cplx O) hn
      rwa [show 4 * n = 2 * (2 * n) by ring, pow_mul] at this
    have h2 : Y ^ (2 * n) ≤ a ^ (2 * n) + Y ^ m / a ^ (m - 2 * n) :=
      pow_le_split hY0 ha0 (by omega)
    have h3 : Y ≤ 64 / 49 * N.sup' hNne (fun t => f t O) := by
      rw [hY, hTdef]; exact normSq_projT_le_net S E (cplx O) hU hEpos
    obtain ⟨t0, ht0, heq⟩ := Finset.exists_mem_eq_sup' hNne (fun t => f t O)
    have h4 : Y ^ m ≤ (64 / 49 : ℝ) ^ m * ∑ t ∈ N, f t O ^ m := by
      calc Y ^ m ≤ (64 / 49 * N.sup' hNne (fun t => f t O)) ^ m := pow_le_pow_left₀ hY0 h3 m
        _ = (64 / 49 : ℝ) ^ m * f t0 O ^ m := by rw [mul_pow, heq]
        _ ≤ (64 / 49 : ℝ) ^ m * ∑ t ∈ N, f t O ^ m := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.single_le_sum (f := fun t => f t O ^ m)
              (fun t _ => pow_nonneg (Sec3.vstat_nonneg _ _ _) _) ht0
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    calc trStat S T n (cplx O) ≤ S.card * Y ^ (2 * n) := h1
      _ ≤ S.card * (a ^ (2 * n) + Y ^ m / a ^ (m - 2 * n)) :=
          mul_le_mul_of_nonneg_left h2 hS0
      _ ≤ S.card * (a ^ (2 * n) + (64 / 49 : ℝ) ^ m * (∑ t ∈ N, f t O ^ m) / a ^ (m - 2 * n)) := by
          apply mul_le_mul_of_nonneg_left _ hS0
          gcongr
      _ = c1 + c2 * ∑ t ∈ N, f t O ^ m := by rw [hc1, hc2]; ring
  -- integrability
  have hfc : ∀ t, Continuous (fun O => f t O ^ m) := fun t =>
    (continuous_vstat_cplx S _).pow _
  have hfi : ∀ t, Integrable (fun O => f t O ^ m) μ := fun t => integrable_ogrp μ (hfc t)
  have hgi : Integrable (fun O => c1 + c2 * ∑ t ∈ N, f t O ^ m) μ :=
    (integrable_const c1).add ((integrable_finsetSum N fun t _ => hfi t).const_mul c2)
  have hint : ∫ O, trStat S T n (cplx O) ∂μ ≤ ∫ O, (c1 + c2 * ∑ t ∈ N, f t O ^ m) ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall htr0) hgi
      (Filter.Eventually.of_forall hpt)
  -- the moments of the net vectors
  set R : ℝ := (((S.card : ℝ) + 2 * m) / Fintype.card z) ^ m with hR
  have hmom : ∀ t ∈ N, ∫ O, f t O ^ m ∂μ ≤ R := by
    intro t ht
    have hB : ∑ j, ‖(colsE U E *ᵥ DAux.netVec E t) j‖ ^ 2 ≤ 1 := by
      refine (sum_norm_sq_mulVec_le _ _).trans ?_
      have h1 : ‖colsE U E‖ ≤ 1 := Sec5.norm_le_one_of_isometry (colsE_isometry hU E)
      have h2 := sum_normSq_netVec_le ht
      calc ‖colsE U E‖ ^ 2 * ∑ j, ‖DAux.netVec E t j‖ ^ 2 ≤ 1 ^ 2 * 1 := by
            gcongr
        _ = 1 := by norm_num
    exact haar_vstat_raw μ hμ S hB m
  have hcard : (N.card : ℝ) ≤ 2 ^ m := by
    have h1 : N.card ≤ 2 ^ (20 * Fintype.card E) := DAux.card_netSet_le E
    have h2 : 2 ^ (20 * Fintype.card E) ≤ 2 ^ m := by
      apply Nat.pow_le_pow_right (by norm_num)
      rw [Fintype.card_coe]; omega
    exact_mod_cast h1.trans h2
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hsum : ∑ t ∈ N, ∫ O, f t O ^ m ∂μ ≤ 2 ^ m * R :=
    calc ∑ t ∈ N, ∫ O, f t O ^ m ∂μ ≤ ∑ _t ∈ N, R := Finset.sum_le_sum hmom
      _ = N.card * R := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ m * R := mul_le_mul_of_nonneg_right hcard hR0
  have hc20 : 0 ≤ c2 := by rw [hc2]; positivity
  have hkey : (64 / 49 : ℝ) ^ m * (2 ^ m * R) = a ^ m := by
    rw [hR, ha, cSub, ← mul_pow, ← mul_pow]
    congr 1
    rw [hm]; push_cast
    field_simp
    ring
  calc ∫ O, trStat S T n (cplx O) ∂μ ≤ ∫ O, (c1 + c2 * ∑ t ∈ N, f t O ^ m) ∂μ := hint
    _ = c1 + c2 * ∑ t ∈ N, ∫ O, f t O ^ m ∂μ := by
        rw [integral_add (integrable_const c1)
          ((integrable_finsetSum N fun t _ => hfi t).const_mul c2), integral_const,
          integral_const_mul, integral_finsetSum N fun t _ => hfi t]
        simp
    _ ≤ c1 + c2 * (2 ^ m * R) := by gcongr
    _ = 2 * S.card * a ^ (2 * n) := by
        rw [hc1, hc2]
        have e : (S.card : ℝ) * ((64 / 49 : ℝ) ^ m / a ^ (m - 2 * n)) * (2 ^ m * R) =
            S.card * (((64 / 49 : ℝ) ^ m * (2 ^ m * R)) / a ^ (m - 2 * n)) := by ring
        rw [e, hkey]
        have e2 : a ^ m = a ^ (2 * n) * a ^ (m - 2 * n) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [e2, mul_div_assoc, div_self (by positivity), mul_one]
        ring

end SubHaar

end Walsh

end Graded
