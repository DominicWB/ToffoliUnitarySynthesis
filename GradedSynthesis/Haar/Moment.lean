import GradedSynthesis.Haar.BP

/-!
# Haar moments of Lipschitz functions

* `haar_moment_le`: Meckes concentration (`meckes_concentration`, applied to `f` and `-f`)
  integrated against `t^{2m-1}` (a discrete layer-cake sum) gives the sub-Gaussian moment bound
  `𝔼|f − 𝔼f|^{2m} ≤ 3 (96 m L²/z)^m` for `L`-Lipschitz `f` on `U(z)`, `z ≥ 4`.
-/

open Matrix MeasureTheory

set_option synthInstance.maxSize 2048
set_option linter.unusedSectionVars false

namespace Graded.HaarM

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### Elementary inequalities -/

section Elem

lemma sq_mul_exp_le (j : ℕ) (hj : 1 ≤ j) :
    ((j : ℝ) + 1) ^ 2 * Real.exp (-(j : ℝ) ^ 2) ≤ 4 * Real.exp (-(j : ℝ)) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hy : 0 ≤ (j : ℝ) ^ 2 - j := by nlinarith
  have hq := Real.quadratic_le_exp_of_nonneg hy
  have e : Real.exp (-(j : ℝ) ^ 2) = Real.exp (-(j : ℝ)) * Real.exp (-((j : ℝ) ^ 2 - j)) := by
    rw [← Real.exp_add]; congr 1; ring
  have key : ((j : ℝ) + 1) ^ 2 ≤ 4 * (1 + ((j : ℝ) ^ 2 - j) + ((j : ℝ) ^ 2 - j) ^ 2 / 2) := by
    nlinarith [mul_nonneg (sq_nonneg ((j : ℝ) - 1)) (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ) ^ 2 + 3)]
  have h2 : ((j : ℝ) + 1) ^ 2 ≤ 4 * Real.exp ((j : ℝ) ^ 2 - j) := by linarith
  have h3 : ((j : ℝ) + 1) ^ 2 * Real.exp (-((j : ℝ) ^ 2 - j)) ≤ 4 := by
    have hpos := Real.exp_pos ((j : ℝ) ^ 2 - j)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    exact h2
  rw [e]
  have hpos := Real.exp_pos (-(j : ℝ))
  calc ((j : ℝ) + 1) ^ 2 * (Real.exp (-(j : ℝ)) * Real.exp (-((j : ℝ) ^ 2 - j)))
      = Real.exp (-(j : ℝ)) * (((j : ℝ) + 1) ^ 2 * Real.exp (-((j : ℝ) ^ 2 - j))) := by ring
    _ ≤ Real.exp (-(j : ℝ)) * 4 := mul_le_mul_of_nonneg_left h3 hpos.le
    _ = 4 * Real.exp (-(j : ℝ)) := by ring

lemma pow_mul_exp_le (j m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) :
    ((j : ℝ) + 1) ^ (2 * m) * Real.exp (-(m * (j : ℝ) ^ 2)) ≤ 4 ^ m * Real.exp (-(j : ℝ)) := by
  have h1 := sq_mul_exp_le j hj
  have e1 : ((j : ℝ) + 1) ^ (2 * m) * Real.exp (-(m * (j : ℝ) ^ 2)) =
      (((j : ℝ) + 1) ^ 2 * Real.exp (-(j : ℝ) ^ 2)) ^ m := by
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    congr 2; ring
  rw [e1]
  have h0 : 0 ≤ ((j : ℝ) + 1) ^ 2 * Real.exp (-(j : ℝ) ^ 2) := by positivity
  calc (((j : ℝ) + 1) ^ 2 * Real.exp (-(j : ℝ) ^ 2)) ^ m ≤ (4 * Real.exp (-(j : ℝ))) ^ m :=
        pow_le_pow_left₀ h0 h1 m
    _ = 4 ^ m * Real.exp (-(j : ℝ)) ^ m := by rw [mul_pow]
    _ ≤ 4 ^ m * Real.exp (-(j : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hle : Real.exp (-(j : ℝ)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; simp
        exact pow_le_of_le_one (Real.exp_pos _).le hle (by omega)

lemma sum_exp_neg_le (K : ℕ) : ∑ j ∈ Finset.range K, Real.exp (-((j : ℝ) + 1)) ≤ 1 := by
  set r := Real.exp (-1) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 / 2 := by
    rw [hr, Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have e : ∀ j : ℕ, Real.exp (-((j : ℝ) + 1)) = r ^ (j + 1) := by
    intro j
    rw [hr, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  simp only [e]
  have key : ∀ K : ℕ, ∑ j ∈ Finset.range K, r ^ (j + 1) ≤ 2 * r := by
    intro K
    induction K with
    | zero => simp; linarith
    | succ K ih =>
      rw [Finset.sum_range_succ']
      have e2 : ∑ j ∈ Finset.range K, r ^ (j + 1 + 1) = r * ∑ j ∈ Finset.range K, r ^ (j + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e2]
      simp only [zero_add, pow_one]
      nlinarith
  linarith [key K]

/-- Discrete layer cake: `g^p ≤ ∑_{j ≤ K} ((j+1)s)^p 1{js ≤ g}` when `g < (K+1)s`. -/
lemma pow_le_sum_indicator {g s : ℝ} (hg : 0 ≤ g) (hs : 0 < s) (K : ℕ)
    (hK : g < ((K : ℝ) + 1) * s) (p : ℕ) :
    g ^ p ≤ ∑ j ∈ Finset.range (K + 1),
      (((j : ℝ) + 1) * s) ^ p * (if (j : ℝ) * s ≤ g then 1 else 0) := by
  set j₀ := ⌊g / s⌋₊ with hj₀
  have h1 : (j₀ : ℝ) ≤ g / s := Nat.floor_le (div_nonneg hg hs.le)
  have h2 : g / s < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj₀K : j₀ ≤ K := by
    have : g / s < (K : ℝ) + 1 := by rw [div_lt_iff₀ hs]; linarith
    have : (j₀ : ℝ) < (K : ℝ) + 1 := lt_of_le_of_lt h1 this
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hlow : (j₀ : ℝ) * s ≤ g := by rwa [le_div_iff₀ hs] at h1
  have hup : g ≤ ((j₀ : ℝ) + 1) * s := by rw [div_lt_iff₀ hs] at h2; linarith
  calc g ^ p ≤ (((j₀ : ℝ) + 1) * s) ^ p * (if (j₀ : ℝ) * s ≤ g then 1 else 0) := by
        rw [if_pos hlow, mul_one]; exact pow_le_pow_left₀ hg hup p
    _ ≤ ∑ j ∈ Finset.range (K + 1),
        (((j : ℝ) + 1) * s) ^ p * (if (j : ℝ) * s ≤ g then 1 else 0) := by
        refine Finset.single_le_sum (f := fun j : ℕ =>
          (((j : ℝ) + 1) * s) ^ p * (if (j : ℝ) * s ≤ g then 1 else 0))
          (fun j _ => ?_) (Finset.mem_range.mpr (by omega))
        have : 0 ≤ ((j : ℝ) + 1) * s := by positivity
        split_ifs <;> positivity

end Elem

/-! ### Continuity and integrability on the unitary group -/

section Cont

lemma continuous_of_lip {f : UGrp I → ℝ} {L : ℝ}
    (hf : ∀ U V : UGrp I, |f U - f V| ≤ L * fnorm ((U : Matrix I I ℂ) - (V : Matrix I I ℂ))) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro V₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hφ : Continuous fun V : UGrp I =>
      L * fnorm ((V : Matrix I I ℂ) - (V₀ : Matrix I I ℂ)) :=
    continuous_const.mul (continuous_fnorm.comp
      (continuous_subtype_val.sub continuous_const))
  have h0 : L * fnorm ((V₀ : Matrix I I ℂ) - (V₀ : Matrix I I ℂ)) = 0 := by
    rw [sub_self, fnorm_zero, mul_zero]
  have := hφ.continuousAt (x := V₀)
  rw [ContinuousAt, h0, Metric.tendsto_nhds] at this
  filter_upwards [this ε hε] with V hV
  rw [Real.dist_eq] at hV ⊢
  calc |f V - f V₀| ≤ L * fnorm ((V : Matrix I I ℂ) - (V₀ : Matrix I I ℂ)) := hf V V₀
    _ ≤ |L * fnorm ((V : Matrix I I ℂ) - (V₀ : Matrix I I ℂ)) - 0| := by
        rw [sub_zero]; exact le_abs_self _
    _ < ε := hV

lemma integrable_of_cont {E : Type*} [NormedAddCommGroup E] {f : UGrp I → E}
    (hf : Continuous f) (μ : Measure (UGrp I)) [IsFiniteMeasure μ] : Integrable f μ :=
  BP.integrable_of_continuous hf μ

end Cont

/-! ### The moment bound from Haar concentration -/

section Moment

/-- Two-sided Haar tail from `meckes_concentration`. -/
lemma haar_tail (μ : Measure (UGrp I)) (hμ : IsHaarProb μ) (f : UGrp I → ℝ) (L : ℝ)
    (hf : ∀ U V : UGrp I, |f U - f V| ≤ L * fnorm ((U : Matrix I I ℂ) - (V : Matrix I I ℂ)))
    (t : ℝ) (ht : 0 < t) :
    μ.real {V | t ≤ |f V - ∫ U, f U ∂μ|} ≤
      2 * Real.exp (-(((Fintype.card I : ℝ) - 2) * t ^ 2) / (12 * L ^ 2)) := by
  haveI := hμ.prob
  have h1 := meckes_concentration μ hμ f L hf t ht
  have hf' : ∀ U V : UGrp I, |(-f) U - (-f) V| ≤ L * fnorm ((U : Matrix I I ℂ) -
      (V : Matrix I I ℂ)) := fun U V => by
    simp only [Pi.neg_apply, neg_sub_neg]
    rw [abs_sub_comm]
    exact hf U V
  have h2 := meckes_concentration μ hμ (-f) L hf' t ht
  have hsub : {V | t ≤ |f V - ∫ U, f U ∂μ|} ⊆
      {U | (∫ V, f V ∂μ) + t ≤ f U} ∪ {U | (∫ V, (-f) V ∂μ) + t ≤ (-f) U} := by
    intro V hV
    simp only [Set.mem_setOf_eq] at hV
    simp only [Set.mem_union, Set.mem_setOf_eq, Pi.neg_apply, integral_neg]
    rcases le_abs'.mp hV with h | h
    · right; linarith
    · left; linarith
  calc μ.real {V | t ≤ |f V - ∫ U, f U ∂μ|}
      ≤ μ.real ({U | (∫ V, f V ∂μ) + t ≤ f U} ∪ {U | (∫ V, (-f) V ∂μ) + t ≤ (-f) U}) :=
        measureReal_mono hsub
    _ ≤ μ.real {U | (∫ V, f V ∂μ) + t ≤ f U} + μ.real {U | (∫ V, (-f) V ∂μ) + t ≤ (-f) U} :=
        measureReal_union_le _ _
    _ ≤ _ := by
        rw [measureReal_def, measureReal_def]
        linarith

/-- **Sub-Gaussian moments on `U(z)`** from Meckes concentration. -/
theorem haar_moment_le (μ : Measure (UGrp I)) (hμ : IsHaarProb μ) (hz : 4 ≤ Fintype.card I)
    (f : UGrp I → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ U V : UGrp I, |f U - f V| ≤ L * fnorm ((U : Matrix I I ℂ) - (V : Matrix I I ℂ)))
    (m : ℕ) (hm : 1 ≤ m) :
    ∫ V, |f V - ∫ U, f U ∂μ| ^ (2 * m) ∂μ ≤ 3 * (96 * m * L ^ 2 / Fintype.card I) ^ m := by
  haveI := hμ.prob
  set c := ∫ U, f U ∂μ with hc
  set z : ℝ := (Fintype.card I : ℝ) with hzdef
  have hz4 : (4 : ℝ) ≤ z := by rw [hzdef]; exact_mod_cast hz
  have hcont := continuous_of_lip hf
  set g : UGrp I → ℝ := fun V => |f V - c| with hgdef
  have hgcont : Continuous g := (hcont.sub continuous_const).abs
  -- the degenerate case `L = 0`
  rcases eq_or_lt_of_le hL with hL0 | hLpos
  · subst hL0
    have hconst : ∀ U V : UGrp I, f U = f V := fun U V => by
      have := hf U V
      rw [zero_mul] at this
      exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
    obtain ⟨V₀⟩ : Nonempty (UGrp I) := ⟨1⟩
    have hcV : c = f V₀ := by
      rw [hc]
      have : (fun U => f U) = fun _ => f V₀ := funext fun U => hconst U V₀
      rw [this, integral_const, probReal_univ, one_smul]
    have : ∀ V, |f V - c| ^ (2 * m) = 0 := fun V => by
      rw [hcV, hconst V V₀, sub_self, abs_zero, zero_pow (by omega)]
    simp only [this, integral_zero]
    positivity
  -- the main case
  set s : ℝ := Real.sqrt (24 * L ^ 2 * m / z) with hsdef
  have hs2 : s ^ 2 = 24 * L ^ 2 * m / z := Real.sq_sqrt (by positivity)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity)
  obtain ⟨B, hB⟩ : ∃ B, ∀ V, g V ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_univ (X := UGrp I)).exists_bound_of_continuousOn
      hgcont.continuousOn
    exact ⟨B, fun V => by
      have := hB V (Set.mem_univ V)
      rwa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at this⟩
  set K : ℕ := ⌈B / s⌉₊ with hKdef
  have hgK : ∀ V, g V < ((K : ℝ) + 1) * s := fun V => by
    have h1 : B / s ≤ K := Nat.le_ceil _
    have h2 : B ≤ K * s := by rwa [div_le_iff₀ hspos] at h1
    nlinarith [hB V]
  -- pointwise layer cake
  set S : ℕ → Set (UGrp I) := fun j => {V | (j : ℝ) * s ≤ g V} with hSdef
  have hSmeas : ∀ j, MeasurableSet (S j) := fun j =>
    (isClosed_le continuous_const hgcont).measurableSet
  have hpt : ∀ V, g V ^ (2 * m) ≤ ∑ j ∈ Finset.range (K + 1),
      (((j : ℝ) + 1) * s) ^ (2 * m) * (S j).indicator 1 V := by
    intro V
    have := pow_le_sum_indicator (abs_nonneg _) hspos K (hgK V) (2 * m)
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    congr 1
  have hint_rhs : ∀ j : ℕ, Integrable (fun V => (((j : ℝ) + 1) * s) ^ (2 * m) *
      (S j).indicator (1 : UGrp I → ℝ) V) μ := fun j =>
    ((integrable_const (1 : ℝ)).indicator (hSmeas j)).const_mul _
  have hint_g : Integrable (fun V => g V ^ (2 * m)) μ :=
    integrable_of_cont (hgcont.pow _) μ
  have hstep1 : ∫ V, g V ^ (2 * m) ∂μ ≤ ∑ j ∈ Finset.range (K + 1),
      (((j : ℝ) + 1) * s) ^ (2 * m) * μ.real (S j) := by
    calc ∫ V, g V ^ (2 * m) ∂μ ≤ ∫ V, ∑ j ∈ Finset.range (K + 1),
          (((j : ℝ) + 1) * s) ^ (2 * m) * (S j).indicator 1 V ∂μ :=
          integral_mono hint_g (integrable_finset_sum _ fun j _ => hint_rhs j) hpt
      _ = ∑ j ∈ Finset.range (K + 1), (((j : ℝ) + 1) * s) ^ (2 * m) * μ.real (S j) := by
          rw [integral_finset_sum _ fun j _ => hint_rhs j]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_const_mul, integral_indicator_one (hSmeas j)]
  -- tails
  have htail : ∀ j : ℕ, 1 ≤ j → μ.real (S j) ≤ 2 * Real.exp (-(m * (j : ℝ) ^ 2)) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have ht : 0 < (j : ℝ) * s := by positivity
    have := haar_tail μ hμ f L hf ((j : ℝ) * s) ht
    refine le_trans (le_of_eq rfl) (this.trans ?_)
    gcongr
    -- `(z - 2) (js)² / (12 L²) ≥ m j²`
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), mul_pow, hs2]
    field_simp
    nlinarith [sq_nonneg (j : ℝ), mul_pos hLpos hLpos]
  have hS0 : μ.real (S 0) ≤ 1 := measureReal_le_one
  have hstep2 : ∑ j ∈ Finset.range (K + 1), (((j : ℝ) + 1) * s) ^ (2 * m) * μ.real (S j) ≤
      s ^ (2 * m) * (1 + 2 * 4 ^ m) := by
    rw [Finset.sum_range_succ']
    have hrest : ∑ j ∈ Finset.range K, (((↑(j + 1) : ℝ) + 1) * s) ^ (2 * m) * μ.real (S (j + 1)) ≤
        s ^ (2 * m) * (2 * 4 ^ m) := by
      calc ∑ j ∈ Finset.range K, (((↑(j + 1) : ℝ) + 1) * s) ^ (2 * m) * μ.real (S (j + 1))
          ≤ ∑ j ∈ Finset.range K, s ^ (2 * m) * (2 * 4 ^ m) * Real.exp (-((j : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have ht := htail (j + 1) (by omega)
            have hpe := pow_mul_exp_le (j + 1) m (by omega) hm
            rw [mul_pow]
            have hs0 : 0 ≤ s ^ (2 * m) := by positivity
            calc ((↑(j + 1) : ℝ) + 1) ^ (2 * m) * s ^ (2 * m) * μ.real (S (j + 1))
                ≤ ((↑(j + 1) : ℝ) + 1) ^ (2 * m) * s ^ (2 * m) *
                    (2 * Real.exp (-(m * ((↑(j + 1) : ℝ)) ^ 2))) :=
                  mul_le_mul_of_nonneg_left ht (by positivity)
              _ = s ^ (2 * m) * 2 * (((↑(j + 1) : ℝ) + 1) ^ (2 * m) *
                    Real.exp (-(m * ((↑(j + 1) : ℝ)) ^ 2))) := by ring
              _ ≤ s ^ (2 * m) * 2 * (4 ^ m * Real.exp (-((↑(j + 1) : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hpe (by positivity)
              _ = s ^ (2 * m) * (2 * 4 ^ m) * Real.exp (-((j : ℝ) + 1)) := by push_cast; ring
        _ = s ^ (2 * m) * (2 * 4 ^ m) * ∑ j ∈ Finset.range K, Real.exp (-((j : ℝ) + 1)) := by
            rw [Finset.mul_sum]
        _ ≤ s ^ (2 * m) * (2 * 4 ^ m) * 1 :=
            mul_le_mul_of_nonneg_left (sum_exp_neg_le K) (by positivity)
        _ = s ^ (2 * m) * (2 * 4 ^ m) := by ring
    have h0 : (((↑(0 : ℕ) : ℝ) + 1) * s) ^ (2 * m) * μ.real (S 0) ≤ s ^ (2 * m) := by
      have := mul_le_mul_of_nonneg_left hS0 (by positivity : (0 : ℝ) ≤ s ^ (2 * m))
      simp only [Nat.cast_zero, zero_add, one_mul]
      linarith
    linarith
  have hfin : s ^ (2 * m) * (1 + 2 * 4 ^ m) ≤ 3 * (96 * m * L ^ 2 / z) ^ m := by
    have e : s ^ (2 * m) = (24 * L ^ 2 * m / z) ^ m := by rw [pow_mul, hs2]
    have e2 : (96 * m * L ^ 2 / z) ^ m = 4 ^ m * (24 * L ^ 2 * m / z) ^ m := by
      rw [← mul_pow]; congr 1; ring
    rw [e, e2]
    have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have hp : 0 ≤ (24 * L ^ 2 * m / z) ^ m := by positivity
    nlinarith
  exact hstep1.trans (hstep2.trans hfin)

end Moment

section Lip

open scoped Matrix.Norms.L2Operator

lemma norm_entry_le_fnorm (A : Matrix I I ℂ) (x y : I) : ‖A x y‖ ≤ fnorm A := by
  rw [fnorm]
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖A x y‖ ^ 2 ≤ ∑ j, ‖A x j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖A x j‖ ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ y)
    _ ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖ ^ 2)
          (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ x)

lemma continuous_of_lipE {E : Type*} [SeminormedAddCommGroup E] {f : UGrp I → E} {L : ℝ}
    (hf : ∀ U V : UGrp I, ‖f U - f V‖ ≤ L * fnorm ((U : Matrix I I ℂ) - (V : Matrix I I ℂ))) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro V₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hφ : Continuous fun V : UGrp I =>
      L * fnorm ((V : Matrix I I ℂ) - (V₀ : Matrix I I ℂ)) :=
    continuous_const.mul (continuous_fnorm.comp
      (continuous_subtype_val.sub continuous_const))
  have h0 : L * fnorm ((V₀ : Matrix I I ℂ) - (V₀ : Matrix I I ℂ)) = 0 := by
    rw [sub_self, fnorm_zero, mul_zero]
  have := hφ.continuousAt (x := V₀)
  rw [ContinuousAt, h0, Metric.tendsto_nhds] at this
  filter_upwards [this ε hε] with V hV
  rw [Real.dist_eq] at hV
  rw [dist_eq_norm]
  calc ‖f V - f V₀‖ ≤ L * fnorm ((V : Matrix I I ℂ) - (V₀ : Matrix I I ℂ)) := hf V V₀
    _ ≤ |L * fnorm ((V : Matrix I I ℂ) - (V₀ : Matrix I I ℂ)) - 0| := by
        rw [sub_zero]; exact le_abs_self _
    _ < ε := hV

end Lip

end Graded.HaarM
