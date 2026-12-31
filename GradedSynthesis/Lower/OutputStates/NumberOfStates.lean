import GradedSynthesis.Lower.OutputStates.HaarColumns
import GradedSynthesis.Lower.Count

/-!
# The number of output states

Lemma 10.1 of the paper, with its constant and on its whole domain, by the volume argument of
Section 10.1. Write `|Φ_U⟩ = N^{-1/2} ∑_{ij} U_ij |i⟩|j⟩` for the output of `U` on one half of a
maximally entangled state (`Graded.Lower.outVec U`).

* `exists_columns`: a state `χ` of two registers splits into columns `√q_j |v_j⟩|j⟩`, Eq. (291).
* `overlap_le_columns`: `|⟨Φ_U|χ⟩|² ≤ (1/N) ∑_j |⟨u_j|v_j⟩|²`, Eq. (292), by Cauchy-Schwarz.
* `haar_state_le_choose`, `haar_state_le`: a fixed `χ` has squared overlap at least `1 - ε/2` with
  `|Φ_U⟩` for a Haar random `U` with probability at most `2^N ε^{N²/4}`, Eq. (297). At least half of
  the columns have squared overlap at least `1 - ε`, and `haar_columns_le` bounds the probability
  for each choice of half of the columns.
* `number_of_output_states`: **Lemma 10.1**. For `N = 2^n`, `n ≥ 1` and `0 < ε ≤ 1/2`, if a finite set
  of states, counted up to a global phase, contains for every unitary `U` a state with squared
  overlap at least `1 - ε/2` with `|Φ_U⟩`, then it has at least `2^{N² log₂(1/ε)/4 - N}` elements.
* `number_of_output_states_general`: the same for every `N ≥ 2`.
* `number_of_output_states_growth`: the logarithm is at least `N² log₂(1/ε)/8` as soon as
  `N² log₂(1/ε) ≥ 64`, which is the bound `Ω(N² log(1/ε))` of the lemma.
-/

open MeasureTheory Matrix
open scoped InnerProductSpace
open Graded.Lower

namespace Graded.Paper.OutputStateCount

/-! ### Pure states -/

/-- Unit vectors are identified when they differ by a global phase. -/
def phaseSetoid (ι : Type*) [Fintype ι] : Setoid {χ : ι → ℂ // nsq χ = 1} where
  r χ χ' := ∃ c : ℂ, ‖c‖ = 1 ∧ χ'.1 = c • χ.1
  iseqv := by
    refine ⟨fun χ => ⟨1, norm_one, (one_smul _ _).symm⟩, ?_, ?_⟩
    · rintro χ χ' ⟨c, hc, h⟩
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc
      exact ⟨c⁻¹, by rw [norm_inv, hc, inv_one], by rw [h, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
    · rintro χ χ' χ'' ⟨c, hc, h⟩ ⟨c', hc', h'⟩
      exact ⟨c' * c, by rw [norm_mul, hc, hc', one_mul], by rw [h', h, smul_smul]⟩

/-- The pure states of a register with basis `ι`: unit vectors up to a global phase. -/
def PureState (ι : Type*) [Fintype ι] : Type _ := Quotient (phaseSetoid ι)

lemma ip_smul_right {ι : Type*} [Fintype ι] (φ χ : ι → ℂ) (c : ℂ) : ip φ (c • χ) = c * ip φ χ := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma nsq_smul_right {ι : Type*} [Fintype ι] (χ : ι → ℂ) (c : ℂ) :
    nsq (c • χ) = ‖c‖ ^ 2 * nsq χ := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- The squared overlap `|⟨φ|χ⟩|²`, which does not depend on the phase of `χ`. -/
noncomputable def PureState.overlap {ι : Type*} [Fintype ι] (φ : ι → ℂ) (s : PureState ι) : ℝ :=
  Quotient.lift (s := phaseSetoid ι) (fun χ => ‖ip φ χ.1‖ ^ 2) (by
    rintro χ χ' ⟨c, hc, h⟩
    simp only [h, ip_smul_right, norm_mul, hc, one_mul]) s

/-- The state of a unit vector. -/
def PureState.mk {ι : Type*} [Fintype ι] (χ : ι → ℂ) (h : nsq χ = 1) : PureState ι :=
  Quotient.mk (phaseSetoid ι) ⟨χ, h⟩

lemma PureState.overlap_mk {ι : Type*} [Fintype ι] (φ χ : ι → ℂ) (h : nsq χ = 1) :
    (PureState.mk χ h).overlap φ = ‖ip φ χ‖ ^ 2 := rfl

/-! ### Comparing two states column by column -/

variable {N : ℕ}

/-- **The columns of a state**, Eq. (291): `χ = ∑_j √q_j |v_j⟩|j⟩` with probabilities `q_j` and unit
vectors `v_j`, arbitrary where `q_j = 0`. -/
lemma exists_columns (hN : 0 < N) {χ : Fin N × Fin N → ℂ} (hχ : nsq χ = 1) :
    ∃ (q : Fin N → ℝ) (v : Fin N → EuclideanSpace ℂ (Fin N)), (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧
      (∀ j, ‖v j‖ = 1) ∧ ∀ i j, χ (i, j) = (Real.sqrt (q j) : ℂ) * v j i := by
  classical
  let c : Fin N → EuclideanSpace ℂ (Fin N) := fun j => WithLp.toLp 2 fun i => χ (i, j)
  let v : Fin N → EuclideanSpace ℂ (Fin N) := fun j =>
    if c j = 0 then EuclideanSpace.single ⟨0, hN⟩ 1 else ((‖c j‖⁻¹ : ℝ) : ℂ) • c j
  refine ⟨fun j => ‖c j‖ ^ 2, v, fun j => by positivity, ?_, fun j => ?_, fun i j => ?_⟩
  · rw [← hχ, nsq, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun j _ => EuclideanSpace.norm_sq_eq _
  · by_cases h : c j = 0
    · simp [v, h]
    · have hpos : 0 < ‖c j‖ := norm_pos_iff.mpr h
      simp only [v, if_neg h]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hpos.ne']
  · have hc : χ (i, j) = (c j) i := rfl
    rw [Real.sqrt_sq (norm_nonneg _), hc]
    by_cases h : c j = 0
    · simp [h]
    · have hpos : ((‖c j‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr h).ne'
      simp only [v, if_neg h, PiLp.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_pos_iff.mpr h).ne']
      simp

/-- **Cauchy-Schwarz over the columns**, Eq. (292): for `χ = ∑_j √q_j |v_j⟩|j⟩`,
`|⟨Φ_U|χ⟩|² ≤ (1/N) ∑_j |⟨u_j|v_j⟩|²` where `u_j` is column `j` of `U`. -/
lemma overlap_le_columns {χ : Fin N × Fin N → ℂ} {q : Fin N → ℝ}
    {v : Fin N → EuclideanSpace ℂ (Fin N)} (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hχ : ∀ i j, χ (i, j) = (Real.sqrt (q j) : ℂ) * v j i) (U : Matrix (Fin N) (Fin N) ℂ) :
    ‖ip (outVec U) χ‖ ^ 2 ≤ 1 / N * ∑ j, ‖⟪colVec U j, v j⟫_ℂ‖ ^ 2 := by
  have h1 : ip (outVec U) χ = (sN N : ℂ) * ∑ j, (Real.sqrt (q j) : ℂ) * ⟪colVec U j, v j⟫_ℂ := by
    simp only [ip, outVec, Fintype.sum_prod_type_right, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hχ i j, star_mul]
    simp only [vecOf, colVec, RCLike.inner_apply, Complex.star_def, Complex.conj_ofReal]
    ring
  have h2 : ‖∑ j, (Real.sqrt (q j) : ℂ) * ⟪colVec U j, v j⟫_ℂ‖ ^ 2 ≤
      ∑ j, ‖⟪colVec U j, v j⟫_ℂ‖ ^ 2 := by
    have h3 : ‖∑ j, (Real.sqrt (q j) : ℂ) * ⟪colVec U j, v j⟫_ℂ‖ ≤
        ∑ j, Real.sqrt (q j) * ‖⟪colVec U j, v j⟫_ℂ‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (q j))
      (fun j => ‖⟪colVec U j, v j⟫_ℂ‖)
    simp only [Real.sq_sqrt (hq _), hq1, one_mul] at h4
    exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans h4
  rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sN_sq]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### The Haar probability for a fixed state -/

/-- Half of the columns contribute an exponent of at least `N²/4`: for `N ≥ 2` and
`m = ⌈N/2⌉`, `N²/4 ≤ ∑_{r < m} (N - 1 - r)`. -/
lemma quarter_sq_le_sum (hN : 2 ≤ N) :
    (N : ℝ) ^ 2 / 4 ≤ ((∑ r : Fin ((N + 1) / 2), (N - 1 - r.1) : ℕ) : ℝ) := by
  set m := (N + 1) / 2 with hm
  have hterm : ∀ r : Fin m, N / 2 ≤ N - 1 - r.1 := fun r => by have := r.2; omega
  have hsum : m * (N / 2) ≤ ∑ r : Fin m, (N - 1 - r.1) := by
    calc m * (N / 2) = ∑ _r : Fin m, N / 2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun r _ => hterm r
  rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h1 : k * k ≤ ∑ r : Fin m, (N - 1 - r.1) := by
      have e1 : m = k := by omega
      have e2 : N / 2 = k := by omega
      refine le_trans (le_of_eq ?_) hsum
      rw [e1, e2]
    have h2 : ((k * k : ℕ) : ℝ) ≤ ((∑ r : Fin m, (N - 1 - r.1) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : (N : ℝ) = k + k := by exact_mod_cast hk
    rw [h3]
    push_cast at h2 ⊢
    nlinarith
  · -- for odd `N` the first column alone gives the missing quarter
    have hk1 : 1 ≤ k := by omega
    have e1 : m = k + 1 := by omega
    have h1 : k * k + k + 1 ≤ ∑ r : Fin m, (N - 1 - r.1) := by
      rw [e1, Fin.sum_univ_succ]
      have h4 : k * k ≤ ∑ r : Fin k, (N - 1 - (r.succ).1) := by
        calc k * k = ∑ _r : Fin k, k := by simp
          _ ≤ _ := Finset.sum_le_sum fun r _ => by
            have := r.2
            simp only [Fin.val_succ]
            omega
      have h5 : k + 1 ≤ N - 1 - ((0 : Fin (k + 1)) : ℕ) := by simp only [Fin.val_zero]; omega
      omega
    have h2 : ((k * k + k + 1 : ℕ) : ℝ) ≤ ((∑ r : Fin m, (N - 1 - r.1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h3 : (N : ℝ) = 2 * k + 1 := by exact_mod_cast hk
    rw [h3]
    push_cast at h2 ⊢
    nlinarith

/-- **The Haar probability for a fixed state**, first bound of Eq. (297): summing over the choices of
half of the columns, `Pr(|⟨Φ_U|χ⟩|² ≥ 1 - ε/2) ≤ (N choose ⌈N/2⌉) ε^{N²/4}`. -/
theorem haar_state_le_choose (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (μ : Measure (UGrp (Fin N))) (hμ : IsHaarProb μ) {χ : Fin N × Fin N → ℂ} (hχ : nsq χ = 1) :
    μ.real {U | 1 - ε / 2 ≤ ‖ip (outVec U.1) χ‖ ^ 2} ≤
      (N.choose ((N + 1) / 2) : ℝ) * ε ^ ((N : ℝ) ^ 2 / 4) := by
  classical
  haveI := hμ.prob
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨q, v, hq, hq1, hv, hχv⟩ := exists_columns (by omega) hχ
  set m := (N + 1) / 2 with hm
  -- at least half of the columns are close
  have hcover : {U : UGrp (Fin N) | 1 - ε / 2 ≤ ‖ip (outVec U.1) χ‖ ^ 2} ⊆
      ⋃ J ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
        {U : UGrp (Fin N) | ∀ j ∈ J, 1 - ε ≤ ‖⟪colVec U.1 j, v j⟫_ℂ‖ ^ 2} := by
    intro U hU
    have hsum : (1 - ε / 2) * N ≤ ∑ j, ‖⟪colVec U.1 j, v j⟫_ℂ‖ ^ 2 := by
      have h := (show 1 - ε / 2 ≤ _ from hU).trans (overlap_le_columns hq hq1 hχv U.1)
      rwa [one_div, ← div_eq_inv_mul, le_div_iff₀ hNpos] at h
    have hx : ∀ j, ‖⟪colVec U.1 j, v j⟫_ℂ‖ ^ 2 ≤ 1 := by
      intro j
      have h := norm_inner_le_norm (𝕜 := ℂ) (colVec U.1 j) (v j)
      rw [norm_colVec, hv, one_mul] at h
      exact pow_le_one₀ (norm_nonneg _) h
    have hhalf := card_good_cols _ hx hε0 hsum
    obtain ⟨J, hJG, hJ⟩ := Finset.exists_subset_card_eq (show m ≤ (Finset.univ.filter
      fun j => 1 - ε ≤ ‖⟪colVec U.1 j, v j⟫_ℂ‖ ^ 2).card by omega)
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ⟩)
      fun j hj => (Finset.mem_filter.mp (hJG hj)).2
  -- the bound for one choice of columns
  have hJ : ∀ J ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      μ.real {U : UGrp (Fin N) | ∀ j ∈ J, 1 - ε ≤ ‖⟪colVec U.1 j, v j⟫_ℂ‖ ^ 2} ≤
        ε ^ ((N : ℝ) ^ 2 / 4) := by
    intro J hJ
    have hcard := (Finset.mem_powersetCard.mp hJ).2
    have hcol := haar_columns_le hε0 hε1 μ hμ (J.orderEmbOfFin hcard)
      (J.orderEmbOfFin hcard).injective (fun r => v (J.orderEmbOfFin hcard r)) fun r => (hv _).le
    rw [Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast] at hcol
    refine ((measureReal_mono (Set.setOf_subset_setOf.2 fun U hU r => ?_)).trans hcol).trans
      (Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (quarter_sq_le_sum hN))
    exact hU _ (Finset.orderEmbOfFin_mem J hcard r)
  calc μ.real {U | 1 - ε / 2 ≤ ‖ip (outVec U.1) χ‖ ^ 2}
      ≤ μ.real (⋃ J ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
          {U : UGrp (Fin N) | ∀ j ∈ J, 1 - ε ≤ ‖⟪colVec U.1 j, v j⟫_ℂ‖ ^ 2}) :=
        measureReal_mono hcover (measure_ne_top μ _)
    _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
          μ.real {U : UGrp (Fin N) | ∀ j ∈ J, 1 - ε ≤ ‖⟪colVec U.1 j, v j⟫_ℂ‖ ^ 2} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _J ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ε ^ ((N : ℝ) ^ 2 / 4) :=
        Finset.sum_le_sum hJ
    _ = (N.choose m : ℝ) * ε ^ ((N : ℝ) ^ 2 / 4) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- **The Haar probability for a fixed state**, Eq. (297):
`Pr(|⟨Φ_U|χ⟩|² ≥ 1 - ε/2) ≤ 2^N ε^{N²/4}`. -/
theorem haar_state_le (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (μ : Measure (UGrp (Fin N))) (hμ : IsHaarProb μ) {χ : Fin N × Fin N → ℂ} (hχ : nsq χ = 1) :
    μ.real {U | 1 - ε / 2 ≤ ‖ip (outVec U.1) χ‖ ^ 2} ≤ 2 ^ N * ε ^ ((N : ℝ) ^ 2 / 4) := by
  refine (haar_state_le_choose hN hε0 hε1 μ hμ hχ).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε0.le _))
  exact_mod_cast Nat.choose_le_two_pow N _

/-! ### Counting the states -/

/-- The union bound over the states: `1 ≤ |S| 2^N ε^{N²/4}`. -/
theorem one_le_card_mul (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (S : Finset (PureState (Fin N × Fin N)))
    (hS : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ∃ s ∈ S, 1 - ε / 2 ≤ s.overlap (outVec U)) :
    1 ≤ (S.card : ℝ) * (2 ^ N * ε ^ ((N : ℝ) ^ 2 / 4)) := by
  obtain ⟨μ, hμ⟩ := haar_exists (Fin N)
  haveI := hμ.prob
  have hs : ∀ s ∈ S, μ.real {U : UGrp (Fin N) | 1 - ε / 2 ≤ s.overlap (outVec U.1)} ≤
      2 ^ N * ε ^ ((N : ℝ) ^ 2 / 4) := by
    intro s _
    induction s using Quotient.inductionOn with
    | h χ => exact haar_state_le hN hε0 hε1 μ hμ χ.2
  calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
    _ ≤ μ.real (⋃ s ∈ S, {U : UGrp (Fin N) | 1 - ε / 2 ≤ s.overlap (outVec U.1)}) := by
        refine measureReal_mono (fun U _ => ?_) (measure_ne_top μ _)
        obtain ⟨s, hsS, h⟩ := hS U.1 U.2
        exact Set.mem_biUnion hsS h
    _ ≤ ∑ s ∈ S, μ.real {U : UGrp (Fin N) | 1 - ε / 2 ≤ s.overlap (outVec U.1)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ S, 2 ^ N * ε ^ ((N : ℝ) ^ 2 / 4) := Finset.sum_le_sum hs
    _ = (S.card : ℝ) * (2 ^ N * ε ^ ((N : ℝ) ^ 2 / 4)) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Number of output states in every dimension.** The bound of Lemma 10.1 for every `N ≥ 2` and
every `0 < ε < 1`. -/
theorem number_of_output_states_general (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (S : Finset (PureState (Fin N × Fin N)))
    (hS : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ∃ s ∈ S, 1 - ε / 2 ≤ s.overlap (outVec U)) :
    (N : ℝ) ^ 2 / 4 * Real.logb 2 (1 / ε) - N ≤ Real.logb 2 S.card := by
  have h1 := one_le_card_mul hN hε0 hε1 S hS
  have hcard : (S.card : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    linarith
  have hpow : ε ^ ((N : ℝ) ^ 2 / 4) ≠ 0 := (Real.rpow_pos_of_pos hε0 _).ne'
  have h2 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
  rw [Real.logb_mul hcard (mul_ne_zero (by positivity) hpow), Real.logb_mul (by positivity) hpow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos hε0] at h2
  rw [one_div, Real.logb_inv]
  linarith

/-- **Lemma 10.1, number of output states.** Let `N = 2^n` with `n ≥ 1` and `0 < ε ≤ 1/2`. Suppose
that for every `U ∈ U(N)` a finite set `S` of states, counted up to a global phase, contains some
`|χ⟩` with `|⟨Φ_U|χ⟩|² ≥ 1 - ε/2`. Then `log₂ |S| ≥ (N²/4) log₂(1/ε) - N`, Eq. (290). -/
theorem number_of_output_states {n : ℕ} (hn : 1 ≤ n) (hN : N = 2 ^ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (S : Finset (PureState (Fin N × Fin N)))
    (hS : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ∃ s ∈ S, 1 - ε / 2 ≤ s.overlap (outVec U)) :
    (N : ℝ) ^ 2 / 4 * Real.logb 2 (1 / ε) - N ≤ Real.logb 2 S.card := by
  refine number_of_output_states_general ?_ hε0 (by linarith) S hS
  rw [hN]
  exact (Nat.pow_le_pow_right (by norm_num) hn : 2 ^ 1 ≤ 2 ^ n)

/-- For `N² ℓ ≥ 64` with `ℓ ≥ 1` the term `N` is at most half of `N² ℓ / 4`. -/
lemma eighth_le {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (h : 64 ≤ (N : ℝ) ^ 2 * ℓ) :
    (N : ℝ) ^ 2 * ℓ / 8 ≤ (N : ℝ) ^ 2 / 4 * ℓ - N := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rcases le_total (N : ℝ) 8 with h8 | h8
  · linarith
  · have h1 : (N : ℝ) ^ 2 * 1 ≤ (N : ℝ) ^ 2 * ℓ := mul_le_mul_of_nonneg_left hℓ (by positivity)
    nlinarith

/-- **The growth of the number of output states in Lemma 10.1**: the logarithm is
`Ω(N² log(1/ε))`, with constant `1/8` once `N² log₂(1/ε) ≥ 64`. -/
theorem number_of_output_states_growth (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : 64 ≤ (N : ℝ) ^ 2 * Real.logb 2 (1 / ε)) (S : Finset (PureState (Fin N × Fin N)))
    (hS : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ∃ s ∈ S, 1 - ε / 2 ≤ s.overlap (outVec U)) :
    (N : ℝ) ^ 2 * Real.logb 2 (1 / ε) / 8 ≤ Real.logb 2 S.card :=
  (eighth_le (one_le_ell hε0 hε1) hL).trans
    (number_of_output_states_general hN hε0 (by linarith) S hS)

end Graded.Paper.OutputStateCount
