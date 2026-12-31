import GradedSynthesis.Lower.OutputStates.GramSchmidt
import GradedSynthesis.Haar.Base
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Overlaps of the columns of a Haar random unitary

The Gram-Schmidt process applied to `N` independent standard complex Gaussian vectors gives a
unitary matrix. Its law is invariant under multiplication on the left, so it is the Haar
probability measure. Haar measure is also invariant under multiplication on the right, in
particular under permutations of the columns, so any fixed choice of columns can be generated first.

* `haar_unique`: two probability measures on `U(N)` invariant on the left are equal.
* `isHaarProb_gramSchmidt`: the law of the Gram-Schmidt columns is the Haar probability measure.
* `haar_columns_le`: for a Haar random unitary `U` and any `m` distinct columns, the probability that
  column `j_r` has squared overlap at least `1 - ε` with a fixed vector `v_r` for every `r < m` is at
  most `∏_{r < m} ε ^ (N - 1 - r)`, Eq. (297) of the paper.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal ENNReal

namespace Graded.Paper.OutputStateCount

/-! ### Uniqueness of Haar measure -/

/-- A probability measure on `U(z)` invariant under multiplication on the left is unique. -/
theorem haar_unique {z : Type} [Fintype z] [DecidableEq z] (μ ν : Measure (UGrp z))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsMulLeftInvariant]
    [ν.IsMulLeftInvariant] : μ = ν := by
  have h : ∀ ρ : Measure (UGrp z), IsProbabilityMeasure ρ → ρ.IsMulLeftInvariant →
      ρ.IsHaarMeasure := by
    intro ρ hp hl
    refine Measure.isHaarMeasure_of_isCompact_nonempty_interior ρ Set.univ isCompact_univ ?_ ?_ ?_
    · rw [interior_univ]; exact Set.univ_nonempty
    · rw [measure_univ]; exact one_ne_zero
    · rw [measure_univ]; exact ENNReal.one_ne_top
  haveI := h μ inferInstance inferInstance
  haveI := h ν inferInstance inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ ν

/-! ### The Gram-Schmidt unitary -/

/-- Column `j` of a square matrix as a vector of `ℂ^N`. -/
def colVec {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i => U i j

/-- Multiplication by a unitary matrix as an isometry of `ℂ^N`. -/
noncomputable def unitaryLIE {N : ℕ} (Q : UGrp (Fin N)) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun x := WithLp.toLp 2 (Q.1 *ᵥ x.ofLp)
  invFun x := WithLp.toLp 2 (Q.1ᴴ *ᵥ x.ofLp)
  left_inv x := by
    ext i
    change ((Q.1ᴴ *ᵥ (Q.1 *ᵥ x.ofLp)) i) = x.ofLp i
    rw [Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
      (Matrix.mem_unitaryGroup_iff').mp Q.2, Matrix.one_mulVec]
  right_inv x := by
    ext i
    change ((Q.1 *ᵥ (Q.1ᴴ *ᵥ x.ofLp)) i) = x.ofLp i
    rw [Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
      (Matrix.mem_unitaryGroup_iff).mp Q.2, Matrix.one_mulVec]
  map_add' x y := by
    ext i
    change (Q.1 *ᵥ (x.ofLp + y.ofLp)) i = (Q.1 *ᵥ x.ofLp) i + (Q.1 *ᵥ y.ofLp) i
    rw [Matrix.mulVec_add]; rfl
  map_smul' c x := by
    ext i
    change (Q.1 *ᵥ (c • x.ofLp)) i = c * (Q.1 *ᵥ x.ofLp) i
    rw [Matrix.mulVec_smul]; rfl
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (Q.1 *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h1 : ∀ y : Fin N → ℂ, ((∑ i : Fin N, ‖y i‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := by
        intro y
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_sum]
      have hC : ((∑ i : Fin N, ‖(Q.1 *ᵥ x.ofLp) i‖ ^ 2 : ℝ) : ℂ) =
          ((∑ i : Fin N, ‖x.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
        rw [h1, h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').mp Q.2,
          Matrix.vecMul_one]
      exact Complex.ofReal_injective hC
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The columns of a unitary matrix are unit vectors. -/
lemma norm_colVec {N : ℕ} (U : UGrp (Fin N)) (j : Fin N) : ‖colVec U.1 j‖ = 1 := by
  have h : colVec U.1 j = unitaryLIE U (EuclideanSpace.single j 1) := by
    ext i
    change U.1 i j = (U.1 *ᵥ (Pi.single j (1 : ℂ))) i
    rw [Matrix.mulVec_single_one]; rfl
  rw [h, LinearIsometryEquiv.norm_map]
  simp

/-- The matrix with the Gram-Schmidt columns is unitary when no step is degenerate. -/
lemma gsPrefix_mem_unitaryGroup {N : ℕ} {g : Fin N → EuclideanSpace ℂ (Fin N)}
    (hg : g ∈ GoodPrefix N N) :
    (Matrix.of fun i j : Fin N => gsPrefix g j i) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  have hu : Orthonormal ℂ (gsPrefix g) := gsPrefix_orthonormal hg
  rw [Matrix.mem_unitaryGroup_iff']
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : ∑ i : Fin N, star (Matrix.of fun r c => gsPrefix g c r) j i *
      (Matrix.of fun r c => gsPrefix g c r) i k = ⟪gsPrefix g j, gsPrefix g k⟫_ℂ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [hinner, orthonormal_iff_ite.mp hu j k]

open Classical in
/-- The unitary matrix obtained from `N` vectors by the Gram-Schmidt process, and the identity on
the null set where a step is degenerate. -/
noncomputable def gsUnitary (N : ℕ) (g : Fin N → EuclideanSpace ℂ (Fin N)) : UGrp (Fin N) :=
  if h : g ∈ GoodPrefix N N then
    ⟨Matrix.of fun i j => gsPrefix g j i, gsPrefix_mem_unitaryGroup h⟩
  else 1

lemma colVec_gsUnitary {N : ℕ} {g : Fin N → EuclideanSpace ℂ (Fin N)} (hg : g ∈ GoodPrefix N N)
    (j : Fin N) : colVec (gsUnitary N g).1 j = gsPrefix g j := by
  ext i
  simp [colVec, gsUnitary, dif_pos hg]

/-- If no Gram-Schmidt step is degenerate for the vectors `g` (`GoodPrefix`), applying a unitary to
all of them multiplies their Gram-Schmidt unitary on the left. -/
lemma gsUnitary_equivariant {N : ℕ} (Q : UGrp (Fin N))
    {g : Fin N → EuclideanSpace ℂ (Fin N)} (hg : g ∈ GoodPrefix N N) :
    gsUnitary N (fun j => unitaryLIE Q (g j)) = Q * gsUnitary N g := by
  have hgQ : (fun j => unitaryLIE Q (g j)) ∈ GoodPrefix N N :=
    (goodPrefix_equivariant (unitaryLIE Q) g).mpr hg
  apply Subtype.ext
  simp only [gsUnitary, dif_pos hgQ, dif_pos hg, Submonoid.coe_mul]
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [gsPrefix_equivariant (unitaryLIE Q) g j]
  change (Q.1 *ᵥ (gsPrefix g j).ofLp) i = ∑ k : Fin N, Q.1 i k * (gsPrefix g j).ofLp k
  rfl

lemma continuous_colVec {N : ℕ} (j : Fin N) :
    Continuous fun U : UGrp (Fin N) => colVec U.1 j := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact (continuous_subtype_val.matrix_elem i j)

lemma gsUnitary_measurable (N : ℕ) : Measurable (gsUnitary N) := by
  have h1 : @Measurable _ (Fin N → Fin N → ℂ) _ _
      (fun g : Fin N → EuclideanSpace ℂ (Fin N) => fun i j : Fin N => (gsPrefix g j).ofLp i) := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.measurable.comp
      ((measurable_pi_apply j).comp (gsPrefix_measurable N))
  have hsub_bor : borel (UGrp (Fin N)) =
      MeasurableSpace.comap (Subtype.val : UGrp (Fin N) → Matrix (Fin N) (Fin N) ℂ)
        (borel (Matrix (Fin N) (Fin N) ℂ)) := borel_comap
  have hbor_eq : borel (Matrix (Fin N) (Fin N) ℂ) =
      (inferInstance : MeasurableSpace (Fin N → Fin N → ℂ)) :=
    (BorelSpace.measurable_eq (α := Fin N → Fin N → ℂ)).symm
  intro s hs
  change @MeasurableSet _ (borel (UGrp (Fin N))) s at hs
  rw [hsub_bor] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [hbor_eq] at ht
  have hpre : gsUnitary N ⁻¹' (Subtype.val ⁻¹' t) =
      ((GoodPrefix N N) ∩ ((fun g => fun i j : Fin N => (gsPrefix g j).ofLp i) ⁻¹' t)) ∪
      ((GoodPrefix N N)ᶜ ∩ ((fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) ⁻¹' t)) := by
    ext g
    by_cases hg : g ∈ GoodPrefix N N
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        gsUnitary, hg, true_and, not_true_eq_false, false_and, or_false]
      rfl
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        gsUnitary, hg, false_and, not_false_eq_true, true_and, false_or]
      rfl
  rw [hpre]
  exact ((goodPrefix_measurableSet N).inter (h1 ht)).union
    ((goodPrefix_measurableSet N).compl.inter (measurable_const ht))

/-- **The Gram-Schmidt columns are Haar distributed.** -/
theorem isHaarProb_gramSchmidt (N : ℕ) :
    IsHaarProb ((ginibreMeasure N N).map (gsUnitary N)) := by
  have hgs_meas : Measurable (gsUnitary N) := gsUnitary_measurable N
  set ν : Measure (UGrp (Fin N)) := (ginibreMeasure N N).map (gsUnitary N) with hν
  haveI hprob : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hgs_meas.aemeasurable
  haveI hleft : ν.IsMulLeftInvariant := by
    refine ⟨fun Q => ?_⟩
    have hgin_inv : (ginibreMeasure N N).map
        (fun g : Fin N → EuclideanSpace ℂ (Fin N) => fun j => unitaryLIE Q (g j)) =
        ginibreMeasure N N := by
      unfold ginibreMeasure
      have heach : ∀ _ : Fin N,
          MeasurePreserving (fun v : EuclideanSpace ℂ (Fin N) => unitaryLIE Q v)
            (stdGaussian (EuclideanSpace ℂ (Fin N)))
            (stdGaussian (EuclideanSpace ℂ (Fin N))) := fun _ =>
        ⟨(toRealLIE (unitaryLIE Q)).continuous.measurable,
          stdGaussian_map (toRealLIE (unitaryLIE Q))⟩
      exact (MeasureTheory.measurePreserving_pi _ _ heach).map_eq
    have hae : (fun g => Q * gsUnitary N g) =ᵐ[ginibreMeasure N N]
        (fun g => gsUnitary N (fun j => unitaryLIE Q (g j))) := by
      filter_upwards [ae_iff.mpr (goodPrefix_compl_measure_zero N N le_rfl)] with g hg
      have hg_good : g ∈ GoodPrefix N N := by simpa using hg
      exact (gsUnitary_equivariant Q hg_good).symm
    have hQ_meas : Measurable (fun U : UGrp (Fin N) => Q * U) := (continuous_const_mul Q).measurable
    have hact_meas : Measurable
        (fun g : Fin N → EuclideanSpace ℂ (Fin N) => fun j => unitaryLIE Q (g j)) :=
      measurable_pi_lambda _ fun j =>
        (toRealLIE (unitaryLIE Q)).continuous.measurable.comp (measurable_pi_apply j)
    calc ν.map (Q * ·)
        = (ginibreMeasure N N).map (fun g => Q * gsUnitary N g) :=
          Measure.map_map hQ_meas hgs_meas
      _ = (ginibreMeasure N N).map (fun g => gsUnitary N (fun j => unitaryLIE Q (g j))) :=
          Measure.map_congr hae
      _ = ((ginibreMeasure N N).map (fun g => fun j => unitaryLIE Q (g j))).map (gsUnitary N) :=
          (Measure.map_map hgs_meas hact_meas).symm
      _ = ν := by rw [hgin_inv]
  obtain ⟨μ, hμ⟩ := haar_exists (Fin N)
  haveI := hμ.prob
  haveI := hμ.left
  rw [haar_unique ν μ]
  exact hμ

/-! ### Permuting the columns -/

/-- The permutation matrix whose right multiplication moves column `σ j` to position `j`. -/
def permUnitary {N : ℕ} (σ : Equiv.Perm (Fin N)) : UGrp (Fin N) :=
  ⟨Matrix.of fun i j => if i = σ j then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (σ j)]
    · by_cases hjk : j = k
      · subst hjk; simp
      · have hne : σ j ≠ σ k := fun h => hjk (σ.injective h)
        simp [hjk, hne]
    · intro i _ hi
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

lemma colVec_mul_permUnitary {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (σ : Equiv.Perm (Fin N)) (j : Fin N) :
    colVec (U * (permUnitary σ).1) j = colVec U (σ j) := by
  ext i
  change (U * (permUnitary σ).1) i j = U i (σ j)
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp [permUnitary]
  · intro k _ hk; simp [permUnitary, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Distinct indices `j_0, …, j_{m-1}` are the images of `0, …, m-1` under a permutation. -/
lemma exists_perm_extending {N m : ℕ} (hm : m ≤ N) (J : Fin m → Fin N)
    (hJ : Function.Injective J) :
    ∃ σ : Equiv.Perm (Fin N), ∀ k : Fin m, σ (Fin.castLE hm k) = J k := by
  let f : Fin N → Fin N := fun i => if h : i.1 < m then J ⟨i.1, h⟩ else i
  have hf : Set.InjOn f {i : Fin N | i.1 < m} := by
    intro i hi j hj h
    simp only [f, dif_pos (show i.1 < m from hi), dif_pos (show j.1 < m from hj)] at h
    have h' := congrArg Fin.val (hJ h)
    exact Fin.ext h'
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (t := Finset.univ) (by simp)
    (fun i _ => by simp : Set.MapsTo f {i : Fin N | i.1 < m} (Finset.univ : Finset (Fin N))) hf
  refine ⟨g.trans (Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x), fun k => ?_⟩
  have h := hg (Fin.castLE hm k) k.2
  change ((g (Fin.castLE hm k) : (Finset.univ : Finset (Fin N))) : Fin N) = J k
  rw [h]
  simp [f]

/-! ### The first columns -/

/-- The first `m` Gram-Schmidt columns depend only on the first `m` vectors. -/
lemma gsPrefix_take {N : ℕ} :
    ∀ {r m : ℕ} (h : m ≤ r) (g : Fin r → EuclideanSpace ℂ (Fin N)),
      (∀ k : Fin m, gsPrefix g (Fin.castLE h k) =
        gsPrefix (fun j : Fin m => g (Fin.castLE h j)) k) ∧
      (g ∈ GoodPrefix N r → (fun j : Fin m => g (Fin.castLE h j)) ∈ GoodPrefix N m)
  | 0, 0, _, _ => ⟨fun k => k.elim0, fun _ => trivial⟩
  | 0, _ + 1, h, _ => by omega
  | r + 1, m, h, g => by
    by_cases hm : m = r + 1
    · subst hm
      exact ⟨fun k => rfl, fun hg => hg⟩
    · have hmr : m ≤ r := by omega
      obtain ⟨ih_gs, ih_good⟩ := gsPrefix_take hmr (fun i : Fin r => g i.castSucc)
      refine ⟨fun k => ?_, fun hg => ?_⟩
      · have hcast : Fin.castLE h k = (Fin.castLE hmr k).castSucc := rfl
        rw [hcast, gsPrefix_castSucc]
        exact ih_gs k
      · exact ih_good ((mem_goodPrefix_succ g).mp hg).1

/-- The first `m` of `N` independent Gaussian vectors are `m` independent Gaussian vectors. -/
lemma ginibreMeasure_take_map {N m : ℕ} (hm : m ≤ N) :
    (ginibreMeasure N N).map
      (fun g : Fin N → EuclideanSpace ℂ (Fin N) => fun k : Fin m => g (Fin.castLE hm k)) =
      ginibreMeasure N m := by
  let E := EuclideanSpace ℂ (Fin N)
  let take : (Fin N → E) → (Fin m → E) := fun g k => g (Fin.castLE hm k)
  have htake_meas : Measurable take :=
    measurable_pi_lambda _ fun k => measurable_pi_apply (Fin.castLE hm k)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply htake_meas (MeasurableSet.univ_pi hs)]
  let t : Fin N → Set E := fun i => if h : i.1 < m then s ⟨i.1, h⟩ else Set.univ
  have hpre : take ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext g
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, take, t]
    constructor
    · intro hg i
      split_ifs with hi
      · exact hg ⟨i.1, hi⟩
      · trivial
    · intro hg k
      have hk := hg (Fin.castLE hm k)
      simpa using hk
  rw [hpre, ginibreMeasure, Measure.pi_pi]
  have hprod : ∏ i : Fin N, stdGaussian E (t i) =
      ∏ i ∈ Finset.univ.map (Fin.castLEEmb hm), stdGaussian E (t i) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hge : ¬ i.1 < m := by
      intro hlt
      apply hi
      rw [Finset.mem_map]
      exact ⟨(⟨i.1, hlt⟩ : Fin m), Finset.mem_univ _, Fin.ext rfl⟩
    simp [t, dif_neg hge, measure_univ]
  rw [hprod, Finset.prod_map]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Fin.castLEEmb_apply, t, dif_pos (show (Fin.castLE hm k).1 < m from k.2)]
  rfl

/-- **Overlaps of chosen columns of a Haar random unitary**, Eq. (297). For distinct columns
`j_0, …, j_{m-1}` and fixed vectors `v_r` of norm at most one, the events
`|⟨u_{j_r} | v_r⟩|² ≥ 1 - ε` hold simultaneously with probability at most
`ε ^ ∑_{r < m} (N - 1 - r)`. The columns `j_0, …, j_{m-1}` are generated first, one at a time. -/
theorem haar_columns_le {N : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (μ : Measure (UGrp (Fin N))) (hμ : IsHaarProb μ) {m : ℕ} (J : Fin m → Fin N)
    (hJ : Function.Injective J) (v : Fin m → EuclideanSpace ℂ (Fin N)) (hv : ∀ r, ‖v r‖ ≤ 1) :
    μ.real {U | ∀ r, 1 - ε ≤ ‖⟪colVec U.1 (J r), v r⟫_ℂ‖ ^ 2} ≤
      ∏ r : Fin m, ε ^ (N - 1 - r.1) := by
  have hmN : m ≤ N := by simpa using Fintype.card_le_of_injective J hJ
  have hG := isHaarProb_gramSchmidt N
  have hμG : μ = (ginibreMeasure N N).map (gsUnitary N) := by
    haveI := hμ.prob
    haveI := hμ.left
    haveI := hG.prob
    haveI := hG.left
    exact haar_unique _ _
  obtain ⟨σ, hσ⟩ := exists_perm_extending hmN J hJ
  -- the event for the first `m` columns
  let A : Set (UGrp (Fin N)) :=
    {U | ∀ r : Fin m, 1 - ε ≤ ‖⟪colVec U.1 (Fin.castLE hmN r), v r⟫_ℂ‖ ^ 2}
  have hA_meas : MeasurableSet A := by
    have heq : A = ⋂ r : Fin m, {U : UGrp (Fin N) |
        1 - ε ≤ ‖⟪colVec U.1 (Fin.castLE hmN r), v r⟫_ℂ‖ ^ 2} := by ext U; simp [A]
    rw [heq]
    refine MeasurableSet.iInter fun r => (isClosed_le continuous_const ?_).measurableSet
    exact ((continuous_colVec _).inner (𝕜 := ℂ) continuous_const).norm.pow 2
  -- moving the chosen columns to the front does not change the probability
  have hset : {U : UGrp (Fin N) | ∀ r, 1 - ε ≤ ‖⟪colVec U.1 (J r), v r⟫_ℂ‖ ^ 2} =
      (· * permUnitary σ) ⁻¹' A := by
    ext U
    simp only [A, Set.mem_setOf_eq, Set.mem_preimage, Submonoid.coe_mul, colVec_mul_permUnitary, hσ]
  have hright : μ.real ((· * permUnitary σ) ⁻¹' A) = μ.real A := by
    haveI := hμ.right
    rw [← map_measureReal_apply (continuous_mul_const _).measurable hA_meas,
      map_mul_right_eq_self μ (permUnitary σ)]
  -- the first `m` columns are the first `m` Gram-Schmidt columns
  let H : Set (Fin m → EuclideanSpace ℂ (Fin N)) :=
    {g | g ∈ GoodPrefix N m ∧ ∀ k : Fin m, 1 - ε ≤ ‖⟪gsPrefix g k, v k⟫_ℂ‖ ^ 2}
  have hH_meas : MeasurableSet H := by
    have heq : H = GoodPrefix N m ∩ ⋂ k : Fin m,
        {g : Fin m → EuclideanSpace ℂ (Fin N) | 1 - ε ≤ ‖⟪gsPrefix g k, v k⟫_ℂ‖ ^ 2} := by
      ext g; simp [H]
    rw [heq]
    refine (goodPrefix_measurableSet m).inter (MeasurableSet.iInter fun k => ?_)
    exact measurableSet_le measurable_const
      ((((continuous_id (X := EuclideanSpace ℂ (Fin N))).inner (𝕜 := ℂ)
        continuous_const).norm.pow 2).measurable.comp
          ((measurable_pi_apply k).comp (gsPrefix_measurable m)))
  let take : (Fin N → EuclideanSpace ℂ (Fin N)) → (Fin m → EuclideanSpace ℂ (Fin N)) :=
    fun g k => g (Fin.castLE hmN k)
  have htake_meas : Measurable take :=
    measurable_pi_lambda _ fun k => measurable_pi_apply (Fin.castLE hmN k)
  have hle : ginibreMeasure N N (gsUnitary N ⁻¹' A) ≤ ginibreMeasure N N (take ⁻¹' H) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_iff.mpr (goodPrefix_compl_measure_zero N N le_rfl)] with g hg hgA
    have hgood : g ∈ GoodPrefix N N := by simpa using hg
    obtain ⟨htake_eq, htake_good⟩ := gsPrefix_take hmN g
    refine ⟨htake_good hgood, fun k => ?_⟩
    have hk := (show gsUnitary N g ∈ A from hgA) k
    rwa [colVec_gsUnitary hgood, htake_eq k] at hk
  calc μ.real {U | ∀ r, 1 - ε ≤ ‖⟪colVec U.1 (J r), v r⟫_ℂ‖ ^ 2}
      = μ.real A := by rw [hset, hright]
    _ = (ginibreMeasure N N).real (gsUnitary N ⁻¹' A) := by
        rw [hμG]; exact map_measureReal_apply (gsUnitary_measurable N) hA_meas
    _ ≤ (ginibreMeasure N N).real (take ⁻¹' H) :=
        ENNReal.toReal_mono (measure_ne_top _ _) hle
    _ = (ginibreMeasure N m).real H := by
        rw [← map_measureReal_apply htake_meas hH_meas, ginibreMeasure_take_map hmN]
    _ ≤ ε ^ (∑ k : Fin m, (N - 1 - k.1)) := gsPrefix_cap_le N hε0 hε1 m hmN v hv
    _ = ∏ r : Fin m, ε ^ (N - 1 - r.1) := (Finset.prod_pow_eq_pow_sum _ _ _).symm

end Graded.Paper.OutputStateCount
