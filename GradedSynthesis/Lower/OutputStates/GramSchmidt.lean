import GradedSynthesis.Lower.OutputStates.SphericalCap

/-!
# Orthonormal columns generated one at a time

Independent standard complex Gaussian vectors in `ℂ^N` are orthonormalised in order by the
Gram-Schmidt process. Given the first `r` orthonormal columns, the next one is uniformly distributed
on the unit sphere of their orthogonal complement, of dimension `N - r`.

* `gsStep_cap_le`: given `r` orthonormal columns, the next column has squared overlap at least
  `1 - ε` with a fixed vector of norm at most one with probability at most `ε ^ (N - 1 - r)`,
  Eq. (295) of the paper with `r - 1` earlier columns written as `r`.
* `gsPrefix_cap_le`: the probability that this holds for each of the first `r` columns is at most
  the product of these bounds, Eq. (296).
-/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal ENNReal Topology

namespace Graded.Paper.OutputStateCount

section GramSchmidt

variable {N : ℕ}

/-- Orthogonal residual of `x` modulo `u : Fin k → ℂ^N`. -/
noncomputable def gsProj {k : ℕ} (u : Fin k → EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  x - ∑ i : Fin k, ⟪u i, x⟫_ℂ • u i

/-- Normalized Gram-Schmidt step (equals `0` if `gsProj u x = 0`). -/
noncomputable def gsStep {k : ℕ} (u : Fin k → EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  (‖gsProj u x‖⁻¹ : ℝ) • gsProj u x

/-- Recursive Gram-Schmidt orthonormalization of a prefix `g : Fin r → ℂ^N`. -/
noncomputable def gsPrefix : {r : ℕ} → (Fin r → EuclideanSpace ℂ (Fin N)) →
    Fin r → EuclideanSpace ℂ (Fin N)
  | 0, _ => Fin.elim0
  | r + 1, g =>
    let u := gsPrefix (fun i : Fin r => g i.castSucc)
    Fin.snoc u (gsStep u (g (Fin.last r)))

/-- Good prefixes: every step has a nonzero orthogonal residual. -/
def GoodPrefix (N : ℕ) : (r : ℕ) → Set (Fin r → EuclideanSpace ℂ (Fin N))
  | 0 => Set.univ
  | r + 1 =>
    {g | (fun i : Fin r => g i.castSucc) ∈ GoodPrefix N r ∧
      gsProj (gsPrefix (fun i : Fin r => g i.castSucc)) (g (Fin.last r)) ≠ 0}

lemma gsPrefix_last {r : ℕ} (g : Fin (r + 1) → EuclideanSpace ℂ (Fin N)) :
    gsPrefix g (Fin.last r) = gsStep (gsPrefix (fun i : Fin r => g i.castSucc)) (g (Fin.last r)) :=
  Fin.snoc_last (α := fun _ => EuclideanSpace ℂ (Fin N)) _ _

lemma gsPrefix_castSucc {r : ℕ} (g : Fin (r + 1) → EuclideanSpace ℂ (Fin N)) (i : Fin r) :
    gsPrefix g i.castSucc = gsPrefix (fun j : Fin r => g j.castSucc) i :=
  Fin.snoc_castSucc (α := fun _ => EuclideanSpace ℂ (Fin N)) _ _ i

lemma mem_goodPrefix_succ {r : ℕ} (g : Fin (r + 1) → EuclideanSpace ℂ (Fin N)) :
    g ∈ GoodPrefix N (r + 1) ↔
      (fun i : Fin r => g i.castSucc) ∈ GoodPrefix N r ∧
      gsProj (gsPrefix (fun i : Fin r => g i.castSucc)) (g (Fin.last r)) ≠ 0 := Iff.rfl

lemma measurable_gsProj {α : Type*} [MeasurableSpace α] {k : ℕ}
    {u : α → Fin k → EuclideanSpace ℂ (Fin N)} (hu : Measurable u)
    {x : α → EuclideanSpace ℂ (Fin N)} (hx : Measurable x) :
    Measurable (fun a => gsProj (u a) (x a)) := by
  unfold gsProj
  refine hx.sub (Finset.measurable_sum Finset.univ fun i _ => ?_)
  have hui : Measurable (fun a => u a i) := (measurable_pi_apply i).comp hu
  have hip : Measurable (fun a => ⟪u a i, x a⟫_ℂ) :=
    (continuous_inner (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin N))).measurable.comp (hui.prodMk hx)
  exact hip.smul hui

lemma measurable_gsStep {α : Type*} [MeasurableSpace α] {k : ℕ}
    {u : α → Fin k → EuclideanSpace ℂ (Fin N)} (hu : Measurable u)
    {x : α → EuclideanSpace ℂ (Fin N)} (hx : Measurable x) :
    Measurable (fun a => gsStep (u a) (x a)) := by
  unfold gsStep
  have hp := measurable_gsProj hu hx
  exact hp.norm.inv.smul hp

lemma gsPrefix_measurable (r : ℕ) : Measurable (gsPrefix (N := N) (r := r)) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
    have hinit : Measurable (fun g : Fin (r + 1) → EuclideanSpace ℂ (Fin N) =>
        fun i : Fin r => g i.castSucc) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply i.castSucc
    have hu : Measurable (fun g : Fin (r + 1) → EuclideanSpace ℂ (Fin N) =>
        gsPrefix (fun i : Fin r => g i.castSucc)) := ih.comp hinit
    have hlast : Measurable (fun g : Fin (r + 1) → EuclideanSpace ℂ (Fin N) =>
        gsStep (gsPrefix (fun i : Fin r => g i.castSucc)) (g (Fin.last r))) :=
      measurable_gsStep hu (measurable_pi_apply (Fin.last r))
    rw [measurable_pi_iff]
    intro i
    by_cases hi : i = Fin.last r
    · subst hi
      have hcomp : (fun g : Fin (r + 1) → EuclideanSpace ℂ (Fin N) => gsPrefix g (Fin.last r)) =
          fun g => gsStep (gsPrefix (fun i : Fin r => g i.castSucc)) (g (Fin.last r)) := by
        funext g; exact gsPrefix_last g
      rw [hcomp]
      exact hlast
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      have hcomp : (fun g : Fin (r + 1) → EuclideanSpace ℂ (Fin N) => gsPrefix g j.castSucc) =
          (fun u : Fin r → EuclideanSpace ℂ (Fin N) => u j) ∘
            (fun g => gsPrefix (fun i : Fin r => g i.castSucc)) := by
        funext g; exact gsPrefix_castSucc g j
      rw [hcomp]
      exact (measurable_pi_apply j).comp hu

lemma goodPrefix_measurableSet : ∀ r : ℕ, MeasurableSet (GoodPrefix N r)
  | 0 => MeasurableSet.univ
  | r + 1 => by
    have hinit : Measurable (fun g : Fin (r + 1) → EuclideanSpace ℂ (Fin N) =>
        fun i : Fin r => g i.castSucc) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply i.castSucc
    have hu : Measurable (fun g : Fin (r + 1) → EuclideanSpace ℂ (Fin N) =>
        gsPrefix (fun i : Fin r => g i.castSucc)) :=
      (gsPrefix_measurable r).comp hinit
    have hproj : Measurable (fun g : Fin (r + 1) → EuclideanSpace ℂ (Fin N) =>
        gsProj (gsPrefix (fun i : Fin r => g i.castSucc)) (g (Fin.last r))) :=
      measurable_gsProj hu (measurable_pi_apply (Fin.last r))
    exact (hinit (goodPrefix_measurableSet r)).inter (hproj (measurableSet_singleton 0).compl)

lemma gsProj_equivariant {k : ℕ} (e : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    (u : Fin k → EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℂ (Fin N)) :
    gsProj (fun i => e (u i)) (e x) = e (gsProj u x) := by
  simp only [gsProj, map_sub, map_sum, map_smul, LinearIsometryEquiv.inner_map_map]

lemma gsStep_equivariant {k : ℕ} (e : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    (u : Fin k → EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℂ (Fin N)) :
    gsStep (fun i => e (u i)) (e x) = e (gsStep u x) := by
  simp only [gsStep, gsProj_equivariant, e.norm_map]
  exact ((toRealLIE e).map_smul (‖gsProj u x‖⁻¹ : ℝ) (gsProj u x)).symm

lemma gsPrefix_equivariant (e : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) :
    ∀ {r : ℕ} (g : Fin r → EuclideanSpace ℂ (Fin N)) (i : Fin r),
      gsPrefix (fun j => e (g j)) i = e (gsPrefix g i)
  | 0, _, i => i.elim0
  | r + 1, g, i => by
    have ih : gsPrefix (fun j : Fin r => e (g j.castSucc)) =
        fun j : Fin r => e (gsPrefix (fun j' : Fin r => g j'.castSucc) j) := by
      funext j
      exact gsPrefix_equivariant e (fun j' : Fin r => g j'.castSucc) j
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [gsPrefix, Fin.snoc_last, ih, gsStep_equivariant]
    · simp only [gsPrefix, Fin.snoc_castSucc, ih]

lemma goodPrefix_equivariant (e : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) :
    ∀ {r : ℕ} (g : Fin r → EuclideanSpace ℂ (Fin N)),
      (fun j => e (g j)) ∈ GoodPrefix N r ↔ g ∈ GoodPrefix N r
  | 0, _ => Iff.rfl
  | r + 1, g => by
    have ih : (fun j : Fin r => e (g j.castSucc)) ∈ GoodPrefix N r ↔
        (fun j : Fin r => g j.castSucc) ∈ GoodPrefix N r :=
      goodPrefix_equivariant e (fun j : Fin r => g j.castSucc)
    have hgs : gsPrefix (fun j : Fin r => e (g j.castSucc)) =
        fun j : Fin r => e (gsPrefix (fun j' : Fin r => g j'.castSucc) j) := by
      funext j
      exact gsPrefix_equivariant e (fun j' : Fin r => g j'.castSucc) j
    simp only [GoodPrefix, Set.mem_setOf_eq, ih, hgs, gsProj_equivariant, ne_eq,
      LinearIsometryEquiv.map_eq_zero_iff]

lemma gsProj_inner_eq_zero {k : ℕ} {u : Fin k → EuclideanSpace ℂ (Fin N)}
    (hu : Orthonormal ℂ u) (x : EuclideanSpace ℂ (Fin N)) (i : Fin k) :
    ⟪u i, gsProj u x⟫_ℂ = 0 := by
  simp only [gsProj, inner_sub_right, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [orthonormal_iff_ite.mp hu i i, if_pos rfl, mul_one, sub_self]
  · intro j _ hji
    rw [orthonormal_iff_ite.mp hu i j, if_neg hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma gsPrefix_orthonormal : ∀ {r : ℕ} {g : Fin r → EuclideanSpace ℂ (Fin N)},
    g ∈ GoodPrefix N r → Orthonormal ℂ (gsPrefix g)
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | r + 1, g, ⟨hg_init, hg_ne⟩ => by
    have hu : Orthonormal ℂ (gsPrefix (fun i : Fin r => g i.castSucc)) :=
      gsPrefix_orthonormal hg_init
    set u := gsPrefix (fun i : Fin r => g i.castSucc)
    set y := gsProj u (g (Fin.last r))
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hg_ne
    have hstep_norm : ‖gsStep u (g (Fin.last r))‖ = 1 := by
      simp only [gsStep]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
    have hstep_ortho : ∀ i : Fin r, ⟪u i, gsStep u (g (Fin.last r))⟫_ℂ = 0 := by
      intro i
      simp only [gsStep]
      rw [← algebraMap_smul ℂ, inner_smul_right, gsProj_inner_eq_zero hu, mul_zero]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [gsPrefix] using hstep_norm
      · simpa [gsPrefix] using hu.1 i'
    · revert hij
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
        simp only [gsPrefix, Fin.snoc_last, Fin.snoc_castSucc]
        rw [inner_eq_zero_symm]
        exact hstep_ortho j'
      · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
        · simp only [gsPrefix, Fin.snoc_last, Fin.snoc_castSucc]
          exact hstep_ortho i'
        · simp only [gsPrefix, Fin.snoc_castSucc]
          exact hu.2 fun heq => h (congr_arg Fin.castSucc heq)

/-- Extend an orthonormal family `u : Fin r → ℂ^N` (`r < N`) to an orthonormal basis `b` of `ℂ^N`. -/
private lemma exists_basis_extending {r : ℕ} (hr : r < N) {u : Fin r → EuclideanSpace ℂ (Fin N)}
    (hu : Orthonormal ℂ u) :
    ∃ b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)),
      ∀ i : Fin r, b ⟨i.1, lt_trans i.2 hr⟩ = u i := by
  let s_idx : Set (Fin N) := {i : Fin N | i.1 < r}
  let u_ext : Fin N → EuclideanSpace ℂ (Fin N) := fun i => if h : i.1 < r then u ⟨i.1, h⟩ else 0
  have hu_ext : Orthonormal ℂ (s_idx.restrict u_ext) := by
    refine ⟨fun i => ?_, fun i k hik => ?_⟩
    · have hi : i.1.1 < r := i.2
      simp only [Set.restrict_apply, u_ext, dif_pos hi]; exact hu.1 ⟨i.1.1, hi⟩
    · have hi : i.1.1 < r := i.2; have hk : k.1.1 < r := k.2
      simp only [Set.restrict_apply, u_ext, dif_pos hi, dif_pos hk]
      refine hu.2 fun heq => hik (Subtype.ext (Fin.ext (congr_arg (fun x : Fin r => x.1) heq)))
  obtain ⟨b, hb⟩ := hu_ext.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin N))
  exact ⟨b, fun i => by simpa [u_ext, dif_pos i.2] using hb ⟨i.1, lt_trans i.2 hr⟩ i.2⟩

private lemma inner_basis_gsProj {r : ℕ} (hr : r < N) {u : Fin r → EuclideanSpace ℂ (Fin N)}
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (hb_u : ∀ i : Fin r, b ⟨i.1, lt_trans i.2 hr⟩ = u i)
    {j : Fin N} (hj : r ≤ j.1) (x : EuclideanSpace ℂ (Fin N)) :
    ⟪b j, gsProj u x⟫_ℂ = ⟪b j, x⟫_ℂ := by
  simp only [gsProj, inner_sub_right, inner_sum, inner_smul_right]
  have hzero : ∑ i : Fin r, ⟪u i, x⟫_ℂ * ⟪b j, u i⟫_ℂ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← hb_u i, b.inner_eq_zero]
    · ring
    · intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
  rw [hzero, sub_zero]

private lemma sum_fin_shift_of_lt_zero {α : Type*} [AddCommMonoid α] {r d : ℕ}
    (hrd : ∀ k : Fin (d + 1), r + k.1 < N) (hsum : r + (d + 1) = N)
    (f : Fin N → α) (h0 : ∀ i : Fin N, i.1 < r → f i = 0) :
    ∑ i : Fin N, f i = ∑ k : Fin (d + 1), f ⟨r + k.1, hrd k⟩ := by
  let f_emb : Fin (d + 1) ↪ Fin N :=
    ⟨fun k => ⟨r + k.1, hrd k⟩, fun k₁ k₂ heq => by
      apply Fin.ext; have := congr_arg Fin.val heq; dsimp at this; omega⟩
  rw [show ∑ k : Fin (d + 1), f ⟨r + k.1, hrd k⟩ = ∑ i ∈ Finset.univ.map f_emb, f i from
    (Finset.sum_map Finset.univ f_emb f).symm]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h0 i ?_
  by_contra hge
  push Not at hge
  apply hi
  rw [Finset.mem_map]
  exact ⟨⟨i.1 - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [f_emb]; omega)⟩

/-- For an orthonormal family `u : Fin r → ℂ^N` with `r < N`, `gsProj u x = 0` has
`stdGaussian`-measure zero. -/
lemma stdGaussian_gsProj_eq_zero {r : ℕ} (hr : r < N) {u : Fin r → EuclideanSpace ℂ (Fin N)}
    (hu : Orthonormal ℂ u) :
    stdGaussian (EuclideanSpace ℂ (Fin N)) {x | gsProj u x = 0} = 0 := by
  let E := EuclideanSpace ℂ (Fin N)
  let μ : Measure E := stdGaussian E
  obtain ⟨b, hb_u⟩ := exists_basis_extending hr hu
  have hsub : {x : E | gsProj u x = 0} ⊆ b.repr ⁻¹' {z : E | z ⟨r, hr⟩ = 0} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hx ⊢
    change (b.repr x) ⟨r, hr⟩ = 0
    rw [b.repr_apply_apply, ← inner_basis_gsProj hr b hb_u (le_refl r) x, hx, inner_zero_right]
  have hmap : μ.map (toRealLIE b.repr) = μ := stdGaussian_map (toRealLIE b.repr)
  have hmeas0 : MeasurableSet {z : E | z ⟨r, hr⟩ = 0} :=
    (isClosed_eq (EuclideanSpace.proj (𝕜 := ℂ) (⟨r, hr⟩ : Fin N)).continuous continuous_const).measurableSet
  have hzero_coord : μ {z : E | z ⟨r, hr⟩ = 0} = 0 := by
    rw [show μ = stdGaussian E from rfl, ← map_pi_stdGaussian_complex N,
      Measure.map_apply (PiLp.continuous_toLp 2 _).measurable hmeas0]
    exact Measure.pi_eval_preimage_null (fun _ : Fin N => stdGaussian ℂ)
      (i := ⟨r, hr⟩) stdGaussian_complex_singleton_zero
  have hpre_zero : μ (b.repr ⁻¹' {z : E | z ⟨r, hr⟩ = 0}) = 0 := by
    have h1 := Measure.map_apply (toRealLIE b.repr).continuous.measurable hmeas0 (μ := μ)
    rw [hmap] at h1
    simpa [Set.preimage, toRealLIE_apply, hzero_coord] using h1.symm
  exact measure_mono_null hsub hpre_zero

/-- Conditional single-step cap bound in the orthogonal complement of an orthonormal `u : Fin r → ℂ^N`:
for `r < N`, `0 < ε < 1`, and `‖v‖ ≤ 1`,
`P_{x ~ stdGaussian}[gsProj u x ≠ 0 ∧ 1 - ε ≤ ‖⟪gsStep u x, v⟫_ℂ‖^2] ≤ ε^(N - 1 - r)`. -/
lemma gsStep_cap_le {r : ℕ} (hr : r < N) {u : Fin r → EuclideanSpace ℂ (Fin N)}
    (hu : Orthonormal ℂ u) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (v : EuclideanSpace ℂ (Fin N)) (hv : ‖v‖ ≤ 1) :
    (stdGaussian (EuclideanSpace ℂ (Fin N))).real
      {x | gsProj u x ≠ 0 ∧ 1 - ε ≤ ‖⟪gsStep u x, v⟫_ℂ‖ ^ 2} ≤ ε ^ (N - 1 - r) := by
  let E := EuclideanSpace ℂ (Fin N)
  let μ : Measure E := stdGaussian E
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (stdGaussian E))
  obtain ⟨b, hb_u⟩ := exists_basis_extending hr hu
  set d : ℕ := N - 1 - r
  have hrd : ∀ k : Fin (d + 1), r + k.1 < N := fun k => by omega
  let E_d := EuclideanSpace ℂ (Fin (d + 1))
  -- Projection map `π : E → E_d` taking the last `d + 1 = N - r` coordinates in basis `b`.
  let π : E → E_d := fun x => WithLp.toLp 2 (fun k : Fin (d + 1) => ⟪b ⟨r + k.1, hrd k⟩, x⟫_ℂ)
  have hπ_cont : Continuous π :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_const.inner (𝕜 := ℂ) continuous_id)
  -- `π` pushes `stdGaussian E` forward to `stdGaussian E_d`.
  have hπ_map : μ.map π = stdGaussian E_d := by
    haveI : IsProbabilityMeasure (μ.map π) :=
      Measure.isProbabilityMeasure_map hπ_cont.measurable.aemeasurable
    apply Measure.ext_of_charFun (E := E_d)
    ext t
    rw [charFun_stdGaussian, charFun_apply]
    have hfm : AEStronglyMeasurable
        (fun x : E_d => Complex.exp ((@inner ℝ _ _ x t : ℂ) * Complex.I))
        (μ.map π) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_id.inner (𝕜 := ℝ) continuous_const)).mul continuous_const)).aestronglyMeasurable
    rw [integral_map hπ_cont.measurable.aemeasurable hfm]
    let w : E := ∑ k : Fin (d + 1), t k • b ⟨r + k.1, hrd k⟩
    have hinner : ∀ x : E, @inner ℝ _ _ (π x) t = @inner ℝ _ _ x w := by
      intro x
      rw [euclidean_real_inner_eq_re, euclidean_real_inner_eq_re]
      congr 1
      dsimp [w]
      rw [PiLp.inner_apply, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right, ← inner_conj_symm x (b ⟨r + k.1, hrd k⟩)]
      simp [π, RCLike.inner_apply]
    have hwnorm : ‖w‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.norm_sq_eq]
      dsimp [w]
      have hon : Orthonormal ℂ (fun k : Fin (d + 1) => b ⟨r + k.1, hrd k⟩) := by
        refine ⟨fun k => b.norm_eq_one _, fun k₁ k₂ hne => b.inner_eq_zero ?_⟩
        intro heq; apply hne; apply Fin.ext; have := congr_arg Fin.val heq; dsimp at this; omega
      rw [hon.inner_sum t t Finset.univ, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hinner]
    change charFun μ w = _
    rw [charFun_stdGaussian, ← Complex.ofReal_pow, ← Complex.ofReal_pow, hwnorm]
  -- Relate `gsProj u x` and `⟪gsProj u x, v⟫` to `π x` and `π v`.
  have hgsProj_norm_sq : ∀ x : E, ‖gsProj u x‖ ^ 2 = ‖π x‖ ^ 2 := by
    intro x
    rw [← b.sum_sq_norm_inner_right (gsProj u x), EuclideanSpace.norm_sq_eq,
      sum_fin_shift_of_lt_zero hrd (by omega) _ fun i hir => ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_basis_gsProj hr b hb_u (Nat.le_add_right r k.1) x]
    · have hbi : b i = u ⟨i.1, hir⟩ := by convert hb_u ⟨i.1, hir⟩ using 1
      rw [hbi, gsProj_inner_eq_zero hu, norm_zero, sq, mul_zero]
  have hgsProj_inner : ∀ x : E, ⟪gsProj u x, v⟫_ℂ = ⟪π x, π v⟫_ℂ := by
    intro x
    rw [← b.sum_inner_mul_inner (gsProj u x) v, PiLp.inner_apply,
      sum_fin_shift_of_lt_zero hrd (by omega) _ fun i hir => ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← inner_conj_symm (gsProj u x) (b ⟨r + k.1, hrd k⟩),
        inner_basis_gsProj hr b hb_u (Nat.le_add_right r k.1) x]
      simp [π, RCLike.inner_apply, mul_comm]
    · have hbi : b i = u ⟨i.1, hir⟩ := by convert hb_u ⟨i.1, hir⟩ using 1
      rw [hbi, inner_eq_zero_symm.mpr (gsProj_inner_eq_zero hu x ⟨i.1, hir⟩), zero_mul]
  have hp_norm : ‖π v‖ ≤ 1 := by
    have hsq : ‖π v‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← hgsProj_norm_sq v, one_pow]
      have hv1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
      have hpyth : ‖gsProj u v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have hdecomp : v = gsProj u v + ∑ i : Fin r, ⟪u i, v⟫_ℂ • u i := by
          simp [gsProj]
        have hortho : ⟪gsProj u v, ∑ i : Fin r, ⟪u i, v⟫_ℂ • u i⟫_ℂ = 0 := by
          rw [inner_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [inner_smul_right, inner_eq_zero_symm.mpr (gsProj_inner_eq_zero hu v i), mul_zero]
        have hnorm_add : ‖v‖ ^ 2 = ‖gsProj u v‖ ^ 2 + ‖∑ i : Fin r, ⟪u i, v⟫_ℂ • u i‖ ^ 2 := by
          conv_lhs => rw [hdecomp]
          rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hortho]
        linarith [sq_nonneg ‖∑ i : Fin r, ⟪u i, v⟫_ℂ • u i‖]
      linarith
    nlinarith [norm_nonneg (π v)]
  -- Push the event forward along `π` and apply `gaussian_cap_le`.
  let C_d : Set E_d := {g : E_d | (1 - ε) * ‖g‖ ^ 2 ≤ ‖⟪g, π v⟫_ℂ‖ ^ 2}
  have hC_d_meas : MeasurableSet C_d :=
    (isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      ((continuous_id.inner continuous_const).norm.pow 2)).measurableSet
  have hsub : {x : E | gsProj u x ≠ 0 ∧ 1 - ε ≤ ‖⟪gsStep u x, v⟫_ℂ‖ ^ 2} ⊆ π ⁻¹' C_d := by
    intro x ⟨hne, hcap⟩
    simp only [Set.mem_preimage, C_d, Set.mem_setOf_eq]
    have hy_pos : 0 < ‖gsProj u x‖ := norm_pos_iff.mpr hne
    have hstep_ip : ‖⟪gsStep u x, v⟫_ℂ‖ ^ 2 = ‖⟪π x, π v⟫_ℂ‖ ^ 2 / ‖π x‖ ^ 2 := by
      simp only [gsStep]
      rw [← algebraMap_smul ℂ, inner_smul_left, hgsProj_inner x, RCLike.algebraMap_eq_ofReal,
        norm_mul, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hy_pos.le),
        mul_pow, inv_pow, hgsProj_norm_sq x, div_eq_inv_mul]
    rw [hstep_ip] at hcap
    have hπx_pos : 0 < ‖π x‖ ^ 2 := by rw [← hgsProj_norm_sq x]; positivity
    exact (le_div_iff₀ hπx_pos).mp hcap
  have hpre_eq : μ.real (π ⁻¹' C_d) = (stdGaussian E_d).real C_d := by
    have h1 := map_measureReal_apply hπ_cont.measurable hC_d_meas (μ := μ)
    rw [hπ_map] at h1
    exact h1.symm
  calc μ.real {x | gsProj u x ≠ 0 ∧ 1 - ε ≤ ‖⟪gsStep u x, v⟫_ℂ‖ ^ 2}
      ≤ μ.real (π ⁻¹' C_d) := measureReal_mono hsub
    _ = (stdGaussian E_d).real C_d := hpre_eq
    _ ≤ ε ^ d := gaussian_cap_le d hε0 hε1 (π v) hp_norm

/-- Product measure of `r` independent `stdGaussian (EuclideanSpace ℂ (Fin N))` columns. -/
noncomputable def ginibreMeasure (N r : ℕ) : Measure (Fin r → EuclideanSpace ℂ (Fin N)) :=
  Measure.pi (fun _ : Fin r => stdGaussian (EuclideanSpace ℂ (Fin N)))

instance (N r : ℕ) : IsProbabilityMeasure (ginibreMeasure N r) := by
  unfold ginibreMeasure
  infer_instance

/-- Splitting `ginibreMeasure N (r + 1)` into `ginibreMeasure N r` and the last column `stdGaussian`. -/
lemma ginibreMeasure_succ_map (N r : ℕ) :
    ((ginibreMeasure N r).prod (stdGaussian (EuclideanSpace ℂ (Fin N)))).map
      (fun p : (Fin r → EuclideanSpace ℂ (Fin N)) × EuclideanSpace ℂ (Fin N) =>
        Fin.snoc p.1 p.2) =
      ginibreMeasure N (r + 1) := by
  set E := EuclideanSpace ℂ (Fin N)
  have h1 := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (r + 1) => stdGaussian E) (Fin.last r)).symm.map_eq
  have hsw := (Measure.measurePreserving_swap
    (μ := ginibreMeasure N r) (ν := stdGaussian E)).map_eq
  have hcomp :
      (fun p : (Fin r → E) × E => Fin.snoc p.1 p.2) =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => E) (Fin.last r)).symm ∘
          Prod.swap := by
    funext ⟨g, x⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [MeasurableEquiv.piFinSuccAbove]
    · simp [MeasurableEquiv.piFinSuccAbove]
  rw [hcomp, ← Measure.map_map
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => E) (Fin.last r)).symm.measurable
    measurable_swap, hsw]
  exact h1

private lemma snoc_measurable (N r : ℕ) :
    Measurable (fun p : (Fin r → EuclideanSpace ℂ (Fin N)) × EuclideanSpace ℂ (Fin N) =>
      Fin.snoc (α := fun _ => EuclideanSpace ℂ (Fin N)) p.1 p.2) := by
  let E := EuclideanSpace ℂ (Fin N)
  rw [measurable_pi_iff]
  intro i
  by_cases hi : i = Fin.last r
  · subst hi
    have hEq : (fun p : (Fin r → E) × E => Fin.snoc (α := fun _ => E) p.1 p.2 (Fin.last r)) =
        Prod.snd := by funext p; exact Fin.snoc_last (α := fun _ => E) p.2 p.1
    rw [hEq]; exact measurable_snd
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    have hEq : (fun p : (Fin r → E) × E => Fin.snoc (α := fun _ => E) p.1 p.2 j.castSucc) =
        (fun f : Fin r → E => f j) ∘ Prod.fst := by
      funext p; exact Fin.snoc_castSucc (α := fun _ => E) p.2 p.1 j
    rw [hEq]; exact (measurable_pi_apply j).comp measurable_fst

/-- For `r ≤ N`, `GoodPrefix N r` has full `ginibreMeasure N r`-measure (complement has measure `0`). -/
theorem goodPrefix_compl_measure_zero (N : ℕ) : ∀ r : ℕ, r ≤ N →
    ginibreMeasure N r (GoodPrefix N r)ᶜ = 0
  | 0, _ => by simp [GoodPrefix]
  | r + 1, hr => by
    let E := EuclideanSpace ℂ (Fin N)
    rw [← ginibreMeasure_succ_map N r]
    have hsnoc_meas := snoc_measurable N r
    rw [Measure.map_apply hsnoc_meas (goodPrefix_measurableSet (N := N) (r + 1)).compl]
    let B : Set ((Fin r → E) × E) :=
      (fun p => Fin.snoc (α := fun _ => E) p.1 p.2) ⁻¹' (GoodPrefix N (r + 1))ᶜ
    have hB_meas : MeasurableSet B := hsnoc_meas (goodPrefix_measurableSet (r + 1)).compl
    rw [Measure.prod_apply hB_meas]
    have ih := goodPrefix_compl_measure_zero N r (Nat.le_of_succ_le hr)
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hB_meas) |>.mpr ?_
    filter_upwards [ae_iff.mpr ih] with g hg
    have hg_good : g ∈ GoodPrefix N r := by simpa using hg
    have hu : Orthonormal ℂ (gsPrefix g) := gsPrefix_orthonormal hg_good
    have hslice : Prod.mk g ⁻¹' B = {x : E | gsProj (gsPrefix g) x = 0} := by
      ext x
      change Fin.snoc (α := fun _ => E) g x ∉ GoodPrefix N (r + 1) ↔ gsProj (gsPrefix g) x = 0
      rw [mem_goodPrefix_succ]
      have hinit : (fun i : Fin r => Fin.snoc (α := fun _ => E) g x i.castSucc) = g := by
        funext i; exact Fin.snoc_castSucc (α := fun _ => E) x g i
      have hlast : Fin.snoc (α := fun _ => E) g x (Fin.last r) = x :=
        Fin.snoc_last (α := fun _ => E) x g
      rw [hinit, hlast]
      simp [hg_good]
    rw [hslice]
    exact stdGaussian_gsProj_eq_zero (Nat.lt_of_succ_le hr) hu

/-- **Sequential Gram-Schmidt product cap bound.**
For `r ≤ N`, `0 < ε < 1`, and fixed target vectors `v : Fin r → ℂ^N` with `‖v k‖ ≤ 1`,
the probability under `ginibreMeasure N r` that the first `r` Gram-Schmidt columns are well-defined
and each achieves squared overlap `≥ 1 - ε` with `v k` is at most `ε ^ (∑ k : Fin r, (N - 1 - k.1))`. -/
theorem gsPrefix_cap_le (N : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ (r : ℕ) (_hr : r ≤ N) (v : Fin r → EuclideanSpace ℂ (Fin N)) (_hv : ∀ k, ‖v k‖ ≤ 1),
      (ginibreMeasure N r).real
        {g | g ∈ GoodPrefix N r ∧ ∀ k : Fin r, 1 - ε ≤ ‖⟪gsPrefix g k, v k⟫_ℂ‖ ^ 2} ≤
        ε ^ (∑ k : Fin r, (N - 1 - k.1))
  | 0, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero]
    exact measureReal_le_one
  | r + 1, hr, v, hv => by
    let E := EuclideanSpace ℂ (Fin N)
    let H_next : Set (Fin (r + 1) → E) :=
      {g | g ∈ GoodPrefix N (r + 1) ∧ ∀ k : Fin (r + 1), 1 - ε ≤ ‖⟪gsPrefix g k, v k⟫_ℂ‖ ^ 2}
    let H_prev : Set (Fin r → E) :=
      {g | g ∈ GoodPrefix N r ∧ ∀ k : Fin r, 1 - ε ≤ ‖⟪gsPrefix g k, v k.castSucc⟫_ℂ‖ ^ 2}
    have hH_next_meas : MeasurableSet H_next := by
      have hrewrite : H_next =
          GoodPrefix N (r + 1) ∩ ⋂ k : Fin (r + 1), {g : Fin (r + 1) → E | 1 - ε ≤ ‖⟪gsPrefix g k, v k⟫_ℂ‖ ^ 2} := by
        ext g; simp [H_next]
      rw [hrewrite]
      refine (goodPrefix_measurableSet (r + 1)).inter (MeasurableSet.iInter fun k => ?_)
      have hm : Measurable (fun g : Fin (r + 1) → E => ‖⟪gsPrefix g k, v k⟫_ℂ‖ ^ 2) :=
        ((continuous_id.inner (𝕜 := ℂ) continuous_const).norm.pow 2).measurable.comp
          ((measurable_pi_apply k).comp (gsPrefix_measurable (r + 1)))
      exact measurableSet_le measurable_const hm
    have hH_prev_meas : MeasurableSet H_prev := by
      have hrewrite : H_prev =
          GoodPrefix N r ∩ ⋂ k : Fin r, {g : Fin r → E | 1 - ε ≤ ‖⟪gsPrefix g k, v k.castSucc⟫_ℂ‖ ^ 2} := by
        ext g; simp [H_prev]
      rw [hrewrite]
      refine (goodPrefix_measurableSet r).inter (MeasurableSet.iInter fun k => ?_)
      have hm : Measurable (fun g : Fin r → E => ‖⟪gsPrefix g k, v k.castSucc⟫_ℂ‖ ^ 2) :=
        ((continuous_id.inner (𝕜 := ℂ) continuous_const).norm.pow 2).measurable.comp
          ((measurable_pi_apply k).comp (gsPrefix_measurable r))
      exact measurableSet_le measurable_const hm
    have hsnoc_meas := snoc_measurable N r
    rw [← ginibreMeasure_succ_map N r,
      map_measureReal_apply hsnoc_meas hH_next_meas]
    let P : Set ((Fin r → E) × E) := (fun p => Fin.snoc (α := fun _ => E) p.1 p.2) ⁻¹' H_next
    have hP_meas : MeasurableSet P := hsnoc_meas hH_next_meas
    rw [← integral_indicator_one hP_meas]
    have hP_int : Integrable (P.indicator (1 : (Fin r → E) × E → ℝ))
        ((ginibreMeasure N r).prod (stdGaussian E)) :=
      (integrable_const (1 : ℝ)).indicator hP_meas
    rw [integral_prod _ hP_int]
    have hinner_le : ∀ g : Fin r → E,
        ∫ x : E, P.indicator (1 : (Fin r → E) × E → ℝ) (g, x) ∂(stdGaussian E) ≤
          H_prev.indicator (fun _ => ε ^ (N - 1 - r)) g := by
      intro g
      by_cases hg : g ∈ H_prev
      · rw [Set.indicator_of_mem hg]
        have hslice_sub :
            (fun x : E => P.indicator (1 : (Fin r → E) × E → ℝ) (g, x)) =
              ({x : E | gsProj (gsPrefix g) x ≠ 0 ∧
                1 - ε ≤ ‖⟪gsStep (gsPrefix g) x, v (Fin.last r)⟫_ℂ‖ ^ 2}).indicator
                (1 : E → ℝ) := by
          ext x
          have hiff : (g, x) ∈ P ↔
              gsProj (gsPrefix g) x ≠ 0 ∧
                1 - ε ≤ ‖⟪gsStep (gsPrefix g) x, v (Fin.last r)⟫_ℂ‖ ^ 2 := by
            change (Fin.snoc (α := fun _ => E) g x ∈ GoodPrefix N (r + 1) ∧
                ∀ k : Fin (r + 1), 1 - ε ≤ ‖⟪gsPrefix (Fin.snoc (α := fun _ => E) g x) k, v k⟫_ℂ‖ ^ 2) ↔ _
            rw [mem_goodPrefix_succ]
            have hinit : (fun i : Fin r => Fin.snoc (α := fun _ => E) g x i.castSucc) = g := by
              funext i; exact Fin.snoc_castSucc (α := fun _ => E) x g i
            have hlast_eq : Fin.snoc (α := fun _ => E) g x (Fin.last r) = x :=
              Fin.snoc_last (α := fun _ => E) x g
            rw [hinit, hlast_eq]
            constructor
            · intro ⟨⟨_, hne⟩, hall⟩
              refine ⟨hne, ?_⟩
              have hlast := hall (Fin.last r)
              rw [gsPrefix_last, hinit, hlast_eq] at hlast
              exact hlast
            · intro ⟨hne, hlast⟩
              refine ⟨⟨hg.1, hne⟩, fun k => ?_⟩
              by_cases hk : k = Fin.last r
              · subst hk; rw [gsPrefix_last, hinit, hlast_eq]; exact hlast
              · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
                rw [gsPrefix_castSucc, hinit]; exact hg.2 j
          simp [Set.indicator, hiff]
        rw [hslice_sub]
        have hslice_meas : MeasurableSet
            {x : E | gsProj (gsPrefix g) x ≠ 0 ∧
              1 - ε ≤ ‖⟪gsStep (gsPrefix g) x, v (Fin.last r)⟫_ℂ‖ ^ 2} := by
          have hproj_m : Measurable (fun x : E => gsProj (gsPrefix g) x) :=
            measurable_gsProj measurable_const measurable_id
          have hstep_m : Measurable (fun x : E => gsStep (gsPrefix g) x) :=
            measurable_gsStep measurable_const measurable_id
          have hm : Measurable (fun x : E => ‖⟪gsStep (gsPrefix g) x, v (Fin.last r)⟫_ℂ‖ ^ 2) :=
            (((continuous_id (X := E)).inner (𝕜 := ℂ) continuous_const).norm.pow 2).measurable.comp
              hstep_m
          exact (hproj_m (measurableSet_singleton 0).compl).inter (measurableSet_le measurable_const hm)
        rw [integral_indicator_one hslice_meas]
        exact gsStep_cap_le (Nat.lt_of_succ_le hr) (gsPrefix_orthonormal hg.1)
          hε0 hε1 (v (Fin.last r)) (hv (Fin.last r))
      · rw [Set.indicator_of_notMem hg]
        have hzero : ∀ x : E, P.indicator (1 : (Fin r → E) × E → ℝ) (g, x) = 0 := by
          intro x
          apply Set.indicator_of_notMem
          intro hmem
          apply hg
          change Fin.snoc (α := fun _ => E) g x ∈ GoodPrefix N (r + 1) ∧
              ∀ k : Fin (r + 1), 1 - ε ≤ ‖⟪gsPrefix (Fin.snoc (α := fun _ => E) g x) k, v k⟫_ℂ‖ ^ 2 at hmem
          rw [mem_goodPrefix_succ] at hmem
          have hinit : (fun i : Fin r => Fin.snoc (α := fun _ => E) g x i.castSucc) = g := by
            funext i; exact Fin.snoc_castSucc (α := fun _ => E) x g i
          rw [hinit] at hmem
          refine ⟨hmem.1.1, fun j => ?_⟩
          have hj := hmem.2 j.castSucc
          rw [gsPrefix_castSucc, hinit] at hj
          exact hj
        simp [hzero]
    have hint_lhs : Integrable (fun g : Fin r → E =>
        ∫ x : E, P.indicator (1 : (Fin r → E) × E → ℝ) (g, x) ∂(stdGaussian E))
        (ginibreMeasure N r) := hP_int.integral_prod_left
    have hint_rhs : Integrable (H_prev.indicator (fun _ : Fin r → E => ε ^ (N - 1 - r)))
        (ginibreMeasure N r) := (integrable_const _).indicator hH_prev_meas
    have hmono := integral_mono hint_lhs hint_rhs hinner_le
    rw [integral_indicator_const _ hH_prev_meas, smul_eq_mul] at hmono
    have ih := gsPrefix_cap_le N hε0 hε1 r (Nat.le_of_succ_le hr)
      (fun k => v k.castSucc) (fun k => hv k.castSucc)
    rw [Fin.sum_univ_castSucc, pow_add]
    have hlast_val : (Fin.last r).1 = r := rfl
    rw [hlast_val]
    exact hmono.trans (mul_le_mul_of_nonneg_right ih (by positivity))

end GramSchmidt

end Graded.Paper.OutputStateCount
