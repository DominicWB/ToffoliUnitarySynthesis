import GradedSynthesis.Closures.Concentration.BasisProjection
import GradedSynthesis.Closures.PaperForms.RandomSigns
import GradedSynthesis.Closures.Elementary.BalancingCommon
import Mathlib.Probability.Independence.Integration

/-!
# Lemmas A.2 and A.3 for arbitrary `2t`-wise independent signs

In Eq. (A4) the change of basis is `Q = S_{8t} H S_{8t-1} H ⋯ H S_0`, where the diagonal matrices
of signs `S_i` are independent and the signs of each of them are `2t`-wise independent. Lemma A.1
constructs such signs from polynomials over a finite field. Here the signs are arbitrary random
variables on an arbitrary probability space with these two properties.

* `SignLayers P k s`: the layers `s i` are independent, and in each layer the signs at any
  collection of at most `k` distinct positions are independent and uniform.
* `changeOfBasis q t s ω`: the matrix `Q` of Eq. (A4) for the outcome `ω`.
* `signMoment_congr`: `E Q^{⊗2t}` is the same for all such signs. Indeed every entry of `Q^{⊗2t}`
  is a sum of products over the layers, in which each layer contributes a product of `2t` of its
  signs (`exists_expansion`), and the expectation of such a product is determined by the
  `2t`-wise independence (`integral_signProd`).
* `moments_of_change_of_basis`: **Lemma A.2**, with `moments_of_change_of_basis_paper` for the
  dimensions of Lemma 5.2.
* `projected_norms`: **Lemma A.3**. Both of its parts use Markov's inequality for a polynomial of
  degree `2t` in the entries of `Q`, whose expectation is therefore the same as for the signs of
  Lemma A.1.
* `signLayers_seed`: the signs constructed in Lemma A.1 have the two properties, so
  `basis_projections_of_general` recovers `BasisProjection.basis_projections`.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Graded.Paper.GeneralSigns

open Walsh BasisProjection

/-! ### The random signs and the change of basis -/

/-- **The hypothesis on the signs in Eq. (A4).** The random signs `s i ω ξ`, for a layer `i`, an
outcome `ω` and a position `ξ` (`true` stands for the sign `-1`), satisfy: the layers are
independent; and in each layer the signs are `k`-wise independent, i.e. at any collection `X` of
at most `k` distinct positions each pattern `p` of signs has probability `(1/2)^{|X|}`. -/
structure SignLayers {Ω ι α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (k : ℕ)
    (s : ι → Ω → α → Bool) : Prop where
  /-- Each layer is a random variable. -/
  measurable : ∀ i, Measurable (s i)
  /-- The layers are independent. -/
  indep : iIndepFun s P
  /-- In each layer the signs at any `r ≤ k` distinct positions are independent and uniform. -/
  uniform : ∀ (i : ι) (X : Finset α), X.card ≤ k → ∀ p : α → Bool,
    P.real {ω | ∀ ξ ∈ X, s i ω ξ = p ξ} = (1 / 2) ^ X.card

/-- **The change of basis of Eq. (A4)**, `Q = S_{8t} H S_{8t-1} H ⋯ H S_0` on `q` qubits, where `H`
is the Walsh–Hadamard transform and `S_i` is the diagonal matrix of the signs `s i ω`. -/
noncomputable def changeOfBasis {Ω : Type*} (q t : ℕ)
    (s : Fin (8 * t + 1) → Ω → Bits (Fin q) → Bool) (ω : Ω) : Op (Fin q) :=
  alternatingWHT q (8 * t) fun i => s i ω

/-- The moment `E Q^{⊗2t}`, entry by entry. -/
noncomputable def signMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (q t : ℕ)
    (s : Fin (8 * t + 1) → Ω → Bits (Fin q) → Bool) :
    Matrix (Fin (2 * t) → Bits (Fin q)) (Fin (2 * t) → Bits (Fin q)) ℂ :=
  Matrix.of fun x y => ∫ ω, tensPow (2 * t) (changeOfBasis q t s ω) x y ∂P

/-! ### The alternating product is real and orthogonal -/

lemma signDiag_mem_unitary {q : ℕ} (σ : Bits (Fin q) → Bool) :
    (Matrix.diagonal fun x => if σ x then (-1 : ℂ) else 1) ∈
      Matrix.unitaryGroup (Bits (Fin q)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  funext x
  by_cases h : σ x <;> simp [h]

lemma alternatingWHT_mem_unitary (q : ℕ) : ∀ (N : ℕ) (s : Fin (N + 1) → Bits (Fin q) → Bool),
    alternatingWHT q N s ∈ Matrix.unitaryGroup (Bits (Fin q)) ℂ
  | 0, s => signDiag_mem_unitary (s 0)
  | N + 1, _ => Submonoid.mul_mem _ (Submonoid.mul_mem _ (signDiag_mem_unitary _)
      (walshH_mem_unitary q)) (alternatingWHT_mem_unitary q N _)

lemma alternatingWHT_real (q : ℕ) : ∀ (N : ℕ) (s : Fin (N + 1) → Bits (Fin q) → Bool)
    (x y : Bits (Fin q)), (alternatingWHT q N s x y).im = 0
  | 0, s, x, y => by
    rw [alternatingWHT, Matrix.diagonal_apply]
    split_ifs <;> simp
  | N + 1, s, x, y => by
    have hH : ∀ a b, (walshH q a b).im = 0 := fun a b => by
      obtain ⟨A, hA⟩ := walshW_isInt q
      rw [walshH, hA, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Complex.ofReal_intCast,
        ← Complex.ofReal_mul, Complex.ofReal_im]
    rw [alternatingWHT, Matrix.mul_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [Matrix.diagonal_mul, Complex.mul_im, alternatingWHT_real q N, mul_zero, zero_add,
      Complex.mul_im, hH, mul_zero, zero_add]
    split_ifs <;> simp

/-! ### Expansion in products of signs -/

/-- The product of the signs of one layer at the positions `a 0, …, a (m-1)`. -/
def signProd {α : Type*} {m : ℕ} (a : Fin m → α) (σ : α → Bool) : ℂ :=
  ∏ l, if σ (a l) then -1 else 1

lemma tensPow_signDiag {q m : ℕ} (σ : Bits (Fin q) → Bool) :
    tensPow m (Matrix.diagonal fun x => if σ x then (-1 : ℂ) else 1) =
      Matrix.diagonal fun a => signProd a σ := by
  ext a b
  by_cases h : a = b
  · subst h
    simp [tensPow, signProd]
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (Matrix.diagonal_apply_ne _ hl)

/-- **Expansion of the tensor power.** Every entry of `(S_N H ⋯ H S_0)^{⊗m}` is a sum, with
coefficients independent of the signs, of products over the layers in which each layer contributes
a product of `m` of its signs. -/
theorem exists_expansion (q m : ℕ) : ∀ N : ℕ, ∃ (J : Type) (_ : Fintype J)
    (c : (Fin m → Bits (Fin q)) → (Fin m → Bits (Fin q)) → J → ℂ)
    (a : (Fin m → Bits (Fin q)) → (Fin m → Bits (Fin q)) → J → Fin (N + 1) →
      Fin m → Bits (Fin q)),
    ∀ (s : Fin (N + 1) → Bits (Fin q) → Bool) (x y : Fin m → Bits (Fin q)),
      tensPow m (alternatingWHT q N s) x y = ∑ j, c x y j * ∏ i, signProd (a x y j i) (s i)
  | 0 => by
    refine ⟨Unit, inferInstance, fun x y _ => if x = y then 1 else 0, fun x _ _ _ => x,
      fun s x y => ?_⟩
    rw [alternatingWHT, tensPow_signDiag, Matrix.diagonal_apply]
    by_cases hxy : x = y <;> simp [hxy]
  | N + 1 => by
    obtain ⟨J, hJ, c, a, h⟩ := exists_expansion q m N
    refine ⟨(Fin m → Bits (Fin q)) × J, inferInstance,
      fun x y uj => tensPow m (walshH q) x uj.1 * c uj.1 y uj.2,
      fun x y uj => Fin.snoc (a uj.1 y uj.2) x, fun s x y => ?_⟩
    rw [alternatingWHT, tensPow_mul, tensPow_mul, tensPow_signDiag, Matrix.mul_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.diagonal_mul, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∏ i, signProd ((Fin.snoc (a u y j) x : Fin (N + 2) → Fin m → Bits (Fin q)) i) (s i) =
        (∏ i, signProd (a u y j i) (Fin.init s i)) * signProd x (s (Fin.last (N + 1))) := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
    rw [e]
    ring

/-! ### Expectations under independent layers of `k`-wise independent signs -/

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The expectation of a product of `m ≤ k` signs of one layer** is the average of the product
over all patterns of signs at the distinct positions which occur. -/
theorem integral_signProd {ι α : Type*} [DecidableEq α] {k : ℕ} {s : ι → Ω → α → Bool}
    (hs : SignLayers P k s) (i : ι) {m : ℕ} (hm : m ≤ k) (a : Fin m → α) :
    ∫ ω, signProd a (s i ω) ∂P =
      ∑ p : ↥(Finset.univ.image a) → Bool,
        (((1 / 2) ^ (Finset.univ.image a).card : ℝ) : ℂ) *
          ∏ l, if p ⟨a l, Finset.mem_image_of_mem a (Finset.mem_univ l)⟩ then -1 else 1 := by
  set X : Finset α := Finset.univ.image a with hX
  have hXk : X.card ≤ k := (Finset.card_image_le.trans (by simp)).trans hm
  let r : Ω → X → Bool := fun ω ξ => s i ω ξ
  have hr : Measurable r := measurable_pi_lambda _ fun ξ =>
    (measurable_pi_apply (ξ : α)).comp (hs.measurable i)
  let g : (X → Bool) → ℂ := fun p =>
    ∏ l, if p ⟨a l, Finset.mem_image_of_mem a (Finset.mem_univ l)⟩ then -1 else 1
  have h1 : ∫ ω, signProd a (s i ω) ∂P = ∫ p, g p ∂(P.map r) :=
    (integral_map (f := g) hr.aemeasurable (Measurable.of_discrete).aestronglyMeasurable).symm
  haveI : IsProbabilityMeasure (P.map r) := Measure.isProbabilityMeasure_map hr.aemeasurable
  rw [h1, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h2 : r ⁻¹' {p} = {ω | ∀ ξ ∈ X, s i ω ξ = if h : ξ ∈ X then p ⟨ξ, h⟩ else false} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, funext_iff,
      Subtype.forall, r]
    exact forall₂_congr fun ξ hξ => by rw [dif_pos hξ]
  rw [map_measureReal_apply hr (measurableSet_singleton p), h2, hs.uniform i X hXk,
    Complex.real_smul]

/-- Every function of the signs of finitely many layers is integrable. -/
lemma integrable_signs {ι α E : Type*} [Finite ι] [Finite α] [NormedAddCommGroup E] {k : ℕ}
    {s : ι → Ω → α → Bool} (hs : SignLayers P k s) (g : (ι → α → Bool) → E) :
    Integrable (fun ω => g fun i => s i ω) P := by
  have hr : Measurable fun ω i => s i ω := measurable_pi_lambda _ hs.measurable
  haveI := Measure.isProbabilityMeasure_map (μ := P) hr.aemeasurable
  exact (Integrable.of_finite (μ := P.map fun ω i => s i ω) (f := g)).comp_measurable hr

/-- **The moments of order `2t` do not depend on the choice of the signs.** Any two families of
independent layers of `2t`-wise independent signs, on any two probability spaces, give the same
matrix `E Q^{⊗2t}`. -/
theorem signMoment_congr {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {q t : ℕ} {s : Fin (8 * t + 1) → Ω → Bits (Fin q) → Bool}
    {s' : Fin (8 * t + 1) → Ω' → Bits (Fin q) → Bool} (hs : SignLayers P (2 * t) s)
    (hs' : SignLayers P' (2 * t) s') : signMoment P q t s = signMoment P' q t s' := by
  obtain ⟨J, hJ, c, a, h⟩ := exists_expansion q (2 * t) (8 * t)
  ext x y
  simp only [signMoment, Matrix.of_apply, changeOfBasis, h]
  rw [integral_finsetSum _ fun j _ => integrable_signs hs fun σ =>
      c x y j * ∏ i, signProd (a x y j i) (σ i),
    integral_finsetSum _ fun j _ => integrable_signs hs' fun σ =>
      c x y j * ∏ i, signProd (a x y j i) (σ i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_const_mul,
    hs.indep.integral_fun_prod_comp (f := fun i => signProd (a x y j i))
      (fun i => (hs.measurable i).aemeasurable)
      fun i => (Measurable.of_discrete).aestronglyMeasurable,
    hs'.indep.integral_fun_prod_comp (f := fun i => signProd (a x y j i))
      (fun i => (hs'.measurable i).aemeasurable)
      fun i => (Measurable.of_discrete).aestronglyMeasurable]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by
    rw [integral_signProd hs i le_rfl, integral_signProd hs' i le_rfl]

/-- The expectation of a bilinear form in `Q^{⊗2t}`. -/
lemma integral_bilin {q t : ℕ} {s : Fin (8 * t + 1) → Ω → Bits (Fin q) → Bool}
    (hs : SignLayers P (2 * t) s) (w v : (Fin (2 * t) → Bits (Fin q)) → ℂ) :
    ∫ ω, w ⬝ᵥ (tensPow (2 * t) (changeOfBasis q t s ω) *ᵥ v) ∂P =
      w ⬝ᵥ (signMoment P q t s *ᵥ v) := by
  have hi : ∀ g : (Fin (8 * t + 1) → Bits (Fin q) → Bool) → ℂ,
      Integrable (fun ω => g fun i => s i ω) P := fun g => integrable_signs hs g
  simp only [dotProduct, Matrix.mulVec, signMoment, Matrix.of_apply, changeOfBasis]
  rw [integral_finsetSum _ fun x _ => hi fun σ =>
    w x * ∑ y, tensPow (2 * t) (alternatingWHT q (8 * t) σ) x y * v y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun y _ => hi fun σ =>
    tensPow (2 * t) (alternatingWHT q (8 * t) σ) x y * v y]
  congr 1
  exact Finset.sum_congr rfl fun y _ => integral_mul_const _ _

end Expectation

/-! ### The signs constructed in Lemma A.1 -/

section Seed

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]

/-- A finite probability law as a measure. -/
noncomputable def lawMeasure (μ : FinLaw Ω) : Measure Ω :=
  ∑ ω, ENNReal.ofReal (μ.w ω) • Measure.dirac ω

variable [DiscreteMeasurableSpace Ω]

lemma lawMeasure_apply (μ : FinLaw Ω) (A : Set Ω) :
    lawMeasure μ A = ENNReal.ofReal (μ.P A) := by
  classical
  rw [lawMeasure, Measure.finsetSum_apply, FinLaw.P_eq_sum, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSet.of_discrete), smul_eq_mul]
    by_cases h : ω ∈ A <;> simp [h]
  · intro ω _
    split_ifs
    exacts [μ.nonneg ω, le_rfl]

lemma lawMeasure_real (μ : FinLaw Ω) (A : Set Ω) : (lawMeasure μ).real A = μ.P A := by
  rw [Measure.real, lawMeasure_apply, ENNReal.toReal_ofReal (μ.P_nonneg A)]

instance (μ : FinLaw Ω) : IsProbabilityMeasure (lawMeasure μ) := by
  classical
  have huniv : μ.P Set.univ = 1 := by
    rw [FinLaw.P_eq_sum]
    simpa using μ.sum_one
  exact ⟨by rw [lawMeasure_apply, huniv, ENNReal.ofReal_one]⟩

lemma integral_lawMeasure (μ : FinLaw Ω) (f : Ω → ℂ) : ∫ ω, f ω ∂lawMeasure μ = μ.EC f := by
  classical
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [lawMeasure_real, Complex.real_smul, FinLaw.P_eq_sum]
  simp

/-- Independence under a finite law is independence under its measure. -/
lemma iIndepFun_lawMeasure {κ : Type*} [Fintype κ] {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {μ : FinLaw Ω} {ξ : ∀ k, Ω → β k} (h : μ.Indep ξ) : iIndepFun ξ (lawMeasure μ) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  have h1 := h fun k x => if k ∈ S then (if x ∈ sets k then 1 else 0) else 1
  have hE : ∀ k, μ.E (fun ω => if k ∈ S then (if ξ k ω ∈ sets k then (1 : ℝ) else 0) else 1) =
      if k ∈ S then μ.P (ξ k ⁻¹' sets k) else 1 := by
    intro k
    by_cases hk : k ∈ S
    · simp only [hk, if_true]
      rw [FinLaw.P_eq_E]
      rfl
    · simp only [hk, if_false]
      exact μ.E_const 1
  have hL : μ.E (fun ω => ∏ k, if k ∈ S then (if ξ k ω ∈ sets k then (1 : ℝ) else 0) else 1) =
      μ.P (⋂ k ∈ S, ξ k ⁻¹' sets k) := by
    rw [FinLaw.P_eq_E]
    refine congrArg μ.E (funext fun ω => ?_)
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_boole]
    simp
  rw [hL] at h1
  simp_rw [hE] at h1
  rw [Finset.prod_ite_mem, Finset.univ_inter] at h1
  rw [lawMeasure_apply, h1, ENNReal.ofReal_prod_of_nonneg fun k _ => μ.P_nonneg _]
  exact Finset.prod_congr rfl fun k _ => (lawMeasure_apply μ _).symm

/-- The signs constructed in Lemma A.1 from `(8t + 1) 2t q` uniform random bits. -/
noncomputable def seedSigns {q : ℕ} (hq : q ≠ 0) (t : ℕ) (i : Fin (8 * t + 1))
    (ω : Bits (Fin (seedLen (8 * t) (2 * t) q))) : Bits (Fin q) → Bool :=
  RandomSigns.seedSign (gfPhi q hq) (gfBit q hq) (8 * t) (2 * t) ω i

/-- **The signs constructed in Lemma A.1 satisfy the hypothesis on the signs in Eq. (A4).** -/
theorem signLayers_seed {q t : ℕ} (hq : q ≠ 0) (ht : 0 < t) :
    SignLayers (lawMeasure (bitsLaw (seedLen (8 * t) (2 * t) q))) (2 * t) (seedSigns hq t) where
  measurable _ := Measurable.of_discrete
  indep := iIndepFun_lawMeasure (RandomSigns.seed_indep _ _ _ _)
  uniform i X hX p := by
    rw [lawMeasure_real]
    exact RandomSigns.seed_pattern _ _ (gfBit_basis_zero hq) _ (by omega) i X hX p

/-- For these signs `Q` is the matrix `walshWord`. -/
lemma changeOfBasis_seed {q : ℕ} (hq : q ≠ 0) (t : ℕ)
    (ω : Bits (Fin (seedLen (8 * t) (2 * t) q))) :
    changeOfBasis q t (seedSigns hq t) ω = walshWord q hq t ω :=
  (word_eq_alternatingWHT (gfPhi q hq) (gfBit q hq) (8 * t) _).symm

lemma signMoment_seed {q : ℕ} (hq : q ≠ 0) (t : ℕ) :
    signMoment (lawMeasure (bitsLaw (seedLen (8 * t) (2 * t) q))) q t (seedSigns hq t) =
      basisMoment hq t := by
  ext x y
  simp only [signMoment, Matrix.of_apply, changeOfBasis_seed, basisMoment, FinLaw.EM_apply]
  exact integral_lawMeasure _ _

end Seed

/-! ### Lemma A.2 -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `E Q^{⊗2t}` is the moment of the change of basis with the signs of Lemma A.1. -/
theorem signMoment_eq_basisMoment {q t : ℕ} (hq : q ≠ 0) (ht : 0 < t)
    {s : Fin (8 * t + 1) → Ω → Bits (Fin q) → Bool} (hs : SignLayers P (2 * t) s) :
    signMoment P q t s = basisMoment hq t :=
  (signMoment_congr hs (signLayers_seed hq ht)).trans (signMoment_seed hq t)

/-- **Lemma A.2 for arbitrary signs.** Let `Q` be the change of basis of Eq. (A4) on `q` qubits,
`z = 2^q`, with independent layers of `2t`-wise independent signs on any probability space, and let
`μ` be a Haar probability measure on the real orthogonal group of dimension `z`. If `t > 0` and
`(4t²)^8 ≤ z`, then `‖E Q^{⊗2t} - E O^{⊗2t}‖ ≤ z^{-3t}` in operator norm. -/
theorem moments_of_change_of_basis {q t : ℕ} (hq : q ≠ 0) (ht : 0 < t)
    (hz : (4 * (t : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q)
    {s : Fin (8 * t + 1) → Ω → Bits (Fin q) → Bool} (hs : SignLayers P (2 * t) s)
    (μ : Measure (OGrp (Bits (Fin q)))) (hμ : IsOHaar μ) :
    ‖signMoment P q t s - oMom μ (2 * t)‖ ≤ (((2 : ℝ) ^ q) ^ t)⁻¹ ^ 3 := by
  rw [signMoment_eq_basisMoment hq ht hs]
  exact walsh_haar_A2_norm hq ht hz μ hμ

/-- **Lemma A.2 for the dimensions of Lemma 5.2**: `d = 2^l ≥ 2^4095`, `z = 2^q ≥ √d` and
`t = 2 n_d = 2 (l + 1)`, for arbitrary independent layers of `2t`-wise independent signs. -/
theorem moments_of_change_of_basis_paper {l q : ℕ} (hl : 4095 ≤ l) (hlo : l ≤ 2 * q)
    {s : Fin (8 * (2 * (l + 1)) + 1) → Ω → Bits (Fin q) → Bool}
    (hs : SignLayers P (2 * (2 * (l + 1))) s)
    (μ : Measure (OGrp (Bits (Fin q)))) (hμ : IsOHaar μ) :
    ‖signMoment P q (2 * (l + 1)) s - oMom μ (2 * (2 * (l + 1)))‖ ≤
      (((2 : ℝ) ^ q) ^ (2 * (l + 1)))⁻¹ ^ 3 :=
  moments_of_change_of_basis (t := 2 * (l + 1)) (by omega) (by omega)
    (Round.walsh_numeric_dim hl hlo) hs μ hμ

/-- **Transfer of an expectation.** If a real function `F` of an orthogonal matrix is a bilinear
form in its `2t`-th tensor power, then `E F(Q)` is the same as for the signs of Lemma A.1. -/
theorem integral_eq_seed {q t : ℕ} (hq : q ≠ 0) (ht : 0 < t)
    {s : Fin (8 * t + 1) → Ω → Bits (Fin q) → Bool} (hs : SignLayers P (2 * t) s)
    (F : Op (Fin q) → ℝ) (w v : (Fin (2 * t) → Bits (Fin q)) → ℂ)
    (hF : ∀ V ∈ Matrix.unitaryGroup (Bits (Fin q)) ℂ, (∀ a b, (V a b).im = 0) →
      ((F V : ℝ) : ℂ) = w ⬝ᵥ (tensPow (2 * t) V *ᵥ v)) :
    ∫ ω, F (changeOfBasis q t s ω) ∂P =
      (bitsLaw (seedLen (8 * t) (2 * t) q)).E fun ω => F (walshWord q hq t ω) := by
  apply Complex.ofReal_injective
  have h1 : ∀ ω, ((F (changeOfBasis q t s ω) : ℝ) : ℂ) =
      w ⬝ᵥ (tensPow (2 * t) (changeOfBasis q t s ω) *ᵥ v) := fun ω =>
    hF _ (alternatingWHT_mem_unitary q _ _) (alternatingWHT_real q _ _)
  have h2 : ∀ ω, ((F (walshWord q hq t ω) : ℝ) : ℂ) =
      w ⬝ᵥ (tensPow (2 * t) (walshWord q hq t ω) *ᵥ v) := fun ω =>
    hF _ (walshWord_mem_unitary hq t ω) (walshWord_real hq t ω)
  have h3 : (((bitsLaw (seedLen (8 * t) (2 * t) q)).E fun ω => F (walshWord q hq t ω) : ℝ) : ℂ) =
      (bitsLaw (seedLen (8 * t) (2 * t) q)).EC fun ω => ((F (walshWord q hq t ω) : ℝ) : ℂ) := by
    simp only [FinLaw.E, FinLaw.EC]
    push_cast
    rfl
  rw [← integral_complex_ofReal, h3]
  simp_rw [h1, h2]
  rw [integral_bilin hs, signMoment_eq_basisMoment hq ht hs, EC_dot_mulVec]
  rfl

end Moments

/-! ### Lemma A.3 -/

section Projections

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The change of basis of Eq. (A4) as a real matrix.** All entries of `changeOfBasis q t s ω`
are real (`toC_changeOfBasisReal`). -/
noncomputable def changeOfBasisReal (q t : ℕ) (s : Fin (8 * t + 1) → Ω → Bits (Fin q) → Bool)
    (ω : Ω) : Matrix (Bits (Fin q)) (Bits (Fin q)) ℝ :=
  (changeOfBasis q t s ω).map Complex.re

omit [MeasurableSpace Ω] in
lemma toC_changeOfBasisReal (q t : ℕ) (s : Fin (8 * t + 1) → Ω → Bits (Fin q) → Bool) (ω : Ω) :
    toC (changeOfBasisReal q t s ω) = changeOfBasis q t s ω := by
  ext x y
  apply Complex.ext
  · simp [toC, changeOfBasisReal]
  · simp [toC, changeOfBasisReal, changeOfBasis, alternatingWHT_real]

/-- Markov's inequality for a function of the signs. -/
lemma markov_signs {ι α : Type*} [Finite ι] [Finite α] {k : ℕ} {s : ι → Ω → α → Bool}
    (hs : SignLayers P k s) (g : (ι → α → Bool) → ℝ) (hg : ∀ σ, 0 ≤ g σ) {A : Set Ω} {τ e : ℝ}
    (hτ : 0 < τ) (hA : ∀ ω ∈ A, τ ≤ g fun i => s i ω) (he : ∫ ω, g (fun i => s i ω) ∂P ≤ e * τ) :
    P.real A ≤ e := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => g fun i => s i ω)
    (Filter.Eventually.of_forall fun ω => hg _) (integrable_signs hs g) τ
  have h2 : P.real A ≤ P.real {ω | τ ≤ g fun i => s i ω} := measureReal_mono hA
  nlinarith

/-- **One vector test** for arbitrary signs, `t = 2n`: the failure probability is at most
`2 (12/n²)^n` when `n⁵ ≤ |S|`. -/
theorem vector_test {q : ℕ} (hq : q ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hz : (4 * ((2 * n : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q)
    {s : Fin (8 * (2 * n) + 1) → Ω → Bits (Fin q) → Bool} (hs : SignLayers P (2 * (2 * n)) s)
    (S : Finset (Bits (Fin q))) (hS : (n : ℝ) ^ 5 ≤ S.card) {x : Bits (Fin q) → ℂ}
    (hx : ∑ j, ‖x j‖ ^ 2 = 1) :
    P.real {ω | (1 + 1 / (n : ℝ)) * (S.card / 2 ^ q) <
        Sec3.vstat S x (changeOfBasis q (2 * n) s ω)} ≤ 2 * (12 / (n : ℝ) ^ 2) ^ n := by
  have hn0 : 0 < n := by omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hZ' : (Fintype.card (Bits (Fin q)) : ℝ) = (2 : ℝ) ^ q := by simp
  have h4n : 4 * n ≤ S.card := by
    have : (4 * n : ℝ) ≤ S.card := by
      refine le_trans ?_ hS
      have h16 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hnr 4
      nlinarith [show (0 : ℝ) ≤ n by positivity]
    exact_mod_cast this
  have hE := walsh_vstat_moment hq hn0 hz S h4n hx
  rw [← integral_eq_seed hq (by omega) hs
    (fun V => (Sec3.vstat S x V - S.card / Fintype.card (Bits (Fin q))) ^ (2 * n))
    (testW (2 * n) (wS S)) (testV (2 * n) (xX x)) (fun V hV hre => by
      rw [Complex.ofReal_pow]
      exact vstat_pow_eq S hx hV hre), hZ'] at hE
  set Z : ℝ := (2 : ℝ) ^ q with hZdef
  have hZ1 : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hZ0 : 0 < Z := by positivity
  set b : ℝ := (S.card : ℝ) with hb
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hS
  set c : ℝ := 1 / (n : ℝ) * (b / Z) with hc
  have hc0 : 0 < c := by positivity
  -- the two terms against `c^{2n} (12/n²)^n`
  have hcn : c ^ (2 * n) * (12 / (n : ℝ) ^ 2) ^ n = (12 * b ^ 2 / ((n : ℝ) ^ 4 * Z ^ 2)) ^ n := by
    rw [pow_mul, ← mul_pow, hc]; congr 1; field_simp
  have hA1 : (12 * n * b / Z ^ 2) ^ n ≤ c ^ (2 * n) * (12 / (n : ℝ) ^ 2) ^ n := by
    rw [hcn]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (n : ℝ) ^ 5 * b ≤ b * b := mul_le_mul_of_nonneg_right hS hb0.le
    nlinarith [show (0 : ℝ) < Z ^ 2 by positivity, show (0 : ℝ) ≤ n by positivity]
  have hA2 : Real.sqrt (Z ^ (2 * n)) * (Z ^ (2 * n))⁻¹ ^ 3 ≤
      c ^ (2 * n) * (12 / (n : ℝ) ^ 2) ^ n := by
    have e : Real.sqrt (Z ^ (2 * n)) * (Z ^ (2 * n))⁻¹ ^ 3 = ((Z ^ 5)⁻¹) ^ n := by
      rw [pow_mul, show (Z ^ 2) ^ n = (Z ^ n) ^ 2 by ring, Real.sqrt_sq (by positivity),
        inv_pow, inv_pow, show (Z ^ 5) ^ n = (Z ^ n) ^ 5 by ring]
      have hw : 0 < Z ^ n := by positivity
      generalize Z ^ n = w at hw ⊢
      field_simp
    rw [e, hcn]
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (n : ℝ) ^ 4 ≤ b ^ 2 := by
      have : (n : ℝ) ^ 2 ≤ b := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hS
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity]
    have h2 : Z ^ 2 ≤ Z ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
    calc 1 * ((n : ℝ) ^ 4 * Z ^ 2) ≤ b ^ 2 * Z ^ 2 := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ b ^ 2 * Z ^ 5 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 12 * b ^ 2 * Z ^ 5 := by nlinarith [show (0 : ℝ) ≤ b ^ 2 * Z ^ 5 by positivity]
  refine markov_signs hs
    (fun σ => (Sec3.vstat S x (alternatingWHT q (8 * (2 * n)) σ) - b / Z) ^ (2 * n))
    (fun σ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    (show 0 < c ^ (2 * n) by positivity) (fun ω hω => ?_) (hE.trans ?_)
  · apply pow_le_pow_left₀ hc0.le
    have h1 : (1 + 1 / (n : ℝ)) * (b / Z) = b / Z + c := by rw [hc]; ring
    have h2 : (1 + 1 / (n : ℝ)) * (b / Z) < Sec3.vstat S x (alternatingWHT q (8 * (2 * n))
      fun i => s i ω) := hω
    linarith
  · linarith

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
  have h5 : (1 / 8 : ℝ) ^ (l + 1) * (2 ^ l) ^ 2 * 4 ≤ 1 / 8 := by
    calc (1 / 8 : ℝ) ^ (l + 1) * (2 ^ l) ^ 2 * 4 ≤ (1 / 8) ^ (l + 1) * (2 ^ l) ^ 2 * 2 ^ l := by
          gcongr
      _ = (1 / 8) ^ (l + 1) * (2 ^ l) ^ 3 := by ring
      _ = 1 / 8 := h3
  calc 2 * r ^ (l + 1) * (16 * (2 ^ l) ^ 2) ≤ 2 * (1 / 8) ^ (l + 1) * (16 * (2 ^ l) ^ 2) := by
        gcongr
    _ = 8 * ((1 / 8 : ℝ) ^ (l + 1) * (2 ^ l) ^ 2 * 4) := by ring
    _ ≤ 1 := by linarith

/-- **Lemma A.3 for arbitrary signs** (concentration of the projected norms). Let
`d = 2^l ≥ 2^4095`, `n_d = l + 1`, `z = 2^{u+β}` and `D = 2^u` with `√d ≤ z ≤ d` and
`m = z/D = 2^β ≥ n_d^5`. Let `Q` be the change of basis of Eq. (A4) with `t = 2 n_d`, for
independent layers of `2t`-wise independent signs on any probability space. Let `Π` project onto a
fixed set `S` of `m` coordinates, and let `μ = m/z = 1/D`. For a fixed real unit vector `x`,
`Pr{‖Π Q x‖² > (1 + 1/n_d) μ} ≤ 1/(16 d²)`, and for a fixed real orthogonal projection `T` of rank
at most `2m`, `Pr{‖Π Q T‖ > 16 √μ} ≤ 1/(16 D²)`. -/
theorem projected_norms {l u β : ℕ} (hl : 4095 ≤ l) (hb : (l + 1) ^ 5 ≤ 2 ^ β)
    (hlo : l ≤ 2 * (u + β)) (hhi : u + β ≤ l)
    {s : Fin (8 * (2 * (l + 1)) + 1) → Ω → Bits (Fin (u + β)) → Bool}
    (hs : SignLayers P (2 * (2 * (l + 1))) s)
    (S : Finset (Bits (Fin (u + β)))) (hS : S.card = 2 ^ β) :
    (∀ x : Bits (Fin (u + β)) → ℝ, ∑ j, x j ^ 2 = 1 →
      P.real {ω | (1 + 1 / ((l : ℝ) + 1)) * (2 ^ β / 2 ^ (u + β)) <
          ∑ i, ((coordProj S * changeOfBasisReal (u + β) (2 * (l + 1)) s ω) *ᵥ x) i ^ 2} ≤
        1 / (16 * (2 ^ l) ^ 2)) ∧
    (∀ T : Matrix (Bits (Fin (u + β))) (Bits (Fin (u + β))) ℝ, Tᵀ = T → T * T = T →
      T.rank ≤ 2 * 2 ^ β →
      P.real {ω | 16 * Real.sqrt (2 ^ β / 2 ^ (u + β)) <
          ‖coordProj S * changeOfBasisReal (u + β) (2 * (l + 1)) s ω * T‖} ≤
        1 / (16 * (2 ^ u) ^ 2)) := by
  have hq : u + β ≠ 0 := by omega
  have hdim := Round.walsh_numeric_dim hl hlo
  change (4 * ((2 * (l + 1) : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ (u + β) at hdim
  have hSr : (S.card : ℝ) = 2 ^ β := by rw [hS]; push_cast; ring
  have hZ : (Fintype.card (Bits (Fin (u + β))) : ℝ) = 2 ^ (u + β) := by simp
  have hbr : ((l + 1 : ℕ) : ℝ) ^ 5 ≤ S.card := by rw [hS]; exact_mod_cast hb
  constructor
  · intro x hx
    have hx' : ∑ j, ‖((x j : ℝ) : ℂ)‖ ^ 2 = 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hx
    have h := vector_test hq (n := l + 1) (by omega) hdim hs S hbr hx'
    have e : ∀ ω, Sec3.vstat S (fun j => ((x j : ℝ) : ℂ))
        (changeOfBasis (u + β) (2 * (l + 1)) s ω) =
        ∑ i, ((coordProj S * changeOfBasisReal (u + β) (2 * (l + 1)) s ω) *ᵥ x) i ^ 2 := by
      intro ω
      rw [sum_coordProj_mulVec_sq, ← toC_changeOfBasisReal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [toC_mulVec]
      simp only [Complex.ofReal_re, Complex.ofReal_im]
      have h0 : (changeOfBasisReal (u + β) (2 * (l + 1)) s ω *ᵥ fun _ => (0 : ℝ)) i = 0 := by
        simp [Matrix.mulVec, dotProduct]
      rw [h0, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
    simp only [e, hSr, Nat.cast_add, Nat.cast_one] at h
    refine h.trans (tail_numeric hl (by positivity) ?_)
    have h1 : (4095 : ℝ) ≤ l := by exact_mod_cast hl
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · intro T hTs hT hr
    obtain ⟨μ, hμ⟩ := ohaar_exists (Bits (Fin (u + β)))
    have hTc : toC T * toC T = toC T := by rw [← toC_mul, hT]
    have hTh : (toC T)ᴴ = toC T := by
      ext i j
      simp only [toC, conjTranspose_apply, map_apply, Complex.ofRealHom_eq_coe, RCLike.star_def,
        Complex.conj_ofReal]
      rw [← Matrix.transpose_apply T, hTs]
    -- the comparison with a Haar orthogonal matrix changes the expectation by at most `z^{-2t}`
    have htr := walsh_trStat_transfer hq (Nat.succ_pos l) hdim S hTh μ hμ
    rw [← integral_eq_seed hq (by omega) hs (fun V => trStat S (toC T) (l + 1) V)
      (testWc (2 * (l + 1)) S) (testV (2 * (l + 1)) fun α β => toC T α β)
      (fun V _ hre => trStat_eq_bilin S hTh hre (Nat.succ_pos l))] at htr
    have hS4 : 2 * (l + 1) ≤ 4 * S.card := by
      have : l + 1 ≤ (l + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
      rw [hS]; omega
    have hhaar := haar_trace_moment μ hμ S (by rw [hS]; positivity) hTs hT (by rw [hS]; exact hr)
      (Nat.succ_pos l) hS4
    rw [hSr, hZ] at hhaar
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
    have herr : Real.sqrt ((S.card : ℝ) ^ t) * ((Z ^ t)⁻¹ ^ 3) *
        Real.sqrt ((fnorm (toC T) ^ 2) ^ t) ≤ (Z ^ t)⁻¹ ^ 2 := by
      have h1 : Real.sqrt ((S.card : ℝ) ^ t) ≤ Real.sqrt (Z ^ t) := by
        apply Real.sqrt_le_sqrt; rw [hSr]; gcongr
      have h2 : Real.sqrt ((fnorm (toC T) ^ 2) ^ t) ≤ Real.sqrt (Z ^ t) := by
        apply Real.sqrt_le_sqrt
        have := fnorm_toC_proj_sq_le hTs hT
        rw [hZ] at this
        gcongr
      have h3 : 0 < Z ^ t := by positivity
      calc _ ≤ Real.sqrt (Z ^ t) * (Z ^ t)⁻¹ ^ 3 * Real.sqrt (Z ^ t) := by gcongr
        _ = (Real.sqrt (Z ^ t) * Real.sqrt (Z ^ t)) * (Z ^ t)⁻¹ ^ 3 := by ring
        _ = (Z ^ t)⁻¹ ^ 2 := by rw [Real.mul_self_sqrt h3.le]; field_simp
    have hEf := htr.trans (add_le_add hhaar herr)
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
    refine markov_signs hs
      (fun σ => trStat S (toC T) (l + 1) (alternatingWHT (u + β) (8 * t) σ))
      (fun σ => sq_nonneg _) (show 0 < (256 * ν) ^ t by positivity) (fun ω hω => ?_)
      (hEf.trans ?_)
    · simp only [Set.mem_setOf_eq] at hω
      rw [← norm_toC, toC_mul, toC_mul, toC_coordProj, toC_changeOfBasisReal] at hω
      refine le_trans ?_ (norm_pow_le_trStat S hTc hTh _ (Nat.succ_pos l))
      calc (256 * ν) ^ t = (16 * Real.sqrt ν) ^ (4 * (l + 1)) := by
            have e : (16 * Real.sqrt ν) ^ 2 = 256 * ν := by
              rw [mul_pow, Real.sq_sqrt hν0.le]; norm_num
            rw [ht, show 4 * (l + 1) = 2 * (2 * (l + 1)) by ring, pow_mul _ 2 (2 * (l + 1)), e]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hω.le _
    calc m * (81 * ν) ^ t + (Z ^ t)⁻¹ ^ 2 ≤ m * (81 * ν) ^ t + m * (81 * ν) ^ t := by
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

end Projections

/-! ### The signs of Lemma A.1 as a special case -/

/-- The statement of `Walsh.walsh_haar_A2_norm`, for the signs constructed in Lemma A.1, is the
case `s = seedSigns` of `moments_of_change_of_basis`. -/
theorem walsh_haar_A2_norm_of_general {q t : ℕ} (hq : q ≠ 0) (ht : 0 < t)
    (hz : (4 * (t : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q) (μ : Measure (OGrp (Bits (Fin q))))
    (hμ : IsOHaar μ) :
    ‖basisMoment hq t - oMom μ (2 * t)‖ ≤ (((2 : ℝ) ^ q) ^ t)⁻¹ ^ 3 := by
  rw [← signMoment_seed hq t]
  exact moments_of_change_of_basis hq ht hz (signLayers_seed hq ht) μ hμ

/-- The statement of `BasisProjection.basis_projections`, for the signs constructed in Lemma A.1,
is the case `s = seedSigns` of `projected_norms`. -/
theorem basis_projections_of_general {l u β : ℕ} (hl : 4095 ≤ l) (hb : (l + 1) ^ 5 ≤ 2 ^ β)
    (hlo : l ≤ 2 * (u + β)) (hhi : u + β ≤ l) (hq : u + β ≠ 0)
    (S : Finset (Bits (Fin (u + β)))) (hS : S.card = 2 ^ β) :
    (∀ x : Bits (Fin (u + β)) → ℝ, ∑ j, x j ^ 2 = 1 →
      (bitsLaw (seedLen (8 * (2 * (l + 1))) (2 * (2 * (l + 1))) (u + β))).P
        {ω | (1 + 1 / ((l : ℝ) + 1)) * (2 ^ β / 2 ^ (u + β)) <
          ∑ i, ((coordProj S * basisMatrix (u + β) hq (l + 1) ω) *ᵥ x) i ^ 2} ≤
        1 / (16 * (2 ^ l) ^ 2)) ∧
    (∀ T : Matrix (Bits (Fin (u + β))) (Bits (Fin (u + β))) ℝ, Tᵀ = T → T * T = T →
      T.rank ≤ 2 * 2 ^ β →
      (bitsLaw (seedLen (8 * (2 * (l + 1))) (2 * (2 * (l + 1))) (u + β))).P
        {ω | 16 * Real.sqrt (2 ^ β / 2 ^ (u + β)) <
          ‖coordProj S * basisMatrix (u + β) hq (l + 1) ω * T‖} ≤
        1 / (16 * (2 ^ u) ^ 2)) := by
  have h := projected_norms hl hb hlo hhi (signLayers_seed hq (by omega)) S hS
  have e : ∀ ω, changeOfBasisReal (u + β) (2 * (l + 1)) (seedSigns hq (2 * (l + 1))) ω =
      basisMatrix (u + β) hq (l + 1) ω := fun ω => by
    rw [changeOfBasisReal, changeOfBasis_seed, basisMatrix]
  simpa only [lawMeasure_real, e] using h

end Graded.Paper.GeneralSigns
