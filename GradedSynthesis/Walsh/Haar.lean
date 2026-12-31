import GradedSynthesis.Walsh.Family
import GradedSynthesis.Haar.Base
import GradedSynthesis.Semantics.Channel

/-!
# The Haar orthogonal moment and (A6)

`OGrp z` is the real orthogonal group of the index type `z`, compact, with a left-invariant Haar
probability measure (`ohaar_exists`). `oMom μ m` is its tensor moment
`P = ∫ O^{⊗m} dμ(O)` (entrywise, as a complex matrix). Three properties of `P` suffice to compare it
with the average of the words (A4):

* `tensPow_mul_oMom`: every real orthogonal `V` fixes `P` from the left, `V^{⊗m} P = P`;
* `sum_Eset_sub_oMom_mulVec`: `v - Pv` sums to zero on the compatible strings of every pairing;
* `nsq_sub_oMom_mulVec`, `nsq_sub_oMom_mulVec_le`: `‖v - Pv‖² = ‖v‖² - ‖Pv‖² ≤ ‖v‖²`.

With the contraction off the pairing span (`EM_walshWord_split_le`, all span coefficients zero)
this gives **(A6)** for the actual Haar moment: `‖(M - P)v‖ ≤ z^{-3t}‖v‖` for every vector `v`
(`walsh_haar_A2`), hence `‖M - P‖ ≤ z^{-3t}` in operator norm (`walsh_haar_A2_norm`), where
`M = 𝔼 V^{⊗2t}` is the average of the words. No formula for `P` is used.
-/

open Matrix MeasureTheory

open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

/-! ### The real orthogonal group -/

section OGrp

/-- The real orthogonal group `O(z)` as a type. -/
abbrev OGrp (z : Type) [Fintype z] [DecidableEq z] : Type := ↥(Matrix.unitaryGroup z ℝ)

variable {z : Type} [Fintype z] [DecidableEq z]

/-- The Borel σ-algebra of the subspace topology. -/
noncomputable instance instMeasurableSpaceOGrp : MeasurableSpace (OGrp z) := borel _

instance instBorelSpaceOGrp : BorelSpace (OGrp z) := ⟨rfl⟩

/-- `O(z)` is compact: closed, with entries of absolute value at most one. -/
lemma isCompact_ogrp : IsCompact (Matrix.unitaryGroup z ℝ : Set (Matrix z z ℝ)) := by
  have hc : IsCompact (Set.pi Set.univ fun _ : z =>
      Set.pi Set.univ fun _ : z => Metric.closedBall (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hcl : IsClosed (Matrix.unitaryGroup z ℝ : Set (Matrix z z ℝ)) := by
    have e : (Matrix.unitaryGroup z ℝ : Set (Matrix z z ℝ)) =
        {U | Uᴴ * U = 1} ∩ {U | U * Uᴴ = 1} := by
      ext U
      simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hU
        exact ⟨(Matrix.mem_unitaryGroup_iff').1 hU, (Matrix.mem_unitaryGroup_iff).1 hU⟩
      · intro hU
        exact (Matrix.mem_unitaryGroup_iff).2 hU.2
    rw [e]
    exact (isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
      continuous_const).inter
      (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const)
  refine hc.of_isClosed_subset hcl ?_
  intro U hU
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  intro i j
  exact entry_norm_bound_of_unitary hU i j

instance instCompactSpaceOGrp : CompactSpace (OGrp z) :=
  isCompact_iff_compactSpace.mp isCompact_ogrp

/-- **A Haar probability measure on `O(z)`**: a left-invariant probability measure. -/
structure IsOHaar (μ : Measure (OGrp z)) : Prop where
  prob : IsProbabilityMeasure μ
  left : μ.IsMulLeftInvariant

/-- Existence of the Haar probability measure on the compact group `O(z)` (Mathlib's
`MeasureTheory.Measure.haarMeasure`, normalised on the whole group). -/
theorem ohaar_exists (z : Type) [Fintype z] [DecidableEq z] :
    ∃ μ : Measure (OGrp z), IsOHaar μ := by
  let μ : Measure (OGrp z) := Measure.haarMeasure ⊤
  have hprob : IsProbabilityMeasure μ := by
    constructor
    have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (OGrp z)))
    simpa using this
  exact ⟨μ, hprob, inferInstance⟩

/-- The complex matrix of a real orthogonal matrix. -/
def cplx (O : OGrp z) : Matrix z z ℂ := (O : Matrix z z ℝ).map (fun x : ℝ => (x : ℂ))

lemma cplx_mul (g O : OGrp z) : cplx (g * O) = cplx g * cplx O := by
  unfold cplx
  show ((g : Matrix z z ℝ) * (O : Matrix z z ℝ)).map _ = _
  exact Matrix.map_mul (f := Complex.ofRealHom)

lemma cplx_conjTranspose (g : OGrp z) : (cplx g)ᴴ = cplx g⁻¹ := by
  ext i j
  simp only [cplx, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal]
  show ((g : Matrix z z ℝ) j i : ℂ) = ((star (g : Matrix z z ℝ)) i j : ℂ)
  rw [Matrix.star_apply]
  simp

lemma cplx_one : cplx (1 : OGrp z) = 1 := by
  ext i j
  simp only [cplx, OneMemClass.coe_one, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma cplx_mem_unitary (g : OGrp z) : cplx g ∈ Matrix.unitaryGroup z ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, cplx_conjTranspose, ← cplx_mul,
    inv_mul_cancel, cplx_one]

/-- The columns of a real orthogonal matrix are orthonormal for the bilinear form: `Oᵀ O = 1`. -/
lemma cplx_transpose_mul (g : OGrp z) : (cplx g)ᵀ * cplx g = 1 := by
  have e : (cplx g)ᵀ = (cplx g)ᴴ := by
    ext i j
    simp [cplx, Matrix.conjTranspose_apply]
  rw [e, cplx_conjTranspose, ← cplx_mul, inv_mul_cancel, cplx_one]

/-- A real unitary complex matrix is an orthogonal matrix. -/
noncomputable def ofReal (V : Matrix z z ℂ) (hV : V ∈ Matrix.unitaryGroup z ℂ)
    (hre : ∀ x y, (V x y).im = 0) : OGrp z :=
  ⟨V.map Complex.re, by
    rw [Matrix.mem_unitaryGroup_iff']
    have h1 := (Matrix.mem_unitaryGroup_iff').1 hV
    ext i j
    have h2 := congrFun (congrFun h1 i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.star_apply, star_trivial] at h2 ⊢
    have h3 : ∀ k, star (V k i) * V k j = ((V k i).re * (V k j).re : ℝ) := by
      intro k
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hre]
    simp only [h3] at h2
    have h4 := congrArg Complex.re h2
    rw [← Complex.ofReal_sum] at h4
    simp only [Complex.ofReal_re] at h4
    rw [h4, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp⟩

lemma cplx_ofReal (V : Matrix z z ℂ) (hV : V ∈ Matrix.unitaryGroup z ℂ)
    (hre : ∀ x y, (V x y).im = 0) : cplx (ofReal V hV hre) = V := by
  ext i j
  apply Complex.ext <;> simp [cplx, ofReal, hre]

end OGrp

/-! ### The tensor moment -/

section Moment

variable {z : Type} [Fintype z] [DecidableEq z]

/-- **The Haar orthogonal moment** `P = ∫ O^{⊗m} dμ(O)`, entrywise. -/
noncomputable def oMom (μ : Measure (OGrp z)) (m : ℕ) : Matrix (Fin m → z) (Fin m → z) ℂ :=
  Matrix.of fun i j => ∫ O, tensPow m (cplx O) i j ∂μ

lemma continuous_tensPow_cplx (m : ℕ) (i j : Fin m → z) :
    Continuous fun O : OGrp z => tensPow m (cplx O) i j := by
  simp only [tensPow, Matrix.of_apply, cplx, Matrix.map_apply]
  exact continuous_finsetProd _ fun s _ =>
    Complex.continuous_ofReal.comp (continuous_subtype_val.matrix_elem _ _)

lemma integrable_tensPow_cplx (μ : Measure (OGrp z)) [IsFiniteMeasure μ] (m : ℕ)
    (i j : Fin m → z) : Integrable (fun O : OGrp z => tensPow m (cplx O) i j) μ :=
  (continuous_tensPow_cplx m i j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Left invariance**: `g^{⊗m} P = P` for every `g ∈ O(z)`. -/
theorem tensPow_mul_oMom (μ : Measure (OGrp z)) (hμ : IsOHaar μ) (m : ℕ) (g : OGrp z) :
    tensPow m (cplx g) * oMom μ m = oMom μ m := by
  haveI := hμ.prob
  haveI := hμ.left
  ext i j
  simp only [oMom, Matrix.mul_apply, Matrix.of_apply]
  have e : ∀ k, tensPow m (cplx g) i k * ∫ O, tensPow m (cplx O) k j ∂μ =
      ∫ O, tensPow m (cplx g) i k * tensPow m (cplx O) k j ∂μ := fun k =>
    (integral_const_mul _ _).symm
  simp only [e]
  rw [← integral_finsetSum _ (fun k _ => (integrable_tensPow_cplx μ m k j).const_mul _)]
  have e2 : (fun O : OGrp z => ∑ k, tensPow m (cplx g) i k * tensPow m (cplx O) k j) =
      fun O => tensPow m (cplx (g * O)) i j := by
    funext O
    rw [cplx_mul, tensPow_mul, Matrix.mul_apply]
  rw [e2]
  exact integral_mul_left_eq_self (fun O : OGrp z => tensPow m (cplx O) i j) g

/-- `g^{⊗m} (Pv) = Pv`. -/
lemma tensPow_mulVec_oMom (μ : Measure (OGrp z)) (hμ : IsOHaar μ) (m : ℕ) (g : OGrp z)
    (v : (Fin m → z) → ℂ) : tensPow m (cplx g) *ᵥ (oMom μ m *ᵥ v) = oMom μ m *ᵥ v := by
  rw [Matrix.mulVec_mulVec, tensPow_mul_oMom μ hμ m g]

/-- Entries of `P v` as integrals. -/
lemma oMom_mulVec_apply (μ : Measure (OGrp z)) [IsFiniteMeasure μ] (m : ℕ)
    (v : (Fin m → z) → ℂ) (i : Fin m → z) :
    (oMom μ m *ᵥ v) i = ∫ O, (tensPow m (cplx O) *ᵥ v) i ∂μ := by
  simp only [Matrix.mulVec, dotProduct, oMom, Matrix.of_apply]
  rw [integral_finsetSum _ (fun k _ => (integrable_tensPow_cplx μ m i k).mul_const _)]
  exact Finset.sum_congr rfl fun k _ => (integral_mul_const _ _).symm

end Moment

/-! ### Pairing sums of a tensor power -/

section PairSum

variable {α : Type} [Fintype α] [DecidableEq α] [LinearOrder α]

/-- The smaller endpoint of the pair of `s`. -/
def rep (π : α → α) (s : α) : α := if s < π s then s else π s

lemma pi_lt_of_not_lt (π : Pairing α) {s : α} (h : ¬s < π.1 s) : π.1 s < s :=
  lt_of_le_of_ne (not_lt.1 h) (π.2 s).2

lemma rep_of_lt (π : Pairing α) {s : α} (h : s < π.1 s) : rep π.1 s = s := if_pos h

lemma rep_pi_of_lt (π : Pairing α) {s : α} (h : s < π.1 s) : rep π.1 (π.1 s) = s := by
  have h' : ¬π.1 s < π.1 (π.1 s) := by rw [(π.2 s).1]; exact not_lt.2 h.le
  rw [rep, if_neg h', (π.2 s).1]

lemma rep_lt (π : Pairing α) (s : α) : rep π.1 s < π.1 (rep π.1 s) := by
  by_cases h : s < π.1 s
  · rw [rep_of_lt π h]; exact h
  · rw [rep, if_neg h, (π.2 s).1]; exact pi_lt_of_not_lt π h

lemma rep_pi (π : Pairing α) (s : α) : rep π.1 (π.1 s) = rep π.1 s := by
  by_cases h : s < π.1 s
  · rw [rep_pi_of_lt π h, rep_of_lt π h]
  · have h2 : π.1 s < π.1 (π.1 s) := by rw [(π.2 s).1]; exact pi_lt_of_not_lt π h
    rw [rep_of_lt π h2, rep, if_neg h]

/-- Compatible strings are determined by their values on the smaller endpoints. -/
def lowEquiv {V : Type} (π : Pairing α) :
    ({i // i < π.1 i} → V) ≃ {j : α → V // Compat π.1 j} where
  toFun g := ⟨fun s => g ⟨rep π.1 s, rep_lt π s⟩, fun s => by
    show g ⟨rep π.1 (π.1 s), _⟩ = g ⟨rep π.1 s, _⟩
    congr 1
    exact Subtype.ext (rep_pi π s)⟩
  invFun j i := j.1 i.1
  left_inv g := by
    funext i
    show g ⟨rep π.1 i.1, _⟩ = g i
    congr 1
    exact Subtype.ext (rep_of_lt π i.2)
  right_inv j := by
    apply Subtype.ext
    funext s
    show j.1 (rep π.1 s) = j.1 s
    by_cases h : s < π.1 s
    · rw [rep_of_lt π h]
    · rw [rep, if_neg h]; exact j.2 s

/-- A product over all points regrouped by pairs. -/
lemma prod_pairs {M : Type*} [CommMonoid M] (π : Pairing α) (h : α → M) :
    ∏ s, h s = ∏ i : {i // i < π.1 i}, (h i.1 * h (π.1 i.1)) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun s => s < π.1 s) h, Finset.prod_mul_distrib]
  congr 1
  symm
  refine Fintype.prod_equiv
    { toFun := fun i => ⟨π.1 i.1, by rw [(π.2 i.1).1]; exact not_lt.2 i.2.le⟩
      invFun := fun s => ⟨π.1 s.1, by rw [(π.2 s.1).1]; exact pi_lt_of_not_lt π s.2⟩
      left_inv := fun i => Subtype.ext (π.2 i.1).1
      right_inv := fun s => Subtype.ext (π.2 s.1).1 } _ _ (fun i => rfl)

/-- **The pairing sums of a tensor power**: for `O` with orthonormal columns, the sum of a column
of `O^{⊗m}` over the strings compatible with a pairing is the indicator of compatibility. -/
theorem sum_compat_prod {z : Type} [Fintype z] [DecidableEq z] (π : Pairing α)
    (O : Matrix z z ℂ) (hO : Oᵀ * O = 1) (a : α → z) :
    ∑ j ∈ Finset.univ.filter (Compat π.1), ∏ s, O (j s) (a s) =
      if Compat π.1 a then 1 else 0 := by
  rw [Finset.sum_subtype (Finset.univ.filter (Compat π.1)) (p := Compat π.1)
    (fun j => by simp)]
  rw [← Fintype.sum_equiv (lowEquiv (V := z) π) (fun g => ∏ s, O ((lowEquiv π g).1 s) (a s))
    _ (fun g => rfl)]
  have e : ∀ g : {i // i < π.1 i} → z, ∏ s, O ((lowEquiv π g).1 s) (a s) =
      ∏ i : {i // i < π.1 i}, (O (g i) (a i.1) * O (g i) (a (π.1 i.1))) := by
    intro g
    rw [prod_pairs π]
    refine Finset.prod_congr rfl fun i _ => ?_
    show O (g ⟨rep π.1 i.1, _⟩) (a i.1) * O (g ⟨rep π.1 (π.1 i.1), _⟩) (a (π.1 i.1)) = _
    have h1 : (⟨rep π.1 i.1, rep_lt π i.1⟩ : {i // i < π.1 i}) = i :=
      Subtype.ext (rep_of_lt π i.2)
    have h2 : (⟨rep π.1 (π.1 i.1), rep_lt π _⟩ : {i // i < π.1 i}) = i :=
      Subtype.ext (rep_pi_of_lt π i.2)
    rw [h1, h2]
  simp only [e]
  rw [← Fintype.prod_sum (fun (i : {i // i < π.1 i}) (x : z) =>
    O x (a i.1) * O x (a (π.1 i.1)))]
  have e2 : ∀ i : {i // i < π.1 i}, ∑ x, O x (a i.1) * O x (a (π.1 i.1)) =
      if a i.1 = a (π.1 i.1) then 1 else 0 := by
    intro i
    have := congrFun (congrFun hO (a i.1)) (a (π.1 i.1))
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa only [Matrix.transpose_apply] using this
  simp only [e2]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h s
    by_cases hs : s < π.1 s
    · exact (h ⟨s, hs⟩ (Finset.mem_univ _)).symm
    · have h3 := h ⟨π.1 s, by rw [(π.2 s).1]; exact pi_lt_of_not_lt π hs⟩ (Finset.mem_univ _)
      have h4 : a (π.1 s) = a (π.1 (π.1 s)) := h3
      rw [(π.2 s).1] at h4
      exact h4
  · intro h i _
    exact (h i.1).symm

end PairSum

/-! ### The three properties of the Haar moment -/

section Props

variable {z : Type} [Fintype z] [DecidableEq z]

/-- **Pairing sums of `P`**: a column of `P` sums to the compatibility indicator over the strings
compatible with a pairing. -/
theorem sum_compat_oMom (μ : Measure (OGrp z)) (hμ : IsOHaar μ) {m : ℕ} (π : Pairing (Fin m))
    (a : Fin m → z) :
    ∑ j ∈ Finset.univ.filter (Compat π.1), oMom μ m j a = if Compat π.1 a then 1 else 0 := by
  haveI := hμ.prob
  simp only [oMom, Matrix.of_apply]
  rw [← integral_finsetSum _ (fun j _ => integrable_tensPow_cplx μ m j a)]
  have e : (fun O : OGrp z => ∑ j ∈ Finset.univ.filter (Compat π.1), tensPow m (cplx O) j a) =
      fun _ => if Compat π.1 a then 1 else 0 := by
    funext O
    simp only [tensPow, Matrix.of_apply]
    exact sum_compat_prod π (cplx O) (cplx_transpose_mul O) a
  rw [e]
  simp

theorem sum_compat_oMom_mulVec (μ : Measure (OGrp z)) (hμ : IsOHaar μ) {m : ℕ}
    (π : Pairing (Fin m)) (v : (Fin m → z) → ℂ) :
    ∑ j ∈ Finset.univ.filter (Compat π.1), (oMom μ m *ᵥ v) j =
      ∑ j ∈ Finset.univ.filter (Compat π.1), v j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_compat_oMom μ hμ π]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- **`v - Pv` sums to zero on the compatible strings of every pairing.** -/
theorem sum_Eset_sub_oMom_mulVec {q m : ℕ} (μ : Measure (OGrp (Bits (Fin q)))) (hμ : IsOHaar μ)
    (π : Pairing (Fin m)) (v : (Fin m → Bits (Fin q)) → ℂ) :
    ∑ j ∈ Eset π.1, (v - oMom μ m *ᵥ v) j = 0 := by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  rw [show (Eset π.1 : Finset (Fin m → Bits (Fin q))) = Finset.univ.filter (Compat π.1) from rfl,
    sum_compat_oMom_mulVec μ hμ π v, sub_self]

lemma tensPow_conjTranspose {I : Type} [Fintype I] (m : ℕ) (A : Matrix I I ℂ) :
    (tensPow m A)ᴴ = tensPow m Aᴴ := by
  ext a b
  simp only [tensPow, Matrix.conjTranspose_apply, Matrix.of_apply]
  exact star_prod _ _

/-- `⟨Pv, g^{⊗m} v⟩ = ⟨Pv, v⟩`: the adjoint of `g^{⊗m}` is `(g⁻¹)^{⊗m}`, which fixes `Pv`. -/
lemma dot_oMom_tensPow (μ : Measure (OGrp z)) (hμ : IsOHaar μ) (m : ℕ) (g : OGrp z)
    (v : (Fin m → z) → ℂ) :
    star (oMom μ m *ᵥ v) ⬝ᵥ (tensPow m (cplx g) *ᵥ v) = star (oMom μ m *ᵥ v) ⬝ᵥ v := by
  obtain ⟨u, hu⟩ : ∃ u, u = oMom μ m *ᵥ v := ⟨_, rfl⟩
  have hfix : (tensPow m (cplx g))ᴴ *ᵥ u = u := by
    rw [tensPow_conjTranspose, cplx_conjTranspose, hu, tensPow_mulVec_oMom μ hμ m g⁻¹ v]
  rw [← hu, Matrix.dotProduct_mulVec]
  have e : star u ᵥ* tensPow m (cplx g) = star ((tensPow m (cplx g))ᴴ *ᵥ u) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [e, hfix]

lemma integrable_tensPow_mulVec (μ : Measure (OGrp z)) [IsFiniteMeasure μ] (m : ℕ)
    (v : (Fin m → z) → ℂ) (i : Fin m → z) :
    Integrable (fun O : OGrp z => (tensPow m (cplx O) *ᵥ v) i) μ := by
  simp only [Matrix.mulVec, dotProduct]
  exact integrable_finsetSum _ fun k _ => (integrable_tensPow_cplx μ m i k).mul_const _

/-- `⟨Pv, Pv⟩ = ⟨Pv, v⟩`. -/
lemma dot_oMom_self (μ : Measure (OGrp z)) (hμ : IsOHaar μ) (m : ℕ) (v : (Fin m → z) → ℂ) :
    star (oMom μ m *ᵥ v) ⬝ᵥ (oMom μ m *ᵥ v) = star (oMom μ m *ᵥ v) ⬝ᵥ v := by
  haveI := hμ.prob
  obtain ⟨u, hu⟩ : ∃ u, u = oMom μ m *ᵥ v := ⟨_, rfl⟩
  rw [← hu]
  have e1 : star u ⬝ᵥ (oMom μ m *ᵥ v) = ∫ O, star u ⬝ᵥ (tensPow m (cplx O) *ᵥ v) ∂μ := by
    simp only [dotProduct]
    rw [integral_finsetSum _ (fun i _ => (integrable_tensPow_mulVec μ m v i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [oMom_mulVec_apply, integral_const_mul]
  have e2 : (fun O : OGrp z => star u ⬝ᵥ (tensPow m (cplx O) *ᵥ v)) = fun _ => star u ⬝ᵥ v := by
    funext O
    rw [hu]
    exact dot_oMom_tensPow μ hμ m O v
  calc star u ⬝ᵥ u = star u ⬝ᵥ (oMom μ m *ᵥ v) := by rw [← hu]
    _ = ∫ O, star u ⬝ᵥ (tensPow m (cplx O) *ᵥ v) ∂μ := e1
    _ = ∫ _O : OGrp z, star u ⬝ᵥ v ∂μ := by rw [e2]
    _ = star u ⬝ᵥ v := by simp

/-- **`‖v - Pv‖² = ‖v‖² - ‖Pv‖²`.** -/
theorem nsq_sub_oMom_mulVec (μ : Measure (OGrp z)) (hμ : IsOHaar μ) (m : ℕ)
    (v : (Fin m → z) → ℂ) : nsq (v - oMom μ m *ᵥ v) = nsq v - nsq (oMom μ m *ᵥ v) := by
  obtain ⟨u, hu⟩ : ∃ u, u = oMom μ m *ᵥ v := ⟨_, rfl⟩
  have hd := dot_oMom_self μ hμ m v
  rw [← hu] at hd ⊢
  have h1 : ∑ i, (v i * (starRingEnd ℂ) (u i)).re = nsq u := by
    have h2 : ∑ i, v i * (starRingEnd ℂ) (u i) = ∑ i, star (u i) * u i := by
      have := hd.symm
      simp only [dotProduct, Pi.star_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, mul_comm]
    rw [← Complex.re_sum, h2, Complex.re_sum]
    simp only [nsq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  simp only [nsq, Pi.sub_apply, Complex.normSq_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, h1]
  ring

theorem nsq_sub_oMom_mulVec_le (μ : Measure (OGrp z)) (hμ : IsOHaar μ) (m : ℕ)
    (v : (Fin m → z) → ℂ) : nsq (v - oMom μ m *ᵥ v) ≤ nsq v := by
  rw [nsq_sub_oMom_mulVec μ hμ m v]
  have : 0 ≤ nsq (oMom μ m *ᵥ v) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  linarith

end Props

/-! ### (A6) for the Haar moment -/

section A2

/-- **The average of the words (A4)**, `M = 𝔼 V^{⊗2t}` under uniform seed bits. -/
noncomputable def basisMoment {q : ℕ} (hq : q ≠ 0) (t : ℕ) :
    Matrix (Fin (2 * t) → Bits (Fin q)) (Fin (2 * t) → Bits (Fin q)) ℂ :=
  (bitsLaw (seedLen (8 * t) (2 * t) q)).EM (fun ω => tensPow (2 * t) (walshWord q hq t ω))

/-- The comparison reduces to three properties of a vector `u` (to be `Pv`): `M u = u`, `v - u`
off the pairing span and `‖v - u‖ ≤ ‖v‖`. -/
theorem basisMoment_residual {q t : ℕ} (hq : q ≠ 0) (ht : 0 < t)
    (hz : (4 * (t : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q)
    (v u : (Fin (2 * t) → Bits (Fin q)) → ℂ)
    (hfix : basisMoment hq t *ᵥ u = u)
    (hpair : ∀ π : Pairing (Fin (2 * t)), ∑ j ∈ Eset π.1, (v - u) j = 0)
    (hnorm : nsq (v - u) ≤ nsq v) :
    nsq (basisMoment hq t *ᵥ v - u) ≤ ((((2 : ℝ) ^ q) ^ t)⁻¹ ^ 3) ^ 2 * nsq v := by
  obtain ⟨r, hr, hb⟩ := EM_walshWord_split_le hq ht hz (fun _ => 0) (v - u) hpair
  have he : basisMoment hq t *ᵥ (v - u) = r := by
    simpa only [basisMoment, zero_smul, Finset.sum_const_zero, zero_add] using hr
  rw [Matrix.mulVec_sub, hfix] at he
  rw [he]
  exact hb.trans (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _))

/-- `M P = P`: every word is real orthogonal and fixes `P`. -/
theorem basisMoment_mul_oMom {q : ℕ} (hq : q ≠ 0) (t : ℕ)
    (μ : Measure (OGrp (Bits (Fin q)))) (hμ : IsOHaar μ) :
    basisMoment hq t * oMom μ (2 * t) = oMom μ (2 * t) := by
  unfold basisMoment
  rw [← FinLaw.EM_mul_right]
  have h : ∀ ω, tensPow (2 * t) (walshWord q hq t ω) * oMom μ (2 * t) = oMom μ (2 * t) := by
    intro ω
    rw [← cplx_ofReal (walshWord q hq t ω) (walshWord_mem_unitary hq t ω)
      (walshWord_real hq t ω)]
    exact tensPow_mul_oMom μ hμ _ _
  simp_rw [h]
  exact FinLaw.EM_const _ _

/-- **(A6) for the Haar orthogonal moment**, as a vector estimate: for every vector `v`,
`‖(M - P) v‖ ≤ z^{-3t} ‖v‖`, where `z = 2^q`, `M` is the average of the words (A4) and `P` the
Haar moment of order `2t`, provided `(4t²)^8 ≤ 2^q`. -/
theorem walsh_haar_A2 {q t : ℕ} (hq : q ≠ 0) (ht : 0 < t)
    (hz : (4 * (t : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q) (μ : Measure (OGrp (Bits (Fin q))))
    (hμ : IsOHaar μ) (v : (Fin (2 * t) → Bits (Fin q)) → ℂ) :
    nsq (basisMoment hq t *ᵥ v - oMom μ (2 * t) *ᵥ v) ≤
      ((((2 : ℝ) ^ q) ^ t)⁻¹ ^ 3) ^ 2 * nsq v :=
  basisMoment_residual hq ht hz v (oMom μ (2 * t) *ᵥ v)
    (by rw [Matrix.mulVec_mulVec, basisMoment_mul_oMom hq t μ hμ])
    (fun π => sum_Eset_sub_oMom_mulVec μ hμ π v)
    (nsq_sub_oMom_mulVec_le μ hμ (2 * t) v)

open scoped Matrix.Norms.L2Operator in
/-- **(A6) in operator norm**: `‖M - P‖ ≤ z^{-3t}`. -/
theorem walsh_haar_A2_norm {q t : ℕ} (hq : q ≠ 0) (ht : 0 < t)
    (hz : (4 * (t : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q) (μ : Measure (OGrp (Bits (Fin q))))
    (hμ : IsOHaar μ) :
    ‖basisMoment hq t - oMom μ (2 * t)‖ ≤ (((2 : ℝ) ^ q) ^ t)⁻¹ ^ 3 := by
  apply l2_opNorm_le_of_sum (by positivity)
  intro v
  have h := walsh_haar_A2 hq ht hz μ hμ v
  rw [Matrix.sub_mulVec]
  simp only [nsq] at h
  simpa only [Complex.sq_norm] using h

end A2

end Walsh

namespace Round

open Prog Logical Sec5 Depth Precision
open Walsh

variable {l : ℕ}

/-- **(A6) for the Haar orthogonal moment on the node wires**, at every height `h ≤ k`: the
average of the words (A4) of order `2t`, `t = 2(l+1)`, on `q = u + β` qubits is within
`z^{-3t}` of the Haar moment in operator norm, for `l ≥ 4095`. -/
theorem walsh_haar_A2_node (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1)
    (μ : Measure (OGrp (Bits (Fin (uB l h + bB l h))))) (hμ : IsOHaar μ) :
    ‖basisMoment (qW_ne_zero hl hh) (tW l) - oMom μ (2 * tW l)‖ ≤
      (((2 : ℝ) ^ (uB l h + bB l h)) ^ tW l)⁻¹ ^ 3 :=
  walsh_haar_A2_norm (qW_ne_zero hl hh) (by unfold tW; omega) (walsh_numeric hl hh) μ hμ

end Round

end Graded
