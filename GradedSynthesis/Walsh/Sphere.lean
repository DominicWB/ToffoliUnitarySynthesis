import GradedSynthesis.Walsh.Haar
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Moments of a coordinate block of a Haar-random unit vector (Appendix A.3, (A20)–(A24))

Let `O` be Haar-distributed on the real orthogonal group of `z`, `x` a real unit vector,
`y = O x` and `Q = Σ_{k ∈ B} y_k²` for a coordinate set `B` of size `b`, `μ = b/z`.

* `sphere_pair`: for `i ∈ B`, `j ∉ B`, invariance under the rational plane rotations
  `R_s` (cosine `(1-s²)/(1+s²)`, sine `2s/(1+s²)`) gives the polynomial identity
  `𝔼[A C U^r] = (1+s²)^{2r+2} 𝔼[y_i y_j (Q-c)^r]` in `s`; its derivative at `s = 0` is
  `𝔼[(y_i² - y_j²)(Q-c)^r] = 2r 𝔼[y_i² y_j² (Q-c)^{r-1}]`.
* `sphere_identity`: summing over the pairs,
  `𝔼[(zQ - b)(Q - c)^r] = 2r 𝔼[Q(1-Q)(Q-c)^{r-1}]` for every constant `c` and `r`.
* `sphere_raw`, `sphere_raw_le`: the raw moments, `(z + 2k) 𝔼 Q^{k+1} = (b + 2k) 𝔼 Q^k` and
  `𝔼 Q^k ≤ ((b + 2k)/z)^k` (Eqs. (A21)–(A22)).
* `sphere_centred`: the centred moments, `𝔼 (Q - μ)^{2n} ≤ (12 n b / z²)^n` for `4n ≤ b`
  (Eq. (A24)).
-/

open Matrix MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

/-! ### Plane rotations -/

section Rot

variable {z : Type} [Fintype z] [DecidableEq z]

/-- The plane rotation in the coordinates `i, j` with cosine `c` and sine `σ`. -/
def rotM (i j : z) (c σ : ℝ) : Matrix z z ℝ := Matrix.of fun a b =>
  if b = i then (if a = i then c else if a = j then σ else 0)
  else if b = j then (if a = i then -σ else if a = j then c else 0)
  else if a = b then 1 else 0

lemma rotM_mulVec_i {i j : z} (hij : i ≠ j) (c σ : ℝ) (y : z → ℝ) :
    (rotM i j c σ *ᵥ y) i = c * y i - σ * y j := by
  simp only [Matrix.mulVec, dotProduct, rotM, Matrix.of_apply]
  rw [Finset.sum_eq_add i j hij (fun k _ hk => by
      simp [hk.1, hk.2, Ne.symm hk.1]) (fun h => absurd (Finset.mem_univ _) h)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [Ne.symm hij]
  ring

lemma rotM_mulVec_j {i j : z} (hij : i ≠ j) (c σ : ℝ) (y : z → ℝ) :
    (rotM i j c σ *ᵥ y) j = σ * y i + c * y j := by
  simp only [Matrix.mulVec, dotProduct, rotM, Matrix.of_apply]
  rw [Finset.sum_eq_add i j hij (fun k _ hk => by
      simp [hk.1, hk.2, Ne.symm hk.2]) (fun h => absurd (Finset.mem_univ _) h)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [Ne.symm hij]

lemma rotM_mulVec_other {i j a : z} (hai : a ≠ i) (haj : a ≠ j) (c σ : ℝ) (y : z → ℝ) :
    (rotM i j c σ *ᵥ y) a = y a := by
  simp only [Matrix.mulVec, dotProduct, rotM, Matrix.of_apply]
  rw [Finset.sum_eq_single a (fun k _ hk => by
      by_cases h1 : k = i
      · simp [h1, hai, haj]
      · by_cases h2 : k = j
        · simp [h2, haj, hai]
        · simp [h1, h2, Ne.symm hk]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [hai, haj]

/-- The rotations are orthogonal. -/
lemma rotM_mem {i j : z} (hij : i ≠ j) {c σ : ℝ} (h : c ^ 2 + σ ^ 2 = 1) :
    rotM i j c σ ∈ Matrix.unitaryGroup z ℝ := by
  have hT : (rotM i j c σ)ᵀ = rotM i j c (-σ) := by
    ext a b
    simp only [Matrix.transpose_apply, rotM, Matrix.of_apply]
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = a
      · subst hb; simp
      · by_cases hb' : b = j
        · subst hb'; simp [Ne.symm hij]
        · simp [hb, hb', Ne.symm hb]
    · by_cases ha' : a = j
      · subst ha'
        by_cases hb : b = i
        · subst hb; simp
        · by_cases hb' : b = a
          · subst hb'; simp [ha]
          · simp [hb, hb', Ne.symm hb', ha]
      · by_cases hb : b = i
        · subst hb; simp [ha, ha', Ne.symm ha]
        · by_cases hb' : b = j
          · subst hb'; simp [ha, ha', Ne.symm ha']
          · simp [ha, ha', hb, hb', eq_comm]
  have hmul : rotM i j c (-σ) * rotM i j c σ = 1 := by
    ext a b
    have e : (rotM i j c (-σ) * rotM i j c σ) a b =
        (rotM i j c (-σ) *ᵥ (rotM i j c σ *ᵥ Pi.single b 1)) a := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
    rw [e]
    by_cases ha : a = i
    · subst ha
      rw [rotM_mulVec_i hij, rotM_mulVec_i hij, rotM_mulVec_j hij]
      have : (c * c + σ * σ) * Pi.single (M := fun _ => ℝ) b 1 a +
          (σ * c - c * σ) * Pi.single (M := fun _ => ℝ) b 1 j = (1 : Matrix z z ℝ) a b := by
        rw [show c * c + σ * σ = 1 by nlinarith, show σ * c - c * σ = 0 by ring]
        simp [Pi.single_apply, Matrix.one_apply]
      linarith
    · by_cases ha' : a = j
      · subst ha'
        rw [rotM_mulVec_j hij, rotM_mulVec_i hij, rotM_mulVec_j hij]
        have : (c * c + σ * σ) * Pi.single (M := fun _ => ℝ) b 1 a +
            (c * σ - σ * c) * Pi.single (M := fun _ => ℝ) b 1 i = (1 : Matrix z z ℝ) a b := by
          rw [show c * c + σ * σ = 1 by nlinarith, show c * σ - σ * c = 0 by ring]
          simp [Pi.single_apply, Matrix.one_apply]
        linarith
      · rw [rotM_mulVec_other ha ha', rotM_mulVec_other ha ha']
        simp [Pi.single_apply, Matrix.one_apply]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, hT, hmul]

/-- The rational rotation with parameter `s`. -/
noncomputable def rotS (i j : z) (hij : i ≠ j) (s : ℝ) : OGrp z :=
  ⟨rotM i j ((1 - s ^ 2) / (1 + s ^ 2)) (2 * s / (1 + s ^ 2)), rotM_mem hij (by
    have hD : (1 + s ^ 2) ≠ 0 := by positivity
    field_simp
    ring)⟩

end Rot

/-! ### The unit vector `y = O x` and the block statistic -/

section Sphere

variable {z : Type} [Fintype z] [DecidableEq z]

/-- `y = O x`. -/
def sY (x : z → ℝ) (O : OGrp z) : z → ℝ := (O : Matrix z z ℝ) *ᵥ x

/-- The block statistic `Q = Σ_{k ∈ B} y_k²` of a vector. -/
def blk (B : Finset z) (y : z → ℝ) : ℝ := ∑ k ∈ B, y k ^ 2

lemma transpose_mul_self (O : OGrp z) : (O : Matrix z z ℝ)ᵀ * (O : Matrix z z ℝ) = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff').1 O.2
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- Orthogonal matrices preserve the Euclidean norm. -/
lemma sum_sq_sY (x : z → ℝ) (O : OGrp z) : ∑ k, sY x O k ^ 2 = ∑ k, x k ^ 2 := by
  have h : sY x O ⬝ᵥ sY x O = x ⬝ᵥ x := by
    unfold sY
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      transpose_mul_self, Matrix.one_mulVec, dotProduct_comm]
  simpa [dotProduct, sq] using h

lemma sY_mul (x : z → ℝ) (g O : OGrp z) : sY x (g * O) = (g : Matrix z z ℝ) *ᵥ sY x O := by
  unfold sY
  rw [Matrix.mulVec_mulVec]
  rfl

lemma continuous_sY (x : z → ℝ) (k : z) : Continuous fun O : OGrp z => sY x O k := by
  simp only [sY, Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun a _ =>
    (continuous_subtype_val.matrix_elem k a).mul continuous_const

lemma continuous_sY_fun (x : z → ℝ) : Continuous fun O : OGrp z => sY x O :=
  continuous_pi fun k => continuous_sY x k

lemma abs_le_one_of_sum_sq {y : z → ℝ} (hy : ∑ k, y k ^ 2 = 1) (k : z) : |y k| ≤ 1 := by
  have h1 : y k ^ 2 ≤ 1 := by
    rw [← hy]
    exact Finset.single_le_sum (f := fun k => y k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)
  rw [← abs_one] at h1 ⊢
  exact sq_le_sq.1 (by simpa using h1)

lemma blk_nonneg (B : Finset z) (y : z → ℝ) : 0 ≤ blk B y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma blk_le_one (B : Finset z) {y : z → ℝ} (hy : ∑ k, y k ^ 2 = 1) : blk B y ≤ 1 := by
  rw [← hy]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ => sq_nonneg _

/-- The block statistic after a rotation that changes coordinate `i ∈ B` and `j ∉ B`. -/
lemma blk_rotM {B : Finset z} {i j : z} (hi : i ∈ B) (hj : j ∉ B) (hij : i ≠ j) (c σ : ℝ)
    (y : z → ℝ) : blk B (rotM i j c σ *ᵥ y) = blk B y - y i ^ 2 + (c * y i - σ * y j) ^ 2 := by
  unfold blk
  rw [← Finset.add_sum_erase B _ hi, ← Finset.add_sum_erase B (fun k => y k ^ 2) hi,
    rotM_mulVec_i hij]
  have e : ∑ k ∈ B.erase i, (rotM i j c σ *ᵥ y) k ^ 2 = ∑ k ∈ B.erase i, y k ^ 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hkj : k ≠ j := fun h => hj (h ▸ Finset.mem_of_mem_erase hk)
    rw [rotM_mulVec_other hki hkj]
  rw [e]
  ring

end Sphere

/-! ### The rotation identity -/

section Identity

variable {z : Type} [Fintype z] [DecidableEq z] (B : Finset z) (i j : z) (c : ℝ) (r : ℕ)

/-- `A = (1 - s²) y_i - 2 s y_j`. -/
def pA (s : ℝ) (y : z → ℝ) : ℝ := (1 - s ^ 2) * y i - 2 * s * y j
/-- `C = 2 s y_i + (1 - s²) y_j`. -/
def pC (s : ℝ) (y : z → ℝ) : ℝ := 2 * s * y i + (1 - s ^ 2) * y j
/-- `U = (1 + s²)² (Q - y_i² - c) + A²`. -/
def pU (s : ℝ) (y : z → ℝ) : ℝ := (1 + s ^ 2) ^ 2 * (blk B y - y i ^ 2 - c) + pA i j s y ^ 2
/-- `A C U^r`. -/
def pF (s : ℝ) (y : z → ℝ) : ℝ := pA i j s y * pC i j s y * pU B i j c s y ^ r
/-- The test function `y_i y_j (Q - c)^r`. -/
def pG (y : z → ℝ) : ℝ := y i * y j * (blk B y - c) ^ r

/-- The `s`-derivatives. -/
def pA' (s : ℝ) (y : z → ℝ) : ℝ := -2 * s * y i - 2 * y j
def pC' (s : ℝ) (y : z → ℝ) : ℝ := 2 * y i - 2 * s * y j
def pU' (s : ℝ) (y : z → ℝ) : ℝ :=
  2 * (1 + s ^ 2) * (2 * s) * (blk B y - y i ^ 2 - c) + 2 * pA i j s y * pA' i j s y
def pF' (s : ℝ) (y : z → ℝ) : ℝ :=
  pA' i j s y * pC i j s y * pU B i j c s y ^ r + pA i j s y * pC' i j s y * pU B i j c s y ^ r +
    pA i j s y * pC i j s y * ((r : ℝ) * pU B i j c s y ^ (r - 1) * pU' B i j c s y)

variable {B i j}

/-- After the rotation `R_s`, the test function is `A C U^r / (1 + s²)^{2r+2}`. -/
lemma pF_eq (hi : i ∈ B) (hj : j ∉ B) (hij : i ≠ j) (s : ℝ) (y : z → ℝ) :
    pF B i j c r s y =
      (1 + s ^ 2) ^ (2 * r + 2) * pG B i j c r ((rotS i j hij s : Matrix z z ℝ) *ᵥ y) := by
  have hD : (1 + s ^ 2) ≠ 0 := by positivity
  simp only [pG, rotS]
  rw [rotM_mulVec_i hij, rotM_mulVec_j hij, blk_rotM hi hj hij]
  set D := 1 + s ^ 2 with hDdef
  have h1 : (1 - s ^ 2) / D * y i - 2 * s / D * y j = pA i j s y / D := by
    simp only [pA]; field_simp
  have h2 : 2 * s / D * y i + (1 - s ^ 2) / D * y j = pC i j s y / D := by
    simp only [pC]; field_simp
  have h3 : blk B y - y i ^ 2 + (pA i j s y / D) ^ 2 - c = pU B i j c s y / D ^ 2 := by
    simp only [pU]; rw [← hDdef]; field_simp; ring
  rw [h1, h2, h3, div_pow, pF]
  field_simp
  ring_nf

/-- Invariance under `R_s`: `𝔼[A C U^r] = (1+s²)^{2r+2} 𝔼[y_i y_j (Q-c)^r]`. -/
theorem integral_pF (μ : Measure (OGrp z)) (hμ : IsOHaar μ) (x : z → ℝ) (hi : i ∈ B)
    (hj : j ∉ B) (hij : i ≠ j) (s : ℝ) :
    ∫ O, pF B i j c r s (sY x O) ∂μ =
      (1 + s ^ 2) ^ (2 * r + 2) * ∫ O, pG B i j c r (sY x O) ∂μ := by
  haveI := hμ.left
  simp_rw [pF_eq c r hi hj hij]
  rw [integral_const_mul]
  congr 1
  have h := integral_mul_left_eq_self (μ := μ) (fun O => pG B i j c r (sY x O)) (rotS i j hij s)
  simpa only [sY_mul] using h

lemma hasDerivAt_pA (y : z → ℝ) (s : ℝ) :
    HasDerivAt (fun s => pA i j s y) (pA' i j s y) s := by
  have h := (((hasDerivAt_pow 2 s).const_sub 1).mul_const (y i)).sub
    (((hasDerivAt_id' s).const_mul 2).mul_const (y j))
  refine h.congr_deriv ?_
  norm_num [pA']

lemma hasDerivAt_pC (y : z → ℝ) (s : ℝ) :
    HasDerivAt (fun s => pC i j s y) (pC' i j s y) s := by
  have h := (((hasDerivAt_id' s).const_mul 2).mul_const (y i)).add
    (((hasDerivAt_pow 2 s).const_sub 1).mul_const (y j))
  refine h.congr_deriv ?_
  norm_num [pC']
  ring

lemma hasDerivAt_pU (y : z → ℝ) (s : ℝ) :
    HasDerivAt (fun s => pU B i j c s y) (pU' B i j c s y) s := by
  have h := ((((hasDerivAt_pow 2 s).const_add 1).pow 2).mul_const
    (blk B y - y i ^ 2 - c)).add ((hasDerivAt_pA (i := i) (j := j) y s).pow 2)
  refine h.congr_deriv ?_
  norm_num [pU']

lemma hasDerivAt_pF (y : z → ℝ) (s : ℝ) :
    HasDerivAt (fun s => pF B i j c r s y) (pF' B i j c r s y) s := by
  have h := ((hasDerivAt_pA (i := i) (j := j) y s).mul (hasDerivAt_pC (i := i) (j := j) y s)).mul
    ((hasDerivAt_pU (B := B) (i := i) (j := j) c y s).pow r)
  refine h.congr_deriv ?_
  simp only [pF', Pi.mul_apply, Pi.pow_apply]
  ring

lemma continuous_pF' (x : z → ℝ) :
    Continuous fun p : ℝ × OGrp z => pF' B i j c r p.1 (sY x p.2) := by
  have hy : ∀ k, Continuous fun p : ℝ × OGrp z => sY x p.2 k := fun k =>
    (continuous_sY x k).comp continuous_snd
  have hb : Continuous fun p : ℝ × OGrp z => blk B (sY x p.2) :=
    continuous_finsetSum _ fun k _ => (hy k).pow 2
  have hs : Continuous fun p : ℝ × OGrp z => p.1 := continuous_fst
  simp only [pF', pA', pC', pU', pU, pA, pC]
  fun_prop

lemma continuous_pF (x : z → ℝ) (s : ℝ) :
    Continuous fun O : OGrp z => pF B i j c r s (sY x O) := by
  have hy : ∀ k, Continuous fun O : OGrp z => sY x O k := fun k => continuous_sY x k
  have hb : Continuous fun O : OGrp z => blk B (sY x O) :=
    continuous_finsetSum _ fun k _ => (hy k).pow 2
  simp only [pF, pU, pA, pC]
  fun_prop

/-- **The derivative at `s = 0`**: `𝔼[d/ds (A C U^r)]_{s=0} = 0`. -/
theorem integral_pF'_zero (μ : Measure (OGrp z)) (hμ : IsOHaar μ) (x : z → ℝ) (hi : i ∈ B)
    (hj : j ∉ B) (hij : i ≠ j) : ∫ O, pF' B i j c r 0 (sY x O) ∂μ = 0 := by
  haveI := hμ.prob
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℝ) 1).prod (isCompact_univ (X := OGrp z))
    |>.exists_bound_of_continuousOn (continuous_pF' c r x).continuousOn
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s O => pF B i j c r s (sY x O)) (F' := fun s O => pF' B i j c r s (sY x O))
    (x₀ := 0) (bound := fun _ => K) (Metric.closedBall_mem_nhds 0 one_pos)
    (Eventually.of_forall fun s => (continuous_pF c r x s).aestronglyMeasurable)
    ((continuous_pF c r x 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_pF' c r x).comp (Continuous.prodMk_right (0 : ℝ))).aestronglyMeasurable
    (Eventually.of_forall fun O s hs => hK (s, O) ⟨hs, Set.mem_univ _⟩)
    (integrable_const K)
    (Eventually.of_forall fun O s _ => hasDerivAt_pF c r (sY x O) s)
  have hE : (fun s => ∫ O, pF B i j c r s (sY x O) ∂μ) =
      fun s => (1 + s ^ 2) ^ (2 * r + 2) * ∫ O, pG B i j c r (sY x O) ∂μ := by
    funext s; exact integral_pF c r μ hμ x hi hj hij s
  have h2 : HasDerivAt (fun s : ℝ => (1 + s ^ 2) ^ (2 * r + 2) * ∫ O, pG B i j c r (sY x O) ∂μ)
      0 0 := by
    have := (((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).pow (2 * r + 2)).mul_const
      (∫ O, pG B i j c r (sY x O) ∂μ)
    refine this.congr_deriv ?_
    simp
  rw [hE] at hD
  exact hD.2.unique h2

lemma pF'_zero (y : z → ℝ) :
    pF' B i j c r 0 y = 2 * (y i ^ 2 - y j ^ 2) * (blk B y - c) ^ r -
      4 * r * (y i ^ 2 * y j ^ 2) * (blk B y - c) ^ (r - 1) := by
  have hU : pU B i j c 0 y = blk B y - c := by simp only [pU, pA]; ring
  simp only [pF', hU, pU', pA', pC', pA, pC]
  ring

end Identity

/-! ### The moment identity -/

section Moments

variable {z : Type} [Fintype z] [DecidableEq z]

lemma integrable_ogrp (μ : Measure (OGrp z)) [IsFiniteMeasure μ] {f : OGrp z → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma continuous_blk (B : Finset z) (x : z → ℝ) :
    Continuous fun O : OGrp z => blk B (sY x O) :=
  continuous_finsetSum _ fun k _ => (continuous_sY x k).pow 2

/-- **One pair of coordinates**, `i ∈ B`, `j ∉ B`:
`𝔼[(y_i² - y_j²)(Q-c)^r] = 2r 𝔼[y_i² y_j² (Q-c)^{r-1}]`. -/
theorem sphere_pair (μ : Measure (OGrp z)) (hμ : IsOHaar μ) (x : z → ℝ) {B : Finset z}
    {i j : z} (hi : i ∈ B) (hj : j ∉ B) (c : ℝ) (r : ℕ) :
    ∫ O, (sY x O i ^ 2 - sY x O j ^ 2) * (blk B (sY x O) - c) ^ r ∂μ =
      2 * r * ∫ O, (sY x O i ^ 2 * sY x O j ^ 2) * (blk B (sY x O) - c) ^ (r - 1) ∂μ := by
  haveI := hμ.prob
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have h0 := integral_pF'_zero c r μ hμ x hi hj hij
  have hc1 : Continuous fun O : OGrp z =>
      (sY x O i ^ 2 - sY x O j ^ 2) * (blk B (sY x O) - c) ^ r := by
    have := continuous_sY x i; have := continuous_sY x j; have := continuous_blk B x; fun_prop
  have hc2 : Continuous fun O : OGrp z =>
      (sY x O i ^ 2 * sY x O j ^ 2) * (blk B (sY x O) - c) ^ (r - 1) := by
    have := continuous_sY x i; have := continuous_sY x j; have := continuous_blk B x; fun_prop
  have e : ∀ O : OGrp z, pF' B i j c r 0 (sY x O) =
      2 * ((sY x O i ^ 2 - sY x O j ^ 2) * (blk B (sY x O) - c) ^ r) -
        (4 * r) * ((sY x O i ^ 2 * sY x O j ^ 2) * (blk B (sY x O) - c) ^ (r - 1)) := fun O => by
    rw [pF'_zero]; ring
  simp_rw [e] at h0
  rw [integral_sub ((integrable_ogrp μ hc1).const_mul 2) ((integrable_ogrp μ hc2).const_mul _),
    integral_const_mul, integral_const_mul, sub_eq_zero] at h0
  linarith

/-- The pair sums: `Σ_{i ∈ B} Σ_{j ∉ B} (y_i² - y_j²) = zQ - b` for a unit vector. -/
lemma sum_pairs_diff (B : Finset z) {y : z → ℝ} (hy : ∑ k, y k ^ 2 = 1) :
    ∑ i ∈ B, ∑ j ∈ Bᶜ, (y i ^ 2 - y j ^ 2) = (Fintype.card z : ℝ) * blk B y - B.card := by
  have hc : ∑ j ∈ Bᶜ, y j ^ 2 = 1 - blk B y := by
    rw [← hy, ← Finset.sum_compl_add_sum B (fun k => y k ^ 2)]; unfold blk; ring
  have hcard : ((Bᶜ).card : ℝ) = Fintype.card z - B.card := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ B)]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc]
  rw [← Finset.mul_sum, hcard]
  unfold blk
  ring

/-- `Σ_{i ∈ B} Σ_{j ∉ B} y_i² y_j² = Q(1 - Q)` for a unit vector. -/
lemma sum_pairs_prod (B : Finset z) {y : z → ℝ} (hy : ∑ k, y k ^ 2 = 1) :
    ∑ i ∈ B, ∑ j ∈ Bᶜ, (y i ^ 2 * y j ^ 2) = blk B y * (1 - blk B y) := by
  have hc : ∑ j ∈ Bᶜ, y j ^ 2 = 1 - blk B y := by
    rw [← hy, ← Finset.sum_compl_add_sum B (fun k => y k ^ 2)]; unfold blk; ring
  simp only [← Finset.mul_sum, hc, ← Finset.sum_mul]
  rfl

/-- **The moment identity** (from (A20)): for a Haar orthogonal `O` and a real unit vector `x`,
`𝔼[(zQ - b)(Q - c)^r] = 2r 𝔼[Q(1-Q)(Q-c)^{r-1}]` for every constant `c` and every `r`. -/
theorem sphere_identity (μ : Measure (OGrp z)) (hμ : IsOHaar μ) {x : z → ℝ}
    (hx : ∑ k, x k ^ 2 = 1) (B : Finset z) (c : ℝ) (r : ℕ) :
    ∫ O, ((Fintype.card z : ℝ) * blk B (sY x O) - B.card) * (blk B (sY x O) - c) ^ r ∂μ =
      2 * r * ∫ O, (blk B (sY x O) * (1 - blk B (sY x O))) * (blk B (sY x O) - c) ^ (r - 1) ∂μ := by
  haveI := hμ.prob
  have hy : ∀ O : OGrp z, ∑ k, sY x O k ^ 2 = 1 := fun O => by rw [sum_sq_sY, hx]
  have hcont1 : ∀ i j, Continuous fun O : OGrp z =>
      (sY x O i ^ 2 - sY x O j ^ 2) * (blk B (sY x O) - c) ^ r := fun i j => by
    have := continuous_sY x i; have := continuous_sY x j; have := continuous_blk B x; fun_prop
  have hcont2 : ∀ i j, Continuous fun O : OGrp z =>
      (sY x O i ^ 2 * sY x O j ^ 2) * (blk B (sY x O) - c) ^ (r - 1) := fun i j => by
    have := continuous_sY x i; have := continuous_sY x j; have := continuous_blk B x; fun_prop
  have hsum := Finset.sum_congr (s₁ := B) rfl fun i hi => Finset.sum_congr (s₁ := Bᶜ) rfl
    fun j hj => sphere_pair μ hμ x hi (Finset.mem_compl.1 hj) c r
  have hL : ∑ i ∈ B, ∑ j ∈ Bᶜ, ∫ O, (sY x O i ^ 2 - sY x O j ^ 2) *
      (blk B (sY x O) - c) ^ r ∂μ =
      ∫ O, ((Fintype.card z : ℝ) * blk B (sY x O) - B.card) * (blk B (sY x O) - c) ^ r ∂μ := by
    simp_rw [← integral_finsetSum _ (fun j _ => integrable_ogrp μ (hcont1 _ j))]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => integrable_ogrp μ (hcont1 i j)))]
    refine integral_congr_ae (Eventually.of_forall fun O => ?_)
    simp only [← Finset.sum_mul]
    rw [sum_pairs_diff B (hy O)]
  have hR : ∑ i ∈ B, ∑ j ∈ Bᶜ, 2 * r * ∫ O, (sY x O i ^ 2 * sY x O j ^ 2) *
      (blk B (sY x O) - c) ^ (r - 1) ∂μ =
      2 * r * ∫ O, (blk B (sY x O) * (1 - blk B (sY x O))) *
        (blk B (sY x O) - c) ^ (r - 1) ∂μ := by
    simp_rw [← Finset.mul_sum]
    congr 1
    simp_rw [← integral_finsetSum _ (fun j _ => integrable_ogrp μ (hcont2 _ j))]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => integrable_ogrp μ (hcont2 i j)))]
    refine integral_congr_ae (Eventually.of_forall fun O => ?_)
    simp only [← Finset.sum_mul]
    rw [sum_pairs_prod B (hy O)]
  rw [← hL, hsum, hR]

end Moments

/-! ### Raw and centred moments -/

section Bounds

variable {z : Type} [Fintype z] [DecidableEq z]

lemma integrable_blk_poly (μ : Measure (OGrp z)) [IsFiniteMeasure μ] (B : Finset z)
    (x : z → ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun O : OGrp z => f (blk B (sY x O))) μ :=
  integrable_ogrp μ (hf.comp (continuous_blk B x))

/-- **Raw moments**: `(z + 2k) 𝔼 Q^{k+1} = (b + 2k) 𝔼 Q^k`. -/
theorem sphere_raw (μ : Measure (OGrp z)) (hμ : IsOHaar μ) {x : z → ℝ}
    (hx : ∑ k, x k ^ 2 = 1) (B : Finset z) (k : ℕ) :
    ((Fintype.card z : ℝ) + 2 * k) * ∫ O, blk B (sY x O) ^ (k + 1) ∂μ =
      ((B.card : ℝ) + 2 * k) * ∫ O, blk B (sY x O) ^ k ∂μ := by
  haveI := hμ.prob
  have h := sphere_identity μ hμ hx B 0 k
  have hI : ∀ m : ℕ, Integrable (fun O : OGrp z => blk B (sY x O) ^ m) μ := fun m =>
    integrable_blk_poly μ B x (fun t => t ^ m) (continuous_pow m)
  have hL : ∫ O, ((Fintype.card z : ℝ) * blk B (sY x O) - B.card) * (blk B (sY x O) - 0) ^ k ∂μ =
      (Fintype.card z : ℝ) * ∫ O, blk B (sY x O) ^ (k + 1) ∂μ -
        B.card * ∫ O, blk B (sY x O) ^ k ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hI _).const_mul _) ((hI _).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun O => ?_)
    simp only [sub_zero]; ring
  rw [hL] at h
  cases k with
  | zero => simp at h ⊢; linarith
  | succ k =>
    have hR : ∫ O, (blk B (sY x O) * (1 - blk B (sY x O))) * (blk B (sY x O) - 0) ^ (k + 1 - 1) ∂μ =
        ∫ O, blk B (sY x O) ^ (k + 1) ∂μ - ∫ O, blk B (sY x O) ^ (k + 1 + 1) ∂μ := by
      rw [← integral_sub (hI _) (hI _)]
      refine integral_congr_ae (Eventually.of_forall fun O => ?_)
      simp only [sub_zero, Nat.add_sub_cancel]; ring
    rw [hR] at h
    push_cast at h ⊢
    linarith

lemma integral_blk_pow_nonneg (μ : Measure (OGrp z)) (B : Finset z) (x : z → ℝ) (k : ℕ) :
    0 ≤ ∫ O, blk B (sY x O) ^ k ∂μ :=
  integral_nonneg fun _ => pow_nonneg (blk_nonneg B _) k

/-- **The raw moment bound**: `𝔼 Q^k ≤ ((b + 2k)/z)^k`. -/
theorem sphere_raw_le (μ : Measure (OGrp z)) (hμ : IsOHaar μ) {x : z → ℝ}
    (hx : ∑ k, x k ^ 2 = 1) (B : Finset z) (k : ℕ) :
    ∫ O, blk B (sY x O) ^ k ∂μ ≤ (((B.card : ℝ) + 2 * k) / Fintype.card z) ^ k := by
  haveI := hμ.prob
  have hz : (0 : ℝ) < Fintype.card z := by
    have : Nonempty z := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : ∑ k, x k ^ 2 = 0 := Finset.sum_of_isEmpty _
      linarith
    exact_mod_cast Fintype.card_pos
  induction k with
  | zero => simp
  | succ k ih =>
    have h := sphere_raw μ hμ hx B k
    have hnn := integral_blk_pow_nonneg μ B x k
    have hz2 : (0 : ℝ) < Fintype.card z + 2 * k := by positivity
    have e : ∫ O, blk B (sY x O) ^ (k + 1) ∂μ =
        ((B.card : ℝ) + 2 * k) / (Fintype.card z + 2 * k) * ∫ O, blk B (sY x O) ^ k ∂μ := by
      field_simp; linarith
    rw [e]
    have hb : (0 : ℝ) ≤ B.card + 2 * k := by positivity
    calc ((B.card : ℝ) + 2 * k) / (Fintype.card z + 2 * k) * ∫ O, blk B (sY x O) ^ k ∂μ
        ≤ ((B.card + 2 * (k + 1 : ℕ)) / Fintype.card z) *
            (((B.card : ℝ) + 2 * k) / Fintype.card z) ^ k := by
          apply mul_le_mul _ ih hnn (by positivity)
          rw [div_le_div_iff₀ hz2 hz]
          push_cast
          nlinarith
      _ ≤ (((B.card : ℝ) + 2 * (k + 1 : ℕ)) / Fintype.card z) ^ (k + 1) := by
          rw [pow_succ']
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply pow_le_pow_left₀ (by positivity)
          apply div_le_div_of_nonneg_right _ hz.le
          push_cast; linarith

/-- **The centred moment step** (from (A20)): with `δ = Q - μ`, `μ = b/z` and `α = 2(2k+1)/z ≤ μ`,
`𝔼 δ^{2k+2} ≤ 3αμ 𝔼 δ^{2k}`. -/
theorem sphere_centred_step (μ : Measure (OGrp z)) (hμ : IsOHaar μ) {x : z → ℝ}
    (hx : ∑ k, x k ^ 2 = 1) (B : Finset z) (k : ℕ)
    (hk : (2 * (2 * k + 1) : ℝ) ≤ B.card) :
    ∫ O, (blk B (sY x O) - B.card / Fintype.card z) ^ (2 * k + 2) ∂μ ≤
      3 * (2 * (2 * k + 1) / Fintype.card z) * (B.card / Fintype.card z) *
        ∫ O, (blk B (sY x O) - B.card / Fintype.card z) ^ (2 * k) ∂μ := by
  haveI := hμ.prob
  set Z : ℝ := (Fintype.card z : ℝ) with hZ
  set m : ℝ := B.card / Z with hm
  set α : ℝ := 2 * (2 * k + 1) / Z with hα
  have hy : ∀ O : OGrp z, ∑ k, sY x O k ^ 2 = 1 := fun O => by rw [sum_sq_sY, hx]
  have hz : (0 : ℝ) < Z := by
    have : Nonempty z := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : ∑ k, x k ^ 2 = 0 := Finset.sum_of_isEmpty _
      linarith
    rw [hZ]; exact_mod_cast Fintype.card_pos
  have hαm : α ≤ m := by
    rw [hα, hm]; exact div_le_div_of_nonneg_right hk hz.le
  have hα0 : 0 ≤ α := by positivity
  have hm0 : 0 ≤ m := by positivity
  have hI : ∀ (f : ℝ → ℝ), Continuous f →
      Integrable (fun O : OGrp z => f (blk B (sY x O))) μ := fun f hf =>
    integrable_blk_poly μ B x f hf
  -- the identity at `c = μ`, `r = 2k+1`
  have h := sphere_identity μ hμ hx B m (2 * k + 1)
  have hL : ∫ O, (Z * blk B (sY x O) - B.card) * (blk B (sY x O) - m) ^ (2 * k + 1) ∂μ =
      Z * ∫ O, (blk B (sY x O) - m) ^ (2 * k + 2) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun O => ?_)
    have : Z * blk B (sY x O) - B.card = Z * (blk B (sY x O) - m) := by
      rw [hm]; field_simp
    simp only [this]; ring
  rw [hL, Nat.add_sub_cancel] at h
  -- bound `Q(1-Q) δ^{2k} ≤ (μ + δ) δ^{2k}` and `α δ^{2k+1} ≤ (δ^{2k+2} + α² δ^{2k})/2`
  have hpt : ∀ O : OGrp z, (blk B (sY x O) * (1 - blk B (sY x O))) * (blk B (sY x O) - m) ^ (2 * k)
      ≤ (Z / (2 * (2 * k + 1))) * ((1 / 2) * (blk B (sY x O) - m) ^ (2 * k + 2) +
        (α * m + α ^ 2 / 2) * (blk B (sY x O) - m) ^ (2 * k)) := by
    intro O
    set Q := blk B (sY x O)
    have hQ0 : 0 ≤ Q := blk_nonneg B _
    have hQ1 : Q ≤ 1 := blk_le_one B (hy O)
    set d := Q - m
    have hd : 0 ≤ d ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have hk0 : (0 : ℝ) < 2 * (2 * k + 1) := by positivity
    have e1 : Z / (2 * (2 * k + 1)) * α = 1 := by rw [hα]; field_simp
    have h1 : Q * (1 - Q) * d ^ (2 * k) ≤ Q * d ^ (2 * k) := by
      have : Q * (1 - Q) ≤ Q := by nlinarith
      exact mul_le_mul_of_nonneg_right this hd
    have h2 : α * (Q * d ^ (2 * k)) ≤ (1 / 2) * d ^ (2 * k + 2) +
        (α * m + α ^ 2 / 2) * d ^ (2 * k) := by
      have hQd : Q = m + d := by simp only [d]; ring
      rw [hQd]
      have : 0 ≤ d ^ (2 * k) * (d - α) ^ 2 := mul_nonneg hd (sq_nonneg _)
      have e2 : d ^ (2 * k + 2) = d ^ (2 * k) * d ^ 2 := by rw [pow_add]
      rw [e2]
      nlinarith
    calc Q * (1 - Q) * d ^ (2 * k) ≤ Q * d ^ (2 * k) := h1
      _ = Z / (2 * (2 * k + 1)) * (α * (Q * d ^ (2 * k))) := by rw [← mul_assoc, e1, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hmono := integral_mono (hI (fun t => (t * (1 - t)) * (t - m) ^ (2 * k)) (by fun_prop))
    ((hI (fun t => (Z / (2 * (2 * k + 1))) *
    ((1 / 2) * (t - m) ^ (2 * k + 2) + (α * m + α ^ 2 / 2) * (t - m) ^ (2 * k))) (by fun_prop)))
    hpt
  rw [integral_const_mul, integral_add ((hI (fun t => (1 / 2 : ℝ) * (t - m) ^ (2 * k + 2))
    (by fun_prop))) ((hI (fun t => (α * m + α ^ 2 / 2) * (t - m) ^ (2 * k)) (by fun_prop))),
    integral_const_mul, integral_const_mul] at hmono
  set M2 := ∫ O, (blk B (sY x O) - m) ^ (2 * k + 2) ∂μ
  set M0 := ∫ O, (blk B (sY x O) - m) ^ (2 * k) ∂μ
  have hM0 : 0 ≤ M0 := integral_nonneg fun O => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  -- `Z M2 = 2(2k+1) 𝔼[Q(1-Q)δ^{2k}] ≤ Z (M2/2 + (αμ + α²/2) M0)`
  have hk1 : (0 : ℝ) < 2 * (2 * k + 1) := by positivity
  have key : Z * M2 ≤ Z * ((1 / 2) * M2 + (α * m + α ^ 2 / 2) * M0) := by
    have e3 : (2 * ((2 * k + 1 : ℕ) : ℝ)) * (Z / (2 * (2 * k + 1))) = Z := by
      push_cast; field_simp
    calc Z * M2 = 2 * ((2 * k + 1 : ℕ) : ℝ) * ∫ O, (blk B (sY x O) * (1 - blk B (sY x O))) *
          (blk B (sY x O) - m) ^ (2 * k) ∂μ := h
      _ ≤ 2 * ((2 * k + 1 : ℕ) : ℝ) * (Z / (2 * (2 * k + 1)) *
          ((1 / 2) * M2 + (α * m + α ^ 2 / 2) * M0)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = Z * ((1 / 2) * M2 + (α * m + α ^ 2 / 2) * M0) := by rw [← mul_assoc, e3]
  have key2 : M2 ≤ (1 / 2) * M2 + (α * m + α ^ 2 / 2) * M0 := le_of_mul_le_mul_left key hz
  have : M2 ≤ (2 * α * m + α ^ 2) * M0 := by linarith
  calc M2 ≤ (2 * α * m + α ^ 2) * M0 := this
    _ ≤ 3 * α * m * M0 := by
      apply mul_le_mul_of_nonneg_right _ hM0
      nlinarith

/-- **The centred moment bound (A24)**: `𝔼 (Q - μ)^{2n} ≤ (12 n b / z²)^n` if `4n ≤ b`. -/
theorem sphere_centred (μ : Measure (OGrp z)) (hμ : IsOHaar μ) {x : z → ℝ}
    (hx : ∑ k, x k ^ 2 = 1) (B : Finset z) (n : ℕ) (hn : 4 * n ≤ B.card) :
    ∫ O, (blk B (sY x O) - B.card / Fintype.card z) ^ (2 * n) ∂μ ≤
      (12 * n * B.card / (Fintype.card z : ℝ) ^ 2) ^ n := by
  haveI := hμ.prob
  have hz : (0 : ℝ) < Fintype.card z := by
    have : Nonempty z := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : ∑ k, x k ^ 2 = 0 := Finset.sum_of_isEmpty _
      linarith
    exact_mod_cast Fintype.card_pos
  have key : ∀ k ≤ n, ∫ O, (blk B (sY x O) - B.card / Fintype.card z) ^ (2 * k) ∂μ ≤
      (12 * n * B.card / (Fintype.card z : ℝ) ^ 2) ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < n := by omega
      have hb : (2 * (2 * k + 1) : ℝ) ≤ B.card := by
        have : 2 * (2 * k + 1) ≤ B.card := by omega
        exact_mod_cast this
      have step := sphere_centred_step μ hμ hx B k hb
      have e : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [e]
      have hc : 3 * (2 * (2 * k + 1) / Fintype.card z) * (B.card / Fintype.card z) ≤
          12 * n * B.card / (Fintype.card z : ℝ) ^ 2 := by
        have e2 : 3 * (2 * (2 * k + 1) / Fintype.card z) * (B.card / Fintype.card z) =
            (3 * (2 * (2 * k + 1)) * B.card) / (Fintype.card z : ℝ) ^ 2 := by
          field_simp
        rw [e2]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : (3 * (2 * (2 * k + 1)) : ℝ) ≤ 12 * n := by
          have : 3 * (2 * (2 * k + 1)) ≤ 12 * n := by omega
          exact_mod_cast this
        nlinarith [(Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)]
      have hM0 : 0 ≤ ∫ O, (blk B (sY x O) - B.card / Fintype.card z) ^ (2 * k) ∂μ :=
        integral_nonneg fun O => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      calc _ ≤ _ := step
        _ ≤ (12 * n * B.card / (Fintype.card z : ℝ) ^ 2) *
            (12 * n * B.card / (Fintype.card z : ℝ) ^ 2) ^ k :=
          mul_le_mul hc (ih hk'.le) hM0 (by positivity)
        _ = _ := (pow_succ' _ k).symm
  exact key n le_rfl

end Bounds

end Walsh

end Graded
