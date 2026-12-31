import GradedSynthesis.Haar.Block
import GradedSynthesis.Haar.Transfer

/-!
# Haar estimates for the two tests of the balancing lemma

The balancing lemma here is that of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md).

Let `V` be Haar distributed on `U(z)`, `z = |X| ≥ 4`.

* **Vector test** (`haar_vec_moment`). For a unit vector `x` and a coordinate set `S` with `|S| = b`,
  `q = ‖P_S V x‖²` has `𝔼 q = b/z` (`haar_vstat_mean`: permutation invariance) and, for every
  `θ > 0`,
  `𝔼 q^m ≤ (1+θ)^{2m} (b/z)^m + 3 (1 + 1/θ)^{2m} (96 m/z)^m`.
  The second term comes from the concentration of the `1`-Lipschitz function `‖P_S V x‖`
  (`HaarM.haar_moment_le`, from the published input `meckes_concentration`). This replaces the
  exact beta moments `(b)_m/(z)_m` of its description.
* **Subspace test** (`haar_sub_moment`). For `Π = U diag(1_T) Uᴴ` (`U` unitary, `|T| ≤ b`), right
  invariance replaces `V U` by `V`. `P_S V diag(1_T)` is then dominated by a `b × b` block of `V`,
  and `Net.haar_block_moment` gives `𝔼 ‖P_S V Π‖^{2k} ≤ 7 (C_net (b + k)/z)^k`.
-/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded.Sec3

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Permutation matrices -/

/-- The coordinate permutation matrix: `(pmat σ * V) a b = V (σ a) b`. -/
def pmat (σ : X ≃ X) : Matrix X X ℂ := Matrix.of fun a c => if σ a = c then 1 else 0

lemma pmat_mulVec (σ : X ≃ X) (w : X → ℂ) (a : X) : (pmat σ *ᵥ w) a = w (σ a) := by
  simp [pmat, Matrix.mulVec, dotProduct]

lemma pmat_mem (σ : X ≃ X) : pmat σ ∈ Matrix.unitaryGroup X ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  simp only [Matrix.mul_apply, pmat, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ a)]
  · by_cases h : a = b
    · subst h; simp
    · have : σ b ≠ σ a := fun h' => h (σ.injective h').symm
      simp [this, h]
  · intro c _ hc; simp [Ne.symm hc]
  · simp

/-! ### Unitaries preserve Euclidean norms -/

lemma sumSq_mulVec_unitary {V : Matrix X X ℂ} (hV : V ∈ Matrix.unitaryGroup X ℂ) (x : X → ℂ) :
    ∑ i, ‖(V *ᵥ x) i‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 := by
  have h1 := opNorm_le_one_of_unitary hV
  have hVs : Vᴴ * V = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hV
    rwa [Matrix.star_eq_conjTranspose] at this
  have h2 : ‖Vᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact h1
  have a1 := sumSq_mulVec_le V x
  have a2 := sumSq_mulVec_le Vᴴ (V *ᵥ x)
  rw [Matrix.mulVec_mulVec, hVs, Matrix.one_mulVec] at a2
  have h1' : ‖V‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg V]
  have h2' : ‖Vᴴ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Vᴴ]
  have s1 : 0 ≤ ∑ j, ‖x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have s2 : 0 ≤ ∑ i, ‖(V *ᵥ x) i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  apply le_antisymm
  · calc _ ≤ ‖V‖ ^ 2 * ∑ j, ‖x j‖ ^ 2 := a1
      _ ≤ 1 * ∑ j, ‖x j‖ ^ 2 := mul_le_mul_of_nonneg_right h1' s1
      _ = _ := one_mul _
  · calc _ ≤ ‖Vᴴ‖ ^ 2 * ∑ i, ‖(V *ᵥ x) i‖ ^ 2 := a2
      _ ≤ 1 * ∑ i, ‖(V *ᵥ x) i‖ ^ 2 := mul_le_mul_of_nonneg_right h2' s2
      _ = _ := one_mul _

/-! ### The vector statistic -/

/-- `q = ‖P_S V x‖²`. -/
noncomputable def vstat (S : Finset X) (x : X → ℂ) (V : Matrix X X ℂ) : ℝ := ∑ i ∈ S, ‖(V *ᵥ x) i‖ ^ 2

lemma vstat_nonneg (S : Finset X) (x : X → ℂ) (V : Matrix X X ℂ) : 0 ≤ vstat S x V :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma continuous_mulVec_apply (x : X → ℂ) (i : X) :
    Continuous fun V : UGrp X => ((V : Matrix X X ℂ) *ᵥ x) i := by
  have : (fun V : UGrp X => ((V : Matrix X X ℂ) *ᵥ x) i) =
      fun V : UGrp X => ∑ j, (V : Matrix X X ℂ) i j * x j := by
    funext V; rfl
  rw [this]
  exact continuous_finsetSum _ fun j _ =>
    (continuous_subtype_val.matrix_elem i j).mul continuous_const

lemma continuous_vstat (S : Finset X) (x : X → ℂ) :
    Continuous fun V : UGrp X => vstat S x (V : Matrix X X ℂ) :=
  continuous_finsetSum _ fun i _ => ((continuous_mulVec_apply x i).norm).pow 2

/-- **Permutation invariance**: `𝔼 |(Vx)_i|² = ‖x‖²/z`. -/
theorem haar_entry_sq (μ : Measure (UGrp X)) (hμ : IsHaarProb μ) (x : X → ℂ) (i : X) :
    ∫ V : UGrp X, ‖((V : Matrix X X ℂ) *ᵥ x) i‖ ^ 2 ∂μ =
      (∑ j, ‖x j‖ ^ 2) / Fintype.card X := by
  haveI := hμ.prob
  haveI := hμ.left
  set f : X → UGrp X → ℝ := fun i V => ‖((V : Matrix X X ℂ) *ᵥ x) i‖ ^ 2 with hf
  have hcont : ∀ i, Continuous (f i) := fun i => ((continuous_mulVec_apply x i).norm).pow 2
  have hsym : ∀ i i', ∫ V, f i V ∂μ = ∫ V, f i' V ∂μ := by
    intro i i'
    let g : UGrp X := ⟨pmat (Equiv.swap i i'), pmat_mem _⟩
    rw [← integral_mul_left_eq_self (f i) g]
    congr 1
    funext V
    show ‖((pmat (Equiv.swap i i') * (V : Matrix X X ℂ)) *ᵥ x) i‖ ^ 2 =
      ‖((V : Matrix X X ℂ) *ᵥ x) i'‖ ^ 2
    rw [← Matrix.mulVec_mulVec, pmat_mulVec, Equiv.swap_apply_left]
  have htot : ∑ i, ∫ V, f i V ∂μ = ∑ j, ‖x j‖ ^ 2 := by
    rw [← integral_finset_sum _ (fun i _ => HaarM.integrable_of_cont (hcont i) μ)]
    have e : (fun V : UGrp X => ∑ i, f i V) = fun _ => ∑ j, ‖x j‖ ^ 2 := by
      funext V; exact sumSq_mulVec_unitary V.2 x
    rw [e, integral_const, probReal_univ, one_smul]
  rw [Finset.sum_congr rfl (fun i' _ => hsym i' i), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at htot
  have hz : (Fintype.card X : ℝ) ≠ 0 := by
    have : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨i⟩
    exact_mod_cast this.ne'
  rw [eq_div_iff hz, mul_comm]
  exact htot

/-- `𝔼 ‖P_S V x‖² = |S| ‖x‖²/z`. -/
theorem haar_vstat_mean (μ : Measure (UGrp X)) (hμ : IsHaarProb μ) (S : Finset X)
    (x : X → ℂ) :
    ∫ V : UGrp X, vstat S x (V : Matrix X X ℂ) ∂μ =
      S.card * (∑ j, ‖x j‖ ^ 2) / Fintype.card X := by
  haveI := hμ.prob
  unfold vstat
  rw [integral_finset_sum S (fun i _ => HaarM.integrable_of_cont
    (f := fun V : UGrp X => ‖((V : Matrix X X ℂ) *ᵥ x) i‖ ^ 2)
    (((continuous_mulVec_apply x i).norm).pow 2) μ)]
  simp only [haar_entry_sq μ hμ x]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

lemma mul_div_pow_succ {l a : ℝ} (hl : l ≠ 0) (q : ℕ) :
    l * (a / l) ^ (q + 1) = (1 / l) ^ q * a ^ (q + 1) := by
  rw [div_pow, _root_.one_div_pow, pow_succ l q]
  field_simp

/-- `(a + b)^p ≤ (1+θ)^{p−1} a^p + (1+1/θ)^{p−1} b^p` for `a, b ≥ 0`, `θ > 0`. -/
lemma add_pow_le_weighted {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 < θ) (p : ℕ) :
    (a + b) ^ p ≤ (1 + θ) ^ (p - 1) * a ^ p + (1 + 1 / θ) ^ (p - 1) * b ^ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hθ1 : (1 + θ) ≠ 0 := by positivity
  set l : ℝ := 1 / (1 + θ) with hl
  have hl0 : 0 < l := by positivity
  have h1l : 1 - l = θ / (1 + θ) := by
    rw [hl, eq_div_iff hθ1, sub_mul, one_mul, div_mul_cancel₀ _ hθ1]; ring
  have h1l0 : 0 < 1 - l := by rw [h1l]; positivity
  have hconv := (convexOn_pow (q + 1)).2 (Set.mem_Ici.2 (div_nonneg ha hl0.le))
    (Set.mem_Ici.2 (div_nonneg hb h1l0.le)) hl0.le h1l0.le (by ring)
  simp only [smul_eq_mul] at hconv
  have hl' : l ≠ 0 := hl0.ne'
  have h1l' : (1 - l) ≠ 0 := h1l0.ne'
  have e1 : l * (a / l) + (1 - l) * (b / (1 - l)) = a + b := by
    rw [mul_div_cancel₀ a hl', mul_div_cancel₀ b h1l']
  rw [e1] at hconv
  have k1 : l * (a / l) ^ (q + 1) = (1 / l) ^ q * a ^ (q + 1) := mul_div_pow_succ hl' q
  have k2 : (1 - l) * (b / (1 - l)) ^ (q + 1) = (1 / (1 - l)) ^ q * b ^ (q + 1) :=
    mul_div_pow_succ h1l' q
  have hlinv : 1 / l = 1 + θ := by rw [hl, one_div_one_div]
  have h1linv : 1 / (1 - l) = 1 + 1 / θ := by
    rw [h1l, one_div_div, add_div, div_self hθ.ne', add_comm]
  rw [k1, k2, hlinv, h1linv] at hconv
  exact hconv

/-- `|f U − f V| ≤ ‖U − V‖_F` for `f = ‖P_S V x‖`, `‖x‖ ≤ 1`. -/
lemma sqrt_vstat_lip (S : Finset X) (x : X → ℂ) (hx : ∑ j, ‖x j‖ ^ 2 ≤ 1)
    (U V : Matrix X X ℂ) :
    |Real.sqrt (vstat S x U) - Real.sqrt (vstat S x V)| ≤ fnorm (U - V) := by
  set w : Matrix X X ℂ → EuclideanSpace ℂ X :=
    fun M => WithLp.toLp 2 (fun i => if i ∈ S then (M *ᵥ x) i else 0) with hw
  have hnorm : ∀ M, Real.sqrt (vstat S x M) = ‖w M‖ := by
    intro M
    rw [EuclideanSpace.norm_eq, vstat]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    simp only [hw, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ S),
        ‖(if i ∈ S then (M *ᵥ x) i else 0)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter] at hi
      simp [hi.2]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [hi]
  rw [hnorm, hnorm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have hsub : w U - w V = WithLp.toLp 2 (fun i => if i ∈ S then ((U - V) *ᵥ x) i else 0) := by
    ext i
    simp only [hw, WithLp.ofLp_sub, Pi.sub_apply, Matrix.sub_mulVec]
    split_ifs <;> simp
  rw [hsub, EuclideanSpace.norm_eq]
  have hle : ∑ i, ‖(if i ∈ S then ((U - V) *ᵥ x) i else 0)‖ ^ 2 ≤
      ∑ i, ‖((U - V) *ᵥ x) i‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs <;> simp
  have h2 := sumSq_mulVec_le (U - V) x
  have h3 : ‖U - V‖ ≤ fnorm (U - V) := Net.norm_le_fnorm _
  have h4 : ‖U - V‖ ^ 2 * ∑ j, ‖x j‖ ^ 2 ≤ fnorm (U - V) ^ 2 := by
    have : ‖U - V‖ ^ 2 ≤ fnorm (U - V) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg ‖U - V‖, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      sq_nonneg ‖x j‖]
  refine Real.sqrt_le_iff.2 ⟨fnorm_nonneg _, ?_⟩
  linarith

/-- **Moments of the vector statistic.** -/
theorem haar_vec_moment (μ : Measure (UGrp X)) (hμ : IsHaarProb μ) (hz : 4 ≤ Fintype.card X)
    (S : Finset X) (x : X → ℂ) (hx : ∑ j, ‖x j‖ ^ 2 = 1) {θ : ℝ} (hθ : 0 < θ) (m : ℕ)
    (hm : 1 ≤ m) :
    ∫ V : UGrp X, vstat S x (V : Matrix X X ℂ) ^ m ∂μ ≤
      (1 + θ) ^ (2 * m) * (S.card / Fintype.card X) ^ m +
        3 * (1 + 1 / θ) ^ (2 * m) * (96 * m / Fintype.card X) ^ m := by
  haveI := hμ.prob
  set z : ℝ := (Fintype.card X : ℝ) with hzdef
  have hz0 : 0 < z := by rw [hzdef]; exact_mod_cast (by omega : 0 < Fintype.card X)
  set f : UGrp X → ℝ := fun V => Real.sqrt (vstat S x (V : Matrix X X ℂ)) with hf
  have hfcont : Continuous f := (continuous_vstat S x).sqrt
  have hlip : ∀ U V : UGrp X, |f U - f V| ≤ 1 * fnorm ((U : Matrix X X ℂ) - (V : Matrix X X ℂ)) :=
    fun U V => by rw [one_mul]; exact sqrt_vstat_lip S x hx.le _ _
  set c := ∫ V, f V ∂μ with hc
  have hmom := HaarM.haar_moment_le μ hμ hz f 1 zero_le_one hlip m hm
  simp only [one_pow, mul_one] at hmom
  -- `c² ≤ 𝔼 f² = |S|/z`
  have hf2 : ∫ V, f V ^ 2 ∂μ = S.card / z := by
    have e : (fun V => f V ^ 2) = fun V : UGrp X => vstat S x (V : Matrix X X ℂ) := by
      funext V; simp only [hf]; rw [Real.sq_sqrt (vstat_nonneg _ _ _)]
    rw [e, haar_vstat_mean μ hμ S x, hx, mul_one]
  have hint : Integrable f μ := HaarM.integrable_of_cont hfcont μ
  have hint2 : Integrable (fun V => f V ^ 2) μ := HaarM.integrable_of_cont (hfcont.pow 2) μ
  have hc0 : 0 ≤ c := integral_nonneg fun V => Real.sqrt_nonneg _
  have hc2 : c ^ 2 ≤ S.card / z := by
    have hvar : 0 ≤ ∫ V, (f V - c) ^ 2 ∂μ := integral_nonneg fun V => sq_nonneg _
    have hexp : ∫ V, (f V - c) ^ 2 ∂μ = ∫ V, f V ^ 2 ∂μ - c ^ 2 := by
      have e : (fun V => (f V - c) ^ 2) = fun V => (f V ^ 2 - 2 * c * f V) + c ^ 2 := by
        funext V; ring
      have hi1 : Integrable (fun V => f V ^ 2 - 2 * c * f V) μ :=
        hint2.sub (hint.const_mul (2 * c))
      have hi2 : Integrable (fun V => 2 * c * f V) μ := hint.const_mul (2 * c)
      rw [e, integral_add hi1 (integrable_const (c ^ 2)), integral_sub hint2 hi2,
        integral_const_mul, integral_const, probReal_univ, one_smul]
      ring
    linarith
  -- pointwise bound
  have hpt : ∀ V : UGrp X, vstat S x (V : Matrix X X ℂ) ^ m ≤
      (1 + θ) ^ (2 * m - 1) * c ^ (2 * m) + (1 + 1 / θ) ^ (2 * m - 1) * |f V - c| ^ (2 * m) := by
    intro V
    have hfv : f V ^ 2 = vstat S x (V : Matrix X X ℂ) := Real.sq_sqrt (vstat_nonneg _ _ _)
    have h1 : f V ≤ c + |f V - c| := by linarith [le_abs_self (f V - c)]
    have h2 : vstat S x (V : Matrix X X ℂ) ^ m = f V ^ (2 * m) := by rw [← hfv, ← pow_mul]
    rw [h2]
    calc f V ^ (2 * m) ≤ (c + |f V - c|) ^ (2 * m) :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 _
      _ ≤ _ := add_pow_le_weighted hc0 (abs_nonneg _) hθ (2 * m)
  have hint3 : Integrable (fun V => |f V - c| ^ (2 * m)) μ :=
    HaarM.integrable_of_cont (((hfcont.sub continuous_const).abs).pow _) μ
  calc ∫ V, vstat S x (V : Matrix X X ℂ) ^ m ∂μ
      ≤ ∫ V, ((1 + θ) ^ (2 * m - 1) * c ^ (2 * m) +
          (1 + 1 / θ) ^ (2 * m - 1) * |f V - c| ^ (2 * m)) ∂μ :=
        integral_mono (HaarM.integrable_of_cont ((continuous_vstat S x).pow m) μ)
          ((integrable_const _).add (hint3.const_mul _)) hpt
    _ = (1 + θ) ^ (2 * m - 1) * c ^ (2 * m) +
          (1 + 1 / θ) ^ (2 * m - 1) * ∫ V, |f V - c| ^ (2 * m) ∂μ := by
        rw [integral_add (integrable_const _) (hint3.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]
    _ ≤ (1 + θ) ^ (2 * m) * (S.card / z) ^ m +
          3 * (1 + 1 / θ) ^ (2 * m) * (96 * m / z) ^ m := by
        have hθ1 : 1 ≤ 1 + θ := by linarith
        have hθ2 : 1 ≤ 1 + 1 / θ := by have : 0 < 1 / θ := by positivity
                                       linarith
        have hcm : c ^ (2 * m) ≤ (S.card / z) ^ m := by
          rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hc2 m
        have hp1 : (1 + θ) ^ (2 * m - 1) ≤ (1 + θ) ^ (2 * m) :=
          pow_le_pow_right₀ hθ1 (by omega)
        have hp2 : (1 + 1 / θ) ^ (2 * m - 1) ≤ (1 + 1 / θ) ^ (2 * m) :=
          pow_le_pow_right₀ hθ2 (by omega)
        have hJ0 : 0 ≤ ∫ V, |f V - c| ^ (2 * m) ∂μ :=
          integral_nonneg fun V => pow_nonneg (abs_nonneg _) _
        have hS0 : 0 ≤ (S.card / z : ℝ) ^ m := by positivity
        have t1 : (1 + θ) ^ (2 * m - 1) * c ^ (2 * m) ≤ (1 + θ) ^ (2 * m) * (S.card / z) ^ m :=
          mul_le_mul hp1 hcm (pow_nonneg hc0 _) (by positivity)
        have t2 : (1 + 1 / θ) ^ (2 * m - 1) * ∫ V, |f V - c| ^ (2 * m) ∂μ ≤
            (1 + 1 / θ) ^ (2 * m) * (3 * (96 * m / z) ^ m) :=
          mul_le_mul hp2 hmom hJ0 (by positivity)
        linarith

/-! ### The subspace test -/

/-- The diagonal projection onto a coordinate set. -/
def dproj (T : Finset X) : Matrix X X ℂ := Matrix.diagonal fun a => if a ∈ T then 1 else 0

/-- `‖M U‖ = ‖M‖` for unitary `U`. -/
lemma norm_mul_unitary {M U : Matrix X X ℂ} (hU : U ∈ Matrix.unitaryGroup X ℂ) :
    ‖M * U‖ = ‖M‖ := by
  have h1 := opNorm_le_one_of_unitary hU
  have hUs : U * Uᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).1 hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have h2 : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact h1
  apply le_antisymm
  · calc ‖M * U‖ ≤ ‖M‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖M‖ := mul_one _
  · calc ‖M‖ = ‖M * U * Uᴴ‖ := by rw [Matrix.mul_assoc, hUs, Matrix.mul_one]
      _ ≤ ‖M * U‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖M * U‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖M * U‖ := mul_one _

/-- A matrix supported on rows `range e₁` and columns `T ⊆ range e₂` is dominated by the block. -/
lemma norm_dproj_mul_dproj_le {b : ℕ} (S T : Finset X) (e₁ e₂ : Fin b → X)
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂) (hS : ∀ a ∈ S, ∃ j, e₁ j = a)
    (hT : ∀ a ∈ T, ∃ j, e₂ j = a) (V : Matrix X X ℂ) :
    ‖dproj S * V * dproj T‖ ≤ ‖V.submatrix e₁ e₂‖ := by
  apply opNorm_le_of_sumSq (norm_nonneg _)
  intro v
  set w : Fin b → ℂ := fun j => if e₂ j ∈ T then v (e₂ j) else 0 with hw
  have hent : ∀ a c, (dproj S * V * dproj T) a c =
      if a ∈ S then (if c ∈ T then V a c else 0) else 0 := by
    intro a c
    simp only [dproj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    split_ifs <;> simp
  have hrow : ∀ a, ((dproj S * V * dproj T) *ᵥ v) a =
      if a ∈ S then ∑ c ∈ T, V a c * v c else 0 := by
    intro a
    simp only [Matrix.mulVec, dotProduct, hent]
    split_ifs with ha
    · simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    · simp
  have hblock : ∀ a ∈ S, ∀ j, e₁ j = a →
      (∑ c ∈ T, V a c * v c) = ((V.submatrix e₁ e₂) *ᵥ w) j := by
    intro a ha j hj
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, hw]
    rw [← hj]
    -- reindex the sum over `T` by `e₂`
    have : ∑ c ∈ T, V (e₁ j) c * v c =
        ∑ i : Fin b, if e₂ i ∈ T then V (e₁ j) (e₂ i) * v (e₂ i) else 0 := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun i _ => e₂ i) ?_ ?_ ?_ ?_).symm
      · intro i hi; simpa using hi
      · intro i _ i' _ h; exact h₂ h
      · intro c hc
        obtain ⟨i, hi⟩ := hT c hc
        exact ⟨i, by simp [hi, hc], hi⟩
      · intro i _; rfl
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  calc ∑ a, ‖((dproj S * V * dproj T) *ᵥ v) a‖ ^ 2
      = ∑ a ∈ S, ‖∑ c ∈ T, V a c * v c‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
        have h0 : ∑ a ∈ Finset.univ.filter (fun a => a ∉ S),
            ‖((dproj S * V * dproj T) *ᵥ v) a‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun a ha => by
            simp only [Finset.mem_filter] at ha; rw [hrow, if_neg ha.2]; simp
        rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hrow, if_pos ha]
    _ = ∑ a ∈ S.attach, ‖((V.submatrix e₁ e₂) *ᵥ w) (Classical.choose (hS a.1 a.2))‖ ^ 2 := by
        rw [← Finset.sum_attach]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hblock a.1 a.2 _ (Classical.choose_spec (hS a.1 a.2))]
    _ ≤ ∑ j, ‖((V.submatrix e₁ e₂) *ᵥ w) j‖ ^ 2 := by
        rw [← Finset.sum_image (f := fun j => ‖((V.submatrix e₁ e₂) *ᵥ w) j‖ ^ 2)]
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => sq_nonneg _)
        · intro a _ a' _ h
          have e1 := Classical.choose_spec (hS a.1 a.2)
          have e2 := Classical.choose_spec (hS a'.1 a'.2)
          have h' : Classical.choose (hS a.1 a.2) = Classical.choose (hS a'.1 a'.2) := h
          exact Subtype.ext (by rw [← e1, ← e2, h'])
    _ ≤ ‖V.submatrix e₁ e₂‖ ^ 2 * ∑ j, ‖w j‖ ^ 2 := sumSq_mulVec_le _ _
    _ ≤ ‖V.submatrix e₁ e₂‖ ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        calc ∑ j, ‖w j‖ ^ 2 = ∑ j ∈ Finset.univ.filter (fun j => e₂ j ∈ T), ‖v (e₂ j)‖ ^ 2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [hw]; split_ifs <;> simp
          _ = ∑ a ∈ (Finset.univ.filter (fun j => e₂ j ∈ T)).image e₂, ‖v a‖ ^ 2 :=
              (Finset.sum_image (f := fun a => ‖v a‖ ^ 2) fun i _ i' _ h => h₂ h).symm
          _ ≤ ∑ a, ‖v a‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => sq_nonneg _)

/-- Every Haar entry has mean zero (left multiplication by `−1`). -/
lemma haar_entry_mean (μ : Measure (UGrp X)) (hμ : IsHaarProb μ) (a c : X) :
    ∫ V : UGrp X, (V : Matrix X X ℂ) a c ∂μ = 0 := by
  haveI := hμ.left
  have hneg : (-1 : Matrix X X ℂ) ∈ Matrix.unitaryGroup X ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; simp
  let g : UGrp X := ⟨-1, hneg⟩
  have h := integral_mul_left_eq_self (μ := μ) (fun V : UGrp X => (V : Matrix X X ℂ) a c) g
  have e : (fun V : UGrp X => ((g * V : UGrp X) : Matrix X X ℂ) a c) =
      fun V : UGrp X => -((V : Matrix X X ℂ) a c) := by
    funext V
    show ((-1 : Matrix X X ℂ) * (V : Matrix X X ℂ)) a c = _
    simp
  rw [e, integral_neg] at h
  have : (2 : ℂ) * ∫ V : UGrp X, (V : Matrix X X ℂ) a c ∂μ = 0 := by
    rw [two_mul]; nth_rewrite 1 [← h]; ring
  simpa using this

/-- **Moments of the subspace statistic**: `𝔼 ‖P_S V Π‖^{2k} ≤ 7 (C_net (b + k)/z)^k` for
`Π = U diag(1_T) Uᴴ`, `|S| = b`, `|T| ≤ b`. -/
theorem haar_sub_moment (μ : Measure (UGrp X)) (hμ : IsHaarProb μ) (hz : 4 ≤ Fintype.card X)
    (S T : Finset X) {b : ℕ} (hb : 1 ≤ b) (hS : S.card = b) (hT : T.card ≤ b)
    (U : Matrix X X ℂ) (hU : U ∈ Matrix.unitaryGroup X ℂ) (k : ℕ) (hk : 1 ≤ k) :
    ∫ V : UGrp X, ‖dproj S * (V : Matrix X X ℂ) * (U * dproj T * Uᴴ)‖ ^ (2 * k) ∂μ ≤
      7 * (Net.Cnet * (b + k) / Fintype.card X) ^ k := by
  haveI := hμ.prob
  haveI := hμ.right
  -- enlarge `T` to `b` coordinates
  have hbz : b ≤ Fintype.card X := by rw [← hS]; exact Finset.card_le_univ S
  obtain ⟨T', hTT', -, hT'⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T) hT
    (by simpa using hbz)
  let e₁ : Fin b → X := fun j => (S.equivFin.symm (Fin.cast hS.symm j) : X)
  let e₂ : Fin b → X := fun j => (T'.equivFin.symm (Fin.cast hT'.symm j) : X)
  have h₁ : Function.Injective e₁ := fun j j' h => by
    have := Subtype.ext h
    simpa using S.equivFin.symm.injective this
  have h₂ : Function.Injective e₂ := fun j j' h => by
    have := Subtype.ext h
    simpa using T'.equivFin.symm.injective this
  have hS1 : ∀ a ∈ S, ∃ j, e₁ j = a := fun a ha =>
    ⟨Fin.cast hS (S.equivFin ⟨a, ha⟩), by simp [e₁]⟩
  have hT1 : ∀ a ∈ T, ∃ j, e₂ j = a := fun a ha =>
    ⟨Fin.cast hT' (T'.equivFin ⟨a, hTT' ha⟩), by simp [e₂]⟩
  -- remove `Uᴴ`, then `U` by right invariance
  have hUs : Uᴴ ∈ Matrix.unitaryGroup X ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
  have e1 : ∀ V : UGrp X, ‖dproj S * (V : Matrix X X ℂ) * (U * dproj T * Uᴴ)‖ =
      ‖dproj S * ((V : Matrix X X ℂ) * U) * dproj T‖ := by
    intro V
    rw [show dproj S * (V : Matrix X X ℂ) * (U * dproj T * Uᴴ) =
      dproj S * ((V : Matrix X X ℂ) * U) * dproj T * Uᴴ by simp only [Matrix.mul_assoc],
      norm_mul_unitary hUs]
  simp only [e1]
  let u : UGrp X := ⟨U, hU⟩
  have hinv := integral_mul_right_eq_self (μ := μ)
    (fun V : UGrp X => ‖dproj S * (V : Matrix X X ℂ) * dproj T‖ ^ (2 * k)) u
  have e2 : (fun V : UGrp X => ‖dproj S * ((V : Matrix X X ℂ) * U) * dproj T‖ ^ (2 * k)) =
      fun V => ‖dproj S * ((V * u : UGrp X) : Matrix X X ℂ) * dproj T‖ ^ (2 * k) := rfl
  rw [e2, hinv]
  -- dominate by the block and apply the block moment bound
  have hcard : 1 ≤ Fintype.card (Fin b) := by simpa using hb
  have hblk := Net.haar_block_moment μ hμ hz hcard e₁ e₂ h₁ h₂ (fun V => (V : Matrix X X ℂ))
    (fun a c => haar_entry_mean μ hμ a c) zero_le_one (fun U V => by rw [one_mul]) k hk
  simp only [Fintype.card_fin, one_pow, mul_one] at hblk
  have hcont1 : Continuous fun V : UGrp X => ‖dproj S * (V : Matrix X X ℂ) * dproj T‖ ^ (2 * k) :=
    (((continuous_const.mul continuous_subtype_val).mul continuous_const).norm).pow _
  have hcont2 : Continuous fun V : UGrp X => ‖(V : Matrix X X ℂ).submatrix e₁ e₂‖ ^ (2 * k) := by
    refine (Continuous.norm ?_).pow _
    exact continuous_subtype_val.matrix_submatrix e₁ e₂
  refine le_trans (integral_mono (HaarM.integrable_of_cont hcont1 μ)
    (HaarM.integrable_of_cont hcont2 μ) fun V => ?_) hblk
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_dproj_mul_dproj_le S T e₁ e₂ h₁ h₂ hS1 hT1 _) _

end Graded.Sec3
