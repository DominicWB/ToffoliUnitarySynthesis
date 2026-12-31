import GradedSynthesis.Closures.Concentration.RoundingTail
import GradedSynthesis.Round.Accept

/-!
# The rounding errors of the recursion from the general concentration lemma (Section 5.5)

For a fixed tree of unitary bases, list the real and imaginary parts of the rounding errors at all
the leaves below a node of height `h` as a real vector `ξ`. Its components are independent, have
mean zero and lie in intervals of length `g`. Each subdivision permutes the entries of the blocks,
changes the two bases, which preserves the Frobenius norm, and multiplies by `α` (Eq. (141)).
Hence the contribution `X` of the leaves below the node has real and imaginary parts
`ζ O ξ` with `O` real orthogonal and `ζ = ∏ α = (λ_h / λ_0) √(b / z_h)` (Eqs. (142) and (143)),
and Lemma 5.5 applies to it.

* `rounding_tail_finite`: Lemma 5.5 for a finite probability law.
* `lx_vec`: the real and imaginary parts of the leaf contribution of a node are `ζ O ξ`.
* `node_tail`: `Pr{‖X‖ > λ/8} ≤ e^{-z}` at every internal node (Eq. (145)).
* `bad_le`: the union bound over the internal nodes (Eq. (146)).
* `root_within`, `root_error`, `round_root`, `progBlock_within`: the error at the root,
  Eq. (89) of Proposition 5.1.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Graded.Paper.RoundingRoot

open Sec5 hiding Good
open Round RoundingTail

/-! ### Finite probability laws -/

section FiniteLaw

variable {Ω n κ : Type*} [Fintype Ω] [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- **Lemma 5.5 for a finite probability law.** -/
theorem rounding_tail_finite (μ : FinLaw Ω) (hz : 0 < Fintype.card n) {ζ g : ℝ} (hζ : 0 < ζ)
    (hg : 0 < g) {ξ : κ → Ω → ℝ} (hInd : μ.Indep ξ) (hMean : ∀ k, μ.E (ξ k) = 0)
    (hInt : ∀ k, ∃ a b : ℝ, b - a ≤ g ∧ ∀ ω, ξ k ω ∈ Set.Icc a b)
    {O : Matrix κ κ ℝ} (hO : O ∈ Matrix.orthogonalGroup κ ℝ) (e : κ ≃ n × n × Bool)
    {X : Ω → Matrix n n ℂ} (hX : ∀ ω, vecR (X ω) ∘ e = ζ • (O *ᵥ fun k => ξ k ω)) :
    μ.P {ω | 8 * g * ζ * Real.sqrt (Fintype.card n) < ‖X ω‖} ≤
      Real.exp (-(Fintype.card n : ℝ)) := by
  classical
  letI : MeasurableSpace Ω := ⊤
  haveI : DiscreteMeasurableSpace Ω := ⟨fun _ => trivial⟩
  set ν : Measure Ω := ∑ ω, ENNReal.ofReal (μ.w ω) • Measure.dirac ω with hν
  have hset : ∀ s : Set Ω, ν s = ENNReal.ofReal (μ.P s) := by
    intro s
    rw [hν, Measure.finsetSum_apply, FinLaw.P_eq_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSet.of_discrete), smul_eq_mul]
      by_cases h : ω ∈ s <;> simp [h]
    · intro ω _
      split_ifs
      exacts [μ.nonneg ω, le_rfl]
  have hreal : ∀ s : Set Ω, ν.real s = μ.P s := fun s => by
    rw [Measure.real, hset, ENNReal.toReal_ofReal (μ.P_nonneg s)]
  have huniv : μ.P Set.univ = 1 := by
    rw [FinLaw.P_eq_sum]; simpa using μ.sum_one
  haveI : IsProbabilityMeasure ν := ⟨by rw [hset, huniv, ENNReal.ofReal_one]⟩
  have hint : ∀ f : Ω → ℝ, ∫ ω, f ω ∂ν = μ.E f := by
    intro f
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hreal, smul_eq_mul, FinLaw.P_eq_sum]
    simp
  have hind : iIndepFun ξ ν := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    let f : κ → ℝ → ℝ := fun k x => if k ∈ S then (if x ∈ sets k then 1 else 0) else 1
    have hE : ∀ k, μ.E (fun ω => f k (ξ k ω)) = if k ∈ S then μ.P (ξ k ⁻¹' sets k) else 1 := by
      intro k
      by_cases hk : k ∈ S
      · simp only [f, hk, if_true]
        rw [FinLaw.P_eq_E]
        rfl
      · simp only [f, hk, if_false, FinLaw.E_const]
    have hprod : μ.P (⋂ k ∈ S, ξ k ⁻¹' sets k) = ∏ k ∈ S, μ.P (ξ k ⁻¹' sets k) := by
      have h := hInd f
      simp_rw [hE] at h
      rw [Finset.prod_ite_mem, Finset.univ_inter] at h
      rw [← h, FinLaw.P_eq_E]
      congr 1
      funext ω
      by_cases hω : ω ∈ ⋂ k ∈ S, ξ k ⁻¹' sets k
      · rw [if_pos hω, eq_comm]
        refine Finset.prod_eq_one fun k _ => ?_
        by_cases hk : k ∈ S
        · have : ξ k ω ∈ sets k := by simpa using Set.mem_iInter₂.1 hω k hk
          simp [f, hk, this]
        · simp [f, hk]
      · rw [if_neg hω, eq_comm]
        simp only [Set.mem_iInter, not_forall] at hω
        obtain ⟨k, hk, hk'⟩ := hω
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        have : ξ k ω ∉ sets k := hk'
        simp [f, hk, this]
    rw [hset, hprod, ENNReal.ofReal_prod_of_nonneg fun k _ => μ.P_nonneg _]
    exact Finset.prod_congr rfl fun k _ => (hset _).symm
  rw [← hreal]
  refine rounding_tail_of_labels hz hζ hg hind (fun k => Measurable.of_discrete)
    (fun k => by rw [hint]; exact hMean k) (fun k => ?_) hO e hX
  obtain ⟨a, b, hab, h⟩ := hInt k
  exact ⟨a, b, hab, Filter.Eventually.of_forall h⟩

omit [Fintype n] [DecidableEq n] in
/-- A real square matrix that preserves the Euclidean norm is orthogonal. -/
lemma mem_orthogonalGroup_of_norm {O : Matrix κ κ ℝ}
    (h : ∀ v : κ → ℝ, ∑ k, (O *ᵥ v) k ^ 2 = ∑ k, v k ^ 2) : O ∈ Matrix.orthogonalGroup κ ℝ := by
  have hsq : ∀ v : κ → ℝ, (O *ᵥ v) ⬝ᵥ (O *ᵥ v) = v ⬝ᵥ v := fun v => by
    simpa only [dotProduct, ← sq] using h v
  have hpol : ∀ v w : κ → ℝ, (O *ᵥ v) ⬝ᵥ (O *ᵥ w) = v ⬝ᵥ w := by
    intro v w
    have h1 := hsq (v + w)
    simp only [mulVec_add, add_dotProduct, dotProduct_add] at h1
    have h2 := dotProduct_comm (O *ᵥ w) (O *ᵥ v)
    have h3 := dotProduct_comm w v
    linarith [hsq v, hsq w]
  have hOO : Oᵀ * O = 1 := by
    ext i j
    have h1 := hpol (Pi.single i 1) (Pi.single j 1)
    rw [mulVec_single_one, mulVec_single_one, dotProduct_single, mul_one, Pi.single_apply] at h1
    rw [Matrix.one_apply]
    exact h1.trans (if_congr eq_comm rfl rfl)
  exact (Matrix.mem_orthogonalGroup_iff' _ _).2 hOO

end FiniteLaw

/-! ### The leaves below a node -/

variable (sh : Shape)

/-- The real coordinates of all the leaves below a node of height `h`: a cell at each
subdivision, then an entry of the leaf and its real or imaginary part. -/
abbrev Leaves : ℕ → Type
  | 0 => LQ sh
  | h + 1 => Cell sh h × Leaves h

/-- The leaf coordinates form a finite type. -/
@[reducible] def Leaves.instFintype : (h : ℕ) → Fintype (Leaves sh h)
  | 0 => inferInstanceAs (Fintype (LQ sh))
  | h + 1 =>
    letI := Leaves.instFintype h
    inferInstanceAs (Fintype (Cell sh h × Leaves sh h))

instance (h : ℕ) : Fintype (Leaves sh h) := Leaves.instFintype sh h

/-- Equality of leaf coordinates is decidable. -/
@[reducible] def Leaves.instDecEq : (h : ℕ) → DecidableEq (Leaves sh h)
  | 0 => inferInstanceAs (DecidableEq (LQ sh))
  | h + 1 =>
    letI := Leaves.instDecEq h
    inferInstanceAs (DecidableEq (Cell sh h × Leaves sh h))

instance (h : ℕ) : DecidableEq (Leaves sh h) := Leaves.instDecEq sh h

/-- Arranging the blocks into an array permutes their entries: the position in the matrix of the
node of each leaf coordinate below it. -/
def position : (h : ℕ) → Leaves sh h ≃ Ix sh h × Ix sh h × Bool
  | 0 => Equiv.refl _
  | h + 1 =>
    { toFun := fun p => ((p.1.1, (position h p.2).1), (p.1.2, (position h p.2).2.1),
        (position h p.2).2.2)
      invFun := fun q => ((q.1.1, q.2.1.1), (position h).symm (q.1.2, q.2.1.2, q.2.2))
      left_inv := fun p => by
        simp only [Prod.mk.eta, Equiv.symm_apply_apply]
      right_inv := fun q => by
        simp only [Equiv.apply_symm_apply] }

variable {sh} {cb : ℕ → ℕ}

/-- The rounding errors at the leaves below a node, listed by leaf coordinate. -/
noncomputable def leafErr (g : ℝ) (al : ℕ → ℝ) :
    (h : ℕ) → Bases sh cb h → Mat sh h → Om sh h → Leaves sh h → ℝ
  | 0, _, A, ω => fun q => lerr g A q (ω q)
  | h + 1, B, A, ω => fun p => leafErr g al h (B.2 p.1) (tgt al B.1 A p.1) (ω p.1) p.2

/-- The matrix obtained at a node by propagating leaf errors `v` through the linear maps
`V† α [·] W` of the subdivisions below it. -/
noncomputable def propagate (al : ℕ → ℝ) : (h : ℕ) → Bases sh cb h → (Leaves sh h → ℝ) → Mat sh h
  | 0, _, v => Matrix.of fun a a' => ⟨v (a, a', false), v (a, a', true)⟩
  | h + 1, B, v =>
    (B.1.V)ᴴ * ((al h : ℂ) • asm fun c => propagate al h (B.2 c) fun k => v (c, k)) * B.1.W

lemma lx_eq_propagate (g : ℝ) (al : ℕ → ℝ) : ∀ (h : ℕ) (B : Bases sh cb h) (A : Mat sh h)
    (ω : Om sh h), lx g al h B A ω = propagate al h B (leafErr g al h B A ω)
  | 0, _, A, ω => rnd_sub_eq A ω
  | h + 1, B, A, ω => by
    simp only [lx, propagate, leafErr]
    congr 4
    funext c
    exact lx_eq_propagate g al h (B.2 c) _ (ω c)

lemma propagate_add (al : ℕ → ℝ) : ∀ (h : ℕ) (B : Bases sh cb h) (v w : Leaves sh h → ℝ),
    propagate al h B (v + w) = propagate al h B v + propagate al h B w
  | 0, _, v, w => by
    ext a a'
    apply Complex.ext <;> simp [propagate]
  | h + 1, B, v, w => by
    have e : (asm fun c => propagate al h (B.2 c) fun k => (v + w) (c, k)) =
        (asm fun c => propagate al h (B.2 c) fun k => v (c, k)) +
          asm fun c => propagate al h (B.2 c) fun k => w (c, k) := by
      ext p q
      have h1 := propagate_add al h (B.2 (p.1, q.1)) (fun k => v ((p.1, q.1), k))
        (fun k => w ((p.1, q.1), k))
      exact congrFun (congrFun h1 p.2) q.2
    simp only [propagate, e, smul_add, Matrix.mul_add, Matrix.add_mul]

lemma propagate_smul (al : ℕ → ℝ) (r : ℝ) : ∀ (h : ℕ) (B : Bases sh cb h) (v : Leaves sh h → ℝ),
    propagate al h B (r • v) = (r : ℂ) • propagate al h B v
  | 0, _, v => by
    ext a a'
    apply Complex.ext <;> simp [propagate]
  | h + 1, B, v => by
    have e : (asm fun c => propagate al h (B.2 c) fun k => (r • v) (c, k)) =
        (r : ℂ) • asm fun c => propagate al h (B.2 c) fun k => v (c, k) := by
      ext p q
      have h1 := propagate_smul al r h (B.2 (p.1, q.1)) (fun k => v ((p.1, q.1), k))
      exact congrFun (congrFun h1 p.2) q.2
    simp only [propagate, e, smul_comm (al h : ℂ) (r : ℂ), Matrix.mul_smul, Matrix.smul_mul]

/-- The product `ζ` of the coefficients `α` of the linear terms below height `h` (Eq. (143)). -/
noncomputable def pathCoef (al : ℕ → ℝ) (h : ℕ) : ℝ := ∏ i ∈ Finset.range h, al i

/-- Changing both bases preserves the Frobenius norm. -/
lemma fnorm_conj {n : Type*} [Fintype n] [DecidableEq n] {V W : Matrix n n ℂ}
    (hV : V ∈ unitaryGroup n ℂ) (hW : W ∈ unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    fnorm (Vᴴ * M * W) = fnorm M := by
  have hle : ∀ {V W : Matrix n n ℂ}, V ∈ unitaryGroup n ℂ → W ∈ unitaryGroup n ℂ →
      ∀ M : Matrix n n ℂ, fnorm (Vᴴ * M * W) ≤ fnorm M := by
    intro V W hV hW M
    have h1 : ‖Vᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact opNorm_le_one_of_unitary hV
    have h2 : ‖W‖ ≤ 1 := opNorm_le_one_of_unitary hW
    have h3 := fnorm_nonneg M
    calc fnorm (Vᴴ * M * W) ≤ fnorm (Vᴴ * M) * ‖W‖ := fnorm_mul_le_right _ _
      _ ≤ ‖Vᴴ‖ * fnorm M * ‖W‖ := by gcongr; exact fnorm_mul_le_left _ _
      _ ≤ 1 * fnorm M * 1 := by gcongr
      _ = fnorm M := by ring
  refine le_antisymm (hle hV hW M) ?_
  have hV' : Vᴴ ∈ unitaryGroup n ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
  have hW' : Wᴴ ∈ unitaryGroup n ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hW
  have h := hle hV' hW' (Vᴴ * M * W)
  have e : Vᴴᴴ * (Vᴴ * M * W) * Wᴴ = M := by
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_right hV,
      Matrix.one_mul, Matrix.mul_assoc, unitary_right hW, Matrix.mul_one]
  rwa [e] at h

/-- **The propagated errors have norm `ζ ‖v‖`** (Eq. (141) at every subdivision). -/
lemma sum_vecR_propagate_sq (al : ℕ → ℝ) : ∀ (h : ℕ) (B : Bases sh cb h), Uni h B →
    ∀ v : Leaves sh h → ℝ,
      ∑ p, vecR (propagate al h B v) p ^ 2 = pathCoef al h ^ 2 * ∑ k, v k ^ 2
  | 0, _, _, v => by
    simp only [pathCoef, Finset.range_zero, Finset.prod_empty, one_pow, one_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨a, a', b⟩ := p
    cases b <;> rfl
  | h + 1, B, hU, v => by
    have ih := fun c => sum_vecR_propagate_sq al h (B.2 c) (hU.2.2 c) fun k => v (c, k)
    have e1 : ∑ p, vecR (propagate al (h + 1) B v) p ^ 2 =
        fnorm ((al h : ℂ) • asm fun c => propagate al h (B.2 c) fun k => v (c, k)) ^ 2 := by
      rw [sum_vecR_sq, ← fnorm_sq]
      exact congrArg (· ^ 2) (fnorm_conj hU.1 hU.2.1 _)
    have e2 : fnorm (asm fun c => propagate al h (B.2 c) fun k => v (c, k)) ^ 2 =
        ∑ c, ∑ p, vecR (propagate al h (B.2 c) fun k => v (c, k)) p ^ 2 := by
      simp_rw [sum_vecR_sq]
      rw [fnorm_sq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    have e3 : ∑ k, v k ^ 2 = ∑ c, ∑ k, v (c, k) ^ 2 := Fintype.sum_prod_type _
    have e4 : pathCoef al (h + 1) = pathCoef al h * al h := Finset.prod_range_succ _ _
    rw [e1, fnorm_smul, mul_pow, e2]
    simp_rw [ih]
    rw [← Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs, e3, e4]
    ring

/-- **Eq. (142)**: for unitary bases and nonzero coefficients the real and imaginary parts of the
leaf contribution of a node are `ζ O ξ`, with `O` a real orthogonal matrix fixed by the bases and
`ξ` the vector of rounding errors at the leaves below the node. -/
theorem lx_vec {al : ℕ → ℝ} {h : ℕ} (hal : pathCoef al h ≠ 0) (B : Bases sh cb h)
    (hU : Uni h B) :
    ∃ O ∈ Matrix.orthogonalGroup (Leaves sh h) ℝ, ∀ (g : ℝ) (A : Mat sh h) (ω : Om sh h),
      vecR (lx g al h B A ω) ∘ position sh h =
        pathCoef al h • (O *ᵥ fun k => leafErr g al h B A ω k) := by
  let L : (Leaves sh h → ℝ) →ₗ[ℝ] (Leaves sh h → ℝ) :=
    { toFun := fun v k => (pathCoef al h)⁻¹ * vecR (propagate al h B v) (position sh h k)
      map_add' := fun v w => by
        funext k
        rw [propagate_add, Pi.add_apply, ← mul_add]
        congr 1
        unfold vecR
        split_ifs <;> simp
      map_smul' := fun r v => by
        funext k
        rw [propagate_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]
        congr 1
        unfold vecR
        split_ifs <;> simp }
  have hL : ∀ v k, (LinearMap.toMatrix' L *ᵥ v) k =
      (pathCoef al h)⁻¹ * vecR (propagate al h B v) (position sh h k) := fun v k => by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  refine ⟨LinearMap.toMatrix' L, mem_orthogonalGroup_of_norm fun v => ?_, fun g A ω => ?_⟩
  · simp_rw [hL, mul_pow]
    rw [← Finset.mul_sum, Equiv.sum_comp (position sh h) fun p => vecR (propagate al h B v) p ^ 2,
      sum_vecR_propagate_sq al h B hU, ← mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hal), one_mul]
  · funext k
    rw [Pi.smul_apply, smul_eq_mul, hL, ← mul_assoc, mul_inv_cancel₀ hal, one_mul,
      lx_eq_propagate]
    rfl

/-! ### The law of the leaf errors -/

/-- The rounding errors at the leaves below a node are independent. -/
theorem indep_leafErr (g : ℝ) (al : ℕ → ℝ) : ∀ (h : ℕ) (B : Bases sh cb h) (A : Mat sh h),
    (law g al h B A).Indep fun k ω => leafErr g al h B A ω k
  | 0, _, A => fun f => by
    have h1 := FinLaw.E_pi_prod (fun q => bern (Int.fract (coord A q / g)))
      (fun q b => f q (lerr g A q b))
    refine h1.trans (Finset.prod_congr rfl fun q _ => ?_)
    exact (FinLaw.E_pi_apply (fun q => bern (Int.fract (coord A q / g))) q
      (fun b => f q (lerr g A q b))).symm
  | h + 1, B, A => fun f => by
    have ih := fun c => indep_leafErr g al h (B.2 c) (tgt al B.1 A c)
    have h1 := FinLaw.E_pi_prod (fun c : Cell sh h => law g al h (B.2 c) (tgt al B.1 A c))
      (fun c ω => ∏ k, f (c, k) (leafErr g al h (B.2 c) (tgt al B.1 A c) ω k))
    have e : (fun ω : Om sh (h + 1) => ∏ p, f p (leafErr g al (h + 1) B A ω p)) =
        fun ω => ∏ c, ∏ k, f (c, k) (leafErr g al h (B.2 c) (tgt al B.1 A c) (ω c) k) := by
      funext ω
      exact Fintype.prod_prod_type _
    rw [e]
    refine h1.trans ?_
    refine Eq.trans ?_ (Fintype.prod_prod_type _).symm
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [ih c (fun k => f (c, k))]
    refine Finset.prod_congr rfl fun k _ => ?_
    exact (FinLaw.E_pi_apply (fun c : Cell sh h => law g al h (B.2 c) (tgt al B.1 A c)) c
      (fun ω => f (c, k) (leafErr g al h (B.2 c) (tgt al B.1 A c) ω k))).symm

/-- Unbiased rounding: every leaf error has mean zero. -/
theorem E_leafErr {g : ℝ} (hg : 0 < g) (al : ℕ → ℝ) : ∀ (h : ℕ) (B : Bases sh cb h)
    (A : Mat sh h) (k : Leaves sh h), (law g al h B A).E (fun ω => leafErr g al h B A ω k) = 0
  | 0, _, A, q => (FinLaw.E_pi_apply (fun q => bern (Int.fract (coord A q / g))) q
      (lerr g A q)).trans (by unfold lerr; exact bern_E_rv_sub hg _)
  | h + 1, B, A, p => (FinLaw.E_pi_apply
      (fun c : Cell sh h => law g al h (B.2 c) (tgt al B.1 A c)) p.1
      (fun ω => leafErr g al h (B.2 p.1) (tgt al B.1 A p.1) ω p.2)).trans
        (E_leafErr hg al h (B.2 p.1) _ p.2)

/-- Every leaf error lies in an interval of length `g`. -/
theorem leafErr_mem_Icc {g : ℝ} (hg : 0 < g) (al : ℕ → ℝ) : ∀ (h : ℕ) (B : Bases sh cb h)
    (A : Mat sh h) (k : Leaves sh h),
    ∃ a b : ℝ, b - a ≤ g ∧ ∀ ω, leafErr g al h B A ω k ∈ Set.Icc a b
  | 0, _, A, q => ⟨_, _, by linarith, fun ω => rv_sub_mem_Icc hg (coord A q) (ω q)⟩
  | h + 1, B, A, p => by
    obtain ⟨a, b, hab, hmem⟩ := leafErr_mem_Icc hg al h (B.2 p.1) (tgt al B.1 A p.1) p.2
    exact ⟨a, b, hab, fun ω => hmem (ω p.1)⟩

/-! ### The tail at a node -/

variable {g : ℝ} {al lamH : ℕ → ℝ}

/-- **Eq. (143)**: `ζ_h = (λ_h / λ_0) √(b / z_h)`, written without division. -/
lemma pathCoef_mul_sqrt : ∀ {h : ℕ},
    (∀ h' < h, al h' * Real.sqrt (sh.R h') * lamH h' = lamH (h' + 1)) →
      pathCoef al h * Real.sqrt (sh.dim h) * lamH 0 = Real.sqrt sh.b * lamH h
  | 0, _ => by
    have e : sh.dim 0 = sh.b := rfl
    rw [pathCoef, Finset.range_zero, Finset.prod_empty, one_mul, e]
  | h + 1, hm => by
    have ih := pathCoef_mul_sqrt (h := h) fun h' hh' => hm h' (by omega)
    have hd : (sh.dim (h + 1) : ℝ) = sh.R h * sh.dim h := by
      simp only [Shape.dim]; push_cast; ring
    rw [← hm h (by omega), hd, Real.sqrt_mul (Nat.cast_nonneg _), pathCoef,
      Finset.prod_range_succ]
    change pathCoef al h * al h * _ * _ = _
    calc pathCoef al h * al h * (Real.sqrt (sh.R h) * Real.sqrt (sh.dim h)) * lamH 0
        = al h * Real.sqrt (sh.R h) * (pathCoef al h * Real.sqrt (sh.dim h) * lamH 0) := by ring
      _ = Real.sqrt sh.b * (al h * Real.sqrt (sh.R h) * lamH h) := by rw [ih]; ring

/-- **The tail at an internal node** (Eq. (145)), from Lemma 5.5: for unitary bases, compatible
positive scales and a grid `0 < g ≤ λ_0 / (64 √b)`, the leaf contribution of a node of dimension
`z` satisfies `Pr{‖X‖ > λ/8} ≤ e^{-z}`. -/
theorem node_tail (hg : 0 < g) (hgl : g ≤ lamH 0 / (64 * Real.sqrt sh.b)) {h : ℕ}
    (hm : ∀ h' < h + 1, al h' * Real.sqrt (sh.R h') * lamH h' = lamH (h' + 1))
    (hl : 0 < lamH (h + 1)) (B : Bases sh cb (h + 1)) (A : Mat sh (h + 1)) (hU : Uni (h + 1) B) :
    (law g al (h + 1) B A).P {ω | ¬ ‖lx g al (h + 1) B A ω‖ ≤ lamH (h + 1) / 8} ≤
      Real.exp (-(sh.dim (h + 1) : ℝ)) := by
  have hb : 0 < Real.sqrt sh.b := Real.sqrt_pos.2 (by exact_mod_cast sh.hb)
  have hz : (0 : ℝ) < sh.dim (h + 1) := by exact_mod_cast dim_pos sh (h + 1)
  have hsz : 0 < Real.sqrt (sh.dim (h + 1)) := Real.sqrt_pos.2 hz
  have hl0 : 0 < lamH 0 := by
    by_contra hc
    have := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by positivity :
      0 ≤ 64 * Real.sqrt sh.b)
    linarith
  have hpath := pathCoef_mul_sqrt hm
  have hζ : 0 < pathCoef al (h + 1) := by
    have h1 : 0 < pathCoef al (h + 1) * (Real.sqrt (sh.dim (h + 1)) * lamH 0) := by
      rw [← mul_assoc, hpath]; positivity
    exact pos_of_mul_pos_left h1 (by positivity)
  obtain ⟨O, hO, hvec⟩ := lx_vec hζ.ne' B hU
  have hcard : Fintype.card (Ix sh (h + 1)) = sh.dim (h + 1) := card_Ix sh (h + 1)
  have htail := rounding_tail_finite (law g al (h + 1) B A)
    (by rw [hcard]; exact dim_pos sh (h + 1)) hζ hg (indep_leafErr g al (h + 1) B A)
    (E_leafErr hg al (h + 1) B A) (leafErr_mem_Icc hg al (h + 1) B A) hO (position sh (h + 1))
    (hvec g A)
  rw [hcard] at htail
  -- `g ζ √z ≤ λ / 64` (Eq. (144))
  have hscale : 8 * g * pathCoef al (h + 1) * Real.sqrt (sh.dim (h + 1)) ≤ lamH (h + 1) / 8 := by
    have h1 : g * (64 * Real.sqrt sh.b) ≤ lamH 0 := (le_div_iff₀ (by positivity)).1 hgl
    have h2 : g * (64 * Real.sqrt sh.b) *
        (pathCoef al (h + 1) * Real.sqrt (sh.dim (h + 1))) ≤ Real.sqrt sh.b * lamH (h + 1) := by
      rw [← hpath, mul_comm (pathCoef al (h + 1) * _) (lamH 0)]
      gcongr
    have h3 : 64 * (g * (pathCoef al (h + 1) * Real.sqrt (sh.dim (h + 1)))) ≤ lamH (h + 1) := by
      refine le_of_mul_le_mul_left ?_ hb
      linarith
    linarith
  refine (FinLaw.P_mono _ fun ω hω => ?_).trans htail
  exact hscale.trans_lt (not_le.1 hω)

/-- **The union bound over the internal nodes** (Eq. (146)): the probability that `‖X‖ ≤ λ/8`
fails at some internal node of a tree of height `h`, its root included, is at most `fl h`, the sum of
`e^{-z}` over these nodes. -/
theorem bad_le (hg : 0 < g) (hgl : g ≤ lamH 0 / (64 * Real.sqrt sh.b)) (K : ℕ)
    (hm : ∀ h' < K, al h' * Real.sqrt (sh.R h') * lamH h' = lamH (h' + 1))
    (hl : ∀ h ≤ K, 0 < lamH h) :
    ∀ h ≤ K, ∀ (B : Bases sh cb h) (A : Mat sh h), Uni h B →
      (law g al h B A).P {ω | ¬ Good g al lamH h B A ω} ≤ fl sh h := by
  intro h
  induction h with
  | zero =>
    intro _ B A _
    have : {ω : Om sh 0 | ¬ Good g al lamH 0 B A ω} = ∅ := by
      ext ω; simp [Good]
    rw [this]
    simp [FinLaw.P_eq_sum, fl]
  | succ h ih =>
    intro hK B A hU
    have hsub : {ω : Om sh (h + 1) | ¬ Good g al lamH (h + 1) B A ω} ⊆
        {ω | ¬ ‖lx g al (h + 1) B A ω‖ ≤ lamH (h + 1) / 8} ∪
          ⋃ c : Cell sh h,
            {ω : Om sh (h + 1) | ¬ Good g al lamH h (B.2 c) (tgt al B.1 A c) (ω c)} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, Good, not_and_or, not_forall] at hω
      rcases hω with h1 | ⟨c, hc⟩
      · exact Or.inl h1
      · exact Or.inr (Set.mem_iUnion.2 ⟨c, hc⟩)
    have hnode := node_tail (cb := cb) hg hgl (fun h' hh' => hm h' (by omega)) (hl _ hK) B A hU
    have hkids : ∀ c : Cell sh h, (law g al (h + 1) B A).P
        {ω : Om sh (h + 1) | ¬ Good g al lamH h (B.2 c) (tgt al B.1 A c) (ω c)} ≤ fl sh h := by
      intro c
      have e := P_pi_apply' (fun c : Cell sh h => law g al h (B.2 c) (tgt al B.1 A c)) c
        (fun x => ¬ Good g al lamH h (B.2 c) (tgt al B.1 A c) x)
      change (FinLaw.pi fun c : Cell sh h => law g al h (B.2 c) (tgt al B.1 A c)).P _ ≤ _
      rw [e]
      exact ih (by omega) (B.2 c) _ (hU.2.2 c)
    calc (law g al (h + 1) B A).P {ω | ¬ Good g al lamH (h + 1) B A ω}
        ≤ (law g al (h + 1) B A).P _ := FinLaw.P_mono _ hsub
      _ ≤ (law g al (h + 1) B A).P {ω | ¬ ‖lx g al (h + 1) B A ω‖ ≤ lamH (h + 1) / 8} +
          (law g al (h + 1) B A).P (⋃ c : Cell sh h,
            {ω : Om sh (h + 1) | ¬ Good g al lamH h (B.2 c) (tgt al B.1 A c) (ω c)}) :=
          FinLaw.P_union_two _ _ _
      _ ≤ Real.exp (-(sh.dim (h + 1) : ℝ)) + ∑ c : Cell sh h, (law g al (h + 1) B A).P
            {ω : Om sh (h + 1) | ¬ Good g al lamH h (B.2 c) (tgt al B.1 A c) (ω c)} :=
          add_le_add hnode (FinLaw.P_union_le _ _)
      _ ≤ Real.exp (-(sh.dim (h + 1) : ℝ)) + ∑ _c : Cell sh h, fl sh h := by
          gcongr with c; exact hkids c
      _ = fl sh (h + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [fl, Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring

/-! ### The error at the root -/

/-- On the event that `‖X‖ ≤ λ/8` at every internal node, the induction from the leaves to the root
bounds the error of the actual block by `λ/4`. Hence, for unitary bases, targets within the
operator envelopes, a height of at most `K` and a grid `0 < g ≤ λ₀ / (64 √b)`, a fresh rounding of
the leaves gives a block within `λ/4` of the target with probability at least `1 - fl`. The hypothesis `Scales` lists the relations between the scales, which
hold for the schedule of the construction (`scales`). -/
theorem root_within {aH tH : ℕ → ℝ} {K : ℕ} (hS : Scales sh cb al lamH aH tH K)
    (hg : 0 < g) (hgl : g ≤ lamH 0 / (64 * Real.sqrt sh.b)) {h : ℕ} (hK : h + 1 ≤ K)
    (B : Bases sh cb (h + 1)) (A : Mat sh (h + 1)) (hF : Fixed al aH (h + 1) B A) :
    1 - fl sh (h + 1) ≤
      (law g al (h + 1) B A).P {ω | ‖blk g al (h + 1) B A ω - A‖ ≤ lamH (h + 1) / 4} := by
  have hbad := bad_le (cb := cb) hg hgl K hS.al_mul hS.lam_pos (h + 1) hK B A hF.uni
  have hsub : {ω | Good g al lamH (h + 1) B A ω} ⊆
      {ω | ‖blk g al (h + 1) B A ω - A‖ ≤ lamH (h + 1) / 4} :=
    fun ω hω => det_block hS hK B A ω hF hω
  have hc := P_add_compl (law g al (h + 1) B A) {ω | Good g al lamH (h + 1) B A ω}
  have e : {ω | Good g al lamH (h + 1) B A ω}ᶜ = {ω | ¬ Good g al lamH (h + 1) B A ω} := rfl
  rw [e] at hc
  have := FinLaw.P_mono (law g al (h + 1) B A) hsub
  linarith

/-- **The error at the root** (Proposition 5.1, `Pr{‖B - A‖ ≤ c/4} ≥ 1/2`). Let `d = 2^l` with
`l ≥ 4095`. For every fixed choice of unitary bases for which all the targets satisfy the operator
envelopes, and every grid `0 < g ≤ λ / (64 √b)`, rounding the leaves independently gives a block
within `c/4` of the target with probability at least `1/2`. -/
theorem root_error {l : ℕ} (hl : 4095 ≤ l) {g : ℝ} (hg : 0 < g)
    (hgl : g ≤ lamS l 0 / (64 * Real.sqrt (shp l).b))
    (B : Bases (shp l) (cbS l) (Depth.kk l + 1)) (A : Mat (shp l) (Depth.kk l + 1))
    (hF : Fixed (alS l) (aS l) (Depth.kk l + 1) B A) :
    1 / 2 ≤ (law g (alS l) (Depth.kk l + 1) B A).P
      {ω | ‖blk g (alS l) (Depth.kk l + 1) B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4} := by
  have h1 := root_within (scales hl) hg hgl le_rfl B A hF
  have h2 := fl_schedule hl
  rw [lamS_root] at h1
  linarith

/-- The error at the root for a tree of unitary bases passing the operator test of Lemma 5.2 at
every node and a target with `‖A‖ ≤ c = 2^{-10}`. -/
theorem round_root {l : ℕ} (hl : 4095 ≤ l) {g : ℝ} (hg : 0 < g)
    (hgl : g ≤ lamS l 0 / (64 * Real.sqrt (shp l).b))
    (B : Bases (shp l) (cbS l) (Depth.kk l + 1)) (A : Mat (shp l) (Depth.kk l + 1))
    (hU : Uni (Depth.kk l + 1) B) (hbal : Bal (alS l) (Depth.kk l + 1) B A)
    (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    1 / 2 ≤ (law g (alS l) (Depth.kk l + 1) B A).P
      {ω | ‖blk g (alS l) (Depth.kk l + 1) B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4} :=
  root_error hl hg hgl B A (fixed_of_bal (fun _ _ => Depth.al_pos _ _) (fun _ hh => aS_rel hh)
    (Depth.kk l + 1) le_rfl B A hU hbal (by rw [aS_root]; exact hA))

/-- **Proposition 5.1 for the actual program**: for every fixed choice of bases for which the
targets satisfy the operator envelopes at the internal nodes and the bound on the normalised
Frobenius norm at the leaves, and which have the colouring of the construction (`ColL`), a fresh
rounding of the leaves gives a program with clean block within `c/4` of the target with probability
at least `1/2`. -/
theorem progBlock_within {l : ℕ} (hl : 4095 ≤ l) {m : ℕ} {g : ℝ} (hg : g = (1 / 2 : ℝ) ^ m)
    (hgl : g ≤ lamS l 0 / (64 * Real.sqrt (shp l).b))
    (B : Bases (shp l) (cbS l) (Depth.kk l + 1)) (A : Mat (shp l) (Depth.kk l + 1))
    (hF : Fixed (alS l) (aS l) (Depth.kk l + 1) B A) (hcol : ColL hl B)
    (hτ : LeafTau (alS l) (2 * lamS l 0) (Depth.kk l + 1) B A) :
    1 / 2 ≤ (law g (alS l) (Depth.kk l + 1) B A).P
      {ω | ‖progBlock hl m g B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4} := by
  have hgpos : 0 < g := by rw [hg]; positivity
  have h := root_error hl hgpos hgl B A hF
  have hb : ∀ ω, progBlock hl m g B A ω = blk g (alS l) (Depth.kk l + 1) B A ω := fun ω =>
    progU4_block (enc0L l) (encBL hl) (Depth.kk l + 1) (grpL hl)
      (fun k _ p => grpL_encBL hl k p) hg (fun k _ => alS_eq hl k) (Depth.kk l + 1) le_rfl B A ω
      hF.uni hcol (massOK_of_leafTau hl hg hgl _ B A hτ ω)
  simp_rw [hb]
  exact h

end Graded.Paper.RoundingRoot
