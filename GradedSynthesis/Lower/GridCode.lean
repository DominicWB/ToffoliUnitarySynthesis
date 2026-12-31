import GradedSynthesis.Lower.Family

/-!
# The grid code: fine tubes are polynomially small in `ε`

Let `K = ⌈ε^{−1/2}⌉`. The grid `G` consists of the `K²` complex numbers `((K + p) + (K + q) i)/K`,
`0 ≤ p, q < K`, with real and imaginary parts in `[1, 2)`. The grid code in dimension `D` consists
of the normalised vectors `x / ‖x‖`, `x ∈ G^D`.

`grid_tube_unit`: for a unit vector `w`, at most `(25/ε) (58 √ε)^D K^{2D}` of the strings `x` have
`|⟨x/‖x‖, w⟩|² ≥ 1 − ε`. Indeed then `x` is within `√(8Dε)` of `μ w`, `μ = ⟨w, x⟩`, and rounding
`μ` to the lattice `η ℤ[i]`, `η = √(8Dε)`, gives one of at most `25/ε` points `ν` with
`‖x − ν w‖² ≤ 24 D ε`. By Markov's inequality at least half of the coordinates satisfy
`|x_i − ν w_i|² ≤ 48 ε`, and a disc of that radius contains at most `29² ≤ 841 ε K²` grid points.
A union bound over `ν` and over the set of these coordinates gives the claim.
-/

open Matrix

namespace Graded

namespace Lower

section Grid

variable (K : ℕ)

/-- The grid point `((K + p) + (K + q) i) / K`. -/
noncomputable def gval (g : Fin K × Fin K) : ℂ :=
  ((((K + (g.1 : ℕ) : ℕ) : ℝ) / K : ℝ) : ℂ) + ((((K + (g.2 : ℕ) : ℕ) : ℝ) / K : ℝ) : ℂ) * Complex.I

variable {K}

lemma gval_re (g : Fin K × Fin K) : (gval K g).re = ((K + (g.1 : ℕ) : ℕ) : ℝ) / K := by
  simp [gval]

lemma gval_im (g : Fin K × Fin K) : (gval K g).im = ((K + (g.2 : ℕ) : ℕ) : ℝ) / K := by
  simp [gval]

lemma one_le_div_bounds (hK : 0 < K) (p : Fin K) :
    1 ≤ ((K + (p : ℕ) : ℕ) : ℝ) / K ∧ ((K + (p : ℕ) : ℕ) : ℝ) / K ≤ 2 := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hp : (p : ℝ) < K := by exact_mod_cast p.2
  push_cast
  constructor
  · rw [le_div_iff₀ hKr]; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  · rw [div_le_iff₀ hKr]; linarith

lemma norm_sq_gval_bounds (hK : 0 < K) (g : Fin K × Fin K) :
    2 ≤ ‖gval K g‖ ^ 2 ∧ ‖gval K g‖ ^ 2 ≤ 8 := by
  rw [Complex.sq_norm, Complex.normSq_apply, gval_re, gval_im]
  obtain ⟨h1, h2⟩ := one_le_div_bounds hK g.1
  obtain ⟨h3, h4⟩ := one_le_div_bounds hK g.2
  constructor <;> nlinarith

/-- The raw grid vector `x ∈ G^D` of a string. -/
noncomputable def gridRaw {D : ℕ} (c : Fin D → Fin K × Fin K) : Fin D → ℂ := fun i => gval K (c i)

/-- The normalised grid vector `x / ‖x‖`. -/
noncomputable def gridVec {D : ℕ} (c : Fin D → Fin K × Fin K) : Fin D → ℂ :=
  fun i => (((Real.sqrt (nsq (gridRaw c)))⁻¹ : ℝ) : ℂ) * gridRaw c i

lemma nsq_gridRaw_bounds (hK : 0 < K) {D : ℕ} (c : Fin D → Fin K × Fin K) :
    2 * D ≤ nsq (gridRaw c) ∧ nsq (gridRaw c) ≤ 8 * D := by
  unfold nsq gridRaw
  constructor
  · calc (2 : ℝ) * D = ∑ _i : Fin D, (2 : ℝ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => (norm_sq_gval_bounds hK (c i)).1
  · calc ∑ i, ‖gval K (c i)‖ ^ 2 ≤ ∑ _i : Fin D, (8 : ℝ) :=
          Finset.sum_le_sum fun i _ => (norm_sq_gval_bounds hK (c i)).2
      _ = 8 * D := by simp [mul_comm]

lemma nsq_scale' {ι : Type*} [Fintype ι] (t : ℝ) (u : ι → ℂ) :
    nsq (fun p => (t : ℂ) * u p) = t ^ 2 * nsq u := by
  simp only [nsq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum]

lemma ip_scale_left {ι : Type*} [Fintype ι] (t : ℝ) (u w : ι → ℂ) :
    ip (fun p => (t : ℂ) * u p) w = (t : ℂ) * ip u w := by
  simp only [ip, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

lemma nsq_gridVec (hK : 0 < K) {D : ℕ} (hD : 0 < D) (c : Fin D → Fin K × Fin K) :
    nsq (gridVec c) = 1 := by
  have hpos : 0 < nsq (gridRaw c) := by
    have := (nsq_gridRaw_bounds hK c).1
    have : (0 : ℝ) < 2 * D := by positivity
    linarith
  unfold gridVec
  rw [nsq_scale', inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

lemma norm_ip_gridVec_sq {D : ℕ} (c : Fin D → Fin K × Fin K) (w : Fin D → ℂ) :
    ‖ip (gridVec c) w‖ ^ 2 = ‖ip (gridRaw c) w‖ ^ 2 / nsq (gridRaw c) := by
  have hpos : 0 ≤ nsq (gridRaw c) := nsq_nonneg _
  unfold gridVec
  rw [ip_scale_left, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hpos]
  ring

/-! ### Grid points near a point -/

/-- Natural numbers `K + p` in a real window of length `2 ρ K`. -/
lemma card_coord_near (hK : 0 < K) (t : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.univ.filter fun p : Fin K => |((K + (p : ℕ) : ℕ) : ℝ) / K - t| ≤ ρ).card : ℝ)
      ≤ 2 * ρ * K + 1 := by
  classical
  have hKr : (0 : ℝ) < K := Nat.cast_pos.2 hK
  set s := Finset.univ.filter fun p : Fin K => |((K + (p : ℕ) : ℕ) : ℝ) / K - t| ≤ ρ
  have hinj : Set.InjOn (fun p : Fin K => K + (p : ℕ)) s := by
    intro p _ q _ h
    exact Fin.ext (by simp only at h; omega)
  have hcard := Finset.card_image_of_injOn hinj
  rw [← hcard]
  apply card_le_of_subset_interval _ (by positivity) (α := K * (t - ρ))
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  have hp' := (Finset.mem_filter.1 hp).2
  rw [abs_le] at hp'
  obtain ⟨h1, h2⟩ := hp'
  have e : ((K + (p : ℕ) : ℕ) : ℝ) = K * (((K + (p : ℕ) : ℕ) : ℝ) / K) := by
    field_simp
  constructor
  · rw [e]; nlinarith
  · rw [e]; nlinarith

/-- **Grid points in a disc**: at most `(2 ρ K + 1)²` grid points lie within `ρ` of `z`. -/
lemma card_grid_near (hK : 0 < K) (z : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.univ.filter fun g : Fin K × Fin K => ‖gval K g - z‖ ^ 2 ≤ ρ ^ 2).card : ℝ)
      ≤ (2 * ρ * K + 1) ^ 2 := by
  classical
  have hsub : (Finset.univ.filter fun g : Fin K × Fin K => ‖gval K g - z‖ ^ 2 ≤ ρ ^ 2) ⊆
      (Finset.univ.filter fun p : Fin K => |((K + (p : ℕ) : ℕ) : ℝ) / K - z.re| ≤ ρ) ×ˢ
        (Finset.univ.filter fun p : Fin K => |((K + (p : ℕ) : ℕ) : ℝ) / K - z.im| ≤ ρ) := by
    intro g hg
    have hg' := (Finset.mem_filter.1 hg).2
    have hn : ‖gval K g - z‖ ≤ ρ := by
      have := norm_nonneg (gval K g - z)
      nlinarith
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · have := Complex.abs_re_le_norm (gval K g - z)
      rw [Complex.sub_re, gval_re] at this
      linarith
    · have := Complex.abs_im_le_norm (gval K g - z)
      rw [Complex.sub_im, gval_im] at this
      linarith
  have h := Finset.card_le_card hsub
  rw [Finset.card_product] at h
  have h1 := card_coord_near hK z.re hρ
  have h2 := card_coord_near hK z.im hρ
  calc _ ≤ (((Finset.univ.filter fun p : Fin K =>
          |((K + (p : ℕ) : ℕ) : ℝ) / K - z.re| ≤ ρ).card *
        (Finset.univ.filter fun p : Fin K =>
          |((K + (p : ℕ) : ℕ) : ℝ) / K - z.im| ≤ ρ).card : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ (2 * ρ * K + 1) * (2 * ρ * K + 1) := by
        rw [Nat.cast_mul]
        exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    _ = (2 * ρ * K + 1) ^ 2 := by ring

end Grid

/-! ### The geometric step -/

/-- Expanding `⟨x − μ w, x − μ w⟩`. -/
lemma ip_sub_smul {D : ℕ} (x w : Fin D → ℂ) (μ : ℂ) :
    ip (fun i => x i - μ * w i) (fun i => x i - μ * w i) =
      ip x x - μ * ip x w - star μ * ip w x + star μ * μ * ip w w := by
  unfold ip
  rw [show (∑ i, star (x i - μ * w i) * (x i - μ * w i)) =
      ∑ i, (star (x i) * x i - μ * (star (x i) * w i) - star μ * (star (w i) * x i)
        + star μ * μ * (star (w i) * w i)) from
    Finset.sum_congr rfl fun i _ => by simp only [star_sub, star_mul]; ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]

/-- The residual of a vector after removing its component along a unit vector. -/
lemma nsq_sub_proj {D : ℕ} (x w : Fin D → ℂ) (hw : nsq w = 1) :
    nsq (fun i => x i - ip w x * w i) = nsq x - ‖ip w x‖ ^ 2 := by
  have h := ip_self (fun i => x i - ip w x * w i)
  rw [ip_sub_smul, ← star_ip w x, ip_self x, ip_self w, hw] at h
  have hmc : ip w x * star (ip w x) = ((‖ip w x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
  have hcm : star (ip w x) * ip w x = ((‖ip w x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm]; exact hmc
  have : ((nsq fun i => x i - ip w x * w i : ℝ) : ℂ) = ((nsq x - ‖ip w x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h, hmc, hcm]
    push_cast
    ring
  exact_mod_cast this

lemma nsq_add_le {D : ℕ} (u v : Fin D → ℂ) :
    nsq (fun i => u i + v i) ≤ 2 * nsq u + 2 * nsq v := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := norm_add_le (u i) (v i)
  nlinarith [norm_nonneg (u i), norm_nonneg (v i), norm_nonneg (u i + v i),
    sq_nonneg (‖u i‖ - ‖v i‖)]

/-- **Markov's inequality over coordinates.** If `∑_i f_i ≤ 24 D ε` with `f_i ≥ 0`, then at least
half of the coordinates have `f_i ≤ 48 ε`. -/
lemma half_coords_small {D : ℕ} (f : Fin D → ℝ) (hf : ∀ i, 0 ≤ f i) {ε : ℝ} (hε : 0 < ε)
    (hsum : ∑ i, f i ≤ 24 * D * ε) : D ≤ 2 * (Finset.univ.filter fun i => f i ≤ 48 * ε).card := by
  classical
  set I := Finset.univ.filter fun i => f i ≤ 48 * ε
  set J := Finset.univ.filter fun i => ¬ f i ≤ 48 * ε
  have hIJ : I.card + J.card = D := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin D => f i ≤ 48 * ε)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hJ : 48 * ε * J.card ≤ 24 * D * ε := by
    calc 48 * ε * J.card = ∑ _i ∈ J, 48 * ε := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ J, f i := Finset.sum_le_sum fun i hi => by
          have := (Finset.mem_filter.1 hi).2; push Not at this; exact this.le
      _ ≤ ∑ i, f i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => hf i
      _ ≤ _ := hsum
  have hJ' : 2 * (J.card : ℝ) ≤ D := by nlinarith
  have : (D : ℝ) ≤ 2 * I.card := by
    have h' : (I.card : ℝ) + J.card = D := by exact_mod_cast hIJ
    linarith
  exact_mod_cast this

/-- `K = ⌈ε^{−1/2}⌉`. -/
noncomputable def gK (ε : ℝ) : ℕ := ⌈(Real.sqrt ε)⁻¹⌉₊

lemma gK_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (Real.sqrt ε)⁻¹ ≤ gK ε ∧ (gK ε : ℝ) ≤ 2 * (Real.sqrt ε)⁻¹ ∧ 0 < gK ε := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.2 hε1
  have hinv : 1 ≤ (Real.sqrt ε)⁻¹ := by rw [le_inv_comm₀ one_pos hs, inv_one]; exact hs1
  refine ⟨Nat.le_ceil _, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show 0 ≤ (Real.sqrt ε)⁻¹ by positivity)
    unfold gK; linarith
  · unfold gK
    exact Nat.ceil_pos.2 (by positivity)

/-- The geometric step: a string in the tube is close, in at least half of its coordinates, to
`ν w` for a lattice point `ν = η (m₁ + m₂ i)`, `|m₁|, |m₂| ≤ K`, `η = √(8Dε)`. -/
lemma tube_near_lattice {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {D : ℕ} (hD : 0 < D)
    (w : Fin D → ℂ) (hw : nsq w = 1) (c : Fin D → Fin (gK ε) × Fin (gK ε))
    (hc : 1 - ε ≤ ‖ip (gridVec c) w‖ ^ 2) :
    ∃ m ∈ Finset.Icc (-(gK ε : ℤ)) (gK ε) ×ˢ Finset.Icc (-(gK ε : ℤ)) (gK ε),
      D ≤ 2 * (Finset.univ.filter fun i => ‖gval (gK ε) (c i) -
        ((Real.sqrt (8 * D * ε) : ℝ) : ℂ) * ((m.1 : ℂ) + (m.2 : ℂ) * Complex.I) * w i‖ ^ 2
          ≤ 48 * ε).card := by
  obtain ⟨hK1, hK2, hK0⟩ := gK_bounds hε hε1
  set x := gridRaw c with hx
  obtain ⟨hX1, hX2⟩ := nsq_gridRaw_bounds hK0 c
  have hXpos : 0 < nsq x := by
    have : (0 : ℝ) < 2 * D := by positivity
    linarith
  -- the overlap with the raw vector
  rw [norm_ip_gridVec_sq, le_div_iff₀ hXpos] at hc
  set μ := ip w x with hμ
  have hμn : ‖μ‖ = ‖ip x w‖ := by rw [hμ, norm_ip_comm]
  have he := nsq_sub_proj x w hw
  rw [← hμ] at he
  have he1 : nsq (fun i => x i - μ * w i) ≤ ε * nsq x := by
    rw [he, hμn]; nlinarith
  have hμ2 : ‖μ‖ ^ 2 ≤ nsq x := by
    have := nsq_nonneg (fun i => x i - μ * w i)
    rw [he] at this; linarith
  -- rounding to the lattice
  set η := Real.sqrt (8 * D * ε) with hη
  have hηpos : 0 < η := Real.sqrt_pos.2 (by positivity)
  have hη2 : η ^ 2 = 8 * D * ε := Real.sq_sqrt (by positivity)
  set m₁ := round (μ.re / η)
  set m₂ := round (μ.im / η)
  have hμle : ‖μ‖ ≤ Real.sqrt (8 * D) := by
    rw [← Real.sqrt_sq (norm_nonneg μ)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hratio : Real.sqrt (8 * D) / η = (Real.sqrt ε)⁻¹ := by
    rw [hη, Real.sqrt_mul' _ hε.le, div_mul_eq_div_div, div_self (Real.sqrt_pos.2
      (by positivity)).ne', one_div]
  have hbound : ∀ t : ℝ, |t| ≤ ‖μ‖ → |round (t / η)| ≤ (gK ε : ℤ) := by
    intro t ht
    have h1 := abs_sub_round (t / η)
    have h2 : |t / η| ≤ (Real.sqrt ε)⁻¹ := by
      rw [abs_div, abs_of_pos hηpos, div_le_iff₀ hηpos, ← hratio, div_mul_cancel₀ _ hηpos.ne']
      exact ht.trans hμle
    have h3 : |((round (t / η) : ℤ) : ℝ)| ≤ gK ε + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub ((round (t / η) : ℤ) : ℝ) (t / η)
      rw [abs_sub_comm] at this
      linarith
    have h4 : (|round (t / η)| : ℤ) < (gK ε : ℤ) + 1 := by
      have : ((|round (t / η)| : ℤ) : ℝ) < (gK ε : ℝ) + 1 := by push_cast; linarith
      exact_mod_cast this
    omega
  have hm₁ : |m₁| ≤ (gK ε : ℤ) := hbound μ.re (Complex.abs_re_le_norm μ)
  have hm₂ : |m₂| ≤ (gK ε : ℤ) := hbound μ.im (Complex.abs_im_le_norm μ)
  refine ⟨(m₁, m₂), Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 hm₁),
    Finset.mem_Icc.2 (abs_le.1 hm₂)⟩, ?_⟩
  set ν : ℂ := (η : ℂ) * ((m₁ : ℂ) + (m₂ : ℂ) * Complex.I) with hν
  have hμν : ‖μ - ν‖ ^ 2 ≤ η ^ 2 / 2 := by
    have r1 := abs_sub_round (μ.re / η)
    have r2 := abs_sub_round (μ.im / η)
    have e1 : (μ - ν).re = η * (μ.re / η - m₁) := by
      rw [hν]; simp; field_simp
    have e2 : (μ - ν).im = η * (μ.im / η - m₂) := by
      rw [hν]; simp; field_simp
    rw [Complex.sq_norm, Complex.normSq_apply, e1, e2]
    have s1 : (μ.re / η - m₁) ^ 2 ≤ 1 / 4 := by
      have := abs_le.1 r1
      nlinarith
    have s2 : (μ.im / η - m₂) ^ 2 ≤ 1 / 4 := by
      have := abs_le.1 r2
      nlinarith
    nlinarith [sq_nonneg η]
  -- the residual at the lattice point
  have hres : nsq (fun i => x i - ν * w i) ≤ 24 * D * ε := by
    have hsplit : (fun i => x i - ν * w i) =
        fun i => (x i - μ * w i) + (μ - ν) * w i := by
      funext i; ring
    rw [hsplit]
    refine (nsq_add_le _ _).trans ?_
    have h2 : nsq (fun i => (μ - ν) * w i) = ‖μ - ν‖ ^ 2 := by
      simp only [nsq, norm_mul, mul_pow, ← Finset.mul_sum]
      rw [show (∑ i, ‖w i‖ ^ 2) = nsq w from rfl, hw, mul_one]
    rw [h2]
    nlinarith
  exact half_coords_small (fun i => ‖x i - ν * w i‖ ^ 2) (fun i => by positivity) hε hres

/-! ### The count -/

/-- The grid points within `√(48 ε)` of `z`. -/
noncomputable def nearSet (ε : ℝ) (z : ℂ) : Finset (Fin (gK ε) × Fin (gK ε)) :=
  Finset.univ.filter fun g => ‖gval (gK ε) g - z‖ ^ 2 ≤ 48 * ε

lemma card_nearSet {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (z : ℂ) :
    ((nearSet ε z).card : ℝ) ≤ 841 * ε * ((gK ε : ℝ) ^ 2) := by
  obtain ⟨hK1, hK2, hK0⟩ := gK_bounds hε hε1
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  set ρ := Real.sqrt (48 * ε) with hρ
  have hρ2 : ρ ^ 2 = 48 * ε := Real.sq_sqrt (by positivity)
  have h := card_grid_near hK0 z (Real.sqrt_nonneg (48 * ε))
  rw [hρ2] at h
  have h48 : Real.sqrt 48 ≤ 7 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hρK : ρ * gK ε ≤ 14 := by
    rw [hρ, Real.sqrt_mul (by norm_num)]
    calc Real.sqrt 48 * Real.sqrt ε * gK ε ≤ Real.sqrt 48 * Real.sqrt ε * (2 * (Real.sqrt ε)⁻¹) :=
          mul_le_mul_of_nonneg_left hK2 (by positivity)
      _ = 2 * Real.sqrt 48 := by field_simp
      _ ≤ 14 := by linarith
  have hεK : 1 ≤ ε * (gK ε : ℝ) ^ 2 := by
    have h1 : (Real.sqrt ε)⁻¹ ^ 2 ≤ (gK ε : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hK1 2
    rw [inv_pow, Real.sq_sqrt hε.le] at h1
    calc (1 : ℝ) = ε * ε⁻¹ := by field_simp
      _ ≤ ε * (gK ε : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 hε.le
  calc ((nearSet ε z).card : ℝ) ≤ (2 * ρ * gK ε + 1) ^ 2 := h
    _ ≤ 29 ^ 2 := by
        have h0 : 0 ≤ 2 * ρ * gK ε + 1 := by positivity
        have : 2 * ρ * gK ε + 1 ≤ 29 := by linarith
        exact pow_le_pow_left₀ h0 this 2
    _ = 841 * 1 := by norm_num
    _ ≤ 841 * (ε * (gK ε : ℝ) ^ 2) := by gcongr
    _ = 841 * ε * ((gK ε : ℝ) ^ 2) := by ring

/-- **The tube bound for the grid code** (unit targets). At most `(25/ε) (58 √ε)^D K^{2D}` of
the grid strings have squared overlap at least `1 − ε` with a unit vector. -/
theorem grid_tube_unit {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 3364) {D : ℕ} (hD : 0 < D)
    (w : Fin D → ℂ) (hw : nsq w = 1) :
    ((Finset.univ.filter fun c : Fin D → Fin (gK ε) × Fin (gK ε) =>
      1 - ε ≤ ‖ip (gridVec c) w‖ ^ 2).card : ℝ) ≤
      25 / ε * (58 * Real.sqrt ε) ^ D * ((gK ε : ℝ) ^ 2) ^ D := by
  classical
  have hε1' : ε ≤ 1 := by linarith
  obtain ⟨hK1, hK2, hK0⟩ := gK_bounds hε hε1'
  set K := gK ε with hKdef
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hs29 : 29 * Real.sqrt ε ≤ 1 := by
    have : Real.sqrt ε ≤ Real.sqrt (1 / 3364) := Real.sqrt_le_sqrt hε1
    have h3364 : Real.sqrt (1 / 3364) = 1 / 58 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
    rw [h3364] at this
    linarith
  set ν : ℤ × ℤ → ℂ := fun m => ((Real.sqrt (8 * D * ε) : ℝ) : ℂ) *
    ((m.1 : ℂ) + (m.2 : ℂ) * Complex.I) with hν
  set Ms := Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K
  set Is := (Finset.univ : Finset (Fin D)).powerset.filter fun I => D ≤ 2 * I.card
  set box : ℤ × ℤ → Finset (Fin D) → Finset (Fin D → Fin K × Fin K) := fun m I =>
    Fintype.piFinset fun i => if i ∈ I then nearSet ε (ν m * w i) else Finset.univ
  -- the tube is covered by the boxes
  have hsub : (Finset.univ.filter fun c : Fin D → Fin K × Fin K =>
      1 - ε ≤ ‖ip (gridVec c) w‖ ^ 2) ⊆ Ms.biUnion fun m => Is.biUnion fun I => box m I := by
    intro c hc
    have hc' := (Finset.mem_filter.1 hc).2
    obtain ⟨m, hm, hI⟩ := tube_near_lattice hε hε1' hD w hw c hc'
    refine Finset.mem_biUnion.2 ⟨m, hm, Finset.mem_biUnion.2 ⟨Finset.univ.filter fun i =>
      ‖gval (gK ε) (c i) - ν m * w i‖ ^ 2 ≤ 48 * ε, ?_, ?_⟩⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hI⟩
    · refine Fintype.mem_piFinset.2 fun i => ?_
      split_ifs with hi
      · have := (Finset.mem_filter.1 hi).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩
      · exact Finset.mem_univ _
  -- each box is small
  have hbox : ∀ m I, I ∈ Is →
      ((box m I).card : ℝ) ≤ (29 * Real.sqrt ε) ^ D * ((K : ℝ) ^ 2) ^ D := by
    intro m I hI
    have hI2 : D ≤ 2 * I.card := (Finset.mem_filter.1 hI).2
    rw [Fintype.card_piFinset]
    push_cast
    calc ∏ i, (((if i ∈ I then nearSet ε (ν m * w i) else Finset.univ).card : ℕ) : ℝ)
        ≤ ∏ i, ((K : ℝ) ^ 2 * (if i ∈ I then 841 * ε else 1)) := by
          refine Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
          split_ifs
          · exact (card_nearSet hε hε1' _).trans (le_of_eq (by ring))
          · apply le_of_eq
            simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
              mul_one, sq, hKdef]
      _ = ((K : ℝ) ^ 2) ^ D * (841 * ε) ^ I.card := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Fintype.prod_ite_mem, Finset.prod_const]
      _ ≤ ((K : ℝ) ^ 2) ^ D * (29 * Real.sqrt ε) ^ D := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h841 : (841 : ℝ) * ε = (29 * Real.sqrt ε) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hε.le]; norm_num
          rw [h841, ← pow_mul]
          exact pow_le_pow_of_le_one (by positivity) hs29 (by omega)
      _ = (29 * Real.sqrt ε) ^ D * ((K : ℝ) ^ 2) ^ D := by ring
  -- the number of lattice points
  have hMs : (Ms.card : ℝ) ≤ 25 / ε := by
    have hc : Ms.card = (2 * K + 1) * (2 * K + 1) := by
      rw [Finset.card_product, Int.card_Icc]
      have : (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [hc]
    push_cast
    have hinv : 1 ≤ (Real.sqrt ε)⁻¹ := by
      rw [le_inv_comm₀ one_pos hs, inv_one]; exact Real.sqrt_le_one.2 hε1'
    have h1 : 2 * (K : ℝ) + 1 ≤ 5 * (Real.sqrt ε)⁻¹ := by linarith
    have h2 : (2 * (K : ℝ) + 1) * (2 * K + 1) ≤ (5 * (Real.sqrt ε)⁻¹) * (5 * (Real.sqrt ε)⁻¹) :=
      mul_le_mul h1 h1 (by positivity) (by positivity)
    have h3 : (5 * (Real.sqrt ε)⁻¹) * (5 * (Real.sqrt ε)⁻¹) = 25 / ε := by
      rw [show (5 * (Real.sqrt ε)⁻¹) * (5 * (Real.sqrt ε)⁻¹) =
        25 * ((Real.sqrt ε) * (Real.sqrt ε))⁻¹ by rw [mul_inv]; ring,
        Real.mul_self_sqrt hε.le, div_eq_mul_inv]
    linarith
  have hIs : (Is.card : ℝ) ≤ 2 ^ D := by
    have := Finset.card_filter_le ((Finset.univ : Finset (Fin D)).powerset)
      (fun I => D ≤ 2 * I.card)
    rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hB0 : 0 ≤ (29 * Real.sqrt ε) ^ D * ((K : ℝ) ^ 2) ^ D := by positivity
  calc _ ≤ ((Ms.biUnion fun m => Is.biUnion fun I => box m I).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ m ∈ Ms, ((Is.biUnion fun I => box m I).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ m ∈ Ms, ∑ I ∈ Is, ((box m I).card : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ Ms, ∑ _I ∈ Is, (29 * Real.sqrt ε) ^ D * ((K : ℝ) ^ 2) ^ D :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun I hI => hbox m I hI
    _ = Ms.card * (Is.card * ((29 * Real.sqrt ε) ^ D * ((K : ℝ) ^ 2) ^ D)) := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ (25 / ε) * (2 ^ D * ((29 * Real.sqrt ε) ^ D * ((K : ℝ) ^ 2) ^ D)) := by
        gcongr
    _ = 25 / ε * (58 * Real.sqrt ε) ^ D * ((K : ℝ) ^ 2) ^ D := by
        have h58 : (58 * Real.sqrt ε) ^ D = 2 ^ D * (29 * Real.sqrt ε) ^ D := by
          rw [← mul_pow]; ring_nf
        rw [h58]
        ring

lemma ip_scale_right {ι : Type*} [Fintype ι] (t : ℝ) (u w : ι → ℂ) :
    ip u (fun p => (t : ℂ) * w p) = (t : ℂ) * ip u w := by
  simp only [ip, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **The tube bound for the grid code** (targets of norm at most one). -/
theorem grid_tube {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 3364) {D : ℕ} (hD : 0 < D)
    (w : Fin D → ℂ) (hw : nsq w ≤ 1) :
    ((Finset.univ.filter fun c : Fin D → Fin (gK ε) × Fin (gK ε) =>
      1 - ε ≤ ‖ip (gridVec c) w‖ ^ 2).card : ℝ) ≤
      25 / ε * (58 * Real.sqrt ε) ^ D * ((gK ε : ℝ) ^ 2) ^ D := by
  classical
  rcases (nsq_nonneg w).lt_or_eq with hpos | hzero
  · -- normalise the target
    set t := (Real.sqrt (nsq w))⁻¹ with ht
    have ht2 : t ^ 2 = (nsq w)⁻¹ := by rw [ht, inv_pow, Real.sq_sqrt hpos.le]
    set ŵ := fun i => (t : ℂ) * w i
    have hŵ : nsq ŵ = 1 := by rw [nsq_scale', ht2, inv_mul_cancel₀ hpos.ne']
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (grid_tube_unit hε hε1 hD ŵ hŵ)
    intro c hc
    have hc' := (Finset.mem_filter.1 hc).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hc'.trans ?_⟩
    rw [ip_scale_right, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ht2]
    have h1 : 1 ≤ (nsq w)⁻¹ := by rw [le_inv_comm₀ one_pos hpos, inv_one]; exact hw
    have h2 := sq_nonneg ‖ip (gridVec c) w‖
    nlinarith
  · -- a zero target meets no tube
    have hw0 : w = 0 := nsq_eq_zero hzero.symm
    have hempty : (Finset.univ.filter fun c : Fin D → Fin (gK ε) × Fin (gK ε) =>
        1 - ε ≤ ‖ip (gridVec c) w‖ ^ 2) = ∅ := by
      refine Finset.filter_false_of_mem fun c _ => ?_
      rw [hw0]
      simp only [ip, Pi.zero_apply, mul_zero, Finset.sum_const_zero, norm_zero]
      norm_num
      linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hs : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
    positivity

lemma gK_pos {ε : ℝ} (hε : 0 < ε) : 0 < gK ε := by
  unfold gK
  have : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  exact Nat.ceil_pos.2 (by positivity)

/-- **The grid code** for the sequential family (`0 < ε`). -/
noncomputable def gridCode (ε : ℝ) (hε : 0 < ε) : SeqCode where
  idx a := Fin (a + 1) → Fin (gK ε) × Fin (gK ε)
  vec _ c := gridVec c
  unit a c := nsq_gridVec (gK_pos hε) (Nat.succ_pos a) c

lemma card_gridCode_idx {ε : ℝ} (hε : 0 < ε) (a : ℕ) :
    (Fintype.card ((gridCode ε hε).idx a) : ℝ) = ((gK ε : ℝ) ^ 2) ^ (a + 1) := by
  change (Fintype.card (Fin (a + 1) → Fin (gK ε) × Fin (gK ε)) : ℝ) = _
  simp [sq]

/-- The tube bound of the grid code in the form used by `SeqCode.card_many_good`. -/
theorem gridCode_tube {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 3364) (a : ℕ)
    (w : Fin (a + 1) → ℂ) (hw : nsq w ≤ 1) :
    ((Finset.univ.filter fun c : (gridCode ε hε).idx a =>
      1 - ε ≤ ‖ip ((gridCode ε hε).vec a c) w‖ ^ 2).card : ℝ) ≤
      (25 / ε * (58 * Real.sqrt ε) ^ (a + 1)) * Fintype.card ((gridCode ε hε).idx a) := by
  rw [card_gridCode_idx]
  have := grid_tube hε hε1 (Nat.succ_pos a) w hw
  rw [mul_assoc] at this ⊢
  exact this

end Lower

end Graded
