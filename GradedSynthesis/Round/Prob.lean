import GradedSynthesis.Round.Det

/-!
# The probabilistic part of the rounding estimate (Section 5.5, Appendix B.2)

Under the hypotheses of `subG_lx`, for a fixed tree of unitary bases, one independent draw of the leaf roundings (`law`):

* `subG_lx`: for all vectors `x, y`, the real and imaginary parts of the test `x† X y` of the
  leaf contribution `X` (`lx`) at height `h` are sub-Gaussian with variance proxy
  `λ_h² ‖x‖² ‖y‖² / (4 · 64² z_h)` (`vH`), where `z_h` is the dimension. At a leaf this is the
  scalar Hoeffding lemma on the grid `0 < g ≤ λ₀ / (64 √b)` (Eq. (132) with `β = 1/64`); at an
  internal node the cells are independent, the change of bases is an isometry and
  `α² λ_h² / z_h = λ_{h+1}² / z_{h+1}` (Eq. (98)).

`Round/Tail.lean` uses these tests for the tail bound at a node (Eq. (144)), the union bound over
the internal nodes and the combined estimate.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Round

open Sec5

variable {sh : Shape} {cb : ℕ → ℕ}

/-! ### Bilinear tests -/

/-- The bilinear test `x† M y`. -/
noncomputable def tst {n : Type*} [Fintype n] (M : Matrix n n ℂ) (x y : n → ℂ) : ℂ :=
  (M *ᵥ y) ⬝ᵥ star x

/-- The squared Euclidean norm `‖x‖²`. -/
noncomputable def nsq {n : Type*} [Fintype n] (x : n → ℂ) : ℝ := ∑ a, ‖x a‖ ^ 2

/-- Block `i` of a vector at height `k + 1`. -/
def vblk {k : ℕ} (x : Ix sh (k + 1) → ℂ) (i : Fin (sh.R k)) : Ix sh k → ℂ := fun a => x (i, a)

lemma nsq_nonneg {n : Type*} [Fintype n] (x : n → ℂ) : 0 ≤ nsq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma tst_conj {n : Type*} [Fintype n] [DecidableEq n] (V M W : Matrix n n ℂ) (x y : n → ℂ) :
    tst (Vᴴ * M * W) x y = tst M (V *ᵥ x) (W *ᵥ y) := by
  have h := quad_expand Vᴴ M Wᴴ x y
  rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h
  unfold tst
  rw [h, dotProduct_comm]

lemma tst_smul {n : Type*} [Fintype n] (c : ℂ) (M : Matrix n n ℂ) (x y : n → ℂ) :
    tst (c • M) x y = c * tst M x y := by
  unfold tst
  rw [smul_mulVec, smul_dotProduct, smul_eq_mul]

lemma tst_asm {k : ℕ} (C : Cell sh k → Mat sh k) (x y : Ix sh (k + 1) → ℂ) :
    tst (asm C) x y = ∑ c : Cell sh k, tst (C c) (vblk x c.1) (vblk y c.2) := by
  rw [asm_eq_sum]
  unfold tst
  rw [Matrix.sum_mulVec, sum_dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [quad_expand, emb_conj_mulVec, emb_conj_mulVec, dotProduct_comm]
  rfl

lemma nsq_vblk {k : ℕ} (x : Ix sh (k + 1) → ℂ) : ∑ i, nsq (vblk x i) = nsq x := by
  unfold nsq vblk
  exact (Fintype.sum_prod_type (fun p : Fin (sh.R k) × Ix sh k => ‖x p‖ ^ 2)).symm

lemma nsq_cells {k : ℕ} (x y : Ix sh (k + 1) → ℂ) :
    ∑ c : Cell sh k, nsq (vblk x c.1) * nsq (vblk y c.2) = nsq x * nsq y := by
  rw [Fintype.sum_prod_type, ← nsq_vblk x, ← nsq_vblk y, Finset.sum_mul_sum]

lemma nsq_eq_dot {n : Type*} [Fintype n] (x : n → ℂ) : ((nsq x : ℝ) : ℂ) = star x ⬝ᵥ x := by
  unfold nsq dotProduct
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

lemma nsq_unitary {n : Type*} [Fintype n] [DecidableEq n] {V : Matrix n n ℂ}
    (hV : V ∈ unitaryGroup n ℂ) (x : n → ℂ) : nsq (V *ᵥ x) = nsq x := by
  have e : star (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = star x ⬝ᵥ x := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, unitary_left hV, one_mulVec]
  have h := nsq_eq_dot (V *ᵥ x)
  rw [e, ← nsq_eq_dot x] at h
  exact_mod_cast h

/-! ### Sub-Gaussian tests of the leaf contribution -/

variable (sh) in
/-- The variance scale `λ² / (4 · 64² z)` of a test at height `h`. -/
noncomputable def vH (lamH : ℕ → ℝ) (h : ℕ) : ℝ := lamH h ^ 2 / (4 * 64 ^ 2 * sh.dim h)

lemma vH_succ {al lamH : ℕ → ℝ} {h : ℕ}
    (hm : al h * Real.sqrt (sh.R h) * lamH h = lamH (h + 1)) :
    al h ^ 2 * vH sh lamH h = vH sh lamH (h + 1) := by
  unfold vH
  rw [← hm]
  have hR : (0 : ℝ) < sh.R h := by exact_mod_cast sh.hR h
  have hd : (0 : ℝ) < sh.dim h := by exact_mod_cast dim_pos sh h
  have hsq : Real.sqrt (sh.R h) ^ 2 = sh.R h := Real.sq_sqrt hR.le
  have e : (sh.dim (h + 1) : ℝ) = sh.R h * sh.dim h := by
    simp only [Shape.dim]; push_cast; ring
  rw [e, mul_pow, mul_pow, hsq]
  field_simp

variable {g : ℝ} {al lamH : ℕ → ℝ}

lemma rnd_sub_eq (A : Mat sh 0) (ω : LQ sh → Bool) :
    rnd g A ω - A = Matrix.of fun a a' =>
      (⟨lerr g A (a, a', false) (ω (a, a', false)), lerr g A (a, a', true) (ω (a, a', true))⟩ :
        ℂ) := by
  ext a a'
  rw [rnd_sub_apply]
  rfl

/-- The leaf tests for `0 < g ≤ λ₀/(64√b)` (scalar Hoeffding): `Re` and `Im` of `x† (C - A) y` for one leaf. -/
lemma subG_leaf (hg : 0 < g) (hgl : g ≤ lamH 0 / (64 * Real.sqrt sh.b)) (A : Mat sh 0)
    (x y : Ix sh 0 → ℂ) :
    SubG (leafLaw g A) (fun ω => (tst (rnd g A ω - A) x y).re) (vH sh lamH 0 * nsq x * nsq y) ∧
    SubG (leafLaw g A) (fun ω => (tst (rnd g A ω - A) x y).im) (vH sh lamH 0 * nsq x * nsq y) := by
  have hb : (0 : ℝ) < sh.b := by exact_mod_cast sh.hb
  have hsb : 0 < Real.sqrt sh.b := Real.sqrt_pos.2 hb
  have hg2 : g ^ 2 / 4 ≤ vH sh lamH 0 := by
    unfold vH
    have h1 : g * (64 * Real.sqrt sh.b) ≤ lamH 0 := by
      rw [le_div_iff₀ (by positivity)] at hgl; exact hgl
    have h2 : (g * (64 * Real.sqrt sh.b)) ^ 2 ≤ lamH 0 ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (g * (64 * Real.sqrt sh.b)) ^ 2 = g ^ 2 * (64 ^ 2 * sh.b) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hb.le]
    rw [h3] at h2
    have e : (sh.dim 0 : ℝ) = sh.b := rfl
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  have hxy : 0 ≤ nsq x * nsq y := mul_nonneg (nsq_nonneg x) (nsq_nonneg y)
  obtain ⟨hRe, hIm⟩ := sumSq_coef (sh := sh) 1 x y
  have key : ∀ c : LQ sh → ℝ, ∑ q, c q ^ 2 = 1 ^ 2 * (nsq x * nsq y) →
      ∑ q, (c q * g) ^ 2 / 4 ≤ vH sh lamH 0 * nsq x * nsq y := by
    intro c hc
    have e : ∑ q, (c q * g) ^ 2 / 4 = g ^ 2 / 4 * ∑ q, c q ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [e, hc, one_pow, one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hg2 hxy
  constructor
  · refine ((subG_leaf_sharp hg A (cRe 1 x y)).mono (key _ hRe)).congr fun ω => ?_
    have h := re_quad (sh := sh) 1 x y (fun q => lerr g A q (ω q))
    rw [Complex.ofReal_one, one_mul] at h
    unfold tst
    rw [rnd_sub_eq, dotProduct_comm, h]
  · refine ((subG_leaf_sharp hg A (cIm 1 x y)).mono (key _ hIm)).congr fun ω => ?_
    have h := im_quad (sh := sh) 1 x y (fun q => lerr g A q (ω q))
    rw [Complex.ofReal_one, one_mul] at h
    unfold tst
    rw [rnd_sub_eq, dotProduct_comm, h]

/-- Under the hypotheses of `subG_lx`, including `Uni`, `0 < g ≤ λ₀/(64√b)` and `α_i √R_i λ_i = λ_{i+1}` for `i < h`, for all vectors `x, y`,
`Re (x† X y)` and `Im (x† X y)` have variance proxy `vH h ‖x‖² ‖y‖²`. -/
theorem subG_lx (hg : 0 < g) (hgl : g ≤ lamH 0 / (64 * Real.sqrt sh.b)) :
    ∀ h, (∀ h' < h, al h' * Real.sqrt (sh.R h') * lamH h' = lamH (h' + 1)) →
      ∀ (B : Bases sh cb h) (A : Mat sh h), Uni h B → ∀ x y : Ix sh h → ℂ,
      SubG (law g al h B A) (fun ω => (tst (lx g al h B A ω) x y).re)
          (vH sh lamH h * nsq x * nsq y) ∧
        SubG (law g al h B A) (fun ω => (tst (lx g al h B A ω) x y).im)
          (vH sh lamH h * nsq x * nsq y) := by
  intro h
  induction h with
  | zero =>
    intro _ B A _ x y
    exact subG_leaf hg hgl A x y
  | succ h ih =>
    intro hm B A hU x y
    obtain ⟨hV, hW, hk⟩ := hU
    have hm' : ∀ h' < h, al h' * Real.sqrt (sh.R h') * lamH h' = lamH (h' + 1) :=
      fun h' hh' => hm h' (by omega)
    set X : Cell sh h → Om sh h → Mat sh h :=
      fun c ωc => lx g al h (B.2 c) (tgt al B.1 A c) ωc with hX
    set xc : Cell sh h → Ix sh h → ℂ := fun c => vblk (B.1.V *ᵥ x) c.1 with hxc
    set yc : Cell sh h → Ix sh h → ℂ := fun c => vblk (B.1.W *ᵥ y) c.2 with hyc
    have expand : ∀ ω : Om sh (h + 1), tst (lx g al (h + 1) B A ω) x y =
        ∑ c, (al h : ℂ) * tst (X c (ω c)) (xc c) (yc c) := by
      intro ω
      show tst ((B.1.V)ᴴ * ((al h : ℂ) • asm fun c => X c (ω c)) * B.1.W) x y = _
      rw [tst_conj, tst_smul, tst_asm, Finset.mul_sum]
    have hvar : ∑ c, al h ^ 2 * (vH sh lamH h * nsq (xc c) * nsq (yc c)) =
        vH sh lamH (h + 1) * nsq x * nsq y := by
      have e : ∀ c, al h ^ 2 * (vH sh lamH h * nsq (xc c) * nsq (yc c)) =
          al h ^ 2 * vH sh lamH h * (nsq (xc c) * nsq (yc c)) := fun c => by ring
      simp only [e]
      rw [← Finset.mul_sum, hxc, hyc, nsq_cells, nsq_unitary hV, nsq_unitary hW,
        vH_succ (hm h (by omega))]
      ring
    have hlaw : law g al (h + 1) B A =
        FinLaw.pi fun c : Cell sh h => law g al h (B.2 c) (tgt al B.1 A c) := rfl
    constructor
    · have hpi := SubG.pi (fun c : Cell sh h => law g al h (B.2 c) (tgt al B.1 A c))
        (fun c ωc => al h * (tst (X c ωc) (xc c) (yc c)).re)
        (fun c => al h ^ 2 * (vH sh lamH h * nsq (xc c) * nsq (yc c)))
        (fun c => ((ih hm' (B.2 c) (tgt al B.1 A c) (hk c) (xc c) (yc c)).1.const_mul (al h)))
      rw [hvar, ← hlaw] at hpi
      refine hpi.congr fun ω => ?_
      rw [expand, Complex.re_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Complex.re_ofReal_mul]
    · have hpi := SubG.pi (fun c : Cell sh h => law g al h (B.2 c) (tgt al B.1 A c))
        (fun c ωc => al h * (tst (X c ωc) (xc c) (yc c)).im)
        (fun c => al h ^ 2 * (vH sh lamH h * nsq (xc c) * nsq (yc c)))
        (fun c => ((ih hm' (B.2 c) (tgt al B.1 A c) (hk c) (xc c) (yc c)).2.const_mul (al h)))
      rw [hvar, ← hlaw] at hpi
      refine hpi.congr fun ω => ?_
      rw [expand, Complex.im_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Complex.im_ofReal_mul]

end Round

end Graded
