import GradedSynthesis.Sec5.Local

/-!
# The leaf contribution: scalar Hoeffding with all internal pilot data fixed

This is the leaf estimate of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md); the corresponding estimate of Section 5.5 is Eq. (145).

Fix a node of height `k + 1` and the pilot data of **all** internal nodes of its subtree (the top
part at gap `k`). The conditional law of the leaf roundings is the product of the entry laws on the
prescribed grids (`subLaw`, `Sec5/Split.lean`). The leaf contribution
`X = ∑_{leaves p} p_{wL} L_p E_p R_pᴴ` is a linear function of the independent centred rounding
errors, each in `[-g, g]`. For unit test vectors `x, y` the real and imaginary parts of `x* X y`
have coefficient vectors of squared norm `p_{wL}² ‖x‖² ‖y‖²` (the Frobenius isometry
`sum_sumSq_trL_trR`), so scalar Hoeffding gives a sub-Gaussian tail with variance proxy
`g² p_{wL}² ≤ β² λ² / z`. A net of `≤ 2^{20 z}` points and `‖X‖ ≤ 2 max_{net} |x*Xy|` give

`ℙ{‖X‖ > 40 βλ | all internal pilot data} ≤ e^{-20 z}` (`leaf_tail_cond`),

and averaging over the internal pilot data gives the unconditional bound (`leaf_tail`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

variable {sh : Shape} {D : Data sh} {P : Par sh}

/-! ### The rounding errors as real coordinates -/

/-- The error of the real coordinate `q` of a leaf rounding. -/
noncomputable def lerr (g : ℝ) (A : Mat sh 0) (q : LQ sh) (b : Bool) : ℝ :=
  rv g (coord A q) b - coord A q

lemma rnd_sub_apply (g : ℝ) (A : Mat sh 0) (ω : LQ sh → Bool) (a a' : Ix sh 0) :
    (rnd g A ω - A) a a' =
      ⟨lerr g A (a, a', false) (ω (a, a', false)), lerr g A (a, a', true) (ω (a, a', true))⟩ := by
  apply Complex.ext <;> simp [rnd, lerr, coord]

/-- `x* (L E Rᴴ) y = (Lᴴx)* E (Rᴴy)`. -/
lemma quad_expand {N n : Type*} [Fintype N] [Fintype n] (L : Matrix N n ℂ) (E : Matrix n n ℂ)
    (R : Matrix N n ℂ) (x y : N → ℂ) :
    ((L * E * Rᴴ) *ᵥ y) ⬝ᵥ star x = star (Lᴴ *ᵥ x) ⬝ᵥ (E *ᵥ (Rᴴ *ᵥ y)) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose]

/-- Sums over leaf coordinates. -/
lemma sum_LQ (f : LQ sh → ℝ) :
    ∑ q, f q = ∑ a : Ix sh 0, ∑ a' : Ix sh 0, (f (a, a', false) + f (a, a', true)) := by
  change ∑ q : Ix sh 0 × Ix sh 0 × Bool, f q = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Fintype.sum_bool, add_comm]

/-- Coefficients of the real part. -/
noncomputable def cRe (s : ℝ) (x y : Ix sh 0 → ℂ) (q : LQ sh) : ℝ :=
  if q.2.2 then -((s : ℂ) * star (x q.1) * y q.2.1).im else ((s : ℂ) * star (x q.1) * y q.2.1).re

/-- Coefficients of the imaginary part. -/
noncomputable def cIm (s : ℝ) (x y : Ix sh 0 → ℂ) (q : LQ sh) : ℝ :=
  if q.2.2 then ((s : ℂ) * star (x q.1) * y q.2.1).re else ((s : ℂ) * star (x q.1) * y q.2.1).im

lemma re_quad (s : ℝ) (x y : Ix sh 0 → ℂ) (er : LQ sh → ℝ) :
    ((s : ℂ) * (star x ⬝ᵥ ((Matrix.of fun a a' => (⟨er (a, a', false), er (a, a', true)⟩ : ℂ)) *ᵥ
      y))).re = ∑ q, cRe s x y q * er q := by
  rw [sum_LQ]
  simp only [dotProduct, mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum, Complex.re_sum,
    cRe, Bool.false_eq_true, if_false, if_true]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma im_quad (s : ℝ) (x y : Ix sh 0 → ℂ) (er : LQ sh → ℝ) :
    ((s : ℂ) * (star x ⬝ᵥ ((Matrix.of fun a a' => (⟨er (a, a', false), er (a, a', true)⟩ : ℂ)) *ᵥ
      y))).im = ∑ q, cIm s x y q * er q := by
  rw [sum_LQ]
  simp only [dotProduct, mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum, Complex.im_sum,
    cIm, Bool.false_eq_true, if_false, if_true]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma sumSq_coef (s : ℝ) (x y : Ix sh 0 → ℂ) :
    ∑ q, cRe s x y q ^ 2 = s ^ 2 * ((∑ a, ‖x a‖ ^ 2) * ∑ a', ‖y a'‖ ^ 2) ∧
    ∑ q, cIm s x y q ^ 2 = s ^ 2 * ((∑ a, ‖x a‖ ^ 2) * ∑ a', ‖y a'‖ ^ 2) := by
  have key : ∀ a a', ((s : ℂ) * star (x a) * y a').re ^ 2 + ((s : ℂ) * star (x a) * y a').im ^ 2 =
      s ^ 2 * (‖x a‖ ^ 2 * ‖y a'‖ ^ 2) := by
    intro a a'
    have h := Complex.normSq_apply ((s : ℂ) * star (x a) * y a')
    rw [Complex.normSq_eq_norm_sq] at h
    rw [sq, sq, ← h, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
    rw [mul_pow, mul_pow, sq_abs]; ring
  constructor
  · rw [sum_LQ, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [cRe, Bool.false_eq_true, if_false, if_true, neg_sq]
    rw [key]
  · rw [sum_LQ, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [cIm, Bool.false_eq_true, if_false, if_true]
    rw [add_comm, key]

/-! ### Sub-Gaussian leaves -/

/-- A leaf rounding: any fixed linear form in its coordinate errors is sub-Gaussian. -/
lemma subG_leaf {g : ℝ} (hg : 0 < g) (A : Mat sh 0) (c : LQ sh → ℝ) :
    SubG (leafLaw g A) (fun ω => ∑ q, c q * lerr g A q (ω q)) (∑ q, (|c q| * g) ^ 2) := by
  unfold leafLaw
  refine SubG.pi _ (fun q b => c q * lerr g A q b) _ fun q => ?_
  refine SubG.of_bdd _ _ ?_ ?_
  · rw [FinLaw.E_const_mul]
    have := bern_E_rv_sub hg (coord A q)
    unfold lerr
    simp only [this, mul_zero]
  · intro b
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_rv_sub_le hg _ b) (abs_nonneg _)

/-! ### The conditional leaf tail -/

/-- Real-coordinate form of the leaf contribution for fixed test vectors. -/
lemma leaf_form {ι N : Type*} [Fintype ι] [Fintype N] (g : ℝ) (A : ι → Mat sh 0)
    (Lp Rp : ι → Matrix N (Ix sh 0) ℂ) (s : ℝ) (x y : N → ℂ) (β : ι → LQ sh → Bool) :
    ((∑ p, ((s : ℝ) : ℂ) • (Lp p * (rnd g (A p) (β p) - A p) * (Rp p)ᴴ)) *ᵥ y) ⬝ᵥ star x =
      ∑ p, (s : ℂ) * (star ((Lp p)ᴴ *ᵥ x) ⬝ᵥ
        ((Matrix.of fun a a' => (⟨lerr g (A p) (a, a', false) (β p (a, a', false)),
          lerr g (A p) (a, a', true) (β p (a, a', true))⟩ : ℂ)) *ᵥ ((Rp p)ᴴ *ᵥ y))) := by
  rw [Matrix.sum_mulVec, sum_dotProduct]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mulVec, smul_dotProduct, quad_expand, smul_eq_mul]
  congr 3

/-- **Conditional leaf tail** (generic form: independent leaves with arbitrary targets and
transports forming a Frobenius isometry). -/
theorem leaf_tail_generic {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N]
    (hN : 0 < Fintype.card N) {g : ℝ} (hg : 0 < g) (A : ι → Mat sh 0)
    (Lp Rp : ι → Matrix N (Ix sh 0) ℂ) {s : ℝ} (hs : 0 < s)
    (hfrob : ∀ v w : N → ℂ, ∑ p, (∑ x, ‖((Lp p)ᴴ *ᵥ v) x‖ ^ 2) * (∑ y, ‖((Rp p)ᴴ *ᵥ w) y‖ ^ 2) =
      (∑ x, ‖v x‖ ^ 2) * (∑ y, ‖w y‖ ^ 2))
    {b : ℝ} (hb : 0 < b) (hgs : g * s ≤ b / Real.sqrt (Fintype.card N)) :
    (FinLaw.pi fun p => leafLaw g (A p)).P
        {β | 40 * b < ‖∑ p, ((s : ℝ) : ℂ) • (Lp p * (rnd g (A p) (β p) - A p) * (Rp p)ᴴ)‖} ≤
      Real.exp (-(20 * (Fintype.card N : ℝ))) := by
  classical
  set ν := FinLaw.pi fun p => leafLaw g (A p) with hν
  set X : (ι → LQ sh → Bool) → Matrix N N ℂ :=
    fun β => ∑ p, ((s : ℝ) : ℂ) • (Lp p * (rnd g (A p) (β p) - A p) * (Rp p)ᴴ) with hX
  set NS := DAux.netSet N with hNS
  set t : ℝ := 10 * b with ht
  have ht0 : 0 ≤ t := by positivity
  set V : ℝ := g ^ 2 * s ^ 2 with hV
  have hV0 : 0 < V := by positivity
  -- each test is sub-Gaussian
  have hvec : ∀ u ∈ NS, ∑ i, ‖DAux.netVec N u i‖ ^ 2 ≤ 1 := by
    intro u hu
    have := (Finset.mem_filter.1 hu).2.2
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_norm_sq _).symm
  have hsub : ∀ u₁ ∈ NS, ∀ u₂ ∈ NS,
      SubG ν (fun β => ((X β *ᵥ DAux.netVec N u₂) ⬝ᵥ star (DAux.netVec N u₁)).re) V ∧
      SubG ν (fun β => ((X β *ᵥ DAux.netVec N u₂) ⬝ᵥ star (DAux.netVec N u₁)).im) V := by
    intro u₁ hu₁ u₂ hu₂
    set x := DAux.netVec N u₁
    set y := DAux.netVec N u₂
    set xp : ι → Ix sh 0 → ℂ := fun p => (Lp p)ᴴ *ᵥ x
    set yp : ι → Ix sh 0 → ℂ := fun p => (Rp p)ᴴ *ᵥ y
    have hfr := hfrob x y
    have hx1 := hvec u₁ hu₁
    have hy1 := hvec u₂ hu₂
    have hxy : (∑ i, ‖x i‖ ^ 2) * (∑ i, ‖y i‖ ^ 2) ≤ 1 := by
      have h0 : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      nlinarith
    have hvar : ∀ c : ι → LQ sh → ℝ,
        (∀ p, ∑ q, c p q ^ 2 = s ^ 2 * ((∑ a, ‖xp p a‖ ^ 2) * ∑ a', ‖yp p a'‖ ^ 2)) →
        ∑ p, ∑ q, (|c p q| * g) ^ 2 ≤ V := by
      intro c hc
      have e : ∑ p, ∑ q, (|c p q| * g) ^ 2 = g ^ 2 * ∑ p, ∑ q, c p q ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [mul_pow, sq_abs]; ring
      rw [e]
      simp only [hc]
      rw [← Finset.mul_sum, hfr, hV]
      have : 0 ≤ g ^ 2 * s ^ 2 := by positivity
      nlinarith
    constructor
    · have h1 := SubG.pi (fun p => leafLaw g (A p))
        (fun p ω => ∑ q, cRe s (xp p) (yp p) q * lerr g (A p) q (ω q)) _
        (fun p => subG_leaf hg (A p) (cRe s (xp p) (yp p)))
      refine (h1.mono (hvar _ fun p => (sumSq_coef s (xp p) (yp p)).1)).congr fun β => ?_
      rw [hX]
      simp only
      rw [leaf_form, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [re_quad s (xp p) (yp p) (fun q => lerr g (A p) q (β p q))]
    · have h1 := SubG.pi (fun p => leafLaw g (A p))
        (fun p ω => ∑ q, cIm s (xp p) (yp p) q * lerr g (A p) q (ω q)) _
        (fun p => subG_leaf hg (A p) (cIm s (xp p) (yp p)))
      refine (h1.mono (hvar _ fun p => (sumSq_coef s (xp p) (yp p)).2)).congr fun β => ?_
      rw [hX]
      simp only
      rw [leaf_form, Complex.im_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [im_quad s (xp p) (yp p) (fun q => lerr g (A p) q (β p q))]
  -- the bad event is covered by the test events
  set Sre : NS × NS → Set (ι → LQ sh → Bool) := fun u =>
    {β | t ≤ |((X β *ᵥ DAux.netVec N u.2.1) ⬝ᵥ star (DAux.netVec N u.1.1)).re|}
  set Sim : NS × NS → Set (ι → LQ sh → Bool) := fun u =>
    {β | t ≤ |((X β *ᵥ DAux.netVec N u.2.1) ⬝ᵥ star (DAux.netVec N u.1.1)).im|}
  have hcover : {β | 40 * b < ‖X β‖} ⊆ (⋃ u, Sre u) ∪ ⋃ u, Sim u := by
    intro β hβ
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hcon
    have hall : ∀ t₁ ∈ NS, ∀ t₂ ∈ NS,
        ‖(X β *ᵥ DAux.netVec N t₂) ⬝ᵥ star (DAux.netVec N t₁)‖ ≤ 2 * t := by
      intro t₁ h₁ t₂ h₂
      have a1 := hcon.1 (⟨t₁, h₁⟩, ⟨t₂, h₂⟩)
      have a2 := hcon.2 (⟨t₁, h₁⟩, ⟨t₂, h₂⟩)
      simp only [Sre, Sim, Set.mem_setOf_eq, not_le] at a1 a2
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      linarith
    have := DAux.opNorm_le_of_netSet hN (X β) (by positivity) hall
    simp only [Set.mem_setOf_eq] at hβ
    rw [ht] at this
    linarith
  -- each test event has small probability
  have hexp : 2 * Real.exp (-(t ^ 2) / (2 * V)) ≤ 2 * Real.exp (-(50 * (Fintype.card N : ℝ))) := by
    gcongr
    have hN' : (0 : ℝ) < Fintype.card N := by exact_mod_cast hN
    have hsq : (g * s) ^ 2 ≤ b ^ 2 / Fintype.card N := by
      have h1 := pow_le_pow_left₀ (by positivity) hgs 2
      rwa [div_pow, Real.sq_sqrt hN'.le] at h1
    rw [ht, hV, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have : (g * s) ^ 2 * Fintype.card N ≤ b ^ 2 := by
      rwa [le_div_iff₀ hN'] at hsq
    nlinarith
  have hpre : ∀ u, ν.P (Sre u) ≤ 2 * Real.exp (-(50 * (Fintype.card N : ℝ))) :=
    fun u => ((hsub _ u.1.2 _ u.2.2).1.abs_tail ht0 hV0).trans hexp
  have hpim : ∀ u, ν.P (Sim u) ≤ 2 * Real.exp (-(50 * (Fintype.card N : ℝ))) :=
    fun u => ((hsub _ u.1.2 _ u.2.2).2.abs_tail ht0 hV0).trans hexp
  -- union bound
  have hcard : (Fintype.card (NS × NS) : ℝ) ≤ 2 ^ (40 * Fintype.card N) := by
    rw [Fintype.card_prod, Fintype.card_coe]
    have h1 : ((NS.card : ℕ) : ℝ) ≤ 2 ^ (20 * Fintype.card N) := by
      exact_mod_cast DAux.card_netSet_le N
    push_cast
    calc (NS.card : ℝ) * NS.card ≤ 2 ^ (20 * Fintype.card N) * 2 ^ (20 * Fintype.card N) := by
          gcongr
      _ = 2 ^ (40 * Fintype.card N) := by rw [← pow_add]; ring_nf
  calc ν.P {β | 40 * b < ‖X β‖}
      ≤ ν.P ((⋃ u, Sre u) ∪ ⋃ u, Sim u) := FinLaw.P_mono _ hcover
    _ ≤ ν.P (⋃ u, Sre u) + ν.P (⋃ u, Sim u) := FinLaw.P_union_two _ _ _
    _ ≤ ∑ u, ν.P (Sre u) + ∑ u, ν.P (Sim u) :=
        add_le_add (FinLaw.P_union_le _ _) (FinLaw.P_union_le _ _)
    _ ≤ ∑ _u : NS × NS, 2 * Real.exp (-(50 * (Fintype.card N : ℝ))) +
          ∑ _u : NS × NS, 2 * Real.exp (-(50 * (Fintype.card N : ℝ))) :=
        add_le_add (Finset.sum_le_sum fun u _ => hpre u) (Finset.sum_le_sum fun u _ => hpim u)
    _ = 4 * (Fintype.card (NS × NS) : ℝ) * Real.exp (-(50 * (Fintype.card N : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ 4 * 2 ^ (40 * Fintype.card N) * Real.exp (-(50 * (Fintype.card N : ℝ))) := by
        gcongr
    _ ≤ Real.exp (-(20 * (Fintype.card N : ℝ))) := by
        have h2 : (2 : ℝ) ^ (40 * Fintype.card N) ≤ Real.exp (28 * (Fintype.card N : ℝ)) := by
          rw [pow_mul]
          have h3 : (2 : ℝ) ^ 40 ≤ Real.exp 28 := by
            have h4 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
            have h5 : (2 : ℝ) ^ 40 = Real.exp (40 * Real.log 2) := by
              rw [← Real.log_rpow (by norm_num), Real.exp_log (by positivity)]; norm_num
            rw [h5]
            exact Real.exp_le_exp.2 (by linarith)
          calc ((2 : ℝ) ^ 40) ^ Fintype.card N ≤ Real.exp 28 ^ Fintype.card N :=
                pow_le_pow_left₀ (by positivity) h3 _
            _ = Real.exp (28 * (Fintype.card N : ℝ)) := by
                rw [← Real.exp_nat_mul]; ring_nf
        have hN1 : (1 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
        have h6 : 4 ≤ Real.exp (2 * (Fintype.card N : ℝ)) := by
          have := Real.add_one_le_exp (2 * (Fintype.card N : ℝ))
          have h7 : (4 : ℝ) ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (1 : ℝ)
            have h8 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos 1]
          exact h7.trans (Real.exp_le_exp.2 (by linarith))
        calc 4 * 2 ^ (40 * Fintype.card N) * Real.exp (-(50 * (Fintype.card N : ℝ)))
            ≤ Real.exp (2 * (Fintype.card N : ℝ)) * Real.exp (28 * (Fintype.card N : ℝ)) *
                Real.exp (-(50 * (Fintype.card N : ℝ))) := by gcongr
          _ = Real.exp (-(20 * (Fintype.card N : ℝ))) := by
              rw [← Real.exp_add, ← Real.exp_add]; ring_nf

end Graded.Sec5

namespace Graded.Sec5

variable {sh : Shape} {D : Data sh} {P : Par sh}

/-- The generic conditional leaf tail at a height known to be `0`. -/
lemma leaf_tail_m {m : ℕ} (hm : m = 0) {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N]
    [DecidableEq N] (hN : 0 < Fintype.card N) (hg : 0 < D.g) (A : ι → Mat sh m)
    (Lp Rp : ι → Matrix N (Ix sh m) ℂ) {s : ℝ} (hs : 0 < s)
    (hfrob : ∀ v w : N → ℂ, ∑ p, (∑ x, ‖((Lp p)ᴴ *ᵥ v) x‖ ^ 2) * (∑ y, ‖((Rp p)ᴴ *ᵥ w) y‖ ^ 2) =
      (∑ x, ‖v x‖ ^ 2) * (∑ y, ‖w y‖ ^ 2))
    {b : ℝ} (hb : 0 < b) (hgs : D.g * s ≤ b / Real.sqrt (Fintype.card N)) :
    (FinLaw.pi fun p => law D m (A p)).P
        {β | 40 * b < ‖∑ p, ((s : ℝ) : ℂ) • (Lp p * birth D m (A p) (β p) * (Rp p)ᴴ)‖} ≤
      Real.exp (-(20 * (Fintype.card N : ℝ))) := by
  subst hm
  exact leaf_tail_generic hN hg A Lp Rp hs hfrob hb hgs

lemma dim_mono : ∀ {h H : ℕ}, h ≤ H → sh.dim h ≤ sh.dim H
  | h, 0, hh => by rw [Nat.le_zero.1 hh]
  | h, H + 1, hh => by
    rcases Nat.lt_or_ge h (H + 1) with h1 | h1
    · have := dim_mono (h := h) (H := H) (by omega)
      change sh.dim h ≤ sh.R H * sh.dim H
      exact this.trans (Nat.le_mul_of_pos_left _ (sh.hR H))
    · rw [show h = H + 1 by omega]

/-- **The leaf contribution** (`C₅ = 40`): averaged over the internal pilot data,
`ℙ{‖X_w‖ > 40βλ_w} ≤ e^{-20 n²}`. -/
theorem leaf_tail (hP : Hyp D P) {k : ℕ} (hk : k < P.L) (T : Cell sh k → Mat sh k) :
    (kidsLaw D k T).P
        {ω | 40 * (P.β * P.lam (k + 1)) < ‖∑ p : Pos sh k k, term D k k T ω p‖} ≤
      Real.exp (-(20 * (P.n : ℝ) ^ 2)) := by
  have hbh : bh k k = 0 := by rw [bh_eq, Nat.sub_self]
  have hb : 0 < P.β * P.lam (k + 1) := mul_pos hP.β_pos (hP.lam_pos (k + 1) (by omega))
  have hcard : Fintype.card (Ix sh (k + 1)) = sh.dim (k + 1) := card_Ix sh (k + 1)
  have hN : 0 < Fintype.card (Ix sh (k + 1)) := by rw [hcard]; exact dim_pos sh _
  have hgs : D.g * sc D k k ≤ P.β * P.lam (k + 1) / Real.sqrt (Fintype.card (Ix sh (k + 1))) := by
    rw [sc_eq_scal k k le_rfl, hbh, hcard]
    exact hP.g_le (k + 1) (by omega) (by omega)
  refine P_kidsLaw_le D k k le_rfl T _ fun τ => ?_
  have hev : {β | join k k le_rfl τ β ∈
      {ω | 40 * (P.β * P.lam (k + 1)) < ‖∑ p : Pos sh k k, term D k k T ω p‖}} =
      {β | 40 * (P.β * P.lam (k + 1)) < ‖∑ p, ((sc D k k : ℝ) : ℂ) •
        (trL D k k T τ p * birth D (bh k k) (inp D k k T τ p) (β p) * (trR D k k T τ p)ᴴ)‖} := by
    ext β
    simp only [Set.mem_setOf_eq, term, topOf_join, botOf_join]
  rw [hev]
  refine (leaf_tail_m hbh hN hP.g_pos (inp D k k T τ) (trL D k k T τ) (trR D k k T τ)
    (sc_pos hP.ς_pos k k) (sum_sumSq_trL_trR hP.unit k k le_rfl T τ) hb hgs).trans ?_
  rw [hcard]
  have h1 : (P.n : ℝ) ^ 2 ≤ sh.dim (k + 1) := by
    exact_mod_cast hP.dim_ge (k + 1) (by omega) (by omega)
  exact Real.exp_le_exp.2 (by linarith)

end Graded.Sec5
