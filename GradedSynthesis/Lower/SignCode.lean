import GradedSynthesis.Lower.Family
import GradedSynthesis.Prob.Hoeffding

/-!
# The sign code: coarse tubes are exponentially small

The sign code in dimension `D` consists of the `4^D` vectors `x / √(2D)` with entries
`x_i ∈ {±1 ± i}`. For a target `w` with `‖w‖ ≤ 1`,
`⟨x, w⟩ = X + i Y` with `X = ∑_i (s_i Re w_i + t_i Im w_i)` and `Y = ∑_i (s_i Im w_i − t_i Re w_i)`
for independent uniform signs `s_i, t_i`. Both are sums of independent centred terms bounded by
`|Re w_i| + |Im w_i|`, hence sub-Gaussian with variance proxy at most `2` (Hoeffding). If
`|⟨v, w⟩|² ≥ 1/2` for the code vector `v = x/√(2D)`, then `X² + Y² ≥ D`, so `|X|` or `|Y|` is at
least `√(D/2)`; each has probability at most `2 e^{−D/8}` (`signCode_tube`).
-/

open Matrix

namespace Graded

namespace Lower

/-- `±1` from a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]

/-- The uniform law on two bits. -/
noncomputable def unif4 : FinLaw (Bool × Bool) where
  w _ := 1 / 4
  nonneg _ := by norm_num
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    norm_num

/-- The uniform law on strings of `D` pairs of bits. -/
noncomputable def unifStr (D : ℕ) : FinLaw (Fin D → Bool × Bool) := FinLaw.pi fun _ => unif4

lemma unifStr_P (D : ℕ) (s : Set (Fin D → Bool × Bool)) [DecidablePred (· ∈ s)] :
    (unifStr D).P s = (Finset.univ.filter (· ∈ s)).card / 4 ^ D := by
  rw [FinLaw.P_eq_sum]
  have hw : ∀ ω : Fin D → Bool × Bool, (unifStr D).w ω = (1 / 4) ^ D := by
    intro ω
    simp [unifStr, FinLaw.pi, unif4]
  simp only [hw]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [div_pow, one_pow]
  ring

/-- The sign code vector `x / √(2D)` with `x_i = ±1 ± i`. -/
noncomputable def signVec (D : ℕ) (c : Fin D → Bool × Bool) : Fin D → ℂ :=
  fun i => (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) * ((sgn (c i).1 : ℂ) + (sgn (c i).2 : ℂ) * Complex.I)

lemma norm_sq_sgn_add (s t : Bool) :
    ‖(sgn s : ℂ) + (sgn t : ℂ) * Complex.I‖ ^ 2 = 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.add_im, Complex.mul_im,
    zero_add, add_zero]
  cases s <;> cases t <;> norm_num [sgn]

lemma nsq_signVec {D : ℕ} (hD : 0 < D) (c : Fin D → Bool × Bool) : nsq (signVec D c) = 1 := by
  unfold nsq signVec
  have h2D : (0 : ℝ) < 2 * D := by positivity
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt h2D.le, norm_sq_sgn_add]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The overlap with a sign vector in real coordinates. -/
lemma ip_signVec {D : ℕ} (c : Fin D → Bool × Bool) (w : Fin D → ℂ) :
    ip (signVec D c) w = (((Real.sqrt (2 * D))⁻¹ : ℝ) : ℂ) *
      (((∑ i, (sgn (c i).1 * (w i).re + sgn (c i).2 * (w i).im) : ℝ) : ℂ) +
        ((∑ i, (sgn (c i).1 * (w i).im - sgn (c i).2 * (w i).re) : ℝ) : ℂ) * Complex.I) := by
  unfold ip signVec
  generalize ((Real.sqrt (2 * (D : ℝ)))⁻¹ : ℝ) = r
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : w i = ((w i).re : ℂ) + ((w i).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
  conv_lhs => rw [hw]
  simp only [star_mul', star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  linear_combination (-(r : ℂ) * (sgn (c i).2 : ℂ) * ((w i).im : ℂ)) * Complex.I_sq

/-- A centred bounded coordinate. -/
lemma subG_coord (α β : ℝ) :
    SubG unif4 (fun p : Bool × Bool => sgn p.1 * α + sgn p.2 * β) ((|α| + |β|) ^ 2) := by
  apply SubG.of_bdd
  · simp [FinLaw.E, unif4, Fintype.sum_prod_type, sgn]
    ring
  · intro p
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sgn, abs_sgn, one_mul, one_mul]

lemma sum_abs_add_sq_le {D : ℕ} (w : Fin D → ℂ) (hw : nsq w ≤ 1) (f g : ℂ → ℝ)
    (hfg : ∀ z, f z ^ 2 + g z ^ 2 = ‖z‖ ^ 2) :
    ∑ i, (|f (w i)| + |g (w i)|) ^ 2 ≤ 2 := by
  have h : ∀ i, (|f (w i)| + |g (w i)|) ^ 2 ≤ 2 * ‖w i‖ ^ 2 := by
    intro i
    rw [← hfg]
    nlinarith [sq_nonneg (|f (w i)| - |g (w i)|), sq_abs (f (w i)), sq_abs (g (w i))]
  calc ∑ i, (|f (w i)| + |g (w i)|) ^ 2 ≤ ∑ i, 2 * ‖w i‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = 2 * nsq w := by rw [nsq, Finset.mul_sum]
    _ ≤ 2 := by linarith

/-- **The tube bound for the sign code.** At threshold `τ ≥ 1/2`, at most the fraction
`4 e^{−D/8}` of the sign vectors in dimension `D` has squared overlap at least `τ` with a vector
of norm at most one. -/
theorem signVec_tube {D : ℕ} (hD : 0 < D) {τ : ℝ} (hτ : 1 / 2 ≤ τ) (w : Fin D → ℂ)
    (hw : nsq w ≤ 1) :
    ((Finset.univ.filter fun c : Fin D → Bool × Bool => τ ≤ ‖ip (signVec D c) w‖ ^ 2).card : ℝ)
      ≤ 4 * Real.exp (-(D : ℝ) / 8) * 4 ^ D := by
  classical
  set X : (Fin D → Bool × Bool) → ℝ :=
    fun c => ∑ i, (sgn (c i).1 * (w i).re + sgn (c i).2 * (w i).im)
  set Y : (Fin D → Bool × Bool) → ℝ :=
    fun c => ∑ i, (sgn (c i).1 * (w i).im + sgn (c i).2 * (-(w i).re))
  have hX : SubG (unifStr D) X 2 := by
    have := SubG.pi (fun _ : Fin D => unif4)
      (fun i (p : Bool × Bool) => sgn p.1 * (w i).re + sgn p.2 * (w i).im)
      (fun i => (|(w i).re| + |(w i).im|) ^ 2) fun i => subG_coord _ _
    refine this.mono ?_
    exact sum_abs_add_sq_le w hw Complex.re Complex.im fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hY : SubG (unifStr D) Y 2 := by
    have := SubG.pi (fun _ : Fin D => unif4)
      (fun i (p : Bool × Bool) => sgn p.1 * (w i).im + sgn p.2 * (-(w i).re))
      (fun i => (|(w i).im| + |-(w i).re|) ^ 2) fun i => subG_coord _ _
    refine this.mono ?_
    exact sum_abs_add_sq_le w hw Complex.im (fun z => -z.re) fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
  set t := Real.sqrt (D / 2)
  have ht : t ^ 2 = D / 2 := Real.sq_sqrt (by positivity)
  -- the tube lies in the union of the two tails
  have hsub : {c : Fin D → Bool × Bool | τ ≤ ‖ip (signVec D c) w‖ ^ 2} ⊆
      {c | t ≤ |X c|} ∪ {c | t ≤ |Y c|} := by
    intro c hc
    simp only [Set.mem_setOf_eq] at hc
    have h2D : (0 : ℝ) < 2 * D := by positivity
    have hn : ‖ip (signVec D c) w‖ ^ 2 = (X c ^ 2 + Y c ^ 2) / (2 * D) := by
      rw [ip_signVec, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, inv_pow, Real.sq_sqrt h2D.le, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, Complex.add_im,
        Complex.mul_im, zero_add, add_zero]
      have hY' : (∑ i, (sgn (c i).1 * (w i).im - sgn (c i).2 * (w i).re)) = Y c := by
        simp only [Y]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hY']
      field_simp
      ring
    rw [hn, le_div_iff₀ h2D] at hc
    have hsq : D ≤ X c ^ 2 + Y c ^ 2 := by nlinarith
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hcon
    have h1 : X c ^ 2 < t ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ hcon.1 (abs_nonneg _) two_ne_zero
    have h2 : Y c ^ 2 < t ^ 2 := by
      rw [← sq_abs (Y c)]; exact pow_lt_pow_left₀ hcon.2 (abs_nonneg _) two_ne_zero
    rw [ht] at h1 h2
    linarith
  have hP := (FinLaw.P_mono (unifStr D) hsub).trans (FinLaw.P_union_two (unifStr D) _ _)
  have hPX := hX.abs_tail (t := t) (Real.sqrt_nonneg _) two_pos
  have hPY := hY.abs_tail (t := t) (Real.sqrt_nonneg _) two_pos
  rw [ht] at hPX hPY
  have hexp : Real.exp (-(D / 2 : ℝ) / (2 * 2)) = Real.exp (-(D : ℝ) / 8) := by
    congr 1; ring
  rw [hexp] at hPX hPY
  rw [unifStr_P] at hP
  have h4 : (0 : ℝ) < 4 ^ D := by positivity
  rw [div_le_iff₀ h4] at hP
  have hcard : ((Finset.univ.filter fun c : Fin D → Bool × Bool =>
      τ ≤ ‖ip (signVec D c) w‖ ^ 2).card : ℝ) =
      ((Finset.univ.filter (· ∈ {c : Fin D → Bool × Bool |
        τ ≤ ‖ip (signVec D c) w‖ ^ 2})).card : ℝ) := rfl
  rw [hcard]
  calc _ ≤ ((unifStr D).P {c | t ≤ |X c|} + (unifStr D).P {c | t ≤ |Y c|}) * 4 ^ D := hP
    _ ≤ (2 * Real.exp (-(D : ℝ) / 8) + 2 * Real.exp (-(D : ℝ) / 8)) * 4 ^ D := by
        gcongr
    _ = 4 * Real.exp (-(D : ℝ) / 8) * 4 ^ D := by ring

/-- **The sign code** for the sequential family. -/
noncomputable def signCode : SeqCode where
  idx a := Fin (a + 1) → Bool × Bool
  vec a c := signVec (a + 1) c
  unit a c := nsq_signVec (Nat.succ_pos a) c

lemma card_signCode_idx (a : ℕ) : Fintype.card (signCode.idx a) = 4 ^ (a + 1) := by
  change Fintype.card (Fin (a + 1) → Bool × Bool) = 4 ^ (a + 1)
  simp

/-- The tube bound of the sign code in the form used by `SeqCode.card_many_good`. -/
theorem signCode_tube {τ : ℝ} (hτ : 1 / 2 ≤ τ) (a : ℕ) (w : Fin (a + 1) → ℂ) (hw : nsq w ≤ 1) :
    ((Finset.univ.filter fun c : signCode.idx a => τ ≤ ‖ip (signCode.vec a c) w‖ ^ 2).card : ℝ)
      ≤ (4 * Real.exp (-1 / 8) ^ (a + 1)) * Fintype.card (signCode.idx a) := by
  have h := signVec_tube (Nat.succ_pos a) hτ w hw
  rw [card_signCode_idx]
  have he : Real.exp (-1 / 8) ^ (a + 1) = Real.exp (-((a + 1 : ℕ) : ℝ) / 8) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [he]
  push_cast at h ⊢
  exact h

end Lower

end Graded
