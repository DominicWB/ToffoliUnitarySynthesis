import GradedSynthesis.Prob.FinLaw
import GradedSynthesis.Prob.Net

/-!
# Scalar Hoeffding inequality for finite product laws

Sub-Gaussian moment generating functions (`SubG μ Y v`: `𝔼 e^{λY} ≤ e^{λ²v/2}` for every real
`λ`) are closed under independent sums (`SubG.pi`, for a product law `FinLaw.pi`), scalar
multiples and negation; a centred variable with `|X| ≤ M` is sub-Gaussian with `v = M²`
(Hoeffding's lemma, `SubG.of_bdd`), and a sub-Gaussian variable has the tail
`ℙ{|Y| ≥ t} ≤ 2e^{-t²/(2v)}` (`SubG.abs_tail`).

This is the scalar concentration estimate used for the leaf roundings in Section 5.5
(Lemma 5.5, Eq. (B11)). The manuscript uses the sharper form of Hoeffding's lemma for a variable
in an interval of length `g` (variance proxy `g²/4`); we use `|X| ≤ g` (variance proxy `g²`),
which only changes the absolute constants `C₅, c₅`.

The Bernoulli law is `bern`, and `DAux.E_exp_le` bounds its exponential moment.
-/

open scoped BigOperators

namespace Graded

/-- The Bernoulli law on `Bool` with `ℙ(true) = p` (clamped to `[0,1]`). -/
noncomputable def bern (p : ℝ) : FinLaw Bool where
  w b := if b then max 0 (min 1 p) else 1 - max 0 (min 1 p)
  nonneg b := by
    split_ifs
    · exact le_max_left _ _
    · have : max 0 (min 1 p) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      linarith
  sum_one := by simp

lemma bern_w_true {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (bern p).w true = p := by
  simp [bern, min_eq_right h1, max_eq_right h0]

lemma bern_w_false {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (bern p).w false = 1 - p := by
  simp [bern, min_eq_right h1, max_eq_right h0]

lemma bern_E {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ) :
    (bern p).E f = (1 - p) * f false + p * f true := by
  simp only [FinLaw.E, Fintype.sum_bool, bern_w_true h0 h1, bern_w_false h0 h1]
  ring

/-- `Y` has a sub-Gaussian moment generating function with variance proxy `v` under `μ`. -/
def SubG {Ω : Type*} [Fintype Ω] (μ : FinLaw Ω) (Y : Ω → ℝ) (v : ℝ) : Prop :=
  ∀ lam : ℝ, μ.E (fun ω => Real.exp (lam * Y ω)) ≤ Real.exp (lam ^ 2 * v / 2)

namespace SubG

variable {Ω : Type*} [Fintype Ω] {μ : FinLaw Ω} {Y Y' : Ω → ℝ} {v v' : ℝ}

/-- **Hoeffding's lemma**: a centred variable with `|X| ≤ M` has `𝔼 e^{λX} ≤ e^{λ²M²/2}`. -/
lemma of_bdd (μ : FinLaw Ω) (X : Ω → ℝ) (hX : μ.E X = 0) {M : ℝ} (hM : ∀ ω, |X ω| ≤ M) :
    SubG μ X (M ^ 2) := by
  intro lam
  obtain ⟨ω₀, _⟩ := μ.exists_w_ne_zero
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ω₀)
  have e2 : lam ^ 2 * M ^ 2 / 2 = (lam * M) ^ 2 / 2 := by ring
  rw [e2]
  rcases hM0.lt_or_eq with hMpos | hM0'
  · set A := (Real.exp (-(lam * M)) + Real.exp (lam * M)) / 2 with hA
    set Bc := (Real.exp (lam * M) - Real.exp (-(lam * M))) / (2 * M) with hBc
    have hpt : ∀ ω, Real.exp (lam * X ω) ≤ A + Bc * X ω := by
      intro ω
      have h1 := DAux.exp_mul_le_chord (lam := lam) hMpos (hM ω)
      have e1 : (M - X ω) / (2 * M) * Real.exp (-(lam * M)) +
          (M + X ω) / (2 * M) * Real.exp (lam * M) = A + Bc * X ω := by
        rw [hA, hBc]; field_simp; ring
      linarith
    calc μ.E (fun ω => Real.exp (lam * X ω)) ≤ μ.E (fun ω => A + Bc * X ω) :=
          FinLaw.E_mono μ (fun ω _ => hpt ω)
      _ = A + Bc * μ.E X := by
          rw [FinLaw.E_add' μ (fun _ => A) (fun ω => Bc * X ω), FinLaw.E_const,
            FinLaw.E_const_mul]
      _ = A := by rw [hX, mul_zero, add_zero]
      _ ≤ Real.exp ((lam * M) ^ 2 / 2) := DAux.exp_add_exp_neg_le (lam * M)
  · have hX0 : ∀ ω, X ω = 0 := fun ω => abs_nonpos_iff.1 (hM0' ▸ hM ω)
    simp only [hX0, mul_zero, Real.exp_zero, FinLaw.E_const, ← hM0']
    norm_num

lemma congr (h : SubG μ Y v) (hY : ∀ ω, Y ω = Y' ω) : SubG μ Y' v := by
  have : Y = Y' := funext hY
  rw [← this]; exact h

lemma mono (h : SubG μ Y v) (hv : v ≤ v') : SubG μ Y v' := by
  intro lam
  refine (h lam).trans (Real.exp_le_exp.2 ?_)
  have : 0 ≤ lam ^ 2 := sq_nonneg lam
  nlinarith

lemma neg (h : SubG μ Y v) : SubG μ (fun ω => -Y ω) v := by
  intro lam
  have := h (-lam)
  simp only [neg_mul, mul_neg, neg_sq] at this ⊢
  simpa using this

lemma const_mul (h : SubG μ Y v) (c : ℝ) : SubG μ (fun ω => c * Y ω) (c ^ 2 * v) := by
  intro lam
  have := h (lam * c)
  have e1 : (fun ω => Real.exp (lam * (c * Y ω))) = fun ω => Real.exp (lam * c * Y ω) := by
    funext ω; ring_nf
  have e2 : lam ^ 2 * (c ^ 2 * v) / 2 = (lam * c) ^ 2 * v / 2 := by ring
  rw [e1, e2]; exact this

/-- **Independent sums**: a product law of sub-Gaussian coordinates. -/
lemma pi {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    (ρ : ∀ i, FinLaw (S i)) (X : ∀ i, S i → ℝ) (v : ι → ℝ) (h : ∀ i, SubG (ρ i) (X i) (v i)) :
    SubG (FinLaw.pi ρ) (fun r => ∑ i, X i (r i)) (∑ i, v i) := by
  intro lam
  have h1 : (fun r : (∀ i, S i) => Real.exp (lam * ∑ i, X i (r i))) =
      fun r => ∏ i, Real.exp (lam * X i (r i)) := by
    funext r; rw [Finset.mul_sum, Real.exp_sum]
  rw [h1, FinLaw.E_pi_prod ρ (fun i u => Real.exp (lam * X i u))]
  calc ∏ i, (ρ i).E (fun u => Real.exp (lam * X i u))
      ≤ ∏ i, Real.exp (lam ^ 2 * v i / 2) :=
        Finset.prod_le_prod (fun i _ => FinLaw.E_nonneg _ (fun u _ => (Real.exp_pos _).le))
          (fun i _ => h i lam)
    _ = Real.exp (lam ^ 2 * (∑ i, v i) / 2) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum, Finset.sum_div]

/-- One-sided tail. -/
lemma tail (h : SubG μ Y v) {t : ℝ} (ht : 0 ≤ t) (hv : 0 < v) :
    μ.P {ω | t ≤ Y ω} ≤ Real.exp (-(t ^ 2) / (2 * v)) := by
  obtain ⟨lam, hlamdef⟩ : ∃ lam, lam = t / v := ⟨_, rfl⟩
  have hlam : 0 ≤ lam := by rw [hlamdef]; exact div_nonneg ht hv.le
  have hsub : {ω | t ≤ Y ω} ⊆ {ω | Real.exp (lam * t) ≤ Real.exp (lam * Y ω)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hlam)
  calc μ.P {ω | t ≤ Y ω}
      ≤ μ.P {ω | Real.exp (lam * t) ≤ Real.exp (lam * Y ω)} := FinLaw.P_mono _ hsub
    _ ≤ μ.E (fun ω => Real.exp (lam * Y ω)) / Real.exp (lam * t) :=
        FinLaw.markov _ _ (fun ω => (Real.exp_pos _).le) (Real.exp_pos _)
    _ ≤ Real.exp (lam ^ 2 * v / 2) / Real.exp (lam * t) := by
        gcongr
        exact h lam
    _ = Real.exp (-(t ^ 2) / (2 * v)) := by
        rw [← Real.exp_sub]
        congr 1
        rw [hlamdef]
        field_simp
        ring

/-- Two-sided tail. -/
lemma abs_tail (h : SubG μ Y v) {t : ℝ} (ht : 0 ≤ t) (hv : 0 < v) :
    μ.P {ω | t ≤ |Y ω|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * v)) := by
  have hsub : {ω | t ≤ |Y ω|} ⊆ {ω | t ≤ Y ω} ∪ {ω | t ≤ (fun ω => -Y ω) ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
    rcases le_or_gt 0 (Y ω) with h0 | h0
    · left; rwa [abs_of_nonneg h0] at hω
    · right; rwa [abs_of_neg h0] at hω
  calc μ.P {ω | t ≤ |Y ω|}
      ≤ μ.P ({ω | t ≤ Y ω} ∪ {ω | t ≤ (fun ω => -Y ω) ω}) := FinLaw.P_mono _ hsub
    _ ≤ μ.P {ω | t ≤ Y ω} + μ.P {ω | t ≤ (fun ω => -Y ω) ω} := FinLaw.P_union_two _ _ _
    _ ≤ Real.exp (-(t ^ 2) / (2 * v)) + Real.exp (-(t ^ 2) / (2 * v)) :=
        add_le_add (h.tail ht hv) (h.neg.tail ht hv)
    _ = 2 * Real.exp (-(t ^ 2) / (2 * v)) := by ring

end SubG

end Graded
