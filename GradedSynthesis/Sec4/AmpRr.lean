import GradedSynthesis.Sec4.Sched

/-!
# The decrease of `a_j r_j` along the schedule

The schedule of the construction with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md)
states, in the paragraph “Choosing the dimensions and summing the errors”: "Also choose
`σ_base > 4K_a`. Then `a_j r_j` strictly decreases over `0 ≤ j < L`, because its successive ratio
is at most `4 K_a/σ_base < 1`." Here `a_j = S.amp c j` (the amplitude step, `a_0 = c > 0`,
`a_{j+1} = (K_a/σ_j) a_j`), `r_j = S.rr j = 1 + log₂ s_j`, `K_a = Ka` and `σ_base = 2^{pσ}`.
For a schedule with `S.OK` and an amplitude `0 < c`, this file states the ratio bound
(`amp_rr_succ_le`, for `j + 1 < L`) and the decrease, strict (`amp_rr_strictAntiOn`) and non-strict
(`amp_rr_antitoneOn`), over the internal levels `0 ≤ j < L`. The general forms `rec_rr_succ_le` and
`rec_rr_strictAntiOn` state the same bounds for any recurrence `a_{j+1} = (K/σ_j) a_j` with
`0 ≤ K`, `σ_base ≤ σ_j` and `r_{j+1} ≤ 4 r_j`: the ratio bound at one level `j`, with
`0 < σ_base`, `0 ≤ a_j` and `0 ≤ r_{j+1}`; the strict decrease on `0 ≤ j < L`, with
`4K < σ_base`, `0 < a_j` and `0 < r_j` for `j < L`, and the other three premises for `j + 1 < L`.
`amp_rr_succ_le` and `amp_rr_strictAntiOn` are their instances at `K = K_a = 8·10⁶`,
`σ_base = 2^{40}`, `a = S.amp c`, `r = S.rr`, `σ = S.σ`; `amp_rr_antitoneOn` follows from the
strict form. It is not imported by any file on this construction's proof of Theorem 1.1
(`Count.graded_uniform`); `Sched.amp_rr_le` (`a_j r_j ≤ a_0 r_0` for `S.OK`, `0 < c` and `j < L`)
is the form used there.
-/

namespace Graded.Sec4

/-- **Successive ratio for the amplitude recurrence, any constants**
for reals `K`, `σb` and sequences `a r σ : ℕ → ℝ`, at a level `j` with
`0 ≤ K`, `0 < σb`, `σb ≤ σ j`, `0 ≤ a j`, `0 ≤ r (j + 1)`, `r (j + 1) ≤ 4 * r j` and
`a (j + 1) = a j * (K / σ j)`, one has `a (j + 1) * r (j + 1) ≤ 4 * K / σb * (a j * r j)`.
This is the quoted claim "its successive ratio is at most `4K_a/σ_base`" for any `K_a` and
`σ_base`; `Sched.amp_rr_succ_le` is the instance `K = K_a = 8·10⁶`, `σb = 2^{pσ} = 2^{40}`,
`a = S.amp c`, `r = S.rr`, `σ = S.σ`. -/
lemma rec_rr_succ_le {K σb : ℝ} {a r σ : ℕ → ℝ} {j : ℕ} (hK : 0 ≤ K) (hσb : 0 < σb)
    (hσ : σb ≤ σ j) (ha : 0 ≤ a j) (hr : 0 ≤ r (j + 1)) (hrr : r (j + 1) ≤ 4 * r j)
    (hrec : a (j + 1) = a j * (K / σ j)) :
    a (j + 1) * r (j + 1) ≤ 4 * K / σb * (a j * r j) := by
  have h2 : K / σ j ≤ K / σb := div_le_div_of_nonneg_left hK hσb hσ
  rw [hrec]
  calc a j * (K / σ j) * r (j + 1)
      ≤ a j * (K / σb) * (4 * r j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 ha) hrr hr
          (mul_nonneg ha (div_nonneg hK hσb.le))
    _ = 4 * K / σb * (a j * r j) := by ring

/-- **Strict decrease for the amplitude recurrence, any constants**
for reals `K`, `σb`, a level count `L` and sequences `a r σ : ℕ → ℝ` with
`0 ≤ K`, `4 * K < σb`, `0 < a j` and `0 < r j` for `j < L`, and `σb ≤ σ j`,
`r (j + 1) ≤ 4 * r j` and `a (j + 1) = a j * (K / σ j)` for `j + 1 < L`, the map
`j ↦ a j * r j` is strictly antitone on `{j | j < L}`. This is the quoted claim "`a_j r_j`
strictly decreases over `0 ≤ j < L`" for any `K_a` and `σ_base > 4K_a`;
`Sched.amp_rr_strictAntiOn` is the instance `K = K_a = 8·10⁶`, `σb = 2^{pσ} = 2^{40}`,
`a = S.amp c`, `r = S.rr`, `σ = S.σ`. -/
lemma rec_rr_strictAntiOn {K σb : ℝ} {L : ℕ} {a r σ : ℕ → ℝ} (hK : 0 ≤ K) (hKσ : 4 * K < σb)
    (ha : ∀ j < L, 0 < a j) (hr : ∀ j < L, 0 < r j)
    (hσ : ∀ j, j + 1 < L → σb ≤ σ j)
    (hrr : ∀ j, j + 1 < L → r (j + 1) ≤ 4 * r j)
    (hrec : ∀ j, j + 1 < L → a (j + 1) = a j * (K / σ j)) :
    StrictAntiOn (fun j => a j * r j) (Set.Iio L) := by
  have hσb : 0 < σb := by linarith
  have hq : 4 * K / σb < 1 := by rw [div_lt_one hσb]; exact hKσ
  have hstep : ∀ j, j + 1 < L → a (j + 1) * r (j + 1) < a j * r j := by
    intro j hj
    have h := rec_rr_succ_le hK hσb (hσ j hj) (ha j (by omega)).le (hr (j + 1) hj).le
      (hrr j hj) (hrec j hj)
    have hpos : 0 < a j * r j := mul_pos (ha j (by omega)) (hr j (by omega))
    calc a (j + 1) * r (j + 1) ≤ 4 * K / σb * (a j * r j) := h
      _ < 1 * (a j * r j) := mul_lt_mul_of_pos_right hq hpos
      _ = a j * r j := one_mul _
  have key : ∀ i k, i + k + 1 < L → a (i + k + 1) * r (i + k + 1) < a i * r i := by
    intro i k
    induction k with
    | zero => intro h; exact hstep i h
    | succ k ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hstep (i + k + 1) (by omega)
      rw [show i + (k + 1) + 1 = i + k + 1 + 1 by omega]
      exact h2.trans h1
  intro i _ j hj hij
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
  exact key i k hj

namespace Sched

variable {S : Sched}

/-- **Successive ratio of `a_j r_j`**: for a schedule with `S.OK`,
an amplitude `0 < c` and a level `j` with `j + 1 < L`,
`a_{j+1} r_{j+1} ≤ (4 K_a/σ_base) a_j r_j`, with `σ_base = 2^{pσ}`. This is the quoted claim
"its successive ratio is at most `4K_a/σ_base`". -/
lemma amp_rr_succ_le (hS : S.OK) {c : ℝ} (hc : 0 < c) (j : ℕ) (hj : j + 1 < S.L) :
    S.amp c (j + 1) * S.rr (j + 1) ≤ 4 * Ka / (2 : ℝ) ^ pσ * (S.amp c j * S.rr j) := by
  have hge := S.σ_ge hS j (by omega)
  have h4 : S.rr (j + 1) ≤ 4 * S.rr j := by
    have := hS.r_ratio j hj
    unfold rr; exact_mod_cast (by omega : S.f (j + 1) + 1 ≤ 4 * (S.f j + 1))
  have ha := amp_pos (S := S) hc j
  have hr1 := S.rr_pos (j + 1)
  have h2 : Ka / S.σ j ≤ Ka / (2 : ℝ) ^ pσ :=
    div_le_div_of_nonneg_left Ka_pos.le (by positivity) hge
  rw [amp_succ]
  calc S.amp c j * (Ka / S.σ j) * S.rr (j + 1)
      ≤ S.amp c j * (Ka / (2 : ℝ) ^ pσ) * (4 * S.rr j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 ha.le) h4 hr1.le
          (mul_nonneg ha.le (div_nonneg Ka_pos.le (by positivity)))
    _ = 4 * Ka / (2 : ℝ) ^ pσ * (S.amp c j * S.rr j) := by ring

/-- **`a_j r_j` decreases strictly**: for a schedule with `S.OK` and
an amplitude `0 < c`, the map `j ↦ a_j r_j` is strictly antitone on the internal levels
`{j | j < L}`. This is the quoted claim "`a_j r_j` strictly decreases over `0 ≤ j < L`"
(successive ratio at most `4 K_a/σ_base < 1`, `amp_rr_succ_le`). -/
lemma amp_rr_strictAntiOn (hS : S.OK) {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (fun j => S.amp c j * S.rr j) (Set.Iio S.L) := by
  have hstep : ∀ j, j + 1 < S.L → S.amp c (j + 1) * S.rr (j + 1) < S.amp c j * S.rr j := by
    intro j hj
    have h := amp_rr_succ_le hS hc j hj
    have hpos : 0 < S.amp c j * S.rr j := mul_pos (amp_pos hc j) (S.rr_pos j)
    have hq : 4 * Ka / (2 : ℝ) ^ pσ < 1 := by unfold Ka pσ; norm_num
    nlinarith
  have key : ∀ i k, i + k + 1 < S.L →
      S.amp c (i + k + 1) * S.rr (i + k + 1) < S.amp c i * S.rr i := by
    intro i k
    induction k with
    | zero => intro h; exact hstep i h
    | succ k ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hstep (i + k + 1) (by omega)
      rw [show i + (k + 1) + 1 = i + k + 1 + 1 by omega]
      exact h2.trans h1
  intro i _ j hj hij
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
  exact key i k hj

/-- **`a_j r_j` is non-increasing**: for a schedule with `S.OK` and
an amplitude `0 < c`, the map `j ↦ a_j r_j` is antitone on the internal levels `{j | j < L}`
(the non-strict form of `amp_rr_strictAntiOn`). -/
lemma amp_rr_antitoneOn (hS : S.OK) {c : ℝ} (hc : 0 < c) :
    AntitoneOn (fun j => S.amp c j * S.rr j) (Set.Iio S.L) := by
  exact (amp_rr_strictAntiOn hS hc).antitoneOn

end Sched

end Graded.Sec4
