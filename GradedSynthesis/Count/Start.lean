import GradedSynthesis.Sec4.Final
import GradedSynthesis.Bank.Graph

/-!
# The fixed constants of the concrete programs: `u₀` and `k`

The description of the construction with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md)
chooses its constants in the order `K₁, β, K_a`, then `σ_base` (here `2^{40}`), then a
sufficiently large fixed lattice point `u₀ = e₀ ln 2` ("`u₀` large enough also for the packing
bounds"; in the tower counts: the bank condition and the work ratio), then `c` (here
`c = cAmp k`), then `d₀`.

* `Count.bankU₀`, `Count.bankCb`: the constants of the bank lemma (`Bank.exists_bank`) at
  `c = 1/100`, that is `ln(M/h) ≥ (1/200) ln(M h)`, half the margin of the bank condition;
  `Count.Kγ = 5 C_b + 5`, the constant of the area loss factor `γ_j² ≤ exp(K_γ/e_j)` of one bank
  level.
* `Count.BigE e`: the numeric conditions of the tower counts on the logarithmic size `e` of a level
  (`e ≥ 10⁹`, `ln e ≤ e/10⁶`, `U₀ ≤ e/10`, `4 K_γ ≤ e`); they hold for all large `e`
  (`bigE_eventually`).
* `eStart = max 179 eBig`: the prefix start of the concrete schedule (`Sec4.sched eStart`).
* `kStart = 12 + 2400 (e₀ + 41)`: the number of amplification rounds, with
  `600 (e₀ + 41) cAmp k ≤ 1` (`kStart_spec`), so that `t₀ = K₁ (r₀ c)² ≤ β/10` and
  `3 r₀ c ≤ 1/2` (`Sec4.hyp_eventually`).
-/

open Filter

namespace Graded

namespace Count

/-- The threshold `U₀` of the bank lemma at margin `1/200` (`c = 1/100` in `Bank.exists_bank`). -/
noncomputable def bankU₀ : ℝ := (Bank.exists_bank (1 / 100) (by norm_num)).choose

/-- The constant `C_b` of the bank lemma at margin `1/200`: `R ≤ (1 + C_b/Λ) √(M h)`,
`Λ = ln(M h)/2`. -/
noncomputable def bankCb : ℝ := (Bank.exists_bank (1 / 100) (by norm_num)).choose_spec.choose

lemma bankCb_pos : 0 < bankCb :=
  (Bank.exists_bank (1 / 100) (by norm_num)).choose_spec.choose_spec.1

/-- **The bank lemma** with the named constants. -/
lemma bank_exists (M h : ℕ) (hM : 0 < M) (hh : 0 < h)
    (h1 : bankU₀ ≤ Real.log ((M : ℝ) * h) / 2)
    (h2 : 1 / 100 * (Real.log ((M : ℝ) * h) / 2) ≤ Real.log ((M : ℝ) / h)) :
    ∃ R : ℕ, (R : ℝ) ≤ (1 + bankCb / (Real.log ((M : ℝ) * h) / 2)) * Real.sqrt ((M : ℝ) * h) ∧
      ∃ m : Fin M → Fin h → Fin R × Fin R, Bank.IsBank m :=
  (Bank.exists_bank (1 / 100) (by norm_num)).choose_spec.choose_spec.2 M h hM hh h1 h2

/-- The constant of the area loss factor of one bank level. -/
noncomputable def Kγ : ℝ := 5 * bankCb + 5

lemma Kγ_pos : 0 < Kγ := by unfold Kγ; have := bankCb_pos; linarith

/-- The numeric conditions of the tower counts on the logarithmic size `e` of a level. -/
def BigE (e : ℕ) : Prop :=
  10 ^ 9 ≤ e ∧ Real.log e ≤ e / 10 ^ 6 ∧ bankU₀ ≤ e / 10 ∧ 4 * Kγ ≤ e

theorem bigE_eventually : ∀ᶠ e : ℕ in atTop, BigE e := by
  have hl := Sec4.ev_log_le 1 0 (by norm_num : (0 : ℝ) < 1 / 10 ^ 6)
  filter_upwards [eventually_ge_atTop (10 ^ 9), hl,
    eventually_ge_atTop ⌈10 * |bankU₀|⌉₊, eventually_ge_atTop ⌈4 * Kγ⌉₊] with e h1 h2 h3 h4
  refine ⟨h1, by linarith, ?_, ?_⟩
  · have h5 : 10 * |bankU₀| ≤ e := (Nat.le_ceil _).trans (by exact_mod_cast h3)
    have := le_abs_self bankU₀
    linarith
  · exact (Nat.le_ceil _).trans (by exact_mod_cast h4)

/-- The threshold for `BigE`. -/
noncomputable def eBig : ℕ := Classical.choose (eventually_atTop.1 bigE_eventually)

lemma bigE_of_ge {e : ℕ} (he : eBig ≤ e) : BigE e :=
  Classical.choose_spec (eventually_atTop.1 bigE_eventually) e he

end Count

namespace Sec4

/-- **The prefix start** `e₀` (`u₀ = e₀ ln 2`): at least `179` (the schedule) and large enough for
the conditions of the tower counts. -/
noncomputable irreducible_def eStart : ℕ := max 179 Count.eBig

lemma eStart_ge : 179 ≤ eStart := by rw [eStart_def]; exact le_max_left _ _

lemma eBig_le_eStart : Count.eBig ≤ eStart := by rw [eStart_def]; exact le_max_right _ _

/-- **The number `k` of amplification rounds** of the concrete programs. -/
noncomputable irreducible_def kStart : ℕ := 12 + 2400 * (eStart + 41)

lemma kStart_ge : 12 ≤ kStart := by rw [kStart_def]; exact Nat.le_add_right _ _

lemma kStart_ge' : 2400 * (eStart + 41) ≤ kStart := by rw [kStart_def]; exact Nat.le_add_left _ _

lemma one_le_kStart : 1 ≤ kStart := le_trans (by norm_num) kStart_ge

/-- `600 (e₀ + 41) cAmp k ≤ 1`. -/
lemma kStart_spec : 600 * ((eStart : ℝ) + 41) * cAmp kStart ≤ 1 := by
  have h1 := cAmp_le kStart
  have h3 : (0 : ℝ) < 3 ^ kStart := by positivity
  have h2 : 2400 * ((eStart : ℝ) + 41) ≤ 3 ^ kStart := by
    have : 2400 * (eStart + 41) < 3 ^ kStart :=
      lt_of_le_of_lt kStart_ge' (Nat.lt_pow_self (by norm_num))
    exact_mod_cast this.le
  have hp := Real.pi_le_four
  have h4 : cAmp kStart * 3 ^ kStart ≤ 4 := by
    rw [le_div_iff₀ h3] at h1; linarith
  have h5 : 600 * ((eStart : ℝ) + 41) * cAmp kStart * 3 ^ kStart ≤ 1 * 3 ^ kStart := by
    have : 600 * ((eStart : ℝ) + 41) * (cAmp kStart * 3 ^ kStart) ≤
        600 * ((eStart : ℝ) + 41) * 4 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    nlinarith
  exact le_of_mul_le_mul_right h5 h3

end Sec4

end Graded
