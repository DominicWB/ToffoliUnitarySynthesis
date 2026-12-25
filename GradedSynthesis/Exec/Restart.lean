import GradedSynthesis.Prob.Sampler
import GradedSynthesis.Exec.Cnt

/-!
# The Las Vegas restart

A run of the compiler is an outcome `ω` of a finite law `μ`; it returns
(`ok ω`) or fails, and costs `cost ω ≥ 0` bit operations, failed runs included. Cost and success
may be correlated **within** a run. The Las Vegas compiler performs the public setup once (cost
`Cset`, not charged anew on a restart) and then fresh independent runs until the first one that
returns.

* `restartCost Cset cost ok n`: the total cost of at most `n` runs, stopped at the first returned
  one: the setup plus the cost of **every** run made, failed ones included.
* **`E_restartCost_le`**: if a run fails with probability at most `1/2`, the expected total cost
  is at most `Cset + 2 E[cost]`, for every cap `n` (from `retry_cost_le`).
* **`P_noReturn_le`**: no run among `n` returns with probability at most `2^{-n}`
  (`retry_fail`); **`noReturn_tendsto`**: almost-sure return (the probability tends to `0`).
* **`mStar P r = ⌈log₂ (2 (P + 1 + r))⌉`** and **`fail_le_half`**: with `m = mStar P r`
  attempts per stage and per coded level, the failure bound `(P + 1) 2^{-m} + r (9/70)^m` of one
  run (`one_run_graphs`) is at most `1/2`.
-/

open Filter

namespace Graded

namespace Exec

variable {Ω : Type} [Fintype Ω]

/-- **The total cost of the Las Vegas compiler** with at most `n` runs: the setup once, then the
cost of every run until (and including) the first one that returns. -/
noncomputable def restartCost (Cset : ℝ) (cost : Ω → ℝ) (ok : Ω → Prop) [DecidablePred ok]
    (n : ℕ) (x : Att Ω n) : ℝ :=
  Cset + retryCost cost ok n x

/-- **The expected total cost is at most `Cset + 2 E[cost]`** when a run fails with probability
at most `1/2`, for every cap on the number of runs; failed runs are charged. -/
theorem E_restartCost_le (μ : FinLaw Ω) (Cset : ℝ) (cost : Ω → ℝ) (hc : ∀ ω, 0 ≤ cost ω)
    (ok : Ω → Prop) [DecidablePred ok] (hfail : μ.P {ω | ¬ ok ω} ≤ 1 / 2) (n : ℕ) :
    (attLaw μ n).E (restartCost Cset cost ok n) ≤ Cset + 2 * μ.E cost := by
  unfold restartCost
  rw [FinLaw.E_add', FinLaw.E_const]
  have := retry_cost_le μ cost hc ok hfail n
  linarith

/-- **No run among `n` returns with probability at most `2^{-n}`.** -/
theorem P_noReturn_le (μ : FinLaw Ω) (ok : Ω → Prop) [DecidablePred ok]
    (hfail : μ.P {ω | ¬ ok ω} ≤ 1 / 2) (n : ℕ) :
    (attLaw μ n).P {x | allFail ok n x} ≤ (1 / 2) ^ n :=
  retry_fail μ ok hfail n

/-- **Almost-sure return**: the probability that none of `n` runs returns tends to `0`. -/
theorem noReturn_tendsto (μ : FinLaw Ω) (ok : Ω → Prop) [DecidablePred ok]
    (hfail : μ.P {ω | ¬ ok ω} ≤ 1 / 2) :
    Tendsto (fun n => (attLaw μ n).P {x | allFail ok n x}) atTop (nhds 0) := by
  refine squeeze_zero (fun n => FinLaw.P_nonneg _ _) (fun n => P_noReturn_le μ ok hfail n) ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- **The number of attempts per stage and per coded level**: `⌈log₂ (2 (P + 1 + r))⌉` for
`P + 1` stages and `r` coded levels. -/
def mStar (P r : ℕ) : ℕ := Nat.clog 2 (2 * (P + 1 + r))

lemma two_pow_mStar (P r : ℕ) : 2 * (P + 1 + r) ≤ 2 ^ mStar P r :=
  Nat.le_pow_clog (by norm_num) _

/-- **With `m = mStar P r` the failure bound of one run is at most `1/2`.** -/
theorem fail_le_half (P r : ℕ) :
    ((P + 1 : ℕ) : ℝ) * (1 / 2) ^ mStar P r + (r : ℝ) * (9 / 70) ^ mStar P r ≤ 1 / 2 := by
  set m := mStar P r
  have h97 : (9 / 70 : ℝ) ^ m ≤ (1 / 2) ^ m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hpow : ((2 * (P + 1 + r) : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast two_pow_mStar P r
  have hhalf : (1 / 2 : ℝ) ^ m = 1 / 2 ^ m := by rw [one_div_pow]
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  calc ((P + 1 : ℕ) : ℝ) * (1 / 2) ^ m + (r : ℝ) * (9 / 70) ^ m
      ≤ ((P + 1 : ℕ) : ℝ) * (1 / 2) ^ m + (r : ℝ) * (1 / 2) ^ m := by gcongr
    _ = ((P + 1 + r : ℕ) : ℝ) / 2 ^ m := by rw [hhalf]; push_cast; ring
    _ ≤ 1 / 2 := by
      rw [div_le_iff₀ h2m]
      push_cast at hpow ⊢
      linarith

end Exec

end Graded
