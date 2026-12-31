import GradedSynthesis.BankD.RateAux

/-!
# Parameters of the deterministic bank construction with bins (Lemma 6.2)

`params_sharp` is the asymptotic existence of parameters for the deterministic bank construction
with bins: for fixed `0 < θ < 1` there are `q ≥ 1`, a threshold `Q₀`, an exponent `γ > 0` and
constants `A > 0` and `cD`, depending only on `θ`, such that for all `M, h ≥ 1` with
`Q = √(M h) ≥ Q₀` and `ln (M/h) ≥ θ ln (M h)` there are a dimension
`1 ≤ d ≤ cD (⌊log₂ (M h)⌋ + 1)`, a threshold `0 ≤ T ≤ d q²` and a side `R ≥ 2` with
`Q ≤ R ≤ (1 + A Q^{-γ}) Q` and `R/h ≥ Q^θ` satisfying the integer hypotheses `H1 q d R` and
`H2 q d T R M h`. `params_sharp_log` states it with `cD = 1`; the bound on `d` makes the search
over `d` polynomial in `M h`.

The proof follows that of `Graded.Bank.exists_bank_sharp` (through
`Graded.Bank.bank_main_rate`): `q` and `μ` from `Graded.Bank.sharp_constants`, the rate
`τ = Q^{-γ}`, `d` from `Graded.Bank.exists_d` (so `d ≤ 2Λ = ln (M h)`, `Λ = ln Q`),
`T = ⌊t d⌋` with `t = ε / (16 μ)`, and `R` from `Graded.Bank.exists_R_rate`. The only new loss
is the factor `2 binSz R − 1 ≤ 12 Λ` (`Rate.binW_le`) in the class-loss term. The colour and sum
counts bound the class loss with the polynomial margin `Q^{ε - γ}`
(`Graded.Bank.ineq_K_rate` at `τ = Q^{-γ}`, `γ ≤ ε/2`), so the extra factor `O(Λ)` is absorbed
by enlarging the threshold on `Λ` (`Rate.params_thresholds`). The real forms of the hypotheses
are converted to the integer forms by `Rate.H1_of_real` and `Rate.H2_of_real`.
-/

namespace Graded.BankD

open Finset Bank

namespace Rate

/-- The parameters at a rate `τ`: the analogue of `Graded.Bank.bank_main_rate` whose conclusion
is the pair of integer hypotheses `H1`, `H2` (with the bin factor `2 binSz R − 1` in the class
loss, paid for by the factor `12 Λ` in the colour and sum inequality), together with the bounds
`1 ≤ d ≤ 2Λ`, `0 ≤ T ≤ d q²` and `2 ≤ R` on the parameters. -/
theorem params_main_rate (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (q : ℕ) (hq : 1 ≤ q)
    (hlogn : 1 ≤ Real.log ((2 * q + 1 : ℕ) : ℝ))
    (hlog2 : Real.log 2 ≤ ε / 2 * Real.log ((2 * q + 1 : ℕ) : ℝ))
    (μ : ℝ) (hμ : 0 < μ) (hexpμ : (4 * (q : ℝ) + 1) * Real.exp (-μ) = ε / 4)
    (Λ τ : ℝ) (hΛ6 : 6 ≤ Λ) (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 6) (hτe : 3 ≤ τ * Real.exp Λ)
    (hH1 : 2 * (2 * Λ * (q : ℝ) ^ 2 + 1) ≤ Real.exp (ε * Λ))
    (hK : 6 * (((2 * q + 1 : ℕ) : ℝ) ^ 2 * (12 * Λ)) ≤ τ * Real.exp (ε * Λ))
    (hX : 12 * (2 * Λ * (q : ℝ) ^ 2 + 1) ^ 2 *
        Real.exp (ε / (16 * μ) / (q : ℝ) ^ 4 -
          (ε / (16 * μ)) ^ 2 * Λ / (2 * (q : ℝ) ^ 4 * Real.log ((2 * q + 1 : ℕ) : ℝ))) ≤ τ)
    (M h : ℕ) (hMh : (M : ℝ) * h = Real.exp (2 * Λ))
    (hMbig : Real.exp ((1 + 4 * ε) * Λ) ≤ M) :
    ∃ (d R : ℕ) (T : ℤ), 1 ≤ d ∧ (d : ℝ) ≤ 2 * Λ ∧ 0 ≤ T ∧ T ≤ d * q ^ 2 ∧ 2 ≤ R ∧
      (1 + τ) * Real.exp Λ ≤ R ∧ (R : ℝ) ≤ (1 + 2 * τ) * Real.exp Λ ∧
      H1 q d R ∧ H2 q d T R M h := by
  obtain ⟨R, hRlo, hRup, hR2e, hRτ3, hR2⟩ := exists_R_rate Λ τ hτ0 hτ hτe
  have hΛpos : 0 < Λ := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * q + 1 := ⟨_, rfl⟩
  rw [← hn] at hlogn hlog2 hK hX
  obtain ⟨ln, hln⟩ : ∃ ln : ℝ, ln = Real.log (n : ℝ) := ⟨_, rfl⟩
  rw [← hln] at hlogn hlog2 hX
  have hnpos : (0 : ℝ) < n := by rw [hn]; positivity
  have hexpln : Real.exp ln = n := by rw [hln]; exact Real.exp_log hnpos
  have hlnpos : 0 < ln := by linarith
  obtain ⟨d, hd1, hd2, hdΛ, hd0⟩ := exists_d ε ln Λ hε hε8 hlogn hΛ6
  -- the threshold `T = ⌊t d⌋`, linear in `d`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ε / (16 * μ) := ⟨_, rfl⟩
  rw [← ht] at hX
  have htpos : 0 < t := by rw [ht]; positivity
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = ⌊t * d⌋ := ⟨_, rfl⟩
  have hTlo : t * d - 1 ≤ T := by
    rw [hT]
    have := Int.sub_one_lt_floor (t * d)
    linarith
  have hThi : (T : ℝ) ≤ t * d := by rw [hT]; exact Int.floor_le _
  have hTbound : 4 * μ * (T : ℝ) ≤ ε * Λ / 2 := by
    have h1 : 4 * μ * (T : ℝ) ≤ 4 * μ * (t * d) :=
      mul_le_mul_of_nonneg_left hThi (by positivity)
    have h2 : 4 * μ * (t * d) = ε / 4 * d := by rw [ht]; field_simp; ring
    have h3 : ε / 4 * (d : ℝ) ≤ ε / 4 * (2 * Λ) := mul_le_mul_of_nonneg_left hdΛ (by positivity)
    linarith
  -- `0 ≤ T ≤ d q²`: `t ≤ 1`, since `1 - μ ≤ e^{-μ} ≤ ε / 20`
  have hT0 : 0 ≤ T := by rw [hT]; exact Int.floor_nonneg.mpr (by positivity)
  have ht1 : t ≤ 1 := by
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 := Real.add_one_le_exp (-μ)
    have h2 : 5 * Real.exp (-μ) ≤ (4 * (q : ℝ) + 1) * Real.exp (-μ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [ht, div_le_one₀ (by positivity)]
    linarith
  have hTq : T ≤ d * q ^ 2 := by
    have hqr : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq)
    have hd0r : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : (T : ℝ) ≤ (d : ℝ) * (q : ℝ) ^ 2 := by
      calc (T : ℝ) ≤ t * d := hThi
        _ ≤ 1 * d := mul_le_mul_of_nonneg_right ht1 hd0r
        _ ≤ (q : ℝ) ^ 2 * d := mul_le_mul_of_nonneg_right hqr hd0r
        _ = (d : ℝ) * (q : ℝ) ^ 2 := by ring
    exact_mod_cast this
  -- concentration and the ball count
  have hβ0 := card_bad_lin q d hq t htpos.le T hTlo
  have hB0 := card_ball_le' q d T μ hμ.le
  rw [hexpμ] at hB0
  have hβ : ((badN q d T : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (2 * d) *
      Real.exp (t / (q : ℝ) ^ 4 - t ^ 2 * d / (2 * (q : ℝ) ^ 4)) := by
    rw [hn]; exact hβ0
  have hB : ((ballN q d T : ℕ) : ℝ) ≤ Real.exp (4 * μ * T + ε / 4 * d) := hB0
  obtain ⟨Bc, hBc⟩ : ∃ B : ℕ, B = ballN q d T := ⟨_, rfl⟩
  obtain ⟨βc, hβc⟩ : ∃ B : ℕ, B = badN q d T := ⟨_, rfl⟩
  rw [← hBc] at hB
  rw [← hβc] at hβ
  have hBexp : (Bc : ℝ) ≤ Real.exp (ε * Λ) := by
    have h1 : ε / 4 * (d : ℝ) ≤ ε / 4 * (2 * Λ) :=
      mul_le_mul_of_nonneg_left hdΛ (by positivity)
    calc (Bc : ℝ) ≤ Real.exp (4 * μ * T + ε / 4 * d) := hB
      _ ≤ Real.exp (ε * Λ) := Real.exp_le_exp.mpr (by linarith)
  -- H1
  have hD : ((d * q ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * Λ * (q : ℝ) ^ 2 + 1 := by
    push_cast
    have := mul_le_mul_of_nonneg_right hdΛ (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)
    linarith
  have hnd : (n : ℝ) ^ d = Real.exp (d * ln) := by rw [Real.exp_nat_mul, hexpln]
  have H1r : ((d * q ^ 2 + 1 : ℕ) : ℝ) * R ≤ (n : ℝ) ^ d := by
    rw [hnd]
    have hexp : Real.exp Λ * Real.exp (ε * Λ) ≤ Real.exp (d * ln) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    calc ((d * q ^ 2 + 1 : ℕ) : ℝ) * R ≤ (2 * Λ * (q : ℝ) ^ 2 + 1) * (2 * Real.exp Λ) :=
          mul_le_mul hD hR2e (by positivity) (by positivity)
      _ = Real.exp Λ * (2 * (2 * Λ * (q : ℝ) ^ 2 + 1)) := by ring
      _ ≤ Real.exp Λ * Real.exp (ε * Λ) :=
          mul_le_mul_of_nonneg_left hH1 (Real.exp_pos Λ).le
      _ ≤ Real.exp (d * ln) := hexp
  -- the missing-pair loss
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = ((d * q ^ 2 + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  have hnn : (0 : ℝ) < (n : ℝ) ^ (2 * d) := by positivity
  have hX' := ineq_X (βc : ℝ) D R ((n : ℝ) ^ (2 * d))
    (Real.exp (t / (q : ℝ) ^ 4 - t ^ 2 * d / (2 * (q : ℝ) ^ 4))) hnn hβ hD0
  have hE : Real.exp (t / (q : ℝ) ^ 4 - t ^ 2 * d / (2 * (q : ℝ) ^ 4)) ≤
      Real.exp (t / (q : ℝ) ^ 4 - t ^ 2 * Λ / (2 * (q : ℝ) ^ 4 * ln)) := by
    apply Real.exp_le_exp.mpr
    have hqpos : (0 : ℝ) < (q : ℝ) ^ 4 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    have e : t ^ 2 * Λ / (2 * (q : ℝ) ^ 4 * ln) = (t ^ 2 / (2 * (q : ℝ) ^ 4)) * (Λ / ln) := by
      field_simp
    have e2 : t ^ 2 * d / (2 * (q : ℝ) ^ 4) = (t ^ 2 / (2 * (q : ℝ) ^ 4)) * d := by ring
    have h1 : Λ / ln ≤ d := by
      have : 0 ≤ ε * Λ := by positivity
      rw [div_le_iff₀ hlnpos]
      linarith
    have h2 : (t ^ 2 / (2 * (q : ℝ) ^ 4)) * (Λ / ln) ≤ (t ^ 2 / (2 * (q : ℝ) ^ 4)) * d :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hc' : 4 * Real.exp (t / (q : ℝ) ^ 4 - t ^ 2 * d / (2 * (q : ℝ) ^ 4)) * D ^ 2 ≤ τ / 3 := by
    have hDle : D ^ 2 ≤ (2 * Λ * (q : ℝ) ^ 2 + 1) ^ 2 :=
      pow_le_pow_left₀ hD0 (by rw [hDdef]; exact hD) 2
    have := mul_le_mul hE hDle (sq_nonneg D) (Real.exp_pos _).le
    linarith
  have hXR : 2 * (βc : ℝ) * D ^ 2 * (R : ℝ) ^ 2 / (n : ℝ) ^ (2 * d) ≤ τ * (R : ℝ) ^ 2 / 3 := by
    have := mul_le_mul_of_nonneg_right hc' (sq_nonneg (R : ℝ))
    linarith
  -- the bin factor `w = 2 binSz R - 1 ≤ 12 Λ`
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = 2 * binSz R - 1 := ⟨_, rfl⟩
  have hwΛ : (w : ℝ) ≤ 12 * Λ := by
    rw [hw]; exact binW_le R Λ (by omega) hR2e (by linarith)
  -- colour, sum and bin counts
  have hK4 := ineq_pow ε Λ ln n d ((4 * q + 1 : ℕ) : ℝ) (by positivity)
    (by rw [hn]; push_cast; linarith) hexpln hlnpos.le hε (by linarith) hlog2 hd2 hΛpos.le
  have hKw : ((4 * q + 1 : ℕ) : ℝ) ^ d * (w : ℝ) ≤
      ((n : ℝ) ^ 2 * (12 * Λ)) * Real.exp ((1 + 2 * ε) * Λ) := by
    calc ((4 * q + 1 : ℕ) : ℝ) ^ d * (w : ℝ)
        ≤ ((n : ℝ) ^ 2 * Real.exp ((1 + 2 * ε) * Λ)) * (12 * Λ) :=
          mul_le_mul hK4 hwΛ (Nat.cast_nonneg _) (by positivity)
      _ = ((n : ℝ) ^ 2 * (12 * Λ)) * Real.exp ((1 + 2 * ε) * Λ) := by ring
  have hKr := ineq_K_rate (((4 * q + 1 : ℕ) : ℝ) ^ d * (w : ℝ)) (Bc : ℝ) M Λ ε
    ((n : ℝ) ^ 2 * (12 * Λ)) τ hτ0 hε hΛpos.le hKw (by positivity) hBexp (by positivity) hK
    (by positivity) hMbig
  have hKr' : ((4 * q + 1 : ℕ) : ℝ) ^ d * ((Bc : ℝ) + 1) * (w : ℝ) ≤ τ * M / 3 := by
    calc ((4 * q + 1 : ℕ) : ℝ) ^ d * ((Bc : ℝ) + 1) * (w : ℝ)
        = ((4 * q + 1 : ℕ) : ℝ) ^ d * (w : ℝ) * ((Bc : ℝ) + 1) := by ring
      _ ≤ τ * M / 3 := hKr
  -- the rounding loss and the budget
  have hRτ : (R : ℝ) ≤ τ * (R : ℝ) ^ 2 / 3 := by
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have h2 : 3 * (R : ℝ) ≤ τ * R * R := mul_le_mul_of_nonneg_right hRτ3 hR0
    have e : τ * (R : ℝ) ^ 2 / 3 = (τ * R * R) / 3 := by ring
    rw [e]
    linarith
  have hMh' : (M : ℝ) * h = Real.exp Λ ^ 2 := by
    rw [hMh, sq, ← Real.exp_add]
    congr 1
    ring
  have hbudget := ineq_budget τ (Real.exp Λ) R ((M : ℝ) * h) hτ0 hτ (Real.exp_pos Λ) hRlo hMh'
  have H2r := ineq_final (M : ℝ) (h : ℝ) (((4 * q + 1 : ℕ) : ℝ) ^ d * ((Bc : ℝ) + 1) * (w : ℝ))
    (2 * (βc : ℝ) * D ^ 2 * (R : ℝ) ^ 2 / (n : ℝ) ^ (2 * d)) (R : ℝ) τ hτ0
    (Nat.cast_nonneg h) hKr' hXR hRτ hbudget
  rw [hBc, hβc, hDdef, hn, hw] at H2r
  rw [hn] at H1r
  exact ⟨d, R, T, hd0, hdΛ, hT0, hTq, hR2, hRlo, hRup, H1_of_real q d R H1r,
    H2_of_real q d T R M h H2r⟩

/-- The threshold inequalities of `params_main_rate` at `τ = e^{-γΛ}`, for `Λ` large: those of
`Graded.Bank.sharp_thresholds`, with the colour and sum inequality strengthened by the factor
`12 Λ` of the bins (absorbed by enlarging the threshold). -/
theorem params_thresholds (ε μ γ : ℝ) (q : ℕ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hμ : 0 < μ)
    (hq : 1 ≤ q) (hlogn : 1 ≤ Real.log ((2 * q + 1 : ℕ) : ℝ)) (hγ0 : 0 < γ) (hγε : γ ≤ ε / 2)
    (hγ1 : γ ≤ (ε / (16 * μ)) ^ 2 / (2 * (q : ℝ) ^ 4 * Real.log ((2 * q + 1 : ℕ) : ℝ)) / 2) :
    ∃ Λ₀ : ℝ, 6 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ →
      Real.exp (-(γ * Λ)) ≤ 1 / 6 ∧ 3 ≤ Real.exp (-(γ * Λ)) * Real.exp Λ ∧
      2 * (2 * Λ * (q : ℝ) ^ 2 + 1) ≤ Real.exp (ε * Λ) ∧
      6 * (((2 * q + 1 : ℕ) : ℝ) ^ 2 * (12 * Λ)) ≤ Real.exp (-(γ * Λ)) * Real.exp (ε * Λ) ∧
      12 * (2 * Λ * (q : ℝ) ^ 2 + 1) ^ 2 * Real.exp (ε / (16 * μ) / (q : ℝ) ^ 4 -
          (ε / (16 * μ)) ^ 2 * Λ / (2 * (q : ℝ) ^ 4 * Real.log ((2 * q + 1 : ℕ) : ℝ))) ≤
        Real.exp (-(γ * Λ)) := by
  obtain ⟨Λ₁, h6, H⟩ := sharp_thresholds ε μ γ q hε hε8 hμ hq hlogn hγ0 hγε hγ1
  obtain ⟨Λd, hΛd⟩ := exists_pow_le_exp (72 * ((2 * q + 1 : ℕ) : ℝ) ^ 2) (ε - γ) 1 (by linarith)
  refine ⟨max Λ₁ Λd, le_trans h6 (le_max_left _ _), fun Λ hΛ => ?_⟩
  obtain ⟨ha, hb, hc, -, he⟩ := H Λ (le_trans (le_max_left _ _) hΛ)
  refine ⟨ha, hb, hc, ?_, he⟩
  have h1 := hΛd Λ (le_trans (le_max_right _ _) hΛ)
  rw [pow_one] at h1
  rw [← Real.exp_add, show -(γ * Λ) + ε * Λ = (ε - γ) * Λ by ring]
  calc 6 * (((2 * q + 1 : ℕ) : ℝ) ^ 2 * (12 * Λ)) = 72 * ((2 * q + 1 : ℕ) : ℝ) ^ 2 * Λ := by
        ring
    _ ≤ Real.exp ((ε - γ) * Λ) := h1

end Rate

open Rate in
/-- **Parameters of the deterministic bank construction with bins (Lemma 6.2), explicit
dimension bound.** Fix `0 < θ < 1`. There are `q ≥ 1`, a threshold `Q₀`, an exponent `γ > 0` and
a constant `A > 0`, depending only on `θ`, such that for all `M, h ≥ 1` with `Q = √(M h) ≥ Q₀`
and `ln (M/h) ≥ θ ln (M h)` there are `d` with `1 ≤ d ≤ ⌊log₂ (M h)⌋ + 1`, `T` with
`0 ≤ T ≤ d q²` and `R ≥ 2` with `Q ≤ R ≤ (1 + A Q^{-γ}) Q` and `R/h ≥ Q^θ`, satisfying `H1 q d R`
and `H2 q d T R M h`. -/
theorem params_sharp_log (θ : ℝ) (hθ0 : 0 < θ) (_hθ1 : θ < 1) :
    ∃ (q : ℕ) (Q₀ γ A : ℝ), 1 ≤ q ∧ 0 < γ ∧ 0 < A ∧
      ∀ M h : ℕ, 0 < M → 0 < h → Q₀ ≤ Real.sqrt ((M : ℝ) * h) →
        θ * Real.log ((M : ℝ) * h) ≤ Real.log ((M : ℝ) / h) →
        ∃ (d R : ℕ) (T : ℤ), 1 ≤ d ∧ d ≤ Nat.log 2 (M * h) + 1 ∧ 0 ≤ T ∧ T ≤ d * q ^ 2 ∧
          2 ≤ R ∧ Real.sqrt ((M : ℝ) * h) ≤ R ∧
          (R : ℝ) ≤ (1 + A * Real.sqrt ((M : ℝ) * h) ^ (-γ)) * Real.sqrt ((M : ℝ) * h) ∧
          Real.sqrt ((M : ℝ) * h) ^ θ ≤ (R : ℝ) / h ∧
          H1 q d R ∧ H2 q d T R M h := by
  -- constants depending only on `θ`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min θ (1 / 2) / 4 := ⟨_, rfl⟩
  have hmin0 : 0 < min θ (1 / 2) := lt_min hθ0 (by norm_num)
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hε8 : ε ≤ 1 / 8 := by rw [hε]; have := min_le_right θ (1 / 2); linarith
  have hεθ : 4 * ε ≤ θ := by rw [hε]; have := min_le_left θ (1 / 2); linarith
  obtain ⟨q, μ, hq, hlogn, hlog2, hμ, hexpμ⟩ := sharp_constants ε hεpos hε8
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = min ((ε / (16 * μ)) ^ 2 /
      (2 * (q : ℝ) ^ 4 * Real.log ((2 * q + 1 : ℕ) : ℝ)) / 2) (ε / 2) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by
    rw [hγ]
    have hl : 0 < Real.log ((2 * q + 1 : ℕ) : ℝ) := by linarith
    apply lt_min <;> positivity
  have hγε : γ ≤ ε / 2 := by rw [hγ]; exact min_le_right _ _
  have hγ1 : γ ≤ (ε / (16 * μ)) ^ 2 / (2 * (q : ℝ) ^ 4 * Real.log ((2 * q + 1 : ℕ) : ℝ)) / 2 := by
    rw [hγ]; exact min_le_left _ _
  obtain ⟨Λ₀, hΛ₀6, hΛ₀⟩ := params_thresholds ε μ γ q hεpos hε8 hμ hq hlogn hγ0 hγε hγ1
  refine ⟨q, Real.exp Λ₀, γ, 2, hq, hγ0, two_pos, ?_⟩
  intro M h hM hh hQ hθ
  have hMhpos : (0 : ℝ) < (M : ℝ) * h := by positivity
  have hMbig := margin_sharp θ ε hεpos.le hεθ M h hM hh hθ
  have hW := width_sharp θ M h
  set Q := Real.sqrt ((M : ℝ) * h) with hQdef
  have hQpos : 0 < Q := Real.sqrt_pos.mpr hMhpos
  set Λ := Real.log Q with hΛ
  have hQe : Q = Real.exp Λ := (Real.exp_log hQpos).symm
  have hΛ₀Λ : Λ₀ ≤ Λ := by
    rw [hΛ, Real.le_log_iff_exp_le hQpos]
    exact hQ
  have hMh : (M : ℝ) * h = Real.exp (2 * Λ) := by
    rw [show 2 * Λ = Λ + Λ by ring, Real.exp_add, ← hQe, hQdef, Real.mul_self_sqrt hMhpos.le]
  obtain ⟨hτ6, hτe, hH1, hK, hX⟩ := hΛ₀ Λ hΛ₀Λ
  obtain ⟨d, R, T, hd1, hdΛ, hT0, hTq, hR2, hRlo, hRhi, H1, H2⟩ := params_main_rate ε hεpos hε8
    q hq hlogn hlog2 μ hμ hexpμ Λ (Real.exp (-(γ * Λ))) (le_trans hΛ₀6 hΛ₀Λ) (Real.exp_pos _)
    hτ6 hτe hH1 hK hX M h hMh hMbig
  have hQR : Q ≤ R := by
    have h1 : Real.exp Λ ≤ (1 + Real.exp (-(γ * Λ))) * Real.exp Λ := by
      have := Real.exp_pos (-(γ * Λ))
      have := Real.exp_pos Λ
      nlinarith
    rw [hQe]
    exact le_trans h1 hRlo
  have hdlog : d ≤ Nat.log 2 (M * h) + 1 := by
    apply d_le_log d M h hM hh
    have e : Real.log ((M : ℝ) * h) = 2 * Λ := by rw [hMh, Real.log_exp]
    rw [e]
    exact hdΛ
  refine ⟨d, R, T, hd1, hdlog, hT0, hTq, hR2, hQR, ?_, hW R hM hh hθ hQR, H1, H2⟩
  have hrpow : Q ^ (-γ) = Real.exp (-(γ * Λ)) := by
    rw [Real.rpow_def_of_pos hQpos, hΛ]
    ring_nf
  rw [hrpow]
  calc (R : ℝ) ≤ (1 + 2 * Real.exp (-(γ * Λ))) * Real.exp Λ := hRhi
    _ = (1 + 2 * Real.exp (-(γ * Λ))) * Q := by rw [← hQe]

/-- **Parameters of the deterministic bank construction with bins (Lemma 6.2).** Fix
`0 < θ < 1`. There are `q ≥ 1`, a threshold `Q₀`, an exponent `γ > 0`, a constant `A > 0` and a
constant `cD`, depending only on `θ`, such that for all `M, h ≥ 1` with `Q = √(M h) ≥ Q₀` and
`ln (M/h) ≥ θ ln (M h)` there are a dimension `1 ≤ d ≤ cD (⌊log₂ (M h)⌋ + 1)`, a threshold
`0 ≤ T ≤ d q²` and a side `R ≥ 2` with `Q ≤ R ≤ (1 + A Q^{-γ}) Q` and `R/h ≥ Q^θ` satisfying the
integer hypotheses `H1 q d R` and `H2 q d T R M h` of the construction. The proof
(`params_sharp_log`) gives `cD = 1` and `A = 2`. -/
theorem params_sharp (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (q : ℕ) (Q₀ γ A : ℝ) (cD : ℕ), 1 ≤ q ∧ 0 < γ ∧ 0 < A ∧
      ∀ M h : ℕ, 0 < M → 0 < h → Q₀ ≤ Real.sqrt ((M : ℝ) * h) →
        θ * Real.log ((M : ℝ) * h) ≤ Real.log ((M : ℝ) / h) →
        ∃ (d R : ℕ) (T : ℤ), 1 ≤ d ∧ d ≤ cD * (Nat.log 2 (M * h) + 1) ∧ 0 ≤ T ∧ T ≤ d * q ^ 2 ∧
          2 ≤ R ∧ Real.sqrt ((M : ℝ) * h) ≤ R ∧
          (R : ℝ) ≤ (1 + A * Real.sqrt ((M : ℝ) * h) ^ (-γ)) * Real.sqrt ((M : ℝ) * h) ∧
          Real.sqrt ((M : ℝ) * h) ^ θ ≤ (R : ℝ) / h ∧
          H1 q d R ∧ H2 q d T R M h := by
  obtain ⟨q, Q₀, γ, A, hq, hγ, hA, H⟩ := params_sharp_log θ hθ0 hθ1
  refine ⟨q, Q₀, γ, A, 1, hq, hγ, hA, fun M h hM hh hQ hθ => ?_⟩
  obtain ⟨d, R, T, hd1, hdlog, hrest⟩ := H M h hM hh hQ hθ
  exact ⟨d, R, T, hd1, by rw [one_mul]; exact hdlog, hrest⟩

end Graded.BankD
