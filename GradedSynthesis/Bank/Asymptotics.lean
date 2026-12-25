import GradedSynthesis.Bank.Construction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parameter choice for the lattice-sphere bank

With `q` fixed, `d ≈ (1 + ε) Λ / log (2q+1)`, `L = ⌊d^{1/4}⌋` and `T = q² L³`, the hypotheses of
`bank_of_params` hold once `Λ` is large (`bank_main`).
-/

namespace Graded.Bank

open Finset

/-- Chernoff bound with `T = q² L³`, `λ = 1 / (q² L²)` and `d ≤ 16 L⁴`. -/
theorem card_bad_le' (q d L : ℕ) (T : ℤ) (hT : T = (q : ℤ) ^ 2 * (L : ℤ) ^ 3) (hq : 1 ≤ q)
    (hL : 1 ≤ L) (hd : d ≤ 16 * L ^ 4) :
    (#((cube q d ×ˢ cube q d).filter (fun p => T < |dot p.1 p.2|)) : ℝ) ≤
      2 * ((2 * q + 1 : ℕ) : ℝ) ^ (2 * d) * Real.exp (8 - L) := by
  subst hT
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have h := card_bad_le q d ((q : ℤ) ^ 2 * (L : ℤ) ^ 3) (1 / ((q : ℝ) ^ 2 * (L : ℝ) ^ 2))
    (by positivity)
  have e1 : (1 / ((q : ℝ) ^ 2 * (L : ℝ) ^ 2)) * (((q : ℤ) ^ 2 * (L : ℤ) ^ 3 : ℤ) : ℝ) = L := by
    push_cast
    field_simp
  have e2 : (1 / ((q : ℝ) ^ 2 * (L : ℝ) ^ 2)) ^ 2 * (q : ℝ) ^ 4 / 2 =
      1 / (2 * (L : ℝ) ^ 4) := by
    field_simp
  rw [e1, e2] at h
  have e3 : ((2 * (q : ℝ) + 1) ^ 2 * Real.exp (1 / (2 * (L : ℝ) ^ 4))) ^ d =
      ((2 * q + 1 : ℕ) : ℝ) ^ (2 * d) * Real.exp (d * (1 / (2 * (L : ℝ) ^ 4))) := by
    rw [mul_pow, ← pow_mul, Real.exp_nat_mul]
    push_cast
    ring
  rw [e3] at h
  have h4 : (d : ℝ) * (1 / (2 * (L : ℝ) ^ 4)) ≤ 8 := by
    have : (d : ℝ) ≤ 16 * (L : ℝ) ^ 4 := by exact_mod_cast hd
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  calc _ ≤ 2 * Real.exp (-(L : ℝ)) * (((2 * q + 1 : ℕ) : ℝ) ^ (2 * d) *
          Real.exp (d * (1 / (2 * (L : ℝ) ^ 4)))) := h
    _ ≤ 2 * Real.exp (-(L : ℝ)) * (((2 * q + 1 : ℕ) : ℝ) ^ (2 * d) * Real.exp 8) := by
        gcongr
    _ = 2 * ((2 * q + 1 : ℕ) : ℝ) ^ (2 * d) * Real.exp (8 - L) := by
        rw [show (8 : ℝ) - L = 8 + -(L : ℝ) by ring, Real.exp_add]
        ring

/-- Ball count in exponential form. -/
theorem card_ball_le' (q d : ℕ) (T : ℤ) (μ : ℝ) (hμ : 0 ≤ μ) :
    (#((cube (2 * q) d).filter (fun w => sqn w ≤ 4 * T)) : ℝ) ≤
      Real.exp (4 * μ * T + (4 * q + 1) * Real.exp (-μ) * d) := by
  have h := card_ball_le (2 * q) d (4 * T) μ hμ
  have h3 : 1 + (2 * ((2 * q : ℕ) : ℝ) + 1) * Real.exp (-μ) ≤
      Real.exp ((4 * q + 1) * Real.exp (-μ)) := by
    have := Real.add_one_le_exp ((4 * q + 1) * Real.exp (-μ))
    push_cast
    linarith
  have h2 : (1 + (2 * ((2 * q : ℕ) : ℝ) + 1) * Real.exp (-μ)) ^ d ≤
      Real.exp ((4 * q + 1) * Real.exp (-μ) * d) := by
    calc _ ≤ (Real.exp ((4 * q + 1) * Real.exp (-μ))) ^ d :=
          pow_le_pow_left₀ (by positivity) h3 d
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  calc _ ≤ Real.exp (μ * ((4 * T : ℤ) : ℝ)) *
        (1 + (2 * ((2 * q : ℕ) : ℝ) + 1) * Real.exp (-μ)) ^ d := h
    _ ≤ Real.exp (μ * ((4 * T : ℤ) : ℝ)) * Real.exp ((4 * q + 1) * Real.exp (-μ) * d) := by
        gcongr
    _ = _ := by
        rw [← Real.exp_add]
        push_cast
        ring_nf

/-! ### Elementary inequalities -/

theorem exp_ge_of_le (ε Λ K : ℝ) (hε : 0 < ε) (hΛ : 0 ≤ Λ) (h : K / ε ^ 2 ≤ Λ) :
    K * Λ / 2 ≤ Real.exp (ε * Λ) := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have h1 : K ≤ ε ^ 2 * Λ := by
    rw [div_le_iff₀ hε2] at h
    linarith
  have h2 : K * Λ ≤ ε ^ 2 * Λ * Λ := mul_le_mul_of_nonneg_right h1 hΛ
  have h4 : 0 ≤ ε * Λ := mul_nonneg hε.le hΛ
  have h3 := Real.quadratic_le_exp_of_nonneg h4
  have e : (ε * Λ) ^ 2 = ε ^ 2 * Λ * Λ := by ring
  rw [e] at h3
  linarith

theorem exists_R (Λ : ℝ) (hΛ6 : 6 ≤ Λ) :
    ∃ R : ℕ, (1 + 1 / Λ) * Real.exp Λ ≤ R ∧ (R : ℝ) ≤ (1 + 2 / Λ) * Real.exp Λ ∧
      (R : ℝ) ≤ 2 * Real.exp Λ ∧ 3 * Λ ≤ (R : ℝ) ∧ 2 ≤ R := by
  have hΛpos : 0 < Λ := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp Λ := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 1 / Λ := ⟨_, rfl⟩
  rw [← he, ← hτ]
  have hepos : 0 < e := by rw [he]; exact Real.exp_pos Λ
  have he2 : Λ ^ 2 / 2 ≤ e := by
    have h := Real.quadratic_le_exp_of_nonneg hΛpos.le
    rw [← he] at h
    linarith
  have hτpos : 0 < τ := by rw [hτ]; positivity
  have hτΛ : τ * Λ = 1 := by rw [hτ]; field_simp
  have hτle : τ ≤ 1 / 6 := by
    rw [hτ, div_le_div_iff₀ hΛpos (by norm_num)]
    linarith
  have hΛ2 : 6 * Λ ≤ Λ ^ 2 := by
    calc 6 * Λ ≤ Λ * Λ := mul_le_mul_of_nonneg_right hΛ6 hΛpos.le
      _ = Λ ^ 2 := (sq Λ).symm
  have hΛe : 3 * Λ ≤ e := by linarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈(1 + τ) * e⌉₊ := ⟨_, rfl⟩
  have hRlo : (1 + τ) * e ≤ R := by rw [hR]; exact Nat.le_ceil _
  have hRhi : (R : ℝ) < (1 + τ) * e + 1 := by
    rw [hR]
    exact Nat.ceil_lt_add_one (by positivity)
  have hτe : 1 ≤ τ * e := by
    have := mul_le_mul_of_nonneg_left (show Λ ≤ e by linarith) hτpos.le
    linarith
  have hτe6 : τ * e ≤ e / 6 := by
    have := mul_le_mul_of_nonneg_right hτle hepos.le
    linarith
  have hτe0 : 0 ≤ τ * e := by positivity
  have e1 : (1 + τ) * e = e + τ * e := by ring
  refine ⟨R, hRlo, ?_, ?_, ?_, ?_⟩
  · have e2 : (1 + 2 / Λ) * e = (1 + τ) * e + τ * e := by rw [hτ]; ring
    rw [e2]
    linarith
  · linarith
  · linarith
  · have : (2 : ℝ) ≤ R := by linarith
    exact_mod_cast this

theorem exists_d (ε ln Λ : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hln : 1 ≤ ln) (hΛ6 : 6 ≤ Λ) :
    ∃ d : ℕ, (1 + ε) * Λ ≤ d * ln ∧ (d : ℝ) * ln < (1 + ε) * Λ + ln ∧
      (d : ℝ) ≤ 2 * Λ ∧ 1 ≤ d := by
  have hlnpos : 0 < ln := by linarith
  have hΛpos : 0 < Λ := by linarith
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ⌈(1 + ε) * Λ / ln⌉₊ := ⟨_, rfl⟩
  have hdlo : (1 + ε) * Λ / ln ≤ d := by rw [hd]; exact Nat.le_ceil _
  have hdhi : (d : ℝ) < (1 + ε) * Λ / ln + 1 := by
    rw [hd]
    exact Nat.ceil_lt_add_one (by positivity)
  have hd1 : (1 + ε) * Λ ≤ d * ln := by
    rw [div_le_iff₀ hlnpos] at hdlo
    linarith
  have hd2 : (d : ℝ) * ln < (1 + ε) * Λ + ln := by
    have := mul_lt_mul_of_pos_right hdhi hlnpos
    rw [add_mul, div_mul_cancel₀ _ hlnpos.ne', one_mul] at this
    exact this
  refine ⟨d, hd1, hd2, ?_, ?_⟩
  · have h2 : (1 + ε) * Λ / ln ≤ (1 + ε) * Λ := div_le_self (by positivity) hln
    have h3 : ε * Λ ≤ Λ / 8 := by
      have := mul_le_mul_of_nonneg_right hε8 hΛpos.le
      linarith
    linarith
  · have hpos : (0 : ℝ) < (1 + ε) * Λ / ln := by positivity
    have : (0 : ℝ) < d := lt_of_lt_of_le hpos hdlo
    have : 0 < d := by exact_mod_cast this
    omega

theorem exists_L (d : ℕ) : ∃ L : ℕ, L ^ 4 ≤ d ∧ d < (L + 1) ^ 4 := by
  refine ⟨Nat.sqrt (Nat.sqrt d), ?_, ?_⟩
  · calc Nat.sqrt (Nat.sqrt d) ^ 4 = (Nat.sqrt (Nat.sqrt d) ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt d) ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) 2
      _ ≤ d := Nat.sqrt_le' d
  · calc d < (Nat.sqrt d + 1) ^ 2 := Nat.lt_succ_sqrt' d
      _ ≤ ((Nat.sqrt (Nat.sqrt d) + 1) ^ 2) ^ 2 :=
          Nat.pow_le_pow_left (Nat.lt_succ_sqrt' _) 2
      _ = (Nat.sqrt (Nat.sqrt d) + 1) ^ 4 := by ring

theorem ineq_T (ε μ Λ q L d : ℝ) (hε : 0 < ε) (hμ : 0 ≤ μ) (_hq : 0 ≤ q)
    (hL : 16 * μ * q ^ 2 / ε + 1 ≤ L) (hL4 : L ^ 4 ≤ d) (hd : d - 1 < 2 * Λ) :
    4 * μ * (q ^ 2 * L ^ 3) ≤ ε * Λ / 2 := by
  have h0 : 0 ≤ 16 * μ * q ^ 2 / ε := by positivity
  have hL1 : 1 ≤ L := by linarith
  have h1 : 16 * μ * q ^ 2 + ε ≤ ε * L := by
    have := mul_le_mul_of_nonneg_left hL hε.le
    have e : ε * (16 * μ * q ^ 2 / ε + 1) = 16 * μ * q ^ 2 + ε := by field_simp
    linarith
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have h3 : (16 * μ * q ^ 2 + ε) * L ^ 3 ≤ ε * L * L ^ 3 :=
    mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) 3)
  have h4 : ε * 1 ≤ ε * L ^ 3 := mul_le_mul_of_nonneg_left hL3 hε.le
  have h5 : ε * L ^ 4 ≤ ε * d := mul_le_mul_of_nonneg_left hL4 hε.le
  have h6 : ε * d < ε * (2 * Λ + 1) := mul_lt_mul_of_pos_left (by linarith) hε
  have e2 : ε * L * L ^ 3 = ε * L ^ 4 := by ring
  linarith

theorem ineq_main (Λ D L ln Q : ℝ) (hL : 1 ≤ L) (hln : 0 ≤ ln) (hD0 : 0 ≤ D) (_hQ : 0 ≤ Q)
    (_hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 16 * L ^ 4 * ln) (hD : D ≤ 17 * Q * L ^ 4)
    (hL13 : (Nat.factorial 13 : ℝ) * (12 * Real.exp 8 * 16 * ln * (17 * Q) ^ 2) ≤ L) :
    12 * Λ * Real.exp 8 * D ^ 2 ≤ Real.exp L := by
  have he8 : 0 < Real.exp 8 := Real.exp_pos 8
  have hL0 : 0 ≤ L := by linarith
  have ha : 12 * Λ * Real.exp 8 ≤ 12 * (16 * L ^ 4 * ln) * Real.exp 8 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ (by norm_num)) he8.le
  have hb : D ^ 2 ≤ (17 * Q * L ^ 4) ^ 2 := pow_le_pow_left₀ hD0 hD 2
  have hc : 0 ≤ 12 * (16 * L ^ 4 * ln) * Real.exp 8 := by positivity
  have h1 : 12 * Λ * Real.exp 8 * D ^ 2 ≤
      12 * (16 * L ^ 4 * ln) * Real.exp 8 * (17 * Q * L ^ 4) ^ 2 :=
    mul_le_mul ha hb (sq_nonneg D) hc
  have e1 : 12 * (16 * L ^ 4 * ln) * Real.exp 8 * (17 * Q * L ^ 4) ^ 2 =
      (12 * Real.exp 8 * 16 * ln * (17 * Q) ^ 2) * L ^ 12 := by ring
  have hf : (0 : ℝ) < (Nat.factorial 13 : ℝ) := by positivity
  have h2 : (12 * Real.exp 8 * 16 * ln * (17 * Q) ^ 2) * L ^ 12 ≤
      L ^ 13 / (Nat.factorial 13 : ℝ) := by
    rw [le_div_iff₀ hf]
    have hL12 : 0 ≤ L ^ 12 := pow_nonneg hL0 12
    calc (12 * Real.exp 8 * 16 * ln * (17 * Q) ^ 2) * L ^ 12 * (Nat.factorial 13 : ℝ)
        = ((Nat.factorial 13 : ℝ) * (12 * Real.exp 8 * 16 * ln * (17 * Q) ^ 2)) * L ^ 12 := by
          ring
      _ ≤ L * L ^ 12 := mul_le_mul_of_nonneg_right hL13 hL12
      _ = L ^ 13 := by ring
  have h3 : L ^ 13 / (Nat.factorial 13 : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp _ hL0 13
  linarith

theorem ineq_c (Λ D L : ℝ) (hΛ : 0 < Λ)
    (hmain : 12 * Λ * Real.exp 8 * D ^ 2 ≤ Real.exp L) :
    4 * Real.exp (8 - L) * D ^ 2 ≤ 1 / Λ / 3 := by
  have h1 : Real.exp (8 - L) * Real.exp L = Real.exp 8 := by
    rw [← Real.exp_add]
    congr 1
    ring
  have heL : 0 < Real.exp L := Real.exp_pos _
  have h2 : 12 * Λ * Real.exp (8 - L) * D ^ 2 ≤ 1 := by
    have h3 : 12 * Λ * Real.exp (8 - L) * D ^ 2 * Real.exp L ≤ 1 * Real.exp L := by
      calc 12 * Λ * Real.exp (8 - L) * D ^ 2 * Real.exp L
          = 12 * Λ * (Real.exp (8 - L) * Real.exp L) * D ^ 2 := by ring
        _ = 12 * Λ * Real.exp 8 * D ^ 2 := by rw [h1]
        _ ≤ Real.exp L := hmain
        _ = 1 * Real.exp L := by ring
    exact le_of_mul_le_mul_right h3 heL
  rw [div_div, le_div_iff₀ (by positivity)]
  linarith

theorem ineq_X (β D R N E : ℝ) (hN : 0 < N) (hβ : β ≤ 2 * N * E) (_hD : 0 ≤ D) :
    2 * β * D ^ 2 * R ^ 2 / N ≤ 4 * E * D ^ 2 * R ^ 2 := by
  rw [div_le_iff₀ hN]
  have := mul_le_mul_of_nonneg_right hβ (by positivity : (0 : ℝ) ≤ 2 * D ^ 2 * R ^ 2)
  linarith

theorem ineq_pow (ε Λ ln : ℝ) (n d : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 2 * n)
    (hln : Real.exp ln = n) (hln0 : 0 ≤ ln) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hlog2 : Real.log 2 ≤ ε / 2 * ln) (hd2 : (d : ℝ) * ln < (1 + ε) * Λ + ln) (hΛ : 0 ≤ Λ) :
    a ^ d ≤ (n : ℝ) ^ 2 * Real.exp ((1 + 2 * ε) * Λ) := by
  have h2 : a ^ d ≤ (2 * (n : ℝ)) ^ d := pow_le_pow_left₀ ha0 ha d
  have h3 : (2 * (n : ℝ)) ^ d = Real.exp (d * Real.log 2 + d * ln) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), hln,
      mul_pow]
  have h4 : (d : ℝ) * Real.log 2 + d * ln ≤ (1 + 2 * ε) * Λ + 2 * ln := by
    have a1 : (d : ℝ) * Real.log 2 ≤ ε / 2 * ((d : ℝ) * ln) := by
      have := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg d)
      linarith
    have a2 : ε / 2 * ((d : ℝ) * ln) ≤ ε / 2 * ((1 + ε) * Λ + ln) :=
      mul_le_mul_of_nonneg_left hd2.le (by positivity)
    have a3 : ε * (ε * Λ) ≤ 1 * (ε * Λ) :=
      mul_le_mul_of_nonneg_right hε1 (mul_nonneg hε.le hΛ)
    have a4 : ε * ln ≤ 1 * ln := mul_le_mul_of_nonneg_right hε1 hln0
    linarith
  have h5 : Real.exp ((1 + 2 * ε) * Λ + 2 * ln) = (n : ℝ) ^ 2 * Real.exp ((1 + 2 * ε) * Λ) := by
    rw [Real.exp_add, show 2 * ln = ((2 : ℕ) : ℝ) * ln by norm_num, Real.exp_nat_mul, hln]
    ring
  calc a ^ d ≤ (2 * (n : ℝ)) ^ d := h2
    _ = Real.exp (d * Real.log 2 + d * ln) := h3
    _ ≤ Real.exp ((1 + 2 * ε) * Λ + 2 * ln) := Real.exp_le_exp.mpr h4
    _ = (n : ℝ) ^ 2 * Real.exp ((1 + 2 * ε) * Λ) := h5

theorem ineq_K (A B M Λ ε nn : ℝ) (hΛ : 0 < Λ) (hε : 0 < ε)
    (hA : A ≤ nn * Real.exp ((1 + 2 * ε) * Λ)) (_hA0 : 0 ≤ A) (hB : B ≤ Real.exp (ε * Λ))
    (hB0 : 0 ≤ B) (h6 : 6 * Λ * nn ≤ Real.exp (ε * Λ)) (hnn : 0 ≤ nn)
    (hM : Real.exp ((1 + 4 * ε) * Λ) ≤ M) :
    A * (B + 1) ≤ 1 / Λ * M / 3 := by
  have hεΛ : 0 ≤ ε * Λ := by positivity
  have hB1 : B + 1 ≤ 2 * Real.exp (ε * Λ) := by
    have : (1 : ℝ) ≤ Real.exp (ε * Λ) := Real.one_le_exp hεΛ
    linarith
  have hprod : A * (B + 1) ≤ nn * Real.exp ((1 + 2 * ε) * Λ) * (2 * Real.exp (ε * Λ)) :=
    mul_le_mul hA hB1 (by linarith) (by positivity)
  have hexpsum : Real.exp ((1 + 2 * ε) * Λ) * Real.exp (ε * Λ) * Real.exp (ε * Λ) =
      Real.exp ((1 + 4 * ε) * Λ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hE : 0 ≤ Real.exp ((1 + 2 * ε) * Λ) * Real.exp (ε * Λ) := by positivity
  have hfinal : nn * Real.exp ((1 + 2 * ε) * Λ) * (2 * Real.exp (ε * Λ)) * (3 * Λ) ≤ M := by
    calc nn * Real.exp ((1 + 2 * ε) * Λ) * (2 * Real.exp (ε * Λ)) * (3 * Λ)
        = (6 * Λ * nn) * (Real.exp ((1 + 2 * ε) * Λ) * Real.exp (ε * Λ)) := by ring
      _ ≤ Real.exp (ε * Λ) * (Real.exp ((1 + 2 * ε) * Λ) * Real.exp (ε * Λ)) :=
          mul_le_mul_of_nonneg_right h6 hE
      _ = Real.exp ((1 + 4 * ε) * Λ) := by rw [← hexpsum]; ring
      _ ≤ M := hM
  have e : 1 / Λ * M / 3 = M / (3 * Λ) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ 3 * Λ)
  linarith

theorem ineq_budget (τ e R N : ℝ) (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 6) (he : 0 < e)
    (hR : (1 + τ) * e ≤ R) (hN : N = e ^ 2) : N + τ * R ^ 2 ≤ R ^ 2 := by
  have h1 : ((1 + τ) * e) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR 2
  have hτ2 : τ * τ ≤ τ * (1 / 6) := mul_le_mul_of_nonneg_left hτ hτ0.le
  have h3 : 1 ≤ (1 - τ) * (1 + τ) ^ 2 := by
    have e1 : (1 - τ) * (1 + τ) ^ 2 = 1 + τ * (1 - τ - τ * τ) := by ring
    rw [e1]
    have : 0 ≤ τ * (1 - τ - τ * τ) := mul_nonneg hτ0.le (by linarith)
    linarith
  have h4 : e ^ 2 ≤ (1 - τ) * ((1 + τ) * e) ^ 2 := by
    have e1 : (1 - τ) * ((1 + τ) * e) ^ 2 = ((1 - τ) * (1 + τ) ^ 2) * e ^ 2 := by ring
    rw [e1]
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg e)
    linarith
  have h5 : (1 - τ) * ((1 + τ) * e) ^ 2 ≤ (1 - τ) * R ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  rw [hN]
  linarith

theorem ineq_final (M h K X R τ : ℝ) (hτ0 : 0 < τ) (hh : 0 ≤ h)
    (hK : K ≤ τ * M / 3) (hX : X ≤ τ * R ^ 2 / 3) (hR : R ≤ τ * R ^ 2 / 3)
    (hbudget : M * h + τ * R ^ 2 ≤ R ^ 2) :
    (M + K) * h + R + X ≤ R ^ 2 := by
  have hKh : K * h ≤ τ * (M * h) / 3 := by
    have := mul_le_mul_of_nonneg_right hK hh
    linarith
  have hMhR : M * h ≤ R ^ 2 := by
    have : 0 ≤ τ * R ^ 2 := by positivity
    linarith
  have hτMh : τ * (M * h) ≤ τ * R ^ 2 := mul_le_mul_of_nonneg_left hMhR hτ0.le
  linarith

/-! ### Assembly -/

theorem bank_main (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (q : ℕ) (hq : 1 ≤ q)
    (hlogn : 1 ≤ Real.log ((2 * q + 1 : ℕ) : ℝ))
    (hlog2 : Real.log 2 ≤ ε / 2 * Real.log ((2 * q + 1 : ℕ) : ℝ))
    (μ : ℝ) (hμ : 0 ≤ μ) (hexpμ : (4 * (q : ℝ) + 1) * Real.exp (-μ) = ε / 4)
    (L₀ : ℝ) (hL₀a : 16 * μ * (q : ℝ) ^ 2 / ε + 1 ≤ L₀)
    (hL₀b : (Nat.factorial 13 : ℝ) *
      (12 * Real.exp 8 * 16 * Real.log ((2 * q + 1 : ℕ) : ℝ) * (17 * (q : ℝ) ^ 2) ^ 2) ≤ L₀)
    (Λ : ℝ) (hΛ6 : 6 ≤ Λ) (hΛa : 12 * ((2 * q + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2 ≤ Λ)
    (hΛb : (8 * (q : ℝ) ^ 2 + 4) / ε ^ 2 ≤ Λ)
    (hΛc : (L₀ + 1) ^ 4 * Real.log ((2 * q + 1 : ℕ) : ℝ) ≤ Λ)
    (M h : ℕ) (hM : 0 < M) (hh : 0 < h)
    (hMh : (M : ℝ) * h = Real.exp (2 * Λ)) (hMbig : Real.exp ((1 + 4 * ε) * Λ) ≤ M) :
    ∃ R : ℕ, (R : ℝ) ≤ (1 + 2 / Λ) * Real.exp Λ ∧
      ∃ m : Fin M → Fin h → Fin R × Fin R,
        (∀ x, Function.Injective fun k => (m x k).1) ∧
        (∀ x, Function.Injective fun k => (m x k).2) ∧
        (∀ x k x' k', m x k = m x' k' → x = x') ∧
        (∀ x k k' x' k'', k ≠ k' → m x' k'' ≠ ((m x k).1, (m x k').2)) := by
  obtain ⟨R, hRlo, hRup, hR2e, hRge, hR2⟩ := exists_R Λ hΛ6
  refine ⟨R, hRup, ?_⟩
  have hΛpos : 0 < Λ := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * q + 1 := ⟨_, rfl⟩
  rw [← hn] at hlogn hlog2 hL₀b hΛa hΛc
  obtain ⟨ln, hln⟩ : ∃ ln : ℝ, ln = Real.log (n : ℝ) := ⟨_, rfl⟩
  rw [← hln] at hlogn hlog2 hL₀b hΛc
  have hnpos : (0 : ℝ) < n := by rw [hn]; positivity
  have hexpln : Real.exp ln = n := by rw [hln]; exact Real.exp_log hnpos
  have hlnpos : 0 < ln := by linarith
  obtain ⟨d, hd1, hd2, hdΛ, hd0⟩ := exists_d ε ln Λ hε hε8 hlogn hΛ6
  have hεΛ0 : 0 ≤ ε * Λ := by positivity
  have hΛd : Λ ≤ d * ln := by linarith
  obtain ⟨L, hL4, hdL⟩ := exists_L d
  have hL₀1 : 1 ≤ L₀ := by
    have : 0 ≤ 16 * μ * (q : ℝ) ^ 2 / ε := by positivity
    linarith
  have hdgeL₀ : (L₀ + 1) ^ 4 ≤ (d : ℝ) := by
    have h1 : (L₀ + 1) ^ 4 * ln ≤ d * ln := by linarith
    exact le_of_mul_le_mul_right h1 hlnpos
  have hLL₀ : L₀ < L := by
    have h1 : (L₀ + 1) ^ 4 < ((L : ℝ) + 1) ^ 4 := by
      have : (d : ℝ) < ((L : ℝ) + 1) ^ 4 := by exact_mod_cast hdL
      linarith
    have := lt_of_pow_lt_pow_left₀ 4 (by positivity) h1
    linarith
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hd16 : d ≤ 16 * L ^ 4 := by
    have : (L + 1) ^ 4 ≤ 16 * L ^ 4 := by
      have : L + 1 ≤ 2 * L := by omega
      calc (L + 1) ^ 4 ≤ (2 * L) ^ 4 := Nat.pow_le_pow_left this 4
        _ = 16 * L ^ 4 := by ring
    omega
  -- the threshold `T = q² L³`
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (q : ℤ) ^ 2 * (L : ℤ) ^ 3 := ⟨_, rfl⟩
  have hTr : (T : ℝ) = (q : ℝ) ^ 2 * (L : ℝ) ^ 3 := by rw [hT]; push_cast; ring
  have hTbound : 4 * μ * (T : ℝ) ≤ ε * Λ / 2 := by
    rw [hTr]
    have hd0r : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    have h1 : ((d : ℝ) - 1) * 1 ≤ ((d : ℝ) - 1) * ln :=
      mul_le_mul_of_nonneg_left hlogn (by linarith)
    have h2 : ε * Λ ≤ 1 * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛpos.le
    have h3 : (d : ℝ) - 1 < 2 * Λ := by linarith
    exact ineq_T ε μ Λ q L d hε hμ (Nat.cast_nonneg q) (le_trans hL₀a hLL₀.le)
      (by exact_mod_cast hL4) h3
  -- the two counting bounds
  have hβ := card_bad_le' q d L T hT hq hL1 hd16
  have hB := card_ball_le' q d T μ hμ
  rw [hexpμ] at hB
  rw [← hn] at hβ
  obtain ⟨Bc, hBc⟩ : ∃ B : ℕ, B = #((cube (2 * q) d).filter (fun w => sqn w ≤ 4 * T)) :=
    ⟨_, rfl⟩
  obtain ⟨βc, hβc⟩ : ∃ B : ℕ, B = #((cube q d ×ˢ cube q d).filter (fun p => T < |dot p.1 p.2|)) :=
    ⟨_, rfl⟩
  rw [← hBc] at hB
  rw [← hβc] at hβ
  have hBexp : (Bc : ℝ) ≤ Real.exp (ε * Λ) := by
    have h1 : ε / 4 * (d : ℝ) ≤ ε / 4 * (2 * Λ) :=
      mul_le_mul_of_nonneg_left hdΛ (by positivity)
    calc (Bc : ℝ) ≤ Real.exp (4 * μ * T + ε / 4 * d) := hB
      _ ≤ Real.exp (ε * Λ) := Real.exp_le_exp.mpr (by linarith)
  -- H1
  have hnd : (n : ℝ) ^ d = Real.exp (d * ln) := by rw [Real.exp_nat_mul, hexpln]
  have H1 : ((d * q ^ 2 + 1 : ℕ) : ℝ) * R ≤ (n : ℝ) ^ d := by
    rw [hnd]
    have hD : ((d * q ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * Λ * (q : ℝ) ^ 2 + 1 := by
      push_cast
      have := mul_le_mul_of_nonneg_right hdΛ (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)
      linarith
    have hexp : Real.exp Λ * Real.exp (ε * Λ) ≤ Real.exp (d * ln) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have hkey : 2 * (2 * Λ * (q : ℝ) ^ 2 + 1) ≤ Real.exp (ε * Λ) := by
      have := exp_ge_of_le ε Λ (8 * (q : ℝ) ^ 2 + 4) hε hΛpos.le hΛb
      linarith
    calc ((d * q ^ 2 + 1 : ℕ) : ℝ) * R ≤ (2 * Λ * (q : ℝ) ^ 2 + 1) * (2 * Real.exp Λ) :=
          mul_le_mul hD hR2e (by positivity) (by positivity)
      _ = Real.exp Λ * (2 * (2 * Λ * (q : ℝ) ^ 2 + 1)) := by ring
      _ ≤ Real.exp Λ * Real.exp (ε * Λ) :=
          mul_le_mul_of_nonneg_left hkey (Real.exp_pos Λ).le
      _ ≤ Real.exp (d * ln) := hexp
  -- H2
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((d * q ^ 2 + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hnn : (0 : ℝ) < (n : ℝ) ^ (2 * d) := by positivity
  have hX := ineq_X (βc : ℝ) D R ((n : ℝ) ^ (2 * d)) (Real.exp (8 - L)) hnn hβ hD0
  have hmain : 12 * Λ * Real.exp 8 * D ^ 2 ≤ Real.exp L := by
    have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hd16r : (d : ℝ) ≤ 16 * (L : ℝ) ^ 4 := by exact_mod_cast hd16
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hΛL : Λ ≤ 16 * (L : ℝ) ^ 4 * ln := by
      have := mul_le_mul_of_nonneg_right hd16r hlnpos.le
      linarith
    have hDL : D ≤ 17 * (q : ℝ) ^ 2 * (L : ℝ) ^ 4 := by
      rw [hD]
      push_cast
      have h1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 * (L : ℝ) ^ 4 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hqr) (one_le_pow₀ hLr)
      have h2 := mul_le_mul_of_nonneg_right hd16r (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)
      linarith
    exact ineq_main Λ D L ln ((q : ℝ) ^ 2) hLr hlnpos.le hD0 (by positivity) hΛpos.le hΛL hDL
      (le_trans hL₀b hLL₀.le)
  have hc' := ineq_c Λ D L hΛpos hmain
  have h6 : 6 * Λ * (n : ℝ) ^ 2 ≤ Real.exp (ε * Λ) := by
    have := exp_ge_of_le ε Λ (12 * (n : ℝ) ^ 2) hε hΛpos.le hΛa
    linarith
  have hK4 := ineq_pow ε Λ ln n d ((4 * q + 1 : ℕ) : ℝ) (by positivity)
    (by rw [hn]; push_cast; linarith) hexpln hlnpos.le hε (by linarith) hlog2 hd2 hΛpos.le
  have hK := ineq_K (((4 * q + 1 : ℕ) : ℝ) ^ d) (Bc : ℝ) M Λ ε ((n : ℝ) ^ 2) hΛpos hε hK4
    (by positivity) hBexp (by positivity) h6 (by positivity) hMbig
  have hRτ : (R : ℝ) ≤ 1 / Λ * (R : ℝ) ^ 2 / 3 := by
    have h1 : 3 ≤ 1 / Λ * R := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hΛpos]
      linarith
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have h2 : 3 * (R : ℝ) ≤ 1 / Λ * R * R := mul_le_mul_of_nonneg_right h1 hR0
    have e : 1 / Λ * (R : ℝ) ^ 2 / 3 = (1 / Λ * R * R) / 3 := by ring
    rw [e]
    linarith
  have hMh' : (M : ℝ) * h = Real.exp Λ ^ 2 := by
    rw [hMh, sq, ← Real.exp_add]
    congr 1
    ring
  have hτle : 1 / Λ ≤ 1 / 6 := by
    rw [div_le_div_iff₀ hΛpos (by norm_num)]
    linarith
  have hbudget := ineq_budget (1 / Λ) (Real.exp Λ) R ((M : ℝ) * h) (by positivity) hτle
    (Real.exp_pos Λ) hRlo hMh'
  have hXR : 2 * (βc : ℝ) * D ^ 2 * (R : ℝ) ^ 2 / (n : ℝ) ^ (2 * d) ≤ 1 / Λ * (R : ℝ) ^ 2 / 3 := by
    have := mul_le_mul_of_nonneg_right hc' (sq_nonneg (R : ℝ))
    have e : 1 / Λ / 3 * (R : ℝ) ^ 2 = 1 / Λ * (R : ℝ) ^ 2 / 3 := by ring
    linarith
  have H2 := ineq_final (M : ℝ) (h : ℝ) (((4 * q + 1 : ℕ) : ℝ) ^ d * ((Bc : ℝ) + 1))
    (2 * (βc : ℝ) * D ^ 2 * (R : ℝ) ^ 2 / (n : ℝ) ^ (2 * d)) (R : ℝ) (1 / Λ) (by positivity)
    (Nat.cast_nonneg h) hK hXR hRτ hbudget
  rw [hBc, hβc, hD, hn] at H2
  rw [hn] at H1
  obtain ⟨m, h1, h2, h3, h4⟩ := bank_of_params q d T R M h hh hM hR2 H1 H2
  exact ⟨m, h1, h2, h3, h4⟩

end Graded.Bank
