import GradedSynthesis.Bank.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Near-minimal induced-matching banks (Lemma 6.2)

A *bank* with `R` vertices on each side stores `M` alternatives, each with `h` tiles. Alternative
`x` places its tile `k` at the bipartite edge `m x k : Fin R × Fin R`.

The bank is correct for the coherent-selection construction (Section 6.4) when

* the `h` edges of one alternative have distinct left endpoints and distinct right endpoints;
* different alternatives use different edges (edge-disjointness);
* a *cross pair* `((m x k).1, (m x k').2)` with `k ≠ k'` is never an edge of any alternative
  (inducedness in the union graph).

`exists_bank_sharp` is the packing statement of Lemma 6.2: for fixed `0 < θ < 1` and
`M, h ≥ 1`, under
`θ ln (M h) ≤ ln (M / h)` (equivalently `h ≤ Q^{1-θ}`) with `Q = √(M h)` above a threshold, there
is a bank with `Q ≤ R ≤ (1 + A Q^{-γ}) Q` (Eq. (176)) and `R / h ≥ Q^θ`, the threshold, `γ > 0`
and `A > 0` depending only on `θ`; `exists_bank_sharp_both` adds, for the same bank, the relative
error `O(Λ^{-2})`, `Λ = ln Q`, of the bank lemma of the construction with a cubic amplification
step (docs/CUBIC_CONSTRUCTION.md), and `exists_bank_sharp_sq` states that bound alone. `exists_bank`
is the form used downstream: for `0 < c` and `M, h ≥ 1`, under a linear margin
`c Λ ≤ log (M / h)`, with
`Λ = log (M h) / 2` above a threshold, the side `R` exceeds the trivial lower bound `√(M h)`
only by a factor `1 + C / Λ`. It has its own proof (`bank_main`), which `Count` uses;
`exists_bank_of_sharp` also derives it from `exists_bank_sharp`.

Proof (files `Bank/Combinatorics`, `Bank/Counting`, `Bank/Construction`, `Bank/Asymptotics`,
and for `exists_bank_sharp` the section below): vertices are the points of one exact sphere
`‖x‖² = r` in a box `{-q, …, q}^d` (`q` depending only on `c`, or for `exists_bank_sharp` only
on `θ`), `x ~ y` when `|x · y| ≤ T`; edges are classified by the centre `x + y` and a greedy
colour of the left endpoint, which gives induced matchings; an `R`-subset with few non-edges is
selected by deletion/averaging, and the classes are cut into groups of exactly `h` edges.
Chernoff and ball-counting bounds are proved by exponential moments over the box.
-/

namespace Graded.Bank

/-- `M` edge-disjoint induced matchings with `h` edges each, in a bipartite graph with `R`
vertices on each side. -/
structure IsBank {R M h : ℕ} (m : Fin M → Fin h → Fin R × Fin R) : Prop where
  left_inj : ∀ x, Function.Injective fun k => (m x k).1
  right_inj : ∀ x, Function.Injective fun k => (m x k).2
  disjoint : ∀ x k x' k', m x k = m x' k' → x = x'
  induced : ∀ x k k' x' k'', k ≠ k' → m x' k'' ≠ ((m x k).1, (m x k').2)

/-- **The uniform near-minimal bank, in the form used downstream** (a weaker form of the packing
bound of Lemma 6.2), a consequence of
`exists_bank_sharp` (`exists_bank_of_sharp`, the same type); its own proof below (`bank_main`)
does not use `exists_bank_sharp`, and `Count` uses this proof. -/
theorem exists_bank (c : ℝ) (hc : 0 < c) :
    ∃ U₀ C : ℝ, 0 < C ∧ ∀ M h : ℕ, 0 < M → 0 < h →
      U₀ ≤ Real.log ((M : ℝ) * h) / 2 →
      c * (Real.log ((M : ℝ) * h) / 2) ≤ Real.log ((M : ℝ) / h) →
      ∃ R : ℕ, (R : ℝ) ≤ (1 + C / (Real.log ((M : ℝ) * h) / 2)) * Real.sqrt ((M : ℝ) * h) ∧
        ∃ m : Fin M → Fin h → Fin R × Fin R, IsBank m := by
  -- constants depending only on `c`
  obtain ⟨c', hc'pos, hc'1, hc'c⟩ : ∃ c' : ℝ, 0 < c' ∧ c' ≤ 1 ∧ c' ≤ c :=
    ⟨min c 1, lt_min hc one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = c' / 8 := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hε8 : ε ≤ 1 / 8 := by rw [hε]; linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈2 / ε⌉₊ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 ^ k := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.one_le_two_pow
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hlogn : 1 ≤ Real.log ((2 * q + 1 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by push_cast; linarith
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hlog2 : Real.log 2 ≤ ε / 2 * Real.log ((2 * q + 1 : ℕ) : ℝ) := by
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log ((2 : ℝ) ^ k) ≤ Real.log ((2 * q + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log (by positivity)
      rw [hq]
      push_cast
      have : (0 : ℝ) < 2 ^ k := by positivity
      linarith
    rw [Real.log_pow] at h1
    have h3 : 2 / ε ≤ (k : ℝ) := by rw [hk]; exact Nat.le_ceil _
    calc Real.log 2 = ε / 2 * (2 / ε * Real.log 2) := by field_simp
      _ ≤ ε / 2 * (k * Real.log 2) := by gcongr
      _ ≤ ε / 2 * Real.log ((2 * q + 1 : ℕ) : ℝ) := by gcongr
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = Real.log (4 * (4 * (q : ℝ) + 1) / ε) := ⟨_, rfl⟩
  have hμarg : 1 ≤ 4 * (4 * (q : ℝ) + 1) / ε := by
    rw [le_div_iff₀ hεpos]
    linarith
  have hμ0 : 0 ≤ μ := by rw [hμ]; exact Real.log_nonneg hμarg
  have hexpμ : (4 * (q : ℝ) + 1) * Real.exp (-μ) = ε / 4 := by
    rw [Real.exp_neg, hμ, Real.exp_log (by linarith)]
    field_simp
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, L₀ = max (16 * μ * (q : ℝ) ^ 2 / ε + 1)
      ((Nat.factorial 13 : ℝ) *
        (12 * Real.exp 8 * 16 * Real.log ((2 * q + 1 : ℕ) : ℝ) * (17 * (q : ℝ) ^ 2) ^ 2)) :=
    ⟨_, rfl⟩
  have hL₀a : 16 * μ * (q : ℝ) ^ 2 / ε + 1 ≤ L₀ := by rw [hL₀]; exact le_max_left _ _
  have hL₀b : (Nat.factorial 13 : ℝ) *
      (12 * Real.exp 8 * 16 * Real.log ((2 * q + 1 : ℕ) : ℝ) * (17 * (q : ℝ) ^ 2) ^ 2) ≤ L₀ := by
    rw [hL₀]; exact le_max_right _ _
  refine ⟨max (max 6 (12 * ((2 * q + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2))
      (max ((8 * (q : ℝ) ^ 2 + 4) / ε ^ 2) ((L₀ + 1) ^ 4 * Real.log ((2 * q + 1 : ℕ) : ℝ))), 2,
      by norm_num, ?_⟩
  intro M h hM hh hU hcΛ
  -- `Λ = log (M h) / 2`
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.log ((M : ℝ) * h) / 2 := ⟨_, rfl⟩
  rw [← hΛ] at hU hcΛ ⊢
  have hΛ6 : 6 ≤ Λ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hU
  have hΛa : 12 * ((2 * q + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2 ≤ Λ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hU
  have hΛb : (8 * (q : ℝ) ^ 2 + 4) / ε ^ 2 ≤ Λ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hU
  have hΛc : (L₀ + 1) ^ 4 * Real.log ((2 * q + 1 : ℕ) : ℝ) ≤ Λ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hU
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hMhpos : (0 : ℝ) < M * h := mul_pos hMpos hhpos
  have h2Λ : 2 * Λ = Real.log ((M : ℝ) * h) := by rw [hΛ]; ring
  have hMh : (M : ℝ) * h = Real.exp (2 * Λ) := by
    rw [h2Λ, Real.exp_log hMhpos]
  have hMbig : Real.exp ((1 + 4 * ε) * Λ) ≤ M := by
    have e1 : Real.log ((M : ℝ) * h) = Real.log M + Real.log h :=
      Real.log_mul hMpos.ne' hhpos.ne'
    have e2 : Real.log ((M : ℝ) / h) = Real.log M - Real.log h :=
      Real.log_div hMpos.ne' hhpos.ne'
    have hΛ0 : 0 ≤ Λ := by linarith
    have h1 : c' * Λ ≤ c * Λ := mul_le_mul_of_nonneg_right hc'c hΛ0
    have hlogM : (1 + 4 * ε) * Λ ≤ Real.log M := by
      rw [hε]
      rw [e2] at hcΛ
      linarith
    calc Real.exp ((1 + 4 * ε) * Λ) ≤ Real.exp (Real.log M) := Real.exp_le_exp.mpr hlogM
      _ = M := Real.exp_log hMpos
  obtain ⟨R, hR, m, h1, h2, h3, h4⟩ := bank_main ε hεpos hε8 q hq1 hlogn hlog2 μ hμ0 hexpμ L₀
    hL₀a hL₀b Λ hΛ6 hΛa hΛb hΛc M h hM hh hMh hMbig
  refine ⟨R, ?_, m, ⟨h1, h2, h3, h4⟩⟩
  have hsqrt : Real.sqrt ((M : ℝ) * h) = Real.exp Λ := by
    rw [hΛ, Real.exp_half, Real.exp_log hMhpos]
  rw [hsqrt]
  exact hR

/-! ### The packing statement of Lemma 6.2 -/

/-! The Lean route builds the bank on one exact sphere of a lattice box (`bank_of_params`), as
for `exists_bank`, in place of the cube distance graph of the proof of Lemma C.1. The helpers
below follow the steps of that proof at a polynomial rate `τ = Q^{-γ}`: concentration of the bad
pairs (`card_bad_lin`, threshold `T` linear in `d`), colour and sum counts (`ineq_K_rate`), the
fit of `R` (`exists_R_rate`), the losses (`bank_main_rate`), the thresholds
(`sharp_thresholds`), the margin (`margin_sharp`) and the width clause (`width_sharp`). -/

/-- Fit of `R` at a rate `0 < τ ≤ 1/6`: some `R` with `(1 + τ) e^Λ ≤ R ≤ (1 + 2τ) e^Λ` (the
proof takes `⌈(1 + τ) e^Λ⌉`), the rounding absorbed once `τ e^Λ ≥ 3`. -/
theorem exists_R_rate (Λ τ : ℝ) (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 6) (hτe : 3 ≤ τ * Real.exp Λ) :
    ∃ R : ℕ, (1 + τ) * Real.exp Λ ≤ R ∧ (R : ℝ) ≤ (1 + 2 * τ) * Real.exp Λ ∧
      (R : ℝ) ≤ 2 * Real.exp Λ ∧ 3 ≤ τ * (R : ℝ) ∧ 2 ≤ R := by
  have hepos : 0 < Real.exp Λ := Real.exp_pos Λ
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈(1 + τ) * Real.exp Λ⌉₊ := ⟨_, rfl⟩
  have hRlo : (1 + τ) * Real.exp Λ ≤ R := by rw [hR]; exact Nat.le_ceil _
  have hRhi : (R : ℝ) < (1 + τ) * Real.exp Λ + 1 := by
    rw [hR]
    exact Nat.ceil_lt_add_one (by positivity)
  have hτR : τ * ((1 + τ) * Real.exp Λ) ≤ τ * R := mul_le_mul_of_nonneg_left hRlo hτ0.le
  have he6 : τ * Real.exp Λ ≤ 1 / 6 * Real.exp Λ := mul_le_mul_of_nonneg_right hτ hepos.le
  have hττ : 0 ≤ τ * (τ * Real.exp Λ) := by positivity
  have e1 : (1 + τ) * Real.exp Λ = Real.exp Λ + τ * Real.exp Λ := by ring
  have e2 : (1 + 2 * τ) * Real.exp Λ = Real.exp Λ + 2 * (τ * Real.exp Λ) := by ring
  have e3 : τ * ((1 + τ) * Real.exp Λ) = τ * Real.exp Λ + τ * (τ * Real.exp Λ) := by ring
  refine ⟨R, hRlo, ?_, ?_, ?_, ?_⟩
  · rw [e2]
    linarith
  · linarith
  · linarith
  · have : (2 : ℝ) ≤ R := by linarith
    exact_mod_cast this

open Finset in
/-- Concentration: for `1 ≤ q` and `0 ≤ t`, the Chernoff bound `card_bad_le` at `λ = t / q⁴` and
a threshold `T ≥ t d - 1` linear in `d`; for `t > 0` the bad-pair fraction decays exponentially
in `d`. -/
theorem card_bad_lin (q d : ℕ) (hq : 1 ≤ q) (t : ℝ) (ht : 0 ≤ t) (T : ℤ)
    (hT : t * d - 1 ≤ T) :
    (#((cube q d ×ˢ cube q d).filter (fun p => T < |dot p.1 p.2|)) : ℝ) ≤
      2 * ((2 * q + 1 : ℕ) : ℝ) ^ (2 * d) *
        Real.exp (t / (q : ℝ) ^ 4 - t ^ 2 * d / (2 * (q : ℝ) ^ 4)) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have h := card_bad_le q d T (t / (q : ℝ) ^ 4) (by positivity)
  have e3 : (((2 * q + 1 : ℝ)) ^ 2 * Real.exp ((t / (q : ℝ) ^ 4) ^ 2 * (q : ℝ) ^ 4 / 2)) ^ d =
      ((2 * q + 1 : ℕ) : ℝ) ^ (2 * d) * Real.exp (d * (t ^ 2 / (2 * (q : ℝ) ^ 4))) := by
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    push_cast
    congr 2
    field_simp
  rw [e3] at h
  have hT' : -(t / (q : ℝ) ^ 4 * T) ≤ -(t / (q : ℝ) ^ 4 * (t * d - 1)) := by
    have := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ t / (q : ℝ) ^ 4)
    linarith
  have ee : t / (q : ℝ) ^ 4 - t ^ 2 * d / (2 * (q : ℝ) ^ 4) =
      -(t / (q : ℝ) ^ 4 * (t * d - 1)) + d * (t ^ 2 / (2 * (q : ℝ) ^ 4)) := by
    field_simp
    ring
  rw [ee, Real.exp_add]
  calc _ ≤ _ := h
    _ ≤ 2 * Real.exp (-(t / (q : ℝ) ^ 4 * (t * d - 1))) *
        (((2 * q + 1 : ℕ) : ℝ) ^ (2 * d) * Real.exp (d * (t ^ 2 / (2 * (q : ℝ) ^ 4)))) := by
      gcongr
    _ = _ := by ring

/-- Colour and sum counts against `M` at a rate `τ` (the analogue of `ineq_K` with `1/Λ`
replaced by `τ`). -/
theorem ineq_K_rate (A B M Λ ε nn τ : ℝ) (hτ : 0 < τ) (hε : 0 < ε) (hΛ : 0 ≤ Λ)
    (hA : A ≤ nn * Real.exp ((1 + 2 * ε) * Λ)) (_hA0 : 0 ≤ A) (hB : B ≤ Real.exp (ε * Λ))
    (hB0 : 0 ≤ B) (h6 : 6 * nn ≤ τ * Real.exp (ε * Λ)) (hnn : 0 ≤ nn)
    (hM : Real.exp ((1 + 4 * ε) * Λ) ≤ M) :
    A * (B + 1) ≤ τ * M / 3 := by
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
  have hfinal : nn * Real.exp ((1 + 2 * ε) * Λ) * (2 * Real.exp (ε * Λ)) * 3 ≤ τ * M := by
    calc nn * Real.exp ((1 + 2 * ε) * Λ) * (2 * Real.exp (ε * Λ)) * 3
        = (6 * nn) * (Real.exp ((1 + 2 * ε) * Λ) * Real.exp (ε * Λ)) := by ring
      _ ≤ (τ * Real.exp (ε * Λ)) * (Real.exp ((1 + 2 * ε) * Λ) * Real.exp (ε * Λ)) :=
          mul_le_mul_of_nonneg_right h6 hE
      _ = τ * Real.exp ((1 + 4 * ε) * Λ) := by rw [← hexpsum]; ring
      _ ≤ τ * M := mul_le_mul_of_nonneg_left hM hτ.le
  linarith

open Finset in
/-- The lattice-sphere bank at a rate `τ` (the analogue of `bank_main` with `T = ⌊t d⌋`,
`t = ε / (16 μ)`, and the width factor `1 + 2τ` in place of `1 + 2/Λ`). -/
theorem bank_main_rate (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (q : ℕ) (hq : 1 ≤ q)
    (hlogn : 1 ≤ Real.log ((2 * q + 1 : ℕ) : ℝ))
    (hlog2 : Real.log 2 ≤ ε / 2 * Real.log ((2 * q + 1 : ℕ) : ℝ))
    (μ : ℝ) (hμ : 0 < μ) (hexpμ : (4 * (q : ℝ) + 1) * Real.exp (-μ) = ε / 4)
    (Λ τ : ℝ) (hΛ6 : 6 ≤ Λ) (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 6) (hτe : 3 ≤ τ * Real.exp Λ)
    (hH1 : 2 * (2 * Λ * (q : ℝ) ^ 2 + 1) ≤ Real.exp (ε * Λ))
    (hK : 6 * ((2 * q + 1 : ℕ) : ℝ) ^ 2 ≤ τ * Real.exp (ε * Λ))
    (hX : 12 * (2 * Λ * (q : ℝ) ^ 2 + 1) ^ 2 *
        Real.exp (ε / (16 * μ) / (q : ℝ) ^ 4 -
          (ε / (16 * μ)) ^ 2 * Λ / (2 * (q : ℝ) ^ 4 * Real.log ((2 * q + 1 : ℕ) : ℝ))) ≤ τ)
    (M h : ℕ) (hM : 0 < M) (hh : 0 < h)
    (hMh : (M : ℝ) * h = Real.exp (2 * Λ)) (hMbig : Real.exp ((1 + 4 * ε) * Λ) ≤ M) :
    ∃ R : ℕ, (1 + τ) * Real.exp Λ ≤ R ∧ (R : ℝ) ≤ (1 + 2 * τ) * Real.exp Λ ∧
      ∃ m : Fin M → Fin h → Fin R × Fin R, IsBank m := by
  obtain ⟨R, hRlo, hRup, hR2e, hRτ3, hR2⟩ := exists_R_rate Λ τ hτ0 hτ hτe
  refine ⟨R, hRlo, hRup, ?_⟩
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
  -- concentration and the ball count
  have hβ := card_bad_lin q d hq t htpos.le T hTlo
  have hB := card_ball_le' q d T μ hμ.le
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
  have hD : ((d * q ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * Λ * (q : ℝ) ^ 2 + 1 := by
    push_cast
    have := mul_le_mul_of_nonneg_right hdΛ (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)
    linarith
  have hnd : (n : ℝ) ^ d = Real.exp (d * ln) := by rw [Real.exp_nat_mul, hexpln]
  have H1 : ((d * q ^ 2 + 1 : ℕ) : ℝ) * R ≤ (n : ℝ) ^ d := by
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
  -- colour and sum counts
  have hK4 := ineq_pow ε Λ ln n d ((4 * q + 1 : ℕ) : ℝ) (by positivity)
    (by rw [hn]; push_cast; linarith) hexpln hlnpos.le hε (by linarith) hlog2 hd2 hΛpos.le
  have hKr := ineq_K_rate (((4 * q + 1 : ℕ) : ℝ) ^ d) (Bc : ℝ) M Λ ε ((n : ℝ) ^ 2) τ hτ0 hε
    hΛpos.le hK4 (by positivity) hBexp (by positivity) hK (by positivity) hMbig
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
  have H2 := ineq_final (M : ℝ) (h : ℝ) (((4 * q + 1 : ℕ) : ℝ) ^ d * ((Bc : ℝ) + 1))
    (2 * (βc : ℝ) * D ^ 2 * (R : ℝ) ^ 2 / (n : ℝ) ^ (2 * d)) (R : ℝ) τ hτ0
    (Nat.cast_nonneg h) hKr hXR hRτ hbudget
  rw [hBc, hβc, hDdef, hn] at H2
  rw [hn] at H1
  obtain ⟨m, h1, h2, h3, h4⟩ := bank_of_params q d T R M h hh hM hR2 H1 H2
  exact ⟨m, ⟨h1, h2, h3, h4⟩⟩

/-- The constants of the construction for a given `0 < ε ≤ 1/8`: `q = 2^k` with `k = ⌈2/ε⌉` and
`μ = log (4 (4q+1) / ε)` (as in `exists_bank`), with `μ > 0`. -/
theorem sharp_constants (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) :
    ∃ (q : ℕ) (μ : ℝ), 1 ≤ q ∧ 1 ≤ Real.log ((2 * q + 1 : ℕ) : ℝ) ∧
      Real.log 2 ≤ ε / 2 * Real.log ((2 * q + 1 : ℕ) : ℝ) ∧ 0 < μ ∧
      (4 * (q : ℝ) + 1) * Real.exp (-μ) = ε / 4 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈2 / ε⌉₊ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 ^ k := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.one_le_two_pow
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hlogn : 1 ≤ Real.log ((2 * q + 1 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by push_cast; linarith
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hlog2 : Real.log 2 ≤ ε / 2 * Real.log ((2 * q + 1 : ℕ) : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ k) ≤ Real.log ((2 * q + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log (by positivity)
      rw [hq]
      push_cast
      have : (0 : ℝ) < 2 ^ k := by positivity
      linarith
    rw [Real.log_pow] at h1
    have h3 : 2 / ε ≤ (k : ℝ) := by rw [hk]; exact Nat.le_ceil _
    calc Real.log 2 = ε / 2 * (2 / ε * Real.log 2) := by field_simp
      _ ≤ ε / 2 * (k * Real.log 2) := by gcongr
      _ ≤ ε / 2 * Real.log ((2 * q + 1 : ℕ) : ℝ) := by gcongr
  refine ⟨q, Real.log (4 * (4 * (q : ℝ) + 1) / ε), hq1, hlogn, hlog2, ?_, ?_⟩
  · apply Real.log_pos
    rw [lt_div_iff₀ hε]
    linarith
  · rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp

/-- For `0 < c`, `a Λ^k` is eventually below `e^{c Λ}`. -/
theorem exists_pow_le_exp (a c : ℝ) (k : ℕ) (hc : 0 < c) :
    ∃ Λ₀ : ℝ, ∀ Λ : ℝ, Λ₀ ≤ Λ → a * Λ ^ k ≤ Real.exp (c * Λ) := by
  refine ⟨max 0 (|a| * (Nat.factorial (k + 1) : ℝ) / c ^ (k + 1)), fun Λ hΛ => ?_⟩
  have hΛ0 : 0 ≤ Λ := le_trans (le_max_left _ _) hΛ
  have hΛa : |a| * (Nat.factorial (k + 1) : ℝ) / c ^ (k + 1) ≤ Λ :=
    le_trans (le_max_right _ _) hΛ
  have hf : (0 : ℝ) < Nat.factorial (k + 1) := by positivity
  have hck : 0 < c ^ (k + 1) := by positivity
  have h1 : |a| * (Nat.factorial (k + 1) : ℝ) ≤ c ^ (k + 1) * Λ := by
    rw [div_le_iff₀ hck] at hΛa
    linarith
  have h2 := Real.pow_div_factorial_le_exp (c * Λ) (by positivity) (k + 1)
  have hpk : 0 ≤ Λ ^ k := pow_nonneg hΛ0 k
  calc a * Λ ^ k ≤ |a| * Λ ^ k := mul_le_mul_of_nonneg_right (le_abs_self a) hpk
    _ = |a| * (Nat.factorial (k + 1) : ℝ) * Λ ^ k / (Nat.factorial (k + 1) : ℝ) := by
        field_simp
    _ ≤ c ^ (k + 1) * Λ * Λ ^ k / (Nat.factorial (k + 1) : ℝ) := by gcongr
    _ = (c * Λ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by ring
    _ ≤ Real.exp (c * Λ) := h2

/-- The threshold inequalities of `bank_main_rate` at `τ = e^{-γΛ}`, for `Λ` large, given
`0 < ε ≤ 1/8`, `0 < μ`, `1 ≤ q`, `1 ≤ log (2q+1)`, `0 < γ ≤ ε/2` and
`γ ≤ (ε/(16μ))² / (2 q⁴ log (2q+1)) / 2`. -/
theorem sharp_thresholds (ε μ γ : ℝ) (q : ℕ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hμ : 0 < μ)
    (hq : 1 ≤ q) (hlogn : 1 ≤ Real.log ((2 * q + 1 : ℕ) : ℝ)) (hγ0 : 0 < γ) (hγε : γ ≤ ε / 2)
    (hγ1 : γ ≤ (ε / (16 * μ)) ^ 2 / (2 * (q : ℝ) ^ 4 * Real.log ((2 * q + 1 : ℕ) : ℝ)) / 2) :
    ∃ Λ₀ : ℝ, 6 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ →
      Real.exp (-(γ * Λ)) ≤ 1 / 6 ∧ 3 ≤ Real.exp (-(γ * Λ)) * Real.exp Λ ∧
      2 * (2 * Λ * (q : ℝ) ^ 2 + 1) ≤ Real.exp (ε * Λ) ∧
      6 * ((2 * q + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (-(γ * Λ)) * Real.exp (ε * Λ) ∧
      12 * (2 * Λ * (q : ℝ) ^ 2 + 1) ^ 2 * Real.exp (ε / (16 * μ) / (q : ℝ) ^ 4 -
          (ε / (16 * μ)) ^ 2 * Λ / (2 * (q : ℝ) ^ 4 * Real.log ((2 * q + 1 : ℕ) : ℝ))) ≤
        Real.exp (-(γ * Λ)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ε / (16 * μ) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log ((2 * q + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← ht, ← hL] at hγ1
  rw [← hL] at hlogn
  rw [← ht, ← hL]
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4 : 0 < (q : ℝ) ^ 4 := by positivity
  have hLpos : 0 < L := by linarith
  have htpos : 0 < t := by rw [ht]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = t ^ 2 / (2 * (q : ℝ) ^ 4 * L) := ⟨_, rfl⟩
  rw [← hg] at hγ1
  have hgpos : 0 < g := by rw [hg]; positivity
  obtain ⟨Λa, hΛa⟩ := exists_pow_le_exp 6 γ 0 hγ0
  obtain ⟨Λb, hΛb⟩ := exists_pow_le_exp 3 (1 - γ) 0 (by linarith)
  obtain ⟨Λc, hΛc⟩ := exists_pow_le_exp (6 * (q : ℝ) ^ 2) ε 1 hε
  obtain ⟨Λd, hΛd⟩ := exists_pow_le_exp (6 * ((2 * q + 1 : ℕ) : ℝ) ^ 2) (ε - γ) 0 (by linarith)
  obtain ⟨Λe, hΛe⟩ := exists_pow_le_exp (108 * (q : ℝ) ^ 4 * Real.exp (t / (q : ℝ) ^ 4))
    (g - γ) 2 (by linarith)
  refine ⟨max (max 6 (max Λa Λb)) (max Λc (max Λd Λe)),
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro Λ hΛ
  simp only [max_le_iff] at hΛ
  obtain ⟨⟨h6, ha, hb⟩, hc, hd, he⟩ := hΛ
  have hqΛ : 1 ≤ (q : ℝ) ^ 2 * Λ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hqr) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hΛa Λ ha
    rw [pow_zero, mul_one] at h1
    rw [Real.exp_neg, ← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
  · have h1 := hΛb Λ hb
    rw [pow_zero, mul_one] at h1
    rw [← Real.exp_add]
    convert h1 using 2
    ring
  · have h1 := hΛc Λ hc
    rw [pow_one] at h1
    nlinarith
  · have h1 := hΛd Λ hd
    rw [pow_zero, mul_one] at h1
    rw [← Real.exp_add]
    convert h1 using 2
    ring
  · have h1 := hΛe Λ he
    have hrw : t / (q : ℝ) ^ 4 - t ^ 2 * Λ / (2 * (q : ℝ) ^ 4 * L) =
        t / (q : ℝ) ^ 4 + -(g * Λ) := by
      rw [hg]
      field_simp
      ring
    rw [hrw, Real.exp_add]
    have hlin : 2 * Λ * (q : ℝ) ^ 2 + 1 ≤ 3 * ((q : ℝ) ^ 2 * Λ) := by nlinarith
    have hsq : (2 * Λ * (q : ℝ) ^ 2 + 1) ^ 2 ≤ 9 * (q : ℝ) ^ 4 * Λ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlin 2
      nlinarith
    calc 12 * (2 * Λ * (q : ℝ) ^ 2 + 1) ^ 2 *
          (Real.exp (t / (q : ℝ) ^ 4) * Real.exp (-(g * Λ)))
        ≤ 12 * (9 * (q : ℝ) ^ 4 * Λ ^ 2) *
          (Real.exp (t / (q : ℝ) ^ 4) * Real.exp (-(g * Λ))) := by gcongr
      _ = (108 * (q : ℝ) ^ 4 * Real.exp (t / (q : ℝ) ^ 4)) * Λ ^ 2 * Real.exp (-(g * Λ)) := by
          ring
      _ ≤ Real.exp ((g - γ) * Λ) * Real.exp (-(g * Λ)) := by gcongr
      _ = Real.exp (-(γ * Λ)) := by
          rw [← Real.exp_add]
          congr 1
          ring

/-- The margin `ln (M/h) ≥ θ ln (M h)` (that is, `h ≤ Q^{1-θ}`) makes `M` large: `M ≥ Q^{1 + 4ε}`
when `0 ≤ 4ε ≤ θ` and `M, h ≥ 1` (`Q = √(M h)`). -/
theorem margin_sharp (θ ε : ℝ) (_hε : 0 ≤ ε) (hεθ : 4 * ε ≤ θ) (M h : ℕ) (hM : 0 < M)
    (hh : 0 < h) (hθ : θ * Real.log ((M : ℝ) * h) ≤ Real.log ((M : ℝ) / h)) :
    Real.exp ((1 + 4 * ε) * Real.log (Real.sqrt ((M : ℝ) * h))) ≤ M := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hMpos : (0 : ℝ) < M := by linarith
  have hhpos : (0 : ℝ) < h := by linarith
  have e1 := Real.log_mul hMpos.ne' hhpos.ne'
  have e2 := Real.log_div hMpos.ne' hhpos.ne'
  have e3 : Real.log (Real.sqrt ((M : ℝ) * h)) = Real.log ((M : ℝ) * h) / 2 :=
    Real.log_sqrt (by positivity)
  have hab : 0 ≤ Real.log ((M : ℝ) * h) := Real.log_nonneg (by nlinarith)
  have h1 := mul_le_mul_of_nonneg_right hεθ hab
  calc Real.exp ((1 + 4 * ε) * Real.log (Real.sqrt ((M : ℝ) * h)))
      ≤ Real.exp (Real.log M) := by
        apply Real.exp_le_exp.mpr
        rw [e3]
        rw [e1, e2] at hθ
        rw [e1] at h1 ⊢
        linarith
    _ = M := Real.exp_log hMpos

/-- The width clause `R / h ≥ Q^θ` for `M, h ≥ 1` and `R ≥ Q`: the margin gives
`h ≤ Q^{1-θ}`. -/
theorem width_sharp (θ : ℝ) (M h R : ℕ) (hM : 0 < M) (hh : 0 < h)
    (hθ : θ * Real.log ((M : ℝ) * h) ≤ Real.log ((M : ℝ) / h))
    (hR : Real.sqrt ((M : ℝ) * h) ≤ R) :
    Real.sqrt ((M : ℝ) * h) ^ θ ≤ (R : ℝ) / h := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have e1 := Real.log_mul hMpos.ne' hhpos.ne'
  have e2 := Real.log_div hMpos.ne' hhpos.ne'
  have hQpos : 0 < Real.sqrt ((M : ℝ) * h) := Real.sqrt_pos.mpr (by positivity)
  have e3 : Real.log (Real.sqrt ((M : ℝ) * h)) = Real.log ((M : ℝ) * h) / 2 :=
    Real.log_sqrt (by positivity)
  rw [le_div_iff₀ hhpos]
  have key : Real.sqrt ((M : ℝ) * h) ^ θ * h ≤ Real.sqrt ((M : ℝ) * h) := by
    rw [Real.rpow_def_of_pos hQpos]
    calc Real.exp (Real.log (Real.sqrt ((M : ℝ) * h)) * θ) * h
        = Real.exp (Real.log (Real.sqrt ((M : ℝ) * h)) * θ + Real.log h) := by
          rw [Real.exp_add, Real.exp_log hhpos]
      _ ≤ Real.exp (Real.log (Real.sqrt ((M : ℝ) * h))) := by
          apply Real.exp_le_exp.mpr
          rw [e3, e1]
          rw [e1, e2] at hθ
          linarith
      _ = Real.sqrt ((M : ℝ) * h) := Real.exp_log hQpos
  linarith

/-- **Lemma 6.2, the packing statement.** Fix `0 < θ < 1`. There are
a threshold `Q₀`, an exponent `γ > 0` and a constant `A > 0` (the implied constant of the
`O(Q^{-γ})` of Eq. (176), made explicit), depending only on `θ`, such that for all `M, h ≥ 1` with
`Q = √(M h) ≥ Q₀` and `ln (M/h) ≥ θ ln (M h)` (equivalently `h ≤ Q^{1-θ}`) there is a bank of
`M` edge-disjoint induced matchings of exactly `h` edges on `R` vertices per side with
`Q ≤ R ≤ (1 + A Q^{-γ}) Q` (Eq. (176)) and `R/h ≥ Q^θ`. -/
theorem exists_bank_sharp (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Q₀ γ A : ℝ, 0 < γ ∧ 0 < A ∧ ∀ M h : ℕ, 0 < M → 0 < h →
      Q₀ ≤ Real.sqrt ((M : ℝ) * h) →
      θ * Real.log ((M : ℝ) * h) ≤ Real.log ((M : ℝ) / h) →
      ∃ R : ℕ, Real.sqrt ((M : ℝ) * h) ≤ R ∧
        (R : ℝ) ≤ (1 + A * Real.sqrt ((M : ℝ) * h) ^ (-γ)) * Real.sqrt ((M : ℝ) * h) ∧
        Real.sqrt ((M : ℝ) * h) ^ θ ≤ (R : ℝ) / h ∧
        ∃ m : Fin M → Fin h → Fin R × Fin R, IsBank m := by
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
  obtain ⟨Λ₀, hΛ₀6, hΛ₀⟩ := sharp_thresholds ε μ γ q hεpos hε8 hμ hq hlogn hγ0 hγε hγ1
  refine ⟨Real.exp Λ₀, γ, 2, hγ0, two_pos, ?_⟩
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
  obtain ⟨R, hRlo, hRhi, m, hm⟩ := bank_main_rate ε hεpos hε8 q hq hlogn hlog2 μ hμ hexpμ Λ
    (Real.exp (-(γ * Λ))) (le_trans hΛ₀6 hΛ₀Λ) (Real.exp_pos _) hτ6 hτe hH1 hK hX M h hM hh
    hMh hMbig
  have hQR : Q ≤ R := by
    have h1 : Real.exp Λ ≤ (1 + Real.exp (-(γ * Λ))) * Real.exp Λ := by
      have := Real.exp_pos (-(γ * Λ))
      have := Real.exp_pos Λ
      nlinarith
    rw [hQe]
    exact le_trans h1 hRlo
  refine ⟨R, hQR, ?_, hW R hM hh hθ hQR, m, hm⟩
  have hrpow : Q ^ (-γ) = Real.exp (-(γ * Λ)) := by
    rw [Real.rpow_def_of_pos hQpos, hΛ]
    ring_nf
  rw [hrpow]
  calc (R : ℝ) ≤ (1 + 2 * Real.exp (-(γ * Λ))) * Real.exp Λ := hRhi
    _ = (1 + 2 * Real.exp (-(γ * Λ))) * Q := by rw [← hQe]

/-- **The relative error `O(Λ^{-2})`** (the last sentence of the bank lemma of the construction with
a cubic amplification step, docs/CUBIC_CONSTRUCTION.md): for fixed `0 < θ < 1` and all `M, h ≥ 1`
with `Q = √(M h)` above a threshold and `ln (M/h) ≥ θ ln (M h)`, the relative error in `R` is
`O(Λ^{-2})`, `Λ = ln Q`. The statement binds its own bank; the proof takes the bank of
`exists_bank_sharp`, whose `A Q^{-γ}` is at most `(2A/γ²)/Λ²` once `Q ≥ 2`. `exists_bank_sharp_both`
states both bounds for one bank. -/
theorem exists_bank_sharp_sq (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Q₀ C : ℝ, 0 < C ∧ ∀ M h : ℕ, 0 < M → 0 < h →
      Q₀ ≤ Real.sqrt ((M : ℝ) * h) →
      θ * Real.log ((M : ℝ) * h) ≤ Real.log ((M : ℝ) / h) →
      ∃ R : ℕ, Real.sqrt ((M : ℝ) * h) ≤ R ∧
        (R : ℝ) ≤ (1 + C / Real.log (Real.sqrt ((M : ℝ) * h)) ^ 2) * Real.sqrt ((M : ℝ) * h) ∧
        Real.sqrt ((M : ℝ) * h) ^ θ ≤ (R : ℝ) / h ∧
        ∃ m : Fin M → Fin h → Fin R × Fin R, IsBank m := by
  obtain ⟨Q₀, γ, A, hγ, hA, H⟩ := exists_bank_sharp θ hθ0 hθ1
  refine ⟨max Q₀ 2, 2 * A / γ ^ 2, by positivity, ?_⟩
  intro M h hM hh hQ hθ
  obtain ⟨R, hR1, hR2, hR3, m, hm⟩ := H M h hM hh (le_trans (le_max_left _ _) hQ) hθ
  refine ⟨R, hR1, le_trans hR2 ?_, hR3, m, hm⟩
  set Q := Real.sqrt ((M : ℝ) * h) with hQdef
  have hQ2 : 2 ≤ Q := le_trans (le_max_right _ _) hQ
  have hQpos : 0 < Q := by linarith
  have hΛpos : 0 < Real.log Q := Real.log_pos (by linarith)
  set Λ := Real.log Q with hΛ
  have hrpow : Q ^ (-γ) = Real.exp (-(γ * Λ)) := by
    rw [Real.rpow_def_of_pos hQpos, hΛ]; ring_nf
  have hx : 0 ≤ γ * Λ := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have he : Real.exp (-(γ * Λ)) * Real.exp (γ * Λ) = 1 := by
    rw [← Real.exp_add]; simp
  have hkey : A * Q ^ (-γ) ≤ 2 * A / γ ^ 2 / Λ ^ 2 := by
    rw [hrpow, div_div, le_div_iff₀ (by positivity)]
    have hE : Real.exp (-(γ * Λ)) * (γ * Λ) ^ 2 ≤ 2 := by
      nlinarith [Real.exp_pos (-(γ * Λ)), sq_nonneg (γ * Λ)]
    calc A * Real.exp (-(γ * Λ)) * (γ ^ 2 * Λ ^ 2)
        = A * (Real.exp (-(γ * Λ)) * (γ * Λ) ^ 2) := by ring
      _ ≤ A * 2 := by gcongr
      _ = 2 * A := by ring
  gcongr

/-- **The packing bound with the relative error `O(Λ^{-2})`, for one bank.** Under the hypotheses of
`exists_bank_sharp` there are a threshold `Q₀`, an exponent `γ > 0` and constants `A, C > 0`,
depending only on `θ`, such that for all `M, h ≥ 1` with `Q = √(M h) ≥ Q₀` and
`ln (M/h) ≥ θ ln (M h)` one bank of `M` edge-disjoint induced matchings of exactly `h` edges on
`R` vertices per side has `Q ≤ R ≤ (1 + A Q^{-γ}) Q`, `R ≤ (1 + C/Λ²) Q` with `Λ = ln Q`, and
`R/h ≥ Q^θ`. The bank is that of `exists_bank_sharp`; `C = 2A/γ²` and the threshold is at least
`2`, so that `Λ > 0`. -/
theorem exists_bank_sharp_both (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Q₀ γ A C : ℝ, 0 < γ ∧ 0 < A ∧ 0 < C ∧ ∀ M h : ℕ, 0 < M → 0 < h →
      Q₀ ≤ Real.sqrt ((M : ℝ) * h) →
      θ * Real.log ((M : ℝ) * h) ≤ Real.log ((M : ℝ) / h) →
      ∃ R : ℕ, Real.sqrt ((M : ℝ) * h) ≤ R ∧
        (R : ℝ) ≤ (1 + A * Real.sqrt ((M : ℝ) * h) ^ (-γ)) * Real.sqrt ((M : ℝ) * h) ∧
        (R : ℝ) ≤ (1 + C / Real.log (Real.sqrt ((M : ℝ) * h)) ^ 2) * Real.sqrt ((M : ℝ) * h) ∧
        Real.sqrt ((M : ℝ) * h) ^ θ ≤ (R : ℝ) / h ∧
        ∃ m : Fin M → Fin h → Fin R × Fin R, IsBank m := by
  obtain ⟨Q₀, γ, A, hγ, hA, H⟩ := exists_bank_sharp θ hθ0 hθ1
  refine ⟨max Q₀ 2, γ, A, 2 * A / γ ^ 2, hγ, hA, by positivity, ?_⟩
  intro M h hM hh hQ hθ
  obtain ⟨R, hR1, hR2, hR3, m, hm⟩ := H M h hM hh (le_trans (le_max_left _ _) hQ) hθ
  refine ⟨R, hR1, hR2, le_trans hR2 ?_, hR3, m, hm⟩
  set Q := Real.sqrt ((M : ℝ) * h) with hQdef
  have hQ2 : 2 ≤ Q := le_trans (le_max_right _ _) hQ
  have hQpos : 0 < Q := by linarith
  have hΛpos : 0 < Real.log Q := Real.log_pos (by linarith)
  set Λ := Real.log Q with hΛ
  have hrpow : Q ^ (-γ) = Real.exp (-(γ * Λ)) := by
    rw [Real.rpow_def_of_pos hQpos, hΛ]; ring_nf
  have hx : 0 ≤ γ * Λ := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have he : Real.exp (-(γ * Λ)) * Real.exp (γ * Λ) = 1 := by
    rw [← Real.exp_add]; simp
  have hkey : A * Q ^ (-γ) ≤ 2 * A / γ ^ 2 / Λ ^ 2 := by
    rw [hrpow, div_div, le_div_iff₀ (by positivity)]
    have hE : Real.exp (-(γ * Λ)) * (γ * Λ) ^ 2 ≤ 2 := by
      nlinarith [Real.exp_pos (-(γ * Λ)), sq_nonneg (γ * Λ)]
    calc A * Real.exp (-(γ * Λ)) * (γ ^ 2 * Λ ^ 2)
        = A * (Real.exp (-(γ * Λ)) * (γ * Λ) ^ 2) := by ring
      _ ≤ A * 2 := by gcongr
      _ = 2 * A := by ring
  gcongr

/-- `exists_bank` (the form consumed by `Count`) follows from `exists_bank_sharp` with
`θ = min c 1 / 4` and `C = A / γ`, using `γ Λ ≤ e^{γ Λ}`. -/
theorem exists_bank_of_sharp (c : ℝ) (hc : 0 < c) :
    ∃ U₀ C : ℝ, 0 < C ∧ ∀ M h : ℕ, 0 < M → 0 < h →
      U₀ ≤ Real.log ((M : ℝ) * h) / 2 →
      c * (Real.log ((M : ℝ) * h) / 2) ≤ Real.log ((M : ℝ) / h) →
      ∃ R : ℕ, (R : ℝ) ≤ (1 + C / (Real.log ((M : ℝ) * h) / 2)) * Real.sqrt ((M : ℝ) * h) ∧
        ∃ m : Fin M → Fin h → Fin R × Fin R, IsBank m := by
  have hm0 : 0 < min c 1 := lt_min hc one_pos
  have hmc : min c 1 ≤ c := min_le_left _ _
  have hm1 : min c 1 ≤ 1 := min_le_right _ _
  obtain ⟨Q₀, γ, A, hγ, hA, H⟩ := exists_bank_sharp (min c 1 / 4) (by positivity) (by linarith)
  refine ⟨max Q₀ 1, A / γ, by positivity, ?_⟩
  intro M h hM hh hU hcΛ
  have hMhpos : (0 : ℝ) < (M : ℝ) * h := by positivity
  set Λ := Real.log ((M : ℝ) * h) / 2 with hΛ
  have hΛ1 : 1 ≤ Λ := le_trans (le_max_right _ _) hU
  have hsqrt : Real.sqrt ((M : ℝ) * h) = Real.exp Λ := by
    rw [hΛ, Real.exp_half, Real.exp_log hMhpos]
  have hQ₀ : Q₀ ≤ Real.sqrt ((M : ℝ) * h) := by
    rw [hsqrt]
    have := Real.add_one_le_exp Λ
    have := le_trans (le_max_left Q₀ 1) hU
    linarith
  have hθ : min c 1 / 4 * Real.log ((M : ℝ) * h) ≤ Real.log ((M : ℝ) / h) := by
    have e : min c 1 / 4 * Real.log ((M : ℝ) * h) = min c 1 / 2 * Λ := by rw [hΛ]; ring
    have h1 : min c 1 / 2 * Λ ≤ c * Λ :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  obtain ⟨R, -, hR, -, m, hm⟩ := H M h hM hh hQ₀ hθ
  refine ⟨R, le_trans hR ?_, m, hm⟩
  rw [hsqrt, ← Real.exp_mul]
  have hx : 0 ≤ γ * Λ := by positivity
  have h1 := Real.add_one_le_exp (γ * Λ)
  have he : Real.exp (Λ * -γ) * Real.exp (γ * Λ) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hkey : A * Real.exp (Λ * -γ) ≤ A / γ / Λ := by
    rw [div_div, le_div_iff₀ (by positivity)]
    have hE : Real.exp (Λ * -γ) * (γ * Λ) ≤ 1 := by
      nlinarith [Real.exp_pos (Λ * -γ)]
    calc A * Real.exp (Λ * -γ) * (γ * Λ) = A * (Real.exp (Λ * -γ) * (γ * Λ)) := by ring
      _ ≤ A * 1 := by gcongr
      _ = A := by ring
  gcongr

end Graded.Bank
