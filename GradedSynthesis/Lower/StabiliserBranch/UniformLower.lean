import GradedSynthesis.Lower.StabiliserBranch.ToffoliNeeded
import GradedSynthesis.Lower.StabiliserBranch.LowerProposition
import GradedSynthesis.Lower.StabiliserBranch.CliffordTLower

/-!
# The lower bounds of Theorem 2.1 for all dimensions and errors

Proposition 10.4 and Theorem 2.1 give the lower bounds for every `N ≥ 2` and `0 < ε ≤ 1/2`.
`LowerProposition` and `CliffordTLower` prove them when `N² log (1/ε)` is at least a constant. For bounded `N² log (1/ε)` the right-hand sides are bounded, and some
unitary needs at least one Toffoli gate (`toffoli_needed`), so a smaller absolute constant covers
all values.

* `lower_uniform`, `lower_uniform_cliffordT`: the Toffoli count (or the `T` count), the gate
  count, `W² + W T` and `W T`, with one absolute constant and no condition on `N² log (1/ε)`.
* `theorem_lower_half`: the lower bounds in the form of Theorem 2.1.
* `lower_half_cliffordT`: the bounds on the two counts for Clifford and `T` circuits. The lower bound
  on the number of qubits is `width_cliffordT` in `TheoremMain`.
-/

open Matrix

namespace Graded.Paper.LowerBounds

open Lower hiding Gate24
open GenModel DynCircGen Branch Stabiliser

variable {N : ℕ}

/-! ### From large to all parameters -/

/-- A bound `c S ≤ T` for `x ≥ L`, with `S ≤ 2x` and `T ≥ 1`, holds for every `x` with a smaller
constant. -/
lemma uniform_arith {x S T c L c' : ℝ} (hc : c' ≤ c) (h0 : 0 ≤ c') (hL : c' * (2 * L) ≤ 1)
    (hS0 : 0 ≤ S) (hS : S ≤ 2 * x) (hT : 1 ≤ T) (h : L ≤ x → c * S ≤ T) : c' * S ≤ T := by
  rcases le_or_gt L x with hx | hx
  · exact (mul_le_mul_of_nonneg_right hc hS0).trans (h hx)
  · have h1 : c' * S ≤ c' * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) h0
    linarith

/-- The uniform constant. -/
lemma exists_constant {c : ℝ} (hc : 0 < c) (L : ℝ) :
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ c' * (2 * L) ≤ 1 := by
  refine ⟨min c (1 / (2 * max L 1)), lt_min hc (by positivity), min_le_left _ _, ?_⟩
  have h1 : (0 : ℝ) < max L 1 := lt_max_of_lt_right one_pos
  rcases le_or_gt L 0 with hL | hL
  · have h2 : 0 ≤ min c (1 / (2 * max L 1)) := le_min hc.le (by positivity)
    nlinarith
  · calc min c (1 / (2 * max L 1)) * (2 * L) ≤ 1 / (2 * max L 1) * (2 * max L 1) := by
          refine mul_le_mul (min_le_right _ _) ?_ (by positivity) (by positivity)
          have := le_max_left L 1
          linarith
      _ = 1 := one_div_mul_cancel (by positivity)

section Sizes

variable (hN : 2 ≤ N) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
include hN hℓ

lemma tof_size_le : (N : ℝ) * Real.sqrt ℓ + ℓ ≤ 2 * ((N : ℝ) ^ 2 * ℓ) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : Real.sqrt ℓ ≤ ℓ := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h2 : (N : ℝ) * Real.sqrt ℓ ≤ (N : ℝ) ^ 2 * ℓ :=
    mul_le_mul (by nlinarith) h1 (Real.sqrt_nonneg _) (by positivity)
  have h3 : ℓ ≤ (N : ℝ) ^ 2 * ℓ := le_mul_of_one_le_left (by linarith) (by nlinarith)
  linarith

lemma one_le_log_size : 1 ≤ Real.logb 2 (2 + N * ℓ) := by
  have h1 : Real.logb 2 2 ≤ Real.logb 2 (2 + N * ℓ) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by
      have : 0 ≤ (N : ℝ) * ℓ := by positivity
      linarith)
  rwa [Real.logb_self_eq_one (by norm_num)] at h1

lemma gate_size_nonneg : 0 ≤ (N : ℝ) ^ 2 * ℓ / Real.logb 2 (2 + N * ℓ) + ℓ := by
  have := one_le_log_size hN hℓ
  positivity

lemma gate_size_le :
    (N : ℝ) ^ 2 * ℓ / Real.logb 2 (2 + N * ℓ) + ℓ ≤ 2 * ((N : ℝ) ^ 2 * ℓ) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := one_le_log_size hN hℓ
  have h2 : (N : ℝ) ^ 2 * ℓ / Real.logb 2 (2 + N * ℓ) ≤ (N : ℝ) ^ 2 * ℓ :=
    div_le_self (by positivity) h1
  have h3 : ℓ ≤ (N : ℝ) ^ 2 * ℓ := le_mul_of_one_le_left (by linarith) (by nlinarith)
  linarith

end Sizes

/-- **The lower bounds of Theorem 2.1 for all parameters.** There is an absolute constant `c > 0`
such that, for every `N ≥ 2` and `0 < ε ≤ 1/2`, if for every `U ∈ U(N)` a circuit of Clifford
and Toffoli gates approximates `U` to diamond error `ε`, then the maximal Toffoli count is at least
`c (N √(log (1/ε)) + log (1/ε))`, the maximal gate count is at least
`c (N² log (1/ε) / log (2 + N log (1/ε)) + log (1/ε))`, and the maximal width `W` and Toffoli
count `T` satisfy `W² + W T ≥ c N² log (1/ε)` and `W T ≥ c N² log (1/ε)`. Each conclusion uses
only its own bound. The maxima are over all measurement outcomes; `lower_uniform_possible` has them
over the outcomes that can occur. -/
theorem lower_uniform : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N,
      (∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ,
      ((∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).tofCount : ℝ) ≤ Tb) →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb) ∧
      ((∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb) ∧
      ((∀ U ∈ unitaryGroup (Fin N) ℂ,
          ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb ∧
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb) := by
  obtain ⟨c, L, hc, h⟩ := lower_proposition
  obtain ⟨c', hc'0, hc', hcL⟩ := exists_constant hc L
  refine ⟨c', hc'0, fun N hN ε hε0 hε1 F hF Tb Gb Wb => ?_⟩
  have hℓ := one_le_ell hε0 hε1
  have hx0 : 0 ≤ (N : ℝ) ^ 2 * ell ε := by positivity
  obtain ⟨V, hV, hV1⟩ := toffoli_needed hN
  have hneed : (1 : ℝ) ≤ (F V).tofCount := by
    obtain ⟨hw, he, ha⟩ := hF V hV
    exact_mod_cast hV1 ε hε1 (F V) hw (cliffordToffoli_of_elem he) ha
  refine ⟨fun hT => ?_, fun hG => ?_, fun hB => ?_⟩
  · exact uniform_arith hc' hc'0.le hcL (by positivity) (tof_size_le hN hℓ)
      (hneed.trans (hT V hV)) fun hx => (h N hN ε hε0 hε1 hx F hF Tb Gb Wb).1 hT
  · refine uniform_arith hc' hc'0.le hcL (gate_size_nonneg hN hℓ) (gate_size_le hN hℓ) ?_
      fun hx => (h N hN ε hε0 hε1 hx F hF Tb Gb Wb).2.1 hG
    have h1 : ((F V).tofCount : ℝ) ≤ (F V).gateCount := by
      exact_mod_cast tofCount_le_gateCount24 (F V)
    exact hneed.trans (h1.trans (hG V hV))
  · have hT1 : 1 ≤ Tb := hneed.trans (hB V hV).1
    have hW1 : 1 ≤ Wb := by
      have h1 : (1 : ℝ) ≤ (F V).peakWidth := by exact_mod_cast one_le_peakWidth hN (F V)
      exact h1.trans (hB V hV).2
    have hprod : 1 ≤ Wb * Tb := by nlinarith
    constructor
    · exact uniform_arith hc' hc'0.le hcL hx0 (by linarith) (by nlinarith)
        fun hx => ((h N hN ε hε0 hε1 hx F hF Tb Gb Wb).2.2 hB).1
    · exact uniform_arith hc' hc'0.le hcL hx0 (by linarith) hprod
        fun hx => ((h N hN ε hε0 hε1 hx F hF Tb Gb Wb).2.2 hB).2

/-- **The same bounds for Clifford and `T` circuits**, with the number of `T` and `T†` gates in
place of the Toffoli count. -/
theorem lower_uniform_cliffordT : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N,
      (∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ,
      ((∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).tcount : ℝ) ≤ Tb) →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb) ∧
      ((∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb) ∧
      ((∀ U ∈ unitaryGroup (Fin N) ℂ,
          ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb ∧
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb) := by
  obtain ⟨c, L, hc, h⟩ := lower_proposition_cliffordT
  obtain ⟨c', hc'0, hc', hcL⟩ := exists_constant hc L
  refine ⟨c', hc'0, fun N hN ε hε0 hε1 F hF Tb Gb Wb => ?_⟩
  have hℓ := one_le_ell hε0 hε1
  have hx0 : 0 ≤ (N : ℝ) ^ 2 * ell ε := by positivity
  obtain ⟨V, hV, hV1⟩ := toffoli_needed hN
  have hneed : (1 : ℝ) ≤ (F V).tcount := by
    obtain ⟨hw, -, ha⟩ := hF V hV
    have h1 : 1 ≤ (F V).tcount := by
      by_contra hcon
      have h0 : (F V).prog.tcount = 0 := by
        have : (F V).tcount = (F V).prog.tcount := rfl
        omega
      have h2 := hV1 ε hε1 (F V) hw (cliffordToffoli_of_tcount h0) ha
      have h3 := tofCount_le_tcount24 (F V).prog
      have h4 : (F V).tofCount = (F V).prog.tofCount := rfl
      omega
    exact_mod_cast h1
  refine ⟨fun hT => ?_, fun hG => ?_, fun hB => ?_⟩
  · exact uniform_arith hc' hc'0.le hcL (by positivity) (tof_size_le hN hℓ)
      (hneed.trans (hT V hV)) fun hx => (h N hN ε hε0 hε1 hx F hF Tb Gb Wb).1 hT
  · refine uniform_arith hc' hc'0.le hcL (gate_size_nonneg hN hℓ) (gate_size_le hN hℓ) ?_
      fun hx => (h N hN ε hε0 hε1 hx F hF Tb Gb Wb).2.1 hG
    have h1 : ((F V).tcount : ℝ) ≤ (F V).gateCount := by
      exact_mod_cast tcount_le_gateCount24 (F V)
    exact hneed.trans (h1.trans (hG V hV))
  · have hT1 : 1 ≤ Tb := hneed.trans (hB V hV).1
    have hW1 : 1 ≤ Wb := by
      have h1 : (1 : ℝ) ≤ (F V).peakWidth := by exact_mod_cast one_le_peakWidth hN (F V)
      exact h1.trans (hB V hV).2
    have hprod : 1 ≤ Wb * Tb := by nlinarith
    constructor
    · exact uniform_arith hc' hc'0.le hcL hx0 (by linarith) (by nlinarith)
        fun hx => ((h N hN ε hε0 hε1 hx F hF Tb Gb Wb).2.2 hB).1
    · exact uniform_arith hc' hc'0.le hcL hx0 (by linarith) hprod
        fun hx => ((h N hN ε hε0 hε1 hx F hF Tb Gb Wb).2.2 hB).2

/-! ### The worst case -/

/-- If every family of circuits has a member with count at least `2 X`, or no family exists, then
one unitary needs count at least `X` for every circuit. -/
lemma exists_worst {Q : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N → Prop}
    (cnt : PaperCircuitGen24 N → ℕ) {X : ℝ} (hX : 0 < X)
    (h : ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N,
      (∀ U ∈ unitaryGroup (Fin N) ℂ, Q U (F U)) →
      (∀ U ∈ unitaryGroup (Fin N) ℂ, (cnt (F U) : ℝ) ≤ X) → 2 * X ≤ X) :
    ∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p, Q U p → X ≤ cnt p := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨p₀, -, -⟩ := hcon 1 (one_mem _)
  let F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N := fun U =>
    if hU : U ∈ unitaryGroup (Fin N) ℂ then (hcon U hU).choose else p₀
  have hF : ∀ U (hU : U ∈ unitaryGroup (Fin N) ℂ), F U = (hcon U hU).choose := fun U hU =>
    dif_pos hU
  have h1 := h F (fun U hU => by rw [hF U hU]; exact (hcon U hU).choose_spec.1) fun U hU => by
    rw [hF U hU]; exact (hcon U hU).choose_spec.2.le
  linarith

/-- The width of circuits with an optimal count, for `log (1/ε) ≤ N²`. -/
lemma width_of_product {ℓ c K T W : ℝ} (hN : 2 ≤ N) (hℓ : 1 ≤ ℓ) (hℓN : ℓ ≤ (N : ℝ) ^ 2)
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hT : T = K * (N * Real.sqrt ℓ + ℓ))
    (h : c * ((N : ℝ) ^ 2 * ℓ) ≤ W * T) :
    c / (2 * (1 + K)) * (N * Real.sqrt ℓ) ≤ W := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set S := (N : ℝ) * Real.sqrt ℓ with hS
  have hs1 : 1 ≤ Real.sqrt ℓ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hℓ
  have hS0 : 0 < S := by positivity
  have hS2 : S * S = (N : ℝ) ^ 2 * ℓ := by
    rw [hS, mul_mul_mul_comm, Real.mul_self_sqrt (by linarith), sq]
  have hℓS : ℓ ≤ S := by
    have h1 : Real.sqrt ℓ ≤ N := by
      rw [Real.sqrt_le_left (by linarith)]
      exact hℓN
    calc ℓ = Real.sqrt ℓ * Real.sqrt ℓ := (Real.mul_self_sqrt (by linarith)).symm
      _ ≤ N * Real.sqrt ℓ := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h2 : W * T ≤ W * (2 * (1 + K) * S) := by
    refine mul_le_mul_of_nonneg_left ?_ hW
    rw [hT]
    nlinarith
  rw [← hS2] at h
  have h3 : c * S * S ≤ W * (2 * (1 + K)) * S := by nlinarith
  have h4 : c * S ≤ W * (2 * (1 + K)) := le_of_mul_le_mul_right h3 hS0
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact h4

/-- **The lower half of Theorem 2.1.** There is an absolute constant `c > 0` such that for every
`N ≥ 2` and `0 < ε ≤ 1/2`:

* some unitary of dimension `N` needs at least `c (N √(log (1/ε)) + log (1/ε))` Toffoli gates in
  every circuit that approximates it to diamond-norm error at most `ε`;
* some unitary needs at least `c (N² log (1/ε) / log (2 + N log (1/ε)) + log (1/ε))` gates in
  every such circuit;
* if `log (1/ε) ≤ N²` and circuits of width at most `W` with at most
  `K (N √(log (1/ε)) + log (1/ε))` Toffoli gates approximate all unitaries of dimension `N`, then
  `W ≥ (c / (1 + K)) N √(log (1/ε))`.

The circuits use preparations, measurements with classical control, resets, discards, all
one-qubit Clifford gates, `CNOT` and Toffoli gates; counts are maxima over all branches of the
program. `theorem_lower_half_possible` has the maxima over the measurement outcomes that can
occur. -/
theorem theorem_lower_half : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ p.Elem ∧ p.Approximates U ε →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ p.tofCount) ∧
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ p.Elem ∧ p.Approximates U ε →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ p.gateCount) ∧
    (ell ε ≤ (N : ℝ) ^ 2 → ∀ K W : ℝ, 0 ≤ K →
      (∀ U ∈ unitaryGroup (Fin N) ℂ, ∃ p : PaperCircuitGen24 N,
        (p.WF ∧ p.Elem ∧ p.Approximates U ε) ∧
        (p.tofCount : ℝ) ≤ K * (N * Real.sqrt (ell ε) + ell ε) ∧ (p.peakWidth : ℝ) ≤ W) →
      c / (1 + K) * (N * Real.sqrt (ell ε)) ≤ W) := by
  classical
  obtain ⟨c, hc, h⟩ := lower_uniform
  refine ⟨c / 2, by positivity, fun N hN ε hε0 hε1 => ?_⟩
  have hℓ := one_le_ell hε0 hε1
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨exists_worst PaperCircuitGen24.tofCount (by positivity) fun F hF hB => ?_,
    exists_worst PaperCircuitGen24.gateCount ?_ fun F hF hB => ?_, fun hℓN K W hK hfam => ?_⟩
  · have := (h N hN ε hε0 hε1 F hF _ 0 0).1 hB
    linarith
  · have h1 := one_le_log_size hN hℓ
    positivity
  · have := (h N hN ε hε0 hε1 F hF 0 _ 0).2.1 hB
    linarith
  · obtain ⟨p₀, -⟩ := hfam 1 (one_mem _)
    let F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N := fun U =>
      if hU : U ∈ unitaryGroup (Fin N) ℂ then (hfam U hU).choose else p₀
    have hF : ∀ U (hU : U ∈ unitaryGroup (Fin N) ℂ), F U = (hfam U hU).choose := fun U hU =>
      dif_pos hU
    have h1 := ((h N hN ε hε0 hε1 F
      (fun U hU => by rw [hF U hU]; exact (hfam U hU).choose_spec.1) _ 0 W).2.2 fun U hU => by
        rw [hF U hU]; exact (hfam U hU).choose_spec.2).2
    have hW : 0 ≤ W := by
      have h2 := (hfam 1 (one_mem _)).choose_spec.2.2
      exact (Nat.cast_nonneg _).trans h2
    have h3 := width_of_product hN hℓ hℓN hK hW rfl h1
    rw [div_div]
    exact h3

/-- **The lower bounds on the two counts in Theorem 2.1 for Clifford and `T` circuits**, with the
number of `T` and `T†` gates in place of the Toffoli count. The lower bound on the number of qubits
is `width_cliffordT` in `TheoremMain`. The maxima are over all measurement outcomes;
`lower_half_cliffordT_possible` has them over the outcomes that can occur. -/
theorem lower_half_cliffordT : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ p.NoToffoli ∧ p.Approximates U ε →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ p.tcount) ∧
    (∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N,
      p.WF ∧ p.NoToffoli ∧ p.Approximates U ε →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ p.gateCount) := by
  obtain ⟨c, hc, h⟩ := lower_uniform_cliffordT
  refine ⟨c / 2, by positivity, fun N hN ε hε0 hε1 => ?_⟩
  have hℓ := one_le_ell hε0 hε1
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨exists_worst PaperCircuitGen24.tcount (by positivity) fun F hF hB => ?_,
    exists_worst PaperCircuitGen24.gateCount ?_ fun F hF hB => ?_⟩
  · have := (h N hN ε hε0 hε1 F hF _ 0 0).1 hB
    linarith
  · have h1 := one_le_log_size hN hℓ
    positivity
  · have := (h N hN ε hε0 hε1 F hF 0 _ 0).2.1 hB
    linarith

end Graded.Paper.LowerBounds
