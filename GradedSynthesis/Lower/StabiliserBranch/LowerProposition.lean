import GradedSynthesis.Lower.StabiliserBranch.RotationPrecision
import GradedSynthesis.Lower.StabiliserBranch.BranchCut

/-!
# Lower bounds for unitary synthesis with Clifford and Toffoli gates

The paper states Proposition 10.4 for Clifford and `T` circuits (`CliffordTLower`, `UniformLower`). Here the same argument is carried out
for circuits of Clifford and Toffoli gates, for which the paper gives the bounds in the remark after
Proposition 10.4.

These are the bounds for large `N² log (1/ε)`, by the argument of Section 10.
`UniformLower` covers the remaining values.

* The first term of the Toffoli count is `toffoli_main_term`: a branch is given by the generators
  of one stabiliser state (`branch_description`), compared with the number of output states needed.
* The additive term is `exists_rotation`: a small rotation has two output amplitudes of very
  different size (`branch_amplitude_ratio`).
* The gate count: the first term is the listing argument of Section 10.2 (`Lower.gate_main`), and
  the additive term follows from `G ≥ T`.
* The width: `width_main_term` divides a branch into parts with at most `W` Toffoli gates. If
  `W ≤ T` then `W² ≤ W T`; otherwise `W T ≥ T²`.

The dimension `N` is arbitrary: the data are held in `⌈log₂ N⌉` qubits.
-/

open Matrix

namespace Graded.Paper.LowerBounds

open Lower hiding Gate24
open GenModel DynCircGen Branch Stabiliser

/-! ### Counts of a circuit -/

lemma tofCount_le_tcount24 {n : ℕ} (c : DynCircGen24 n) : c.tofCount ≤ c.tcount := by
  induction c with
  | stop _ => exact le_rfl
  | prep _ c ih => exact ih
  | gate g c ih =>
    have h : g.tof ≤ g.cost := by
      cases g with
      | base g => cases g <;> simp [GenModel.Gate24.tof, GenModel.Gate24.cost, Gate.tof, Gate.cost]
      | cliff1 _ _ _ => exact le_rfl
    exact Nat.add_le_add h ih
  | meas _ c₀ c₁ ih₀ ih₁ => exact max_le_max ih₀ ih₁
  | reset _ c ih => exact ih
  | discard _ c ih => exact ih

lemma tcount_le_opCount24 {n : ℕ} (c : DynCircGen24 n) : c.tcount ≤ c.opCount := by
  induction c with
  | stop _ => exact Nat.zero_le _
  | prep _ c ih => simp only [DynCircGen24.tcount, DynCircGen24.opCount]; omega
  | gate g c ih =>
    have h : g.cost ≤ 1 := by
      cases g with
      | base g => cases g <;> simp [GenModel.Gate24.cost, Gate.cost]
      | cliff1 _ _ _ => exact Nat.zero_le _
    simp only [DynCircGen24.tcount, DynCircGen24.opCount]; omega
  | meas _ c₀ c₁ ih₀ ih₁ => simp only [DynCircGen24.tcount, DynCircGen24.opCount]; omega
  | reset _ c ih => simp only [DynCircGen24.tcount, DynCircGen24.opCount]; omega
  | discard _ c ih => simp only [DynCircGen24.tcount, DynCircGen24.opCount]; omega

variable {N : ℕ}

lemma tcount_le_gateCount24 (p : PaperCircuitGen24 N) : p.tcount ≤ p.gateCount :=
  (tcount_le_opCount24 p.prog).trans (Nat.le_add_left _ _)

lemma tofCount_le_gateCount24 (p : PaperCircuitGen24 N) : p.tofCount ≤ p.gateCount :=
  (tofCount_le_tcount24 p.prog).trans (tcount_le_gateCount24 p)

lemma one_le_peakWidth (hN : 2 ≤ N) (p : PaperCircuitGen24 N) : 1 ≤ p.peakWidth := by
  have h1 := GenModel.peak_ge_n p.toGen
  rw [p.toGen_peakWidth] at h1
  have h2 : 1 ≤ p.n := by
    have h3 : p.n ≠ 0 := by
      intro h0
      have := p.dim_le
      rw [h0] at this
      omega
    omega
  exact h2.trans h1

/-- **The additive term of the Toffoli count** for every `N ≥ 2` and `0 < ε ≤ 1/16`: some unitary
of dimension `N` needs at least `(1/6) log₂ (1/ε) - (1/3) log₂ 6` Toffoli gates. -/
theorem exists_rotation (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    ∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ p : PaperCircuitGen24 N, p.WF → p.Elem →
      p.Approximates U ε → 1 / 6 * Real.logb 2 (1 / ε) - 1 / 3 * Real.logb 2 6 ≤ p.tofCount := by
  obtain ⟨d, rfl⟩ : ∃ d, N = d + 1 + 1 := ⟨N - 2, by omega⟩
  let v : Fin (d + 1 + 1) → ℂ := fun i => if (i : ℕ) = 0 then ((Real.sqrt (1 - 4 * ε) : ℝ) : ℂ)
    else if (i : ℕ) = 1 then ((2 * Real.sqrt ε : ℝ) : ℂ) else 0
  have hv : nsq v = 1 := by
    rw [nsq, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by
      have h : v i.succ.succ = 0 := by simp [v]
      rw [h, norm_zero]; norm_num]
    have h0 : v 0 = ((Real.sqrt (1 - 4 * ε) : ℝ) : ℂ) := if_pos rfl
    have h1 : v (Fin.succ 0) = ((2 * Real.sqrt ε : ℝ) : ℂ) := by simp [v]
    rw [h0, h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt hε0.le]
    ring
  obtain ⟨R, hR, hR0⟩ := exists_unitary_firstCol v hv
  exact ⟨R, hR, fun p hw he ha => rotation_toffoli_of_col hN hε0 hε1 hR hR0 p hw he ha⟩

section Family

variable (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
  (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
  (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N)
  (hF : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
include hN hε0 hε1 hL hF

/-- The first term of the Toffoli count, for a real bound. -/
lemma tof_main_real {Tb : ℝ} (hT : ∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).tofCount : ℝ) ≤ Tb) :
    (N : ℝ) * Real.sqrt (ell ε) / 2 ^ 13 ≤ Tb := by
  have h0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hT 1 (one_mem _))
  exact (toffoli_main_term hN hε0 hε1 hL F hF ⌊Tb⌋₊ fun U hU => Nat.le_floor (hT U hU)).trans
    (Nat.floor_le h0)

/-- **The Toffoli count of Proposition 10.4** for `N² log (1/ε) ≥ 2^100`:
`T ≥ 2^{-14} (N √(log (1/ε)) + log (1/ε))`. -/
theorem toffoli_count_lower {Tb : ℝ}
    (hT : ∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).tofCount : ℝ) ≤ Tb) :
    1 / 2 ^ 14 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb := by
  have hmain := tof_main_real hN hε0 hε1 hL F hF hT
  have hℓ := one_le_ell hε0 hε1
  set S := (N : ℝ) * Real.sqrt (ell ε) with hS
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hS0 : 0 ≤ S := by positivity
  have hS2 : S ^ 2 = (N : ℝ) ^ 2 * ell ε := by rw [hS, mul_pow, Real.sq_sqrt (by linarith)]
  have h50 : (2 : ℝ) ^ 50 ≤ S := by
    refine le_of_sq_le_sq ?_ hS0
    rw [hS2]
    exact le_trans (by norm_num) hL
  have hadd : ell ε ≤ 2 ^ 13 * Tb := by
    rcases le_or_gt (ell ε) 12 with h12 | h12
    · have h1 : (12 : ℝ) ≤ S := le_trans (by norm_num) h50
      have h2 : S ≤ 2 ^ 13 * Tb := by
        rw [div_le_iff₀ (by positivity)] at hmain
        linarith
      linarith
    · have hε16 : ε ≤ 1 / 16 := by
        have h1 := eps_eq_rpow hε0
        rw [h1]
        calc (2 : ℝ) ^ (-ell ε) ≤ (2 : ℝ) ^ (-4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 16 := by rw [Real.rpow_neg (by norm_num)]; norm_num
      obtain ⟨R, hR, hR1⟩ := exists_rotation hN hε0 hε16
      obtain ⟨hw, he, ha⟩ := hF R hR
      have h1 := (hR1 (F R) hw he ha).trans (hT R hR)
      have h6 : Real.logb 2 6 ≤ 3 := by
        have h8 : Real.logb 2 8 = 3 := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
        rw [← h8]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      have h2 : Real.logb 2 (1 / ε) = ell ε := rfl
      rw [h2] at h1
      linarith
  rw [div_le_iff₀ (by positivity)] at hmain
  linarith

/-- **The gate count of Proposition 10.4** for `N² log (1/ε) ≥ 2^100`, with the constant
`2^{-48}`. -/
theorem gate_count_lower {Gb : ℝ}
    (hG : ∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) :
    1 / 2 ^ 48 * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb := by
  have hℓ := one_le_ell hε0 hε1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- `G ≥ T`
  have htof : ∀ U ∈ unitaryGroup (Fin N) ℂ, ((F U).tofCount : ℝ) ≤ Gb := by
    intro U hU
    refine le_trans ?_ (hG U hU)
    exact_mod_cast tofCount_le_gateCount24 (F U)
  have hT := toffoli_count_lower hN hε0 hε1 hL F hF htof
  have hs : 1 ≤ Real.sqrt (ell ε) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hℓ
  have hNS : (N : ℝ) ≤ N * Real.sqrt (ell ε) := le_mul_of_one_le_right hN0 hs
  have hGb0 : 0 ≤ Gb := (Nat.cast_nonneg _).trans (hG 1 (one_mem _))
  -- the listing argument for the compiled circuits
  have hcomp : ∀ U ∈ unitaryGroup (Fin N) ℂ,
      (((F U).toGen.compile).gateCount : ℝ) ≤ (9 + 5 * 2 ^ 19) * (5 * Gb) := by
    intro U hU
    refine compiled_gate_le _ ((F U).toGen_wf (hF U hU).1) ?_ (by linarith)
    have h1 : ((F U).toGen.gateCount : ℝ) ≤ 5 * (F U).gateCount := by
      exact_mod_cast (F U).toGen_gateCount_le
    exact h1.trans (mul_le_mul_of_nonneg_left (hG U hU) (by norm_num))
  have h := gate_main hN hε0 hε1 hL (fun U => (F U).toGen.compile)
    (fun U hU => (compile_approximates_iff _ ((F U).toGen_wf (hF U hU).1) U ε).2
      (((F U).toGen_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2))
    ⌊(9 + 5 * 2 ^ 19) * (5 * Gb)⌋₊ fun U hU => Nat.le_floor (hcomp U hU)
  have h' := h.trans (Nat.floor_le (by positivity))
  linarith

/-- **The width of Proposition 10.4** for `N² log (1/ε) ≥ 2^100`:
`W² + W T ≥ 2^{-25} N² log (1/ε)` and `W T ≥ 2^{-26} N² log (1/ε)`. -/
theorem width_lower {Tb Wb : ℝ} (hB : ∀ U ∈ unitaryGroup (Fin N) ℂ,
    ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) :
    1 / 2 ^ 25 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb ∧
    1 / 2 ^ 26 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb := by
  have hT0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 (one_mem _)).1
  have hW0 : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 (one_mem _)).2
  have h1 := width_main_term hN hε0 hε1 (le_trans (by norm_num) hL) F hF ⌊Wb⌋₊ ⌊Tb⌋₊
    (fun U hU => Nat.le_floor (hB U hU).2) fun U hU => Nat.le_floor (hB U hU).1
  have hWf := Nat.floor_le hW0
  have hTf := Nat.floor_le hT0
  have hsum : 1 / 2 ^ 25 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb := by
    have h2 : ((⌊Wb⌋₊ : ℕ) : ℝ) ^ 2 + (⌊Wb⌋₊ : ℕ) * (⌊Tb⌋₊ : ℕ) ≤ Wb ^ 2 + Wb * Tb := by gcongr
    linarith
  refine ⟨hsum, ?_⟩
  have hmain := tof_main_real hN hε0 hε1 hL F hF fun U hU => (hB U hU).1
  have hprod := product_of_bounds_gen (N := N) (c₁ := 1 / 2 ^ 13) (c₂ := 1 / 2 ^ 25)
    (one_le_ell hε0 hε1) hW0 hT0 (by positivity) (by linarith) hsum
  have hmin : min ((1 : ℝ) / 2 ^ 25 / 2) ((1 / 2 ^ 13) ^ 2) = 1 / 2 ^ 26 := by norm_num
  rwa [hmin] at hprod

end Family

/-- **Proposition 10.4 (lower bounds for unitary synthesis) for large `N² log (1/ε)`**, through the stabiliser description
of a branch (Lemma 10.2), the ratio of output amplitudes (Lemma 10.3) and the division of a branch
into parts. There are absolute constants `c > 0` and `L₀` such that for `N ≥ 2`, `0 < ε ≤ 1/2` and
`N² log (1/ε) ≥ L₀` every family of circuits approximating all unitaries of dimension `N` to
diamond error `ε` has maximal Toffoli count `T ≥ c (N √(log (1/ε)) + log (1/ε))`, maximal gate count
`G ≥ c (N² log (1/ε) / log (2 + N log (1/ε)) + log (1/ε))` and maximal width `W` with
`W T ≥ c N² log (1/ε)`. -/
theorem lower_proposition : LowerStatementGenModel24 := by
  refine ⟨1 / 2 ^ 48, 2 ^ 100, by positivity, fun N hN ε hε0 hε1 hL F hF Tb Gb Wb =>
    ⟨fun hT => ?_, fun hG => gate_count_lower hN hε0 hε1 hL F hF hG, fun hB => ?_⟩⟩
  · have h := toffoli_count_lower hN hε0 hε1 hL F hF hT
    have hℓ := one_le_ell hε0 hε1
    have h0 : 0 ≤ (N : ℝ) * Real.sqrt (ell ε) + ell ε := by positivity
    linarith
  · obtain ⟨h1, h2⟩ := width_lower hN hε0 hε1 hL F hF hB
    have hℓ := one_le_ell hε0 hε1
    have h0 : 0 ≤ (N : ℝ) ^ 2 * ell ε := by positivity
    constructor <;> linarith

end Graded.Paper.LowerBounds
