import GradedSynthesis.Level.SelectionCost.SelectionToffoli
import GradedSynthesis.Level.SelectionCost.SelectionOperations
import GradedSynthesis.Level.Main

/-!
# The cost of coherent selection (Section 7)

The total Toffoli, qubit and gate counts of the circuit that selects among `m = 2^L` programs of
dimension `d = 2^n`, `n ≥ 4095`, derived through the lemmas of Section 7: the packing loss
`1 + C_* D_j^{-γ'}` of Lemma 7.2, the phase count `B_j = O(z_j²)` of Lemma 7.3 and the sums of
Section 7.4.

* `toffoli_le`, `qubits_le`: `O(d √m)` Toffoli gates and qubits;
* `gates_le`: `O(d² m / log₂(2 + d m))` gates of all kinds;
* `select_bounds`: the three bounds with one constant;
* `coherent_selection`: the coherent selection of Section 7.5 with these bounds (Proposition 7.6), for `2^L`
  programs on at least 4095 data qubits.
-/

namespace Graded.Paper.SelectionCost

open Finset Prog Round Depth Level Level.Pub Supply Bank

/-- **The Toffoli gates of coherent selection are `O(d √m)`**, including those of the preparation
of the phase states at the root. -/
theorem toffoli_le : ∃ C : ℝ, ∀ n L : ℕ, 4095 ≤ n →
    (Tn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 : ℝ) +
        RtSel.ovT (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) ≤
      C * (2 ^ n * Real.sqrt (2 ^ L)) := by
  obtain ⟨CT, hCT⟩ := toffoli_root_le
  obtain ⟨Cw, hCw⟩ := exists_width_bounds
  refine ⟨4 * ((CT : ℝ) + (2 + 2 * Cw)), fun n L hn => ?_⟩
  have h1 := hCT n hn (L - L / 2) (L / 2)
  have h2 := (ov_le (L - L / 2) (L / 2) _ Cw (2 ^ n) (hCw n hn).1 Nat.one_le_two_pow).1
  have h3 : Tn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 +
      RtSel.ovT (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) ≤
      (CT + (2 + 2 * Cw)) * ((1 + 2 ^ (L - L / 2) + 2 ^ (L / 2)) * 2 ^ n) := by
    rw [Nat.add_mul]; exact Nat.add_le_add h1 h2
  have h4 : ((Tn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 +
      RtSel.ovT (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) : ℕ) : ℝ) ≤
      ((CT : ℝ) + (2 + 2 * Cw)) * ((1 + (2 : ℝ) ^ (L - L / 2) + 2 ^ (L / 2)) * 2 ^ n) := by
    exact_mod_cast h3
  have h5 := Q_le_sqrt L ((2 : ℝ) ^ n) (by positivity)
  push_cast at h4
  have hc : (0 : ℝ) ≤ (CT : ℝ) + (2 + 2 * Cw) := by positivity
  calc _ ≤ ((CT : ℝ) + (2 + 2 * Cw)) * ((1 + (2 : ℝ) ^ (L - L / 2) + 2 ^ (L / 2)) * 2 ^ n) := h4
    _ ≤ ((CT : ℝ) + (2 + 2 * Cw)) * (4 * (2 ^ n * Real.sqrt (2 ^ L))) :=
        mul_le_mul_of_nonneg_left h5 hc
    _ = _ := by ring

/-- **The qubits of coherent selection are `O(d √m)`**, including those of the preparation of the
phase states at the root. -/
theorem qubits_le : ∃ C : ℝ, ∀ n L : ℕ, 4095 ≤ n →
    (Wn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 : ℝ) +
        RtSel.ovW (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) ≤
      C * (2 ^ n * Real.sqrt (2 ^ L)) := by
  obtain ⟨CW, hCW⟩ := qubits_root_le
  obtain ⟨Cw, hCw⟩ := exists_width_bounds
  refine ⟨4 * ((CW : ℝ) + (1 + Cw)), fun n L hn => ?_⟩
  have h1 := hCW n hn (L - L / 2) (L / 2)
  have h2 := (ov_le (L - L / 2) (L / 2) _ Cw (2 ^ n) (hCw n hn).1 Nat.one_le_two_pow).2.1
  have h3 : Wn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 +
      RtSel.ovW (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) ≤
      (CW + (1 + Cw)) * ((1 + 2 ^ (L - L / 2) + 2 ^ (L / 2)) * 2 ^ n) := by
    rw [Nat.add_mul]; exact Nat.add_le_add h1 h2
  have h4 : ((Wn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 +
      RtSel.ovW (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) : ℕ) : ℝ) ≤
      ((CW : ℝ) + (1 + Cw)) * ((1 + (2 : ℝ) ^ (L - L / 2) + 2 ^ (L / 2)) * 2 ^ n) := by
    exact_mod_cast h3
  have h5 := Q_le_sqrt L ((2 : ℝ) ^ n) (by positivity)
  push_cast at h4
  have hc : (0 : ℝ) ≤ (CW : ℝ) + (1 + Cw) := by positivity
  calc _ ≤ ((CW : ℝ) + (1 + Cw)) * ((1 + (2 : ℝ) ^ (L - L / 2) + 2 ^ (L / 2)) * 2 ^ n) := h4
    _ ≤ ((CW : ℝ) + (1 + Cw)) * (4 * (2 ^ n * Real.sqrt (2 ^ L))) :=
        mul_le_mul_of_nonneg_left h5 hc
    _ = _ := by ring

/-- **The gates of coherent selection are `O(d² m / log₂(2 + d m))`**: three times the qubits and
operations of the root call together with the preparation of the phase states at the root. -/
theorem gates_le : ∃ C : ℝ, ∀ n L : ℕ, 4095 ≤ n →
    3 * (((Wn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 +
        On (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 : ℕ) : ℝ) +
        RtSel.ovO (L - L / 2) (L / 2) ((plan n).wid (kk n + 1))) ≤
      C * (((2 : ℝ) ^ n) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ n * 2 ^ L)) := by
  obtain ⟨CW, hCW⟩ := qubits_root_le
  obtain ⟨C1, hC1⟩ := operations_split
  obtain ⟨C2, hC2⟩ := setting_reads_le
  obtain ⟨C3, hC3⟩ := lookup_products_le
  obtain ⟨C4, hC4⟩ := lookup_outputs_le
  obtain ⟨Cw, hCw⟩ := exists_width_bounds
  refine ⟨3 * (6 * ((CW : ℝ) + C1 + (7 + 20 * Cw)) + C2 + 36 * C3 + 54 * C4 + 54 * (Cw : ℝ) ^ 2),
    fun n L hn => ?_⟩
  set Lr := L - L / 2 with hLr
  set Lc := L / 2 with hLc
  set w := (plan n).wid (kk n + 1) with hw
  have hn1 : 1 ≤ n := by omega
  have hd1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  -- the bounds in `ℕ`
  have hW := hCW n hn Lr Lc
  have hO := hC1 n hn Lr Lc
  have hA := hC2 n hn
  have hB := hC3 n hn Lr Lc
  have hBs := hC4 n hn Lc
  have hov := (ov_le Lr Lc w Cw (2 ^ n) (hCw n hn).1 hd1).2.2
  have hroot := rootMap_le n L w Cw (by omega) (hCw n hn).1 (wroot_ge hn)
  have hrd := rdSum_le_real n Lr Lc
  -- the comparisons with `T`
  set T := ((2 : ℝ) ^ n) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ n * 2 ^ L) with hT
  have hQT := Q_le_T n L hn1
  have hdT := dsq_div_n_le_T n L hn1
  have haT := abSum_div_le_T n L hn1
  have hrT := root_div_le_T n L hn1 (by omega)
  have hT0 : 0 ≤ T := by
    have := logb_pos_two_add n L
    positivity
  -- casts
  set QR := (1 + (2 : ℝ) ^ Lr + 2 ^ Lc) * 2 ^ n with hQR
  have hQ0 : 0 ≤ QR := by positivity
  have cW : (Wn (plan n) (kk n + 1) Lr Lc 0 : ℝ) ≤ CW * QR := by
    have := (Nat.cast_le (α := ℝ)).2 hW; push_cast at this; exact this
  have cO : (On (plan n) (kk n + 1) Lr Lc 0 : ℝ) ≤ C1 * QR + anSum n + rdSum n Lr Lc := by
    have := (Nat.cast_le (α := ℝ)).2 hO; push_cast at this; exact this
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have cA : (anSum n : ℝ) ≤ C2 * T := by
    have h1 : ((n : ℝ) + 1) * anSum n ≤ C2 * ((2 : ℝ) ^ n) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).2 hA
      push_cast at this
      exact this.trans (le_of_eq (by ring))
    have h2 : (anSum n : ℝ) ≤ C2 * (((2 : ℝ) ^ n) ^ 2 / ((n : ℝ) + 1)) := by
      rw [mul_div_assoc', le_div_iff₀ hn0]; linarith
    calc (anSum n : ℝ) ≤ C2 * (((2 : ℝ) ^ n) ^ 2 / ((n : ℝ) + 1)) := h2
      _ ≤ C2 * T := mul_le_mul_of_nonneg_left hdT (Nat.cast_nonneg _)
  have hΛc0 : (0 : ℝ) < max 1 (Lc : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have cB : (abSum n Lr Lc : ℝ) / max 1 (Lc : ℝ) ≤ 4 * C3 * T := by
    have h1 : ((n : ℝ) + 1) * abSum n Lr Lc ≤ C3 * (2 ^ L * ((2 : ℝ) ^ n) ^ 2) := by
      have := (Nat.cast_le (α := ℝ)).2 hB
      push_cast at this
      have e : (C3 : ℝ) * ((2 : ℝ) ^ Lr * 2 ^ Lc) * ((2 : ℝ) ^ n * 2 ^ n) =
          C3 * (2 ^ L * ((2 : ℝ) ^ n) ^ 2) := by
        rw [hLr, hLc, two_pow_mul_split]; ring
      exact this.trans (le_of_eq e)
    have h2 : (abSum n Lr Lc : ℝ) / max 1 (Lc : ℝ) ≤
        C3 * (2 ^ L * ((2 : ℝ) ^ n) ^ 2 / (((n : ℝ) + 1) * max 1 (Lc : ℝ))) := by
      rw [mul_div_assoc', div_le_div_iff₀ hΛc0 (by positivity)]
      have : (abSum n Lr Lc : ℝ) * (((n : ℝ) + 1) * max 1 (Lc : ℝ)) =
          (((n : ℝ) + 1) * abSum n Lr Lc) * max 1 (Lc : ℝ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h1 hΛc0.le
    calc _ ≤ C3 * (2 ^ L * ((2 : ℝ) ^ n) ^ 2 / (((n : ℝ) + 1) * max 1 (Lc : ℝ))) := h2
      _ ≤ C3 * (4 * T) := mul_le_mul_of_nonneg_left haT (Nat.cast_nonneg _)
      _ = 4 * C3 * T := by ring
  have cBs : (bSum n Lc : ℝ) ≤ C4 * QR := by
    have := (Nat.cast_le (α := ℝ)).2 hBs
    push_cast at this
    have h1 : (2 : ℝ) ^ Lc * 2 ^ n ≤ QR := by
      rw [hQR]
      have : (2 : ℝ) ^ Lc ≤ 1 + 2 ^ Lr + 2 ^ Lc := by
        have : (0 : ℝ) ≤ 2 ^ Lr := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    calc (bSum n Lc : ℝ) ≤ C4 * (2 ^ Lc * 2 ^ n) := this
      _ ≤ C4 * QR := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have cov : (RtSel.ovW Lr Lc w : ℝ) +
      2 * (((2 ^ (Lr + 1) - 1) + (2 ^ (Lc + 1) - 1) + 2 ^ Lr : ℕ) : ℝ) +
      ((w + w + 2 * (2 ^ Lr * w + 2 ^ Lc * w) + 2 * (2 ^ Lc * w) : ℕ) : ℝ) +
      9 * ((2 ^ Lc * w : ℕ) : ℝ) ≤ (7 + 20 * Cw) * QR := by
    have := (Nat.cast_le (α := ℝ)).2 hov
    push_cast at this ⊢
    linarith
  have hovO : RtSel.ovO Lr Lc w = (RtSel.ovW Lr Lc w : ℝ) +
      2 * (((2 ^ (Lr + 1) - 1) + (2 ^ (Lc + 1) - 1) + 2 ^ Lr : ℕ) : ℝ) +
      ((w + w + 2 * (2 ^ Lr * w + 2 ^ Lc * w) + 2 * (2 ^ Lc * w) : ℕ) : ℝ) +
      9 * (((2 ^ Lr * w : ℕ) : ℝ) * ((2 ^ Lc * w : ℕ) : ℝ) /
        Real.logb 2 (2 + ((2 ^ Lc * w : ℕ) : ℝ)) + ((2 ^ Lc * w : ℕ) : ℝ)) := rfl
  have cR : ((2 ^ Lr * w : ℕ) : ℝ) * ((2 ^ Lc * w : ℕ) : ℝ) /
      Real.logb 2 (2 + ((2 ^ Lc * w : ℕ) : ℝ)) ≤ 6 * (Cw : ℝ) ^ 2 * T := by
    calc _ ≤ (Cw : ℝ) ^ 2 * ((2 : ℝ) ^ L * ((2 : ℝ) ^ n) ^ 2 /
          (((L / 2 : ℕ) : ℝ) + ((n / 5 : ℕ) : ℝ))) := hroot
      _ ≤ (Cw : ℝ) ^ 2 * (6 * T) := mul_le_mul_of_nonneg_left hrT (by positivity)
      _ = 6 * (Cw : ℝ) ^ 2 * T := by ring
  have hsum : ((Wn (plan n) (kk n + 1) Lr Lc 0 + On (plan n) (kk n + 1) Lr Lc 0 : ℕ) : ℝ) =
      (Wn (plan n) (kk n + 1) Lr Lc 0 : ℝ) + (On (plan n) (kk n + 1) Lr Lc 0 : ℝ) := by
    push_cast; ring
  rw [hsum, hovO]
  have hc6 : QR ≤ 6 * T := hQT
  have m1 := mul_le_mul_of_nonneg_left hc6 (Nat.cast_nonneg CW : (0 : ℝ) ≤ CW)
  have m2 := mul_le_mul_of_nonneg_left hc6 (Nat.cast_nonneg C1 : (0 : ℝ) ≤ C1)
  have m3 := mul_le_mul_of_nonneg_left hc6 (Nat.cast_nonneg C4 : (0 : ℝ) ≤ C4)
  have m4 := mul_le_mul_of_nonneg_left hc6
    (by positivity : (0 : ℝ) ≤ 7 + 20 * (Cw : ℝ))
  linarith only [cW, cO, hrd, cA, cB, cBs, cov, cR, m1, m2, m3, m4]

/-- **The bounds of Section 7 with one constant**: for all `n ≥ 4095` and `L`, with `d = 2^n` and
`m = 2^L`, coherent selection uses at most `C d √m` Toffoli gates, at most `C d √m` qubits and at
most `C d² m / log₂(2 + d m)` gates. The constant comes from the packing loss `C_* D_j^{-γ'}` of
Lemma 7.2 through the phase count of Lemma 7.3. -/
theorem select_bounds : ∃ Csel : ℝ,
    (∀ n L : ℕ, 4095 ≤ n →
      Troot n L + RtSel.ovT (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) ≤
        Csel * (2 ^ n * Real.sqrt (2 ^ L))) ∧
    (∀ n L : ℕ, 4095 ≤ n →
      Wroot n L + RtSel.ovW (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) ≤
        Csel * (2 ^ n * Real.sqrt (2 ^ L))) ∧
    (∀ n L : ℕ, 4095 ≤ n →
      3 * (Oroot n L + RtSel.ovO (L - L / 2) (L / 2) ((plan n).wid (kk n + 1))) ≤
        Csel * (((2 : ℝ) ^ n) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ n * 2 ^ L))) := by
  obtain ⟨C1, h1⟩ := toffoli_le
  obtain ⟨C2, h2⟩ := qubits_le
  obtain ⟨C3, h3⟩ := gates_le
  refine ⟨max (max C1 C2) C3, fun n L hn => ?_, fun n L hn => ?_, fun n L hn => ?_⟩
  · exact (h1 n L hn).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  · exact (h2 n L hn).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  · have hx : (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ n * 2 ^ L) := by
      have := logb_pos_two_add n L
      positivity
    exact (h3 n L hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)

/-- **Coherent selection with the bounds of Section 7**: there is one constant `C` such that for
every data register `D` with at least 4095 qubits and every `L`, the finite core of the Walsh
family has a circuit that applies the selected one of `2^L` programs, with the Toffoli, qubit and
gate counts of `select_bounds`. -/
theorem coherent_selection :
    ∃ Csel : ℝ, SelectWith (finCore walshFam absSupply_walshFam) Csel := by
  obtain ⟨Csel, hT, hW, hO⟩ := select_bounds
  exact ⟨Csel, RtSel.selectWith_of_root walshFam absSupply_walshFam (fun l => plan l) Troot Wroot
    Oroot (fun D _ _ hl L xs => root_plan (l := Fintype.card D) hl L xs) Csel hT hW hO⟩

end Graded.Paper.SelectionCost
