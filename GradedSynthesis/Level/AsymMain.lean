import GradedSynthesis.Level.AsymReal
import GradedSynthesis.Level.RtFin

/-!
# The resource bounds of Eqs. (42)–(43) for the plans of the schedule

For `d = 2^n` with `n ≥ 4095`, the plan `Pub.plan n`, the root height `k + 1` (`k = kk n`) and a
label of `L` bits split into the row (`L_r = L - ⌊L/2⌋` bits) and the column (`L_c = ⌊L/2⌋`
bits), `m = 2^L`, the bounds of the cost recursion of the root call (`Tn`, `Wn`, `On`) with the
additive overheads of the root (`RtSel.ovT`, `ovW`, `ovO`) satisfy Eqs. (42)–(43):

* `Tof_main`: Toffoli gates `O(d √m)`;
* `Wid_main`: wires `O(d √m)`;
* `Ops_main`: three times the wires and operations with the root's overheads,
  `O(d² m / log₂(2 + d m))`;
* `asym_main`: the three bounds with one constant, in the shape of the hypotheses `hT`, `hW`,
  `hO` of `RtSel.selectWith_of_root` for `T n L = Tn`, `W n L = Wn` and `O n L = Wn + On`
  (`asym_selectBounds`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

open Prog Round Depth Pub

/-- The root width is `O(d)`, as an existential constant. -/
lemma ex_wroot : ∃ Cw : ℕ, ∀ l, 4095 ≤ l → (plan l).wid (kk l + 1) ≤ Cw * 2 ^ l :=
  ⟨CWroot, fun _ hl => plan_wid_top_le hl⟩

/-- **The root's Toffoli and wire overheads are `O((1 + 2^{L_r} + 2^{L_c}) d)`.** -/
lemma ov_le (Lr Lc w Cw d : ℕ) (hw : w ≤ Cw * d) (hd : 1 ≤ d) :
    RtSel.ovT Lr Lc w ≤ (2 + 2 * Cw) * ((1 + 2 ^ Lr + 2 ^ Lc) * d) ∧
    RtSel.ovW Lr Lc w ≤ (1 + Cw) * ((1 + 2 ^ Lr + 2 ^ Lc) * d) ∧
    RtSel.ovW Lr Lc w + 2 * ((2 ^ (Lr + 1) - 1) + (2 ^ (Lc + 1) - 1) + 2 ^ Lr) +
      (w + w + 2 * (2 ^ Lr * w + 2 ^ Lc * w) + 2 * (2 ^ Lc * w)) + 9 * (2 ^ Lc * w) ≤
      (7 + 20 * Cw) * ((1 + 2 ^ Lr + 2 ^ Lc) * d) := by
  have hX : 2 ^ Lr * w ≤ Cw * (2 ^ Lr * d) := by
    calc 2 ^ Lr * w ≤ 2 ^ Lr * (Cw * d) := Nat.mul_le_mul_left _ hw
      _ = Cw * (2 ^ Lr * d) := by ring
  have hY : 2 ^ Lc * w ≤ Cw * (2 ^ Lc * d) := by
    calc 2 ^ Lc * w ≤ 2 ^ Lc * (Cw * d) := Nat.mul_le_mul_left _ hw
      _ = Cw * (2 ^ Lc * d) := by ring
  have hXd : 2 ^ Lr ≤ 2 ^ Lr * d := Nat.le_mul_of_pos_right _ hd
  have hYd : 2 ^ Lc ≤ 2 ^ Lc * d := Nat.le_mul_of_pos_right _ hd
  have e : (1 + 2 ^ Lr + 2 ^ Lc) * d = d + 2 ^ Lr * d + 2 ^ Lc * d := by ring
  have hCd : w ≤ Cw * d := hw
  have p1 : 2 ^ (Lr + 1) = 2 * 2 ^ Lr := by rw [pow_succ]; ring
  have p2 : 2 ^ (Lc + 1) = 2 * 2 ^ Lc := by rw [pow_succ]; ring
  have eA : (2 + 2 * Cw) * ((1 + 2 ^ Lr + 2 ^ Lc) * d) =
      2 * d + 2 * (2 ^ Lr * d) + 2 * (2 ^ Lc * d) + 2 * (Cw * d) + 2 * (Cw * (2 ^ Lr * d)) +
        2 * (Cw * (2 ^ Lc * d)) := by ring
  have eB : (1 + Cw) * ((1 + 2 ^ Lr + 2 ^ Lc) * d) =
      d + 2 ^ Lr * d + 2 ^ Lc * d + Cw * d + Cw * (2 ^ Lr * d) + Cw * (2 ^ Lc * d) := by ring
  have eC : (7 + 20 * Cw) * ((1 + 2 ^ Lr + 2 ^ Lc) * d) =
      7 * d + 7 * (2 ^ Lr * d) + 7 * (2 ^ Lc * d) + 20 * (Cw * d) + 20 * (Cw * (2 ^ Lr * d)) +
        20 * (Cw * (2 ^ Lc * d)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · unfold RtSel.ovT; rw [eA]; omega
  · unfold RtSel.ovW; rw [eB]; omega
  · unfold RtSel.ovW; rw [eC, p1, p2]; omega

/-- **The Toffoli gates of the root call with the root's overheads are `O(d √m)`** (Eq. (42)). -/
theorem Tof_main : ∃ C : ℝ, ∀ n L : ℕ, 4095 ≤ n →
    (Tn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 : ℝ) +
        RtSel.ovT (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) ≤
      C * (2 ^ n * Real.sqrt (2 ^ L)) := by
  obtain ⟨CT, hCT⟩ := Tn_root_le
  obtain ⟨Cw, hCw⟩ := ex_wroot
  refine ⟨4 * ((CT : ℝ) + (2 + 2 * Cw)), fun n L hn => ?_⟩
  have h1 := hCT n hn (L - L / 2) (L / 2)
  have h2 := (ov_le (L - L / 2) (L / 2) _ Cw (2 ^ n) (hCw n hn) Nat.one_le_two_pow).1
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

/-- **The wires of the root call with the root's overheads are `O(d √m)`** (Eq. (42)). -/
theorem Wid_main : ∃ C : ℝ, ∀ n L : ℕ, 4095 ≤ n →
    (Wn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 : ℝ) +
        RtSel.ovW (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) ≤
      C * (2 ^ n * Real.sqrt (2 ^ L)) := by
  obtain ⟨CW, hCW⟩ := Wn_root_le
  obtain ⟨Cw, hCw⟩ := ex_wroot
  refine ⟨4 * ((CW : ℝ) + (1 + Cw)), fun n L hn => ?_⟩
  have h1 := hCW n hn (L - L / 2) (L / 2)
  have h2 := (ov_le (L - L / 2) (L / 2) _ Cw (2 ^ n) (hCw n hn) Nat.one_le_two_pow).2.1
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

/-- **The root map of the root preparation** (Eqs. (219) and (232)): with `w = w_root ≤ C_w d` and
`w ≥ 2^{⌊n/5⌋}`, `(2^{L_r} w)(2^{L_c} w) / log₂(2 + 2^{L_c} w) ≤ C_w² m d² / (L_c + ⌊n/5⌋)`. -/
lemma rootMap_le (n L w Cw : ℕ) (hn : 5 ≤ n) (hw : w ≤ Cw * 2 ^ n) (hw' : 2 ^ (n / 5) ≤ w) :
    ((2 ^ (L - L / 2) * w : ℕ) : ℝ) * ((2 ^ (L / 2) * w : ℕ) : ℝ) /
        Real.logb 2 (2 + ((2 ^ (L / 2) * w : ℕ) : ℝ)) ≤
      (Cw : ℝ) ^ 2 * ((2 : ℝ) ^ L * ((2 : ℝ) ^ n) ^ 2 /
        (((L / 2 : ℕ) : ℝ) + ((n / 5 : ℕ) : ℝ))) := by
  have hlog : ((L / 2 : ℕ) : ℝ) + ((n / 5 : ℕ) : ℝ) ≤
      Real.logb 2 (2 + ((2 ^ (L / 2) * w : ℕ) : ℝ)) := by
    have h0 : (2 : ℝ) ^ (L / 2 + n / 5) ≤ ((2 ^ (L / 2) * w : ℕ) : ℝ) := by
      rw [pow_add]; push_cast
      have : ((2 : ℝ) ^ (n / 5)) ≤ (w : ℝ) := by exact_mod_cast hw'
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h := le_logb_two_add h0
    push_cast at h ⊢
    exact h
  have hpos : (0 : ℝ) < ((L / 2 : ℕ) : ℝ) + ((n / 5 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((n / 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 5)
    have : (0 : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hnum : ((2 ^ (L - L / 2) * w : ℕ) : ℝ) * ((2 ^ (L / 2) * w : ℕ) : ℝ) ≤
      (Cw : ℝ) ^ 2 * ((2 : ℝ) ^ L * ((2 : ℝ) ^ n) ^ 2) := by
    have hw2 : (w : ℝ) ≤ (Cw : ℝ) * 2 ^ n := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    have hm := two_pow_mul_split L
    push_cast
    calc (2 : ℝ) ^ (L - L / 2) * (w : ℝ) * (2 ^ (L / 2) * (w : ℝ)) =
        ((2 : ℝ) ^ (L - L / 2) * 2 ^ (L / 2)) * ((w : ℝ) * w) := by ring
      _ ≤ ((2 : ℝ) ^ (L - L / 2) * 2 ^ (L / 2)) * (((Cw : ℝ) * 2 ^ n) * ((Cw : ℝ) * 2 ^ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hw2 hw2 hw0 (by positivity)) (by positivity)
      _ = (Cw : ℝ) ^ 2 * ((2 : ℝ) ^ L * ((2 : ℝ) ^ n) ^ 2) := by rw [hm]; ring
  have hnum0 : (0 : ℝ) ≤ (Cw : ℝ) ^ 2 * ((2 : ℝ) ^ L * ((2 : ℝ) ^ n) ^ 2) := by positivity
  rw [mul_div_assoc']
  calc ((2 ^ (L - L / 2) * w : ℕ) : ℝ) * ((2 ^ (L / 2) * w : ℕ) : ℝ) /
        Real.logb 2 (2 + ((2 ^ (L / 2) * w : ℕ) : ℝ)) ≤
      (Cw : ℝ) ^ 2 * ((2 : ℝ) ^ L * ((2 : ℝ) ^ n) ^ 2) /
        Real.logb 2 (2 + ((2 ^ (L / 2) * w : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hnum (hpos.le.trans hlog)
    _ ≤ (Cw : ℝ) ^ 2 * ((2 : ℝ) ^ L * ((2 : ℝ) ^ n) ^ 2) /
        (((L / 2 : ℕ) : ℝ) + ((n / 5 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left hnum0 hpos hlog

/-- **The operations of the root call with the root's overheads are
`O(d² m / log₂(2 + d m))`** (Eq. (43)): three times its wires and operations (legalisation) with
the overheads of the root. -/
theorem Ops_main : ∃ C : ℝ, ∀ n L : ℕ, 4095 ≤ n →
    3 * (((Wn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 +
        On (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 : ℕ) : ℝ) +
        RtSel.ovO (L - L / 2) (L / 2) ((plan n).wid (kk n + 1))) ≤
      C * (((2 : ℝ) ^ n) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ n * 2 ^ L)) := by
  obtain ⟨CW, hCW⟩ := Wn_root_le
  obtain ⟨C1, hC1⟩ := On_le_split
  obtain ⟨C2, hC2⟩ := n_anSum_le
  obtain ⟨C3, hC3⟩ := n_abSum_le
  obtain ⟨C4, hC4⟩ := bSum_le
  obtain ⟨Cw, hCw⟩ := ex_wroot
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
  have hov := (ov_le Lr Lc w Cw (2 ^ n) (hCw n hn) hd1).2.2
  have hroot := rootMap_le n L w Cw (by omega) (hCw n hn) (wroot_ge hn)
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

/-- **The bounds of Eqs. (42)–(43) for the plans of the schedule** (Sections 7.3–7.6): one
constant `C` such that for all `n ≥ 4095` and label widths `L`, the Toffoli gates and the wires of
the root call with the root's overheads are at most `C d √m` and three times its wires and
operations with the root's overheads at most `C d² m / log₂(2 + d m)`, `d = 2^n`, `m = 2^L`. -/
theorem asym_main : ∃ C : ℝ, ∀ n L : ℕ, 4095 ≤ n →
    (Tn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 : ℝ) +
        RtSel.ovT (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) ≤
      C * (2 ^ n * Real.sqrt (2 ^ L)) ∧
    (Wn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 : ℝ) +
        RtSel.ovW (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) ≤
      C * (2 ^ n * Real.sqrt (2 ^ L)) ∧
    3 * (((Wn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 +
        On (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 : ℕ) : ℝ) +
        RtSel.ovO (L - L / 2) (L / 2) ((plan n).wid (kk n + 1))) ≤
      C * (((2 : ℝ) ^ n) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ n * 2 ^ L)) := by
  obtain ⟨C1, h1⟩ := Tof_main
  obtain ⟨C2, h2⟩ := Wid_main
  obtain ⟨C3, h3⟩ := Ops_main
  refine ⟨max (max C1 C2) C3, fun n L hn => ⟨?_, ?_, ?_⟩⟩
  · have hx : (0 : ℝ) ≤ 2 ^ n * Real.sqrt (2 ^ L) := by positivity
    exact (h1 n L hn).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) hx)
  · have hx : (0 : ℝ) ≤ 2 ^ n * Real.sqrt (2 ^ L) := by positivity
    exact (h2 n L hn).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) hx)
  · have hx : (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ n * 2 ^ L) := by
      have := logb_pos_two_add n L
      positivity
    exact (h3 n L hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)

/-- The Toffoli bound of the root call of the plan of the schedule. -/
noncomputable def Troot (n L : ℕ) : ℝ := Tn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0

/-- The wire bound of the root call of the plan of the schedule. -/
noncomputable def Wroot (n L : ℕ) : ℝ := Wn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0

/-- The bound on the wires and operations of the root call of the plan of the schedule. -/
noncomputable def Oroot (n L : ℕ) : ℝ :=
  ((Wn (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 + On (plan n) (kk n + 1) (L - L / 2) (L / 2) 0 :
    ℕ) : ℝ)

/-- **The hypotheses `hT`, `hW`, `hO` of `RtSel.selectWith_of_root`** for the plans of the
schedule and the bounds `Troot`, `Wroot`, `Oroot` of the cost recursion. -/
theorem asym_selectBounds : ∃ Csel : ℝ,
    (∀ n L : ℕ, 4095 ≤ n →
      Troot n L + RtSel.ovT (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) ≤
        Csel * (2 ^ n * Real.sqrt (2 ^ L))) ∧
    (∀ n L : ℕ, 4095 ≤ n →
      Wroot n L + RtSel.ovW (L - L / 2) (L / 2) ((plan n).wid (kk n + 1)) ≤
        Csel * (2 ^ n * Real.sqrt (2 ^ L))) ∧
    (∀ n L : ℕ, 4095 ≤ n →
      3 * (Oroot n L + RtSel.ovO (L - L / 2) (L / 2) ((plan n).wid (kk n + 1))) ≤
        Csel * (((2 : ℝ) ^ n) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ n * 2 ^ L))) := by
  obtain ⟨C, hC⟩ := asym_main
  exact ⟨C, fun n L hn => (hC n L hn).1, fun n L hn => (hC n L hn).2.1,
    fun n L hn => (hC n L hn).2.2⟩

/-- **Proposition 3.1's selection field from root calls within the cost recursion**: if every
selection at every `|D| ≥ 4095` has a root call of the plan of the schedule without `T` gates,
with the records of a call, at most `Troot` Toffoli gates, at most `Wroot` wires and at most
`Oroot` wires plus operations, then `SelectWith (finCore F hS) C_sel` holds for some `C_sel`. -/
theorem selectWith_of_rootCost (F : ∀ l, SeedFamily l)
    (hS : ∀ l (hl : 4095 ≤ l), AbsSupply (F l) hl)
    (hroot : ∀ (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D) (L : ℕ)
      (xs : Bits (Fin L) → FDesc (F (Fintype.card D)) (kk (Fintype.card D) + 1)),
      ∃ (Sc : Type) (_ : Fintype Sc) (_ : DecidableEq Sc)
        (c : Circ ((plan (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0 Sc))
        (γ : List ℝ),
        c.NoT ∧ Weights γ 1 ∧
        (plan (Fintype.card D)).CallRec hl
          (RtSel.rootDesc (plan (Fintype.card D)) (kk (Fintype.card D) + 1) (L - L / 2) (L / 2)
            (RtSel.labRt L xs)) c γ ∧
        (c.tofCount : ℝ) ≤ Troot (Fintype.card D) L ∧
        (Fintype.card ((plan (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0
          Sc) : ℝ) ≤ Wroot (Fintype.card D) L ∧
        ((Fintype.card ((plan (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0
          Sc) + c.opCount : ℕ) : ℝ) ≤ Oroot (Fintype.card D) L) :
    ∃ Csel : ℝ, SelectWith (finCore F hS) Csel := by
  obtain ⟨Csel, hT, hW, hO⟩ := asym_selectBounds
  exact ⟨Csel, RtSel.selectWith_of_root F hS (fun l => plan l) Troot Wroot Oroot hroot Csel hT hW
    hO⟩

end Level

end Graded
