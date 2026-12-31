import GradedSynthesis.Level.AsymUnroll

/-!
# The local costs of one invocation in terms of its widths (Section 7.4)

For any plan, the local costs of an invocation at height `h + 1` are bounded by the indicators of
its full child label (`2^{L_i'}`, Eq. (220)), the decoders of its supply (`M` groups and `q²`
entries), its routing network (`k 2^k` switches) and its width `w' = wid (h + 1) = R_b · wid h`:
the bank has at least `nEv q H ≥ H` vertices per side (`nEv_le_Rb`, `Hn_le_Rb`), so the copies,
the scatters, the reversal of the bundles and the corrections of the supply are `O(w')`
(`supT_le`, `revT_le`, `supO_le`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

section Plan

variable {l : ℕ} (P : Plan l) (h : ℕ)

/-- The group register has `M` values. -/
lemma two_pow_gI : 2 ^ P.gI h = (P.sp h).M := by
  have := Fintype.card_congr (P.sp h).encG
  simpa using this

/-- The entry register has `q²` values. -/
lemma two_pow_kI : 2 ^ P.kI h = (P.sp h).q * (P.sp h).q := by
  have := Fintype.card_congr (P.sp h).enc
  simpa using this

lemma one_le_M : 1 ≤ (P.sp h).M := by
  rw [← two_pow_gI]; exact Nat.one_le_two_pow

lemma one_le_q : 1 ≤ (P.sp h).q := by
  have h1 := two_pow_kI P h
  have h2 : 1 ≤ 2 ^ P.kI h := Nat.one_le_two_pow
  rcases Nat.eq_zero_or_pos (P.sp h).q with h0 | h0
  · rw [h0] at h1; omega
  · exact h0

/-- **Each matching of the bank has `nEv q H` edges on `R_b` vertices per side.** -/
lemma nEv_le_Rb : nEv (P.sp h).q (Hn l h) ≤ (P.sp h).Rb := by
  have h1 := Fintype.card_le_of_injective _ ((P.sp h).hm.left_inj ((P.sp h).encG fun _ => false))
  simpa using h1

lemma Hn_le_nEv : Hn l h ≤ nEv (P.sp h).q (Hn l h) := by
  have := one_le_q P h
  unfold nEv
  exact Nat.le_mul_of_pos_right _ (by positivity)

/-- The bank has at least `H` vertices per side. -/
lemma Hn_le_Rb : Hn l h ≤ (P.sp h).Rb := (Hn_le_nEv P h).trans (nEv_le_Rb P h)

lemma one_le_wid (h : ℕ) : 1 ≤ P.wid h := P.wid_pos h

lemma wid_succ_eq : P.wid (h + 1) = (P.sp h).Rb * P.wid h := rfl

lemma kr_eq (h : ℕ) : P.kr h = 2 * P.wid h + 1 := by unfold Plan.kr; ring

lemma kr_le (h : ℕ) : P.kr h ≤ 3 * P.wid h := by
  rw [kr_eq]; have := one_le_wid P h; omega

lemma Rb_le_wid_succ : (P.sp h).Rb ≤ P.wid (h + 1) := by
  rw [wid_succ_eq]; exact Nat.le_mul_of_pos_right _ (P.wid_pos h)

/-- `H w ≤ w'`. -/
lemma Hn_mul_wid_le : Hn l h * P.wid h ≤ P.wid (h + 1) := by
  rw [wid_succ_eq]; exact Nat.mul_le_mul_right _ (Hn_le_Rb P h)

/-- `nEv q H · w ≤ w'`. -/
lemma nEv_mul_wid_le : nEv (P.sp h).q (Hn l h) * P.wid h ≤ P.wid (h + 1) := by
  rw [wid_succ_eq]; exact Nat.mul_le_mul_right _ (nEv_le_Rb P h)

/-- **The reversal of the bundles is `O(w')`**: `revT ≤ 3 w'`. -/
lemma revT_le : revT P h ≤ 3 * P.wid (h + 1) := by
  have hH : Hn l h = nbOf h * 2 ^ hcL l h := rfl
  have h1 : 2 * (2 ^ hcL l h / 2) * nbOf h ≤ Hn l h := by
    rw [hH]
    calc 2 * (2 ^ hcL l h / 2) * nbOf h ≤ 2 ^ hcL l h * nbOf h :=
          Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
      _ = nbOf h * 2 ^ hcL l h := mul_comm _ _
  have h2 := Hn_mul_wid_le P h
  unfold revT
  calc 2 ^ hcL l h / 2 * nbOf h * (3 * (P.wid h + P.wid h)) =
      3 * (2 * (2 ^ hcL l h / 2) * nbOf h * P.wid h) := by ring
    _ ≤ 3 * (Hn l h * P.wid h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
    _ ≤ 3 * P.wid (h + 1) := Nat.mul_le_mul_left _ h2

end Plan

section Loc

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ)

/-- The indicator preparation: `prepT ≤ (1 + 2^{L_r}) 2^{L_i'}`. -/
lemma prepT_le : prepT P h Lr Li ≤ (1 + 2 ^ Lr) * 2 ^ Lch P h Li := by
  unfold prepT
  have : 2 ^ Lch P h Li - 1 ≤ 2 ^ Lch P h Li := Nat.sub_le _ _
  nlinarith

/-- The indicator preparation: `prepO ≤ (2 + 2^{L_r}) 2^{L_i'}`. -/
lemma prepO_le : prepO P h Lr Li ≤ (2 + 2 ^ Lr) * 2 ^ Lch P h Li := by
  unfold prepO
  have : 2 ^ (Lch P h Li + 1) - 1 ≤ 2 * 2 ^ Lch P h Li := by rw [pow_succ]; omega
  nlinarith

/-- **The Toffoli gates of the supply stage**: the decoders (`2 (M + q²)`), the flag reads and
scatters (`24 w'`), the routing network (`8 w k 2^k`) and the corrections (`6 · 2^{L_c} w'`). -/
lemma supT_le : supT P h Lc ≤ 2 * ((P.sp h).M + (P.sp h).q * (P.sp h).q) + 24 * P.wid (h + 1) +
    8 * (P.wid h * ((P.sp h).rt.k * 2 ^ (P.sp h).rt.k)) + 6 * (2 ^ Lc * P.wid (h + 1)) := by
  have hM := two_pow_gI P h
  have hq := two_pow_kI P h
  have hN := nEv_mul_wid_le P h
  have hw' := one_le_wid P (h + 1)
  have hkr := kr_eq P (h + 1)
  have e1 : 2 * (Hn l h * (P.wid h + P.wid h) * (3 * ((P.sp h).q * (P.sp h).q) + 2 * (P.sp h).q))
      ≤ 12 * (nEv (P.sp h).q (Hn l h) * P.wid h) := by
    unfold nEv
    have : 3 * ((P.sp h).q * (P.sp h).q) + 2 * (P.sp h).q ≤
        3 * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) := by omega
    calc 2 * (Hn l h * (P.wid h + P.wid h) * (3 * ((P.sp h).q * (P.sp h).q) + 2 * (P.sp h).q))
        ≤ 2 * (Hn l h * (P.wid h + P.wid h) *
            (3 * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
      _ = 12 * (Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h) := by
          ring
  have e2 : 2 * (2 * (P.wid h * (2 * ((P.sp h).rt.k * 2 ^ (P.sp h).rt.k) + 3 * (P.sp h).Rb))) =
      8 * (P.wid h * ((P.sp h).rt.k * 2 ^ (P.sp h).rt.k)) + 12 * P.wid (h + 1) := by
    rw [wid_succ_eq]; ring
  have e4 : 2 * (2 ^ Lc * P.kr (h + 1)) ≤ 6 * (2 ^ Lc * P.wid (h + 1)) := by
    rw [hkr]
    have : 2 * P.wid (h + 1) + 1 ≤ 3 * P.wid (h + 1) := by omega
    calc 2 * (2 ^ Lc * (2 * P.wid (h + 1) + 1)) ≤ 2 * (2 ^ Lc * (3 * P.wid (h + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
      _ = 6 * (2 ^ Lc * P.wid (h + 1)) := by ring
  have h5 : 2 * ((2 ^ P.gI h - 1) + (2 ^ P.kI h - 1)) ≤
      2 * ((P.sp h).M + (P.sp h).q * (P.sp h).q) := by omega
  unfold supT
  omega

/-- **The operations of the supply stage**: the decoders and the gates of the entry flags
(`16 (M + q²)`), the Hadamards, copies, flags and scatters (`48 w'`), the routing network
(`24 w k 2^k`), the reads of the routing settings (`2 N_a M`) and the corrections. -/
lemma supO_le : supO P h Lr Lc Li ≤ 16 * ((P.sp h).M + (P.sp h).q * (P.sp h).q) +
    48 * P.wid (h + 1) + 24 * (P.wid h * ((P.sp h).rt.k * 2 ^ (P.sp h).rt.k)) +
    2 * (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb * (P.sp h).M) +
    Lf.corrLen Lr Lc Li (P.kr (h + 1)) := by
  have hM := two_pow_gI P h
  have hq := two_pow_kI P h
  have hN := nEv_mul_wid_le P h
  have hHw := Hn_mul_wid_le P h
  have e1 : Hn l h * (P.wid h + P.wid h) * (3 * ((P.sp h).q * (P.sp h).q) + 2 * (P.sp h).q) ≤
      6 * (nEv (P.sp h).q (Hn l h) * P.wid h) := by
    unfold nEv
    have : 3 * ((P.sp h).q * (P.sp h).q) + 2 * (P.sp h).q ≤
        3 * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) := by omega
    calc Hn l h * (P.wid h + P.wid h) * (3 * ((P.sp h).q * (P.sp h).q) + 2 * (P.sp h).q)
        ≤ Hn l h * (P.wid h + P.wid h) *
            (3 * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q))) :=
          Nat.mul_le_mul_left _ this
      _ = 6 * (Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h) := by
          ring
  have e2 : Hn l h * 3 * (P.wid h + P.wid h) = 6 * (Hn l h * P.wid h) := by ring
  have e3 : 2 * (2 * (nEv (P.sp h).q (Hn l h) * P.wid h) +
      2 * (P.wid h * (2 * nEv (P.sp h).q (Hn l h) + 6 * ((P.sp h).rt.k * 2 ^ (P.sp h).rt.k) +
        3 * (P.sp h).Rb))) =
      12 * (nEv (P.sp h).q (Hn l h) * P.wid h) +
        24 * (P.wid h * ((P.sp h).rt.k * 2 ^ (P.sp h).rt.k)) + 12 * P.wid (h + 1) := by
    rw [wid_succ_eq]; ring
  have e5 : 3 * ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) = 6 * P.wid (h + 1) := by
    rw [wid_succ_eq]; ring
  have h5 : 2 * ((2 ^ (P.gI h + 1) - 1) + (2 ^ (P.kI h + 1) - 1)) ≤
      4 * ((P.sp h).M + (P.sp h).q * (P.sp h).q) := by
    rw [pow_succ, pow_succ, hM, hq]; omega
  unfold supO
  omega

/-- **The local Toffoli gates of an invocation in terms of its widths.** -/
lemma locT_le : locT P h Lr Lc Li ≤ 2 * ((1 + 2 ^ Lr) * 2 ^ Lch P h Li) +
    2 * ((P.sp h).M + (P.sp h).q * (P.sp h).q) + 27 * P.wid (h + 1) +
    8 * (P.wid h * ((P.sp h).rt.k * 2 ^ (P.sp h).rt.k)) + 6 * (2 ^ Lc * P.wid (h + 1)) + 21 := by
  have h1 := prepT_le P h Lr Li
  have h2 := supT_le P h Lc
  have h3 := revT_le P h
  unfold locT
  omega

/-- **The local operations of an invocation in terms of its widths.** -/
lemma locO_le : locO P h Lr Lc Li ≤ 2 * ((2 + 2 ^ Lr) * 2 ^ Lch P h Li) +
    16 * ((P.sp h).M + (P.sp h).q * (P.sp h).q) + 57 * P.wid (h + 1) +
    24 * (P.wid h * ((P.sp h).rt.k * 2 ^ (P.sp h).rt.k)) +
    2 * (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb * (P.sp h).M) +
    Lf.corrLen Lr Lc Li (P.kr (h + 1)) + 46 := by
  have h1 := prepO_le P h Lr Li
  have h2 := supO_le P h Lr Lc Li
  have h3 := revT_le P h
  unfold locO
  omega

end Loc

end Level

end Graded
