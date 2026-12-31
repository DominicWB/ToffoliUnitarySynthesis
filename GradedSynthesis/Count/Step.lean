import GradedSynthesis.Count.Spec
import GradedSynthesis.Count.Affine

/-!
# The tower counts: one level of the tower

The invariant `LInv fT fW T w Z e B` of a tower level with `T` triples of the constant width `w`
(`Z = log₂` of its dimension, `e` its own logarithmic splitting ratio, `B` its indicator
exponent) and affine costs `fT` (non-Clifford gates) and `fW` (temporaries):

* `4^Z ≤ T w² ≤ C_A 4^Z exp(4K_γ/e)` (the area factor and the area bound of the tower counts:
  the area is `Θ(z²)` up to the convergent product of the loss factors);
* `fT.a + fT.c ≤ K T w` and `fW.a + fW.c ≤ K T w` (the resource recurrence: one invocation costs
  `O(T w)`, the bank work of the level, because the work ratio is at most `1/2` and all local
  terms are small against `w`);
* `fT.b + 3, fW.b + 3 ≤ 41 · 2^B` (the indicator volume).

**`coded_step`**: a coded graded node level (`h` colour bits, `j` intra bits, `e = h + j`) over a
child with the invariant has the invariant, with `Z = Z' + e`, `B = B' + h + 2e + 6`, provided
`e` is large (`BigE`), the schedule's gap conditions hold, and the polynomial local terms are
below `2^{Z'}/10^5`. **`leaf_inv`**: the large leaf has the invariant.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Count

open Node Call Prog LeafCall Tower

/-! ### Sizes -/

lemma length_csOf (h : ℕ) : (csOf h).length = 2 ^ h := by
  have := congrArg List.length (Sec2.colList_cval h)
  simp only [List.length_map, List.length_reverse, List.length_range] at this
  simp [csOf, this]

lemma card_PSG (h j : ℕ) : Fintype.card (PSG h j) = 2 * (h + j) + 2 := by
  simp [PSG, LQ, FW, Fintype.card_sum]; ring

lemma card_WN (h j : ℕ) (CW : Type) [Fintype CW] [DecidableEq CW] :
    Fintype.card (WN h j CW) = 3 + (h + j) + Fintype.card CW := by
  simp [WN, WQ, FW, Fintype.card_sum]; ring

lemma stepK_eq (h j : ℕ) (CW : Type) [Fintype CW] [DecidableEq CW] :
    stepK h j CW = 128 * 2 ^ h + 106 * h + 34 * j + 526 + 28 * Fintype.card CW := by
  unfold stepK tcLam
  rw [card_WN, pow_add, pow_add]
  push_cast; ring

lemma wstepK_eq (h j : ℕ) (CW : Type) [Fintype CW] [DecidableEq CW] :
    wstepK h j CW = 32 * 2 ^ h + 25 * h + 5 * j + 160 + 5 * Fintype.card CW := by
  unfold wstepK wcLam
  rw [card_WN, pow_add, pow_add]
  push_cast; ring

lemma length_allG (ι : Type) [Fintype ι] [DecidableEq ι] :
    (allG ι).length = 7 * Fintype.card ι + 2 * Fintype.card ι ^ 2 + Fintype.card ι ^ 3 := by
  simp [allG, List.length_flatMap, List.sum_replicate, Finset.length_toList]
  ring

lemma libK_le (h j : ℕ) (CD : Type) [Fintype CD] [DecidableEq CD] (nb : ℕ) :
    libK h j CD nb ≤ ((nb + 3 : ℕ) : ℝ) * (7 * (1 + (h + j) + Fintype.card CD : ℕ) +
      2 * (1 + (h + j) + Fintype.card CD : ℕ) ^ 2 + (1 + (h + j) + Fintype.card CD : ℕ) ^ 3) := by
  unfold libK
  have h1 : (libW (DQ h j CD)).length ≤ (allG (DQ h j CD)).length := List.length_filter_le _ _
  rw [length_allG] at h1
  have hc : Fintype.card (DQ h j CD) = 1 + (h + j) + Fintype.card CD := by
    simp [DQ, FW, Fintype.card_sum]; ring
  rw [hc] at h1
  have h2 : ((libW (DQ h j CD)).length : ℝ) ≤ ((7 * (1 + (h + j) + Fintype.card CD) +
      2 * (1 + (h + j) + Fintype.card CD) ^ 2 + (1 + (h + j) + Fintype.card CD) ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h2 ⊢
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### The invariant -/

/-- The cost constant of the invariant. -/
noncomputable def KC : ℝ := 100 + 100 * scC

lemma KC_pos : 0 < KC := by unfold KC; have := scC_pos; linarith

/-- The area constant of the invariant. -/
noncomputable def CA : ℝ := 2 ^ 16

/-- **The invariant of a tower level.** -/
structure LInv (fT fW : Aff) (T w Z e B : ℕ) : Prop where
  T_pos : 1 ≤ T
  w_pos : 1 ≤ w
  area_lo : (4 : ℝ) ^ Z ≤ T * (w : ℝ) ^ 2
  area_hi : (T : ℝ) * (w : ℝ) ^ 2 ≤ CA * 4 ^ Z * Real.exp (4 * Kγ / e)
  costT : fT.a + fT.c ≤ KC * T * w
  costW : fW.a + fW.c ≤ KC * T * w
  indT : fT.b + 3 ≤ 41 * 2 ^ B
  indW : fW.b + 3 ≤ 41 * 2 ^ B
  aT : 0 ≤ fT.a
  bT : 0 ≤ fT.b
  cT : 0 ≤ fT.c
  aW : 0 ≤ fW.a
  bW : 0 ≤ fW.b
  cW : 0 ≤ fW.c

/-! ### Numeric lemmas -/

/-- `x 2^a ≤ 2^b` from a logarithmic bound. -/
lemma mul_two_pow_le {x : ℝ} {a b : ℕ} (hx : 0 < x)
    (h : Real.log x + a * Real.log 2 ≤ b * Real.log 2) : x * 2 ^ a ≤ 2 ^ b := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hx.ne' (by positivity),
    Real.log_pow, Real.log_pow]
  exact h

/-- **The gap of a level**: `10¹² e¹⁶ · 2^{f'+1} ≤ 2^{h+2j}`, from `2e − h − f' ≥ e/20 − 82`. -/
lemma gap_le {h j f' : ℕ} (hBig : BigE (h + j)) (hff : 20 * (h + f') ≤ 39 * (h + j) + 1640) :
    10 ^ 12 * ((h + j : ℕ) : ℝ) ^ 16 * (2 * 2 ^ f') ≤ (2 : ℝ) ^ (h + 2 * j) := by
  obtain ⟨hE9, hlogE, -, -⟩ := hBig
  have hE9' : (10 : ℝ) ^ 9 ≤ ((h + j : ℕ) : ℝ) := by exact_mod_cast hE9
  have hE0 : (0 : ℝ) < ((h + j : ℕ) : ℝ) := by linarith
  have e1 : 10 ^ 12 * ((h + j : ℕ) : ℝ) ^ 16 * (2 * 2 ^ f') ≤
      ((h + j : ℕ) : ℝ) ^ 16 * 2 ^ (f' + 41) := by
    rw [pow_add]
    have : (10 : ℝ) ^ 12 * 2 ≤ 2 ^ 41 := by norm_num
    have hp : (0 : ℝ) ≤ ((h + j : ℕ) : ℝ) ^ 16 * 2 ^ f' := by positivity
    nlinarith
  refine e1.trans (mul_two_pow_le (by positivity) ?_)
  rw [Real.log_pow]
  have hffr : 20 * ((h : ℝ) + f') ≤ 39 * ((h + j : ℕ) : ℝ) + 1640 := by exact_mod_cast hff
  have hl2 := log_two_lo
  have hgap : ((h + j : ℕ) : ℝ) / 20 - 82 ≤ ((h + 2 * j : ℕ) : ℝ) - f' := by
    push_cast at hffr ⊢; linarith
  have hk : ((h + 2 * j : ℕ) : ℝ) - ((f' + 41 : ℕ) : ℝ) ≥ ((h + j : ℕ) : ℝ) / 20 - 123 := by
    push_cast at hgap ⊢; linarith
  have p : 0.69 * (((h + j : ℕ) : ℝ) / 20 - 123) ≤
      (((h + 2 * j : ℕ) : ℝ) - ((f' + 41 : ℕ) : ℝ)) * Real.log 2 := by
    have : (0 : ℝ) ≤ ((h + j : ℕ) : ℝ) / 20 - 123 := by linarith
    nlinarith
  have h12 : ((16 : ℕ) : ℝ) = 16 := by norm_num
  rw [h12]
  nlinarith

/-- `a ≤ b` for nonnegative reals from `a² ≤ b²`. -/
lemma le_of_sq_le_sq' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb two_ne_zero).1 h

/-! ### The coefficients of a coded level -/

section Coded

variable {C : LevelImpl} {Tc wc : ℕ} (hTw : TripleW C Tc wc) (S : SpecW Tc wc) (h j nb : ℕ)

lemma sum_tw (x y : ℝ) : (∑ _t : Fin Tc, (x * (wc : ℝ) + y)) = Tc * (x * wc + y) := by
  simp; ring

lemma nodeAffT_ac (f : Aff) :
    (nodeAffT C hTw.toTriple (S.toCoded hTw) h j nb f).a +
        (nodeAffT C hTw.toTriple (S.toCoded hTw) h j nb f).c =
      ((csOf h).length : ℝ) * (3 * (f.a + f.c) + 3 * (4 * ((S.R * S.qt : ℕ) : ℝ) + 4 +
        2 * (S.q * S.q + 2 * S.q) * (Tc * (2 * wc + 1)) + 8 * S.qt * S.ng +
        12 * (S.q * S.q + 2 * S.q) * (Tc * wc) + 2 * 2 ^ Fintype.card (PSG h j)) +
        stepK h j C.W + 12 * ((S.R * S.qt : ℕ) : ℝ)) + 16 + 10 * libK h j C.Dw nb := by
  unfold nodeAffT codedAffT
  have e1 : (∑ t : Fin Tc, (2 * (wc : ℝ) + 1)) = Tc * (2 * wc + 1) := by simp; ring
  have e2 : (∑ _t : Fin Tc, (wc : ℝ)) = Tc * wc := by simp
  simp only [TripleW.toTriple] at *
  rw [e1, e2]
  push_cast
  ring

lemma nodeAffT_b (f : Aff) :
    (nodeAffT C hTw.toTriple (S.toCoded hTw) h j nb f).b =
      3 * ((csOf h).length : ℝ) * ((4 * f.b + 8) * 2 ^ Fintype.card (PSG h j)) + 36 := rfl

lemma nodeAffW_ac (f : Aff) :
    (nodeAffW C hTw.toTriple (S.toCoded hTw) h j nb f).a +
        (nodeAffW C hTw.toTriple (S.toCoded hTw) h j nb f).c =
      ((csOf h).length : ℝ) * (3 * (f.a + f.c) + 3 * (1 + 12 * (Tc * wc) +
        (6 * S.R * S.qt + 2 * S.h * (S.qt + Nat.clog 2 S.R) + S.ng + nGrp S.M S.q +
          2 ^ Fintype.card (PSG h j) + Fintype.card (PSG h j) +
          (4 * (S.q * S.q + 2 * S.q) + 2) * (Tc * wc) + 6)) + wstepK h j C.W) + 3 + 7 +
        2 * libK h j C.Dw nb := by
  unfold nodeAffW codedAffW
  have e2 : (∑ _t : Fin Tc, (wc : ℝ)) = Tc * wc := by simp
  have e3 : (∑ e, (4 * C.width e : ℝ)) = 12 * (Tc * wc) := by
    rw [← Finset.mul_sum, hTw.sum_width]; push_cast; ring
  simp only [TripleW.toTriple] at *
  rw [e2, e3]
  push_cast
  ring

lemma nodeAffW_b (f : Aff) :
    (nodeAffW C hTw.toTriple (S.toCoded hTw) h j nb f).b =
      3 * ((csOf h).length : ℝ) * ((4 * f.b + 4) * 2 ^ Fintype.card (PSG h j)) + 9 := rfl

end Coded

/-! ### One coded level -/

lemma two_pow_PSG (h j : ℕ) : (2 : ℝ) ^ Fintype.card (PSG h j) = 4 * 4 ^ (h + j) := by
  rw [card_PSG, pow_add, pow_mul]; norm_num; ring

lemma four_pow_eq (h j : ℕ) : (2 : ℝ) ^ h * 2 ^ (h + 2 * j) = 4 ^ (h + j) := by
  rw [← pow_add, show h + (h + 2 * j) = 2 * (h + j) by ring, pow_mul]; norm_num

/-- `a ≤ b` from `a² ≤ c` and `c ≤ b²` (nonnegative `a`, `b`). -/
lemma le_of_sq_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ^ 2 ≤ c) (h2 : c ≤ b ^ 2) :
    a ≤ b := le_of_sq_le_sq' ha hb (h1.trans h2)

set_option maxHeartbeats 8000000 in
/-- **One coded graded node level** over a child with the invariant. -/
theorem coded_step {C : LevelImpl} {Tc wc : ℕ} (hTw : TripleW C Tc wc) {fT fW : Aff}
    {Z' e' B' h j f' nb : ℕ} (hI : LInv fT fW Tc wc Z' e' B')
    (hBig : BigE (h + j)) (hTc : Tc ≤ 2 * 2 ^ f')
    (hf : 5 * h ≤ 4 * (h + j)) (hff : 20 * (h + f') ≤ 39 * (h + j) + 1640)
    (hf' : 5 * f' ≤ 7 * (h + j) + 205) (he' : 4 * (h + j) ≤ 3 * e')
    (hZ : 5 * (h + j) ≤ 2 * Z')
    (hpoly : 10 ^ 5 * (((h + j : ℕ) : ℝ) + Fintype.card C.W + libK h j C.Dw nb + 10) ≤
      (2 : ℝ) ^ Z') :
    ∃ (S : SpecW Tc wc) (_ : S.M = Fintype.card (AltG h j)),
      LInv (nodeAffT C hTw.toTriple (S.toCoded hTw) h j nb fT)
        (nodeAffW C hTw.toTriple (S.toCoded hTw) h j nb fW)
        (csOf h).length (S.R * S.qt) (Z' + (h + j)) (h + j) (B' + h + 2 * (h + j) + 6) := by
  have hgap := gap_le hBig hff
  obtain ⟨S, hSM, hSq, hlo, hhi, hqtH, hH, hclog, hng, hM'⟩ :=
    exists_levelSpec hBig hI.T_pos hTc hI.w_pos hf hff hf'
  refine ⟨S, hSM, ?_⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ((h + j : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hEdef] at hgap hhi hqtH hH hng hM' hpoly
  have hE9 : (10 : ℝ) ^ 9 ≤ E := by rw [hEdef]; exact_mod_cast hBig.1
  have hE1 : (1 : ℝ) ≤ E := le_trans (by norm_num) hE9
  -- the child
  have hTc1 : (1 : ℝ) ≤ Tc := by exact_mod_cast hI.T_pos
  have hwc1 : (1 : ℝ) ≤ wc := by exact_mod_cast hI.w_pos
  have hTcr : (Tc : ℝ) ≤ 2 * 2 ^ f' := by exact_mod_cast hTc
  have hcA := hI.area_lo
  -- the parent width
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = ((S.R * S.qt : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hwdef] at hlo hhi
  have hw0 : 0 ≤ w := by rw [hwdef]; exact Nat.cast_nonneg _
  have hRqt : (S.R : ℝ) * S.qt = w := by rw [hwdef]; push_cast; ring
  have hqt1 : (1 : ℝ) ≤ S.qt := by exact_mod_cast S.hqt
  have hR0 : (0 : ℝ) ≤ S.R := Nat.cast_nonneg _
  have hRw : (S.R : ℝ) ≤ w := by rw [← hRqt]; nlinarith
  -- the size of `M`
  obtain ⟨Mr, hMr⟩ : ∃ Mr : ℝ, Mr = (2 : ℝ) ^ (h + 2 * j) := ⟨_, rfl⟩
  rw [← hMr] at hgap hlo hhi hM'
  have hMr1 : (1 : ℝ) ≤ Mr := by rw [hMr]; exact one_le_pow₀ (by norm_num)
  -- the master inequality `10⁶ e⁸ Tc wc ≤ w`
  have hmaster : 10 ^ 6 * E ^ 8 * (Tc * wc) ≤ w := by
    apply le_of_sq_le (by positivity) hw0 _ hlo
    have h1 : (10 ^ 6 * E ^ 8 * (Tc * wc)) ^ 2 = (10 ^ 12 * E ^ 16 * Tc) * (Tc * wc ^ 2) := by ring
    rw [h1]
    have h2 : 10 ^ 12 * E ^ 16 * (Tc : ℝ) ≤ Mr := by
      refine le_trans ?_ hgap
      exact mul_le_mul_of_nonneg_left hTcr (by positivity)
    have h3 : (0 : ℝ) ≤ Tc * wc ^ 2 := by positivity
    calc (10 ^ 12 * E ^ 16 * Tc) * (Tc * wc ^ 2) ≤ Mr * (Tc * wc ^ 2) :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = Mr * Tc * wc ^ 2 := by ring
  have hTw0 : (0 : ℝ) ≤ Tc * wc := by positivity
  have hE8 : 1 ≤ E ^ 8 := one_le_pow₀ hE1
  have hsmall : ∀ k : ℕ, k ≤ 8 → E ^ k * (Tc * wc) ≤ w / 10 ^ 6 := by
    intro k hk
    have h1 : E ^ k ≤ E ^ 8 := pow_le_pow_right₀ hE1 hk
    rw [le_div_iff₀ (by norm_num)]
    calc E ^ k * (Tc * wc) * 10 ^ 6 ≤ E ^ 8 * (Tc * wc) * 10 ^ 6 := by gcongr
      _ = 10 ^ 6 * E ^ 8 * (Tc * wc) := by ring
      _ ≤ w := hmaster
  -- `w` is large: `2^{h+2j} 4^{Z'} ≤ w²`
  have hbig : Mr * 4 ^ Z' ≤ w ^ 2 := by
    calc Mr * 4 ^ Z' ≤ Mr * (Tc * wc ^ 2) := by gcongr
      _ = Mr * Tc * wc ^ 2 := by ring
      _ ≤ w ^ 2 := hlo
  have hwZ : (2 : ℝ) ^ Z' ≤ w := by
    apply le_of_sq_le (by positivity) hw0 _ hbig
    rw [← pow_mul, show Z' * 2 = 2 * Z' by ring, pow_mul]; norm_num
    nlinarith [show (0 : ℝ) < 4 ^ Z' by positivity]
  have hpw : 10 ^ 5 * (E + Fintype.card C.W + libK h j C.Dw nb + 10) ≤ w := hpoly.trans hwZ
  have hW0 : (0 : ℝ) ≤ Fintype.card C.W := Nat.cast_nonneg _
  have hlib0 := libK_nonneg h j C.Dw nb
  -- exponential sizes against `w`
  have hexpo : ∀ a : ℕ, a ≤ h + 2 * j + 2 * Z' → (2 : ℝ) ^ a ≤ Mr * 4 ^ Z' := by
    intro a ha
    rw [hMr, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) ha
  have hlab : 2400 * (4 : ℝ) ^ (h + j) ≤ w := by
    apply le_of_sq_le (by positivity) hw0 _ hbig
    have : (2400 * (4 : ℝ) ^ (h + j)) ^ 2 ≤ 2 ^ (4 * (h + j) + 23) := by
      rw [mul_pow, ← pow_mul, pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
        show 2 * ((h + j) * 2) = 4 * (h + j) by ring]
      have : (2400 : ℝ) ^ 2 ≤ 2 ^ 23 := by norm_num
      nlinarith [show (0 : ℝ) < 2 ^ (4 * (h + j)) by positivity]
    refine this.trans (hexpo _ ?_)
    have : 23 ≤ h + j := le_trans (by norm_num) hBig.1
    omega
  have hcol : 25600 * (2 : ℝ) ^ h ≤ w := by
    apply le_of_sq_le (by positivity) hw0 _ hbig
    have : (25600 * (2 : ℝ) ^ h) ^ 2 ≤ 2 ^ (2 * h + 30) := by
      rw [mul_pow, ← pow_mul, pow_add, show h * 2 = 2 * h by ring]
      have : (25600 : ℝ) ^ 2 ≤ 2 ^ 30 := by norm_num
      nlinarith [show (0 : ℝ) < 2 ^ (2 * h) by positivity]
    refine this.trans (hexpo _ ?_)
    have : 30 ≤ h + j := le_trans (by norm_num) hBig.1
    omega
  have hgrp : 200 * ((nGrp S.M S.q : ℕ) : ℝ) ≤ w := by
    have h1 : ((nGrp S.M S.q : ℕ) : ℝ) ≤ 2 * Mr := by
      have : (1 : ℝ) ≤ E ^ 2 := one_le_pow₀ hE1
      have h0 : (0 : ℝ) ≤ ((nGrp S.M S.q : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    apply le_of_sq_le (by positivity) hw0 _ hbig
    have h2 : (400 * Mr) ^ 2 ≤ Mr * 4 ^ Z' := by
      have h3 : 160000 * Mr ≤ 4 ^ Z' := by
        have hb := hBig.1
        have : (2 : ℝ) ^ (h + 2 * j + 18) ≤ 4 ^ Z' := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_add, ← hMr] at this
        nlinarith
      nlinarith
    calc (200 * ((nGrp S.M S.q : ℕ) : ℝ)) ^ 2 ≤ (400 * Mr) ^ 2 := by
          have h0 : (0 : ℝ) ≤ ((nGrp S.M S.q : ℕ) : ℝ) := Nat.cast_nonneg _
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ Mr * 4 ^ Z' := h2
  -- the spec in the cost formulas
  have hq : (S.q : ℝ) = E := by rw [hSq, hEdef]
  have hq2 : (S.q : ℝ) * S.q + 2 * S.q ≤ 3 * E ^ 2 := by rw [hq]; nlinarith
  have hq2' : (0 : ℝ) ≤ (S.q : ℝ) * S.q + 2 * S.q := by positivity
  have hngw : 8 * (S.qt : ℝ) * S.ng ≤ 8 * scC * w + 1296 * scC * (w / 10 ^ 6) := by
    have hC := scC_pos
    have h1 : (S.qt : ℝ) * S.ng ≤ scC * (S.qt * S.R) + 27 * scC * (E ^ 3 * (S.qt * S.h)) := by
      have := mul_le_mul_of_nonneg_left hng (show (0 : ℝ) ≤ S.qt by positivity)
      nlinarith
    have h2 : (S.qt : ℝ) * S.h ≤ 6 * E ^ 3 * Tc * wc := by
      have := hqtH; push_cast at this; linarith
    have h3 : E ^ 3 * ((S.qt : ℝ) * S.h) ≤ 6 * (E ^ 6 * (Tc * wc)) := by
      have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ E ^ 3 by positivity)
      nlinarith
    have h4 := hsmall 6 (by norm_num)
    have h5 : (S.qt : ℝ) * S.R = w := by rw [← hRqt]; ring
    rw [h5] at h1
    nlinarith
  have hstep : stepK h j C.W ≤ w / 100 := by
    rw [stepK_eq]
    have h1 : (h : ℝ) + j = E := by rw [hEdef]; push_cast; ring
    have h2 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  have hwstep : wstepK h j C.W ≤ w / 100 := by
    rw [wstepK_eq]
    have h1 : (h : ℝ) + j = E := by rw [hEdef]; push_cast; ring
    have h2 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  have hPSG := two_pow_PSG h j
  have hP : (Fintype.card (PSG h j) : ℝ) = 2 * E + 2 := by
    rw [card_PSG, hEdef]; push_cast; ring
  -- the colours
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = ((csOf h).length : ℝ) := ⟨_, rfl⟩
  have hs : s = (2 : ℝ) ^ h := by rw [hsdef, length_csOf]; push_cast; ring
  have hs1 : (1 : ℝ) ≤ s := by rw [hs]; exact one_le_pow₀ (by norm_num)
  have hsM : s * Mr = 4 ^ (h + j) := by rw [hs, hMr]; exact four_pow_eq h j
  have hKC := KC_pos
  have hC := scC_pos
  constructor
  · -- `T_pos`
    rw [length_csOf]; exact Nat.one_le_two_pow
  · -- `w_pos`
    have h1 : (1 : ℝ) ≤ w := by
      have : (1 : ℝ) ≤ 2 ^ Z' := one_le_pow₀ (by norm_num)
      linarith
    rw [hwdef] at h1; exact_mod_cast h1
  · -- `area_lo`
    rw [← hsdef, ← hwdef, pow_add]
    calc (4 : ℝ) ^ Z' * 4 ^ (h + j) ≤ (Tc * wc ^ 2) * (s * Mr) := by
          rw [hsM]; gcongr
      _ = s * (Mr * Tc * wc ^ 2) := by ring
      _ ≤ s * w ^ 2 := by gcongr
  · -- `area_hi`
    rw [← hsdef, ← hwdef]
    have h1 := hI.area_hi
    have hexp : Real.exp (Kγ / E) * Real.exp (4 * Kγ / e') ≤ Real.exp (4 * Kγ / E) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have he'0 : (0 : ℝ) < e' := by
        have : (1 : ℝ) ≤ (e' : ℝ) := by
          have : 1 ≤ e' := by have := hBig.1; omega
          exact_mod_cast this
        linarith
      have h4 : 4 * E ≤ 3 * (e' : ℝ) := by
        rw [hEdef]; exact_mod_cast he'
      have hK := Kγ_pos
      have h5 : 4 * Kγ / e' ≤ 3 * Kγ / E := by
        rw [div_le_div_iff₀ he'0 (by linarith)]; nlinarith
      have h6 : 4 * Kγ / E = Kγ / E + 3 * Kγ / E := by ring
      linarith
    have hx0 : (0 : ℝ) ≤ Real.exp (Kγ / E) := (Real.exp_pos _).le
    have hCA : (0 : ℝ) ≤ CA := by unfold CA; positivity
    calc s * w ^ 2 ≤ s * (Real.exp (Kγ / E) * (Mr * Tc * wc ^ 2)) := by gcongr
      _ = Real.exp (Kγ / E) * (s * Mr) * (Tc * wc ^ 2) := by ring
      _ ≤ Real.exp (Kγ / E) * (s * Mr) * (CA * 4 ^ Z' * Real.exp (4 * Kγ / e')) := by
          gcongr
      _ = CA * (4 ^ Z' * 4 ^ (h + j)) * (Real.exp (Kγ / E) * Real.exp (4 * Kγ / e')) := by
          rw [hsM]; ring
      _ ≤ CA * (4 ^ Z' * 4 ^ (h + j)) * Real.exp (4 * Kγ / E) := by gcongr
      _ = CA * 4 ^ (Z' + (h + j)) * Real.exp (4 * Kγ / ((h + j : ℕ) : ℝ)) := by
          rw [← pow_add, hEdef]
  · -- `costT`
    rw [nodeAffT_ac, ← hsdef, ← hwdef]
    have h1 := hI.costT
    have hY : 3 * (fT.a + fT.c) + 3 * (4 * w + 4 + 2 * (S.q * S.q + 2 * S.q) *
        (Tc * (2 * wc + 1)) + 8 * S.qt * S.ng + 12 * (S.q * S.q + 2 * S.q) * (Tc * wc) +
        2 * 2 ^ Fintype.card (PSG h j)) + stepK h j C.W + 12 * w ≤ (KC - 1) * w := by
      have a1 : fT.a + fT.c ≤ KC * (w / 10 ^ 6) := by
        have := hsmall 0 (by norm_num); rw [pow_zero, one_mul] at this
        calc fT.a + fT.c ≤ KC * Tc * wc := h1
          _ = KC * (Tc * wc) := by ring
          _ ≤ KC * (w / 10 ^ 6) := by gcongr
      have a2 : (S.q * S.q + 2 * S.q : ℝ) * (Tc * (2 * wc + 1)) ≤ 9 * (w / 10 ^ 6) := by
        have h2 := hsmall 2 (by norm_num)
        have h3 : (Tc : ℝ) * (2 * wc + 1) ≤ 3 * (Tc * wc) := by nlinarith
        calc (S.q * S.q + 2 * S.q : ℝ) * (Tc * (2 * wc + 1)) ≤ 3 * E ^ 2 * (3 * (Tc * wc)) := by
              gcongr
          _ = 9 * (E ^ 2 * (Tc * wc)) := by ring
          _ ≤ 9 * (w / 10 ^ 6) := by gcongr
      have a3 : (S.q * S.q + 2 * S.q : ℝ) * (Tc * wc) ≤ 3 * (w / 10 ^ 6) := by
        have h2 := hsmall 2 (by norm_num)
        calc (S.q * S.q + 2 * S.q : ℝ) * (Tc * wc) ≤ 3 * E ^ 2 * (Tc * wc) := by gcongr
          _ = 3 * (E ^ 2 * (Tc * wc)) := by ring
          _ ≤ 3 * (w / 10 ^ 6) := by gcongr
      have a4 : 2 * (2 : ℝ) ^ Fintype.card (PSG h j) ≤ w / 300 := by rw [hPSG]; linarith
      have a5 : (4 : ℝ) ≤ w / 1000 := by linarith
      unfold KC at a1 ⊢
      nlinarith
    have h16 : 16 + 10 * libK h j C.Dw nb ≤ w := by linarith
    calc s * (3 * (fT.a + fT.c) + 3 * (4 * w + 4 + 2 * (S.q * S.q + 2 * S.q) *
          (Tc * (2 * wc + 1)) + 8 * S.qt * S.ng + 12 * (S.q * S.q + 2 * S.q) * (Tc * wc) +
          2 * 2 ^ Fintype.card (PSG h j)) + stepK h j C.W + 12 * w) + 16 +
          10 * libK h j C.Dw nb
        ≤ s * ((KC - 1) * w) + w := by
          have := mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ s by linarith)
          linarith
      _ ≤ KC * s * w := by nlinarith
  · -- `costW`
    rw [nodeAffW_ac, ← hsdef]
    have h1 := hI.costW
    have hY : 3 * (fW.a + fW.c) + 3 * (1 + 12 * (Tc * wc) +
        (6 * S.R * S.qt + 2 * S.h * (S.qt + Nat.clog 2 S.R) + S.ng + nGrp S.M S.q +
          2 ^ Fintype.card (PSG h j) + Fintype.card (PSG h j) +
          (4 * (S.q * S.q + 2 * S.q) + 2) * (Tc * wc) + 6)) + wstepK h j C.W ≤
        (KC - 1) * w := by
      have a1 : fW.a + fW.c ≤ KC * (w / 10 ^ 6) := by
        have := hsmall 0 (by norm_num); rw [pow_zero, one_mul] at this
        calc fW.a + fW.c ≤ KC * Tc * wc := h1
          _ = KC * (Tc * wc) := by ring
          _ ≤ KC * (w / 10 ^ 6) := by gcongr
      have a2 : (12 : ℝ) * (Tc * wc) ≤ 12 * (w / 10 ^ 6) := by
        have := hsmall 0 (by norm_num); rw [pow_zero, one_mul] at this; linarith
      have a3 : 6 * (S.R : ℝ) * S.qt = 6 * w := by rw [mul_assoc, hRqt]
      have a4 : 2 * (S.h : ℝ) * (S.qt + Nat.clog 2 S.R) ≤ 30 * (w / 10 ^ 6) := by
        have h2 : (S.qt : ℝ) * S.h ≤ 6 * E ^ 3 * Tc * wc := by
          have := hqtH; push_cast at this; linarith
        have h3 : (Nat.clog 2 S.R : ℝ) ≤ 3 * E := by
          rw [hEdef]; exact_mod_cast hclog
        have h4 : (S.h : ℝ) * Nat.clog 2 S.R ≤ 9 * (E ^ 5 * (Tc * wc)) := by
          have h5 : (S.h : ℝ) * Nat.clog 2 S.R ≤ 3 * E ^ 4 * Tc * (3 * E) := by
            gcongr
          calc (S.h : ℝ) * Nat.clog 2 S.R ≤ 3 * E ^ 4 * Tc * (3 * E) := h5
            _ = 9 * (E ^ 5 * Tc) * 1 := by ring
            _ ≤ 9 * (E ^ 5 * Tc) * wc := by gcongr
            _ = 9 * (E ^ 5 * (Tc * wc)) := by ring
        have h6 := hsmall 3 (by norm_num)
        have h7 := hsmall 5 (by norm_num)
        nlinarith
      have a5 : (S.ng : ℝ) ≤ scC * w + 81 * scC * (w / 10 ^ 6) := by
        have h2 : (S.h : ℝ) * (3 * E) ^ 3 ≤ 81 * (E ^ 7 * (Tc * wc)) := by
          have h3 : (S.h : ℝ) * (3 * E) ^ 3 ≤ 3 * E ^ 4 * Tc * (3 * E) ^ 3 := by gcongr
          calc (S.h : ℝ) * (3 * E) ^ 3 ≤ 3 * E ^ 4 * Tc * (3 * E) ^ 3 := h3
            _ = 81 * (E ^ 7 * Tc) * 1 := by ring
            _ ≤ 81 * (E ^ 7 * Tc) * wc := by gcongr
            _ = 81 * (E ^ 7 * (Tc * wc)) := by ring
        have h4 := hsmall 7 (by norm_num)
        nlinarith
      have a6 : (2 : ℝ) ^ Fintype.card (PSG h j) ≤ w / 600 := by rw [hPSG]; linarith
      have a7 : (Fintype.card (PSG h j) : ℝ) ≤ w / 1000 := by rw [hP]; linarith
      have a8 : (4 * (S.q * S.q + 2 * S.q) + 2 : ℝ) * (Tc * wc) ≤ 14 * (w / 10 ^ 6) := by
        have h2 := hsmall 2 (by norm_num)
        have h3 := hsmall 0 (by norm_num); rw [pow_zero, one_mul] at h3
        nlinarith
      have a9 : (1 : ℝ) + 6 ≤ w / 1000 := by linarith
      have a10 : ((nGrp S.M S.q : ℕ) : ℝ) ≤ w / 200 := by linarith
      unfold KC at a1 ⊢
      nlinarith
    have h16 : 3 + 7 + 2 * libK h j C.Dw nb ≤ (S.R * S.qt : ℕ) := by rw [← hwdef]; linarith
    rw [← hwdef] at h16 ⊢
    calc s * (3 * (fW.a + fW.c) + 3 * (1 + 12 * (Tc * wc) +
          (6 * S.R * S.qt + 2 * S.h * (S.qt + Nat.clog 2 S.R) + S.ng + nGrp S.M S.q +
            2 ^ Fintype.card (PSG h j) + Fintype.card (PSG h j) +
            (4 * (S.q * S.q + 2 * S.q) + 2) * (Tc * wc) + 6)) + wstepK h j C.W) + 3 + 7 +
          2 * libK h j C.Dw nb
        ≤ s * ((KC - 1) * w) + w := by
          have := mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ s by linarith)
          linarith
      _ ≤ KC * s * w := by nlinarith
  · -- `indT`
    rw [nodeAffT_b, ← hsdef]
    have h1 := hI.indT
    have h2 : (0 : ℝ) ≤ fT.b := hI.bT
    have h3 : 41 * (2 : ℝ) ^ (B' + h + 2 * (h + j) + 6) =
        16 * s * 2 ^ Fintype.card (PSG h j) * (41 * 2 ^ B') := by
      rw [hPSG, hs, pow_add, pow_add, pow_add, pow_mul]; norm_num; ring
    rw [h3]
    have h5 : (4 : ℝ) ≤ s * 2 ^ Fintype.card (PSG h j) := by
      rw [hPSG]
      have : (1 : ℝ) ≤ 4 ^ (h + j) := one_le_pow₀ (by norm_num)
      nlinarith
    have e1 : 3 * s * ((4 * fT.b + 8) * 2 ^ Fintype.card (PSG h j)) + 36 + 3 =
        12 * (s * 2 ^ Fintype.card (PSG h j)) * fT.b +
          24 * (s * 2 ^ Fintype.card (PSG h j)) + 39 := by ring
    have e2 : 16 * s * 2 ^ Fintype.card (PSG h j) * (41 * 2 ^ B') =
        16 * ((s * 2 ^ Fintype.card (PSG h j)) * (41 * 2 ^ B')) := by ring
    rw [e1, e2]
    obtain ⟨X, hX⟩ : ∃ X, X = s * 2 ^ Fintype.card (PSG h j) := ⟨_, rfl⟩
    rw [← hX] at h5 ⊢
    have hm := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ X by linarith)
    have hY : (0 : ℝ) ≤ X * (41 * 2 ^ B') := by positivity
    nlinarith
  · -- `indW`
    rw [nodeAffW_b, ← hsdef]
    have h1 := hI.indW
    have h2 : (0 : ℝ) ≤ fW.b := hI.bW
    have h3 : 41 * (2 : ℝ) ^ (B' + h + 2 * (h + j) + 6) =
        16 * s * 2 ^ Fintype.card (PSG h j) * (41 * 2 ^ B') := by
      rw [hPSG, hs, pow_add, pow_add, pow_add, pow_mul]; norm_num; ring
    rw [h3]
    have h5 : (4 : ℝ) ≤ s * 2 ^ Fintype.card (PSG h j) := by
      rw [hPSG]
      have : (1 : ℝ) ≤ 4 ^ (h + j) := one_le_pow₀ (by norm_num)
      nlinarith
    have e1 : 3 * s * ((4 * fW.b + 4) * 2 ^ Fintype.card (PSG h j)) + 9 + 3 =
        12 * (s * 2 ^ Fintype.card (PSG h j)) * fW.b +
          12 * (s * 2 ^ Fintype.card (PSG h j)) + 12 := by ring
    have e2 : 16 * s * 2 ^ Fintype.card (PSG h j) * (41 * 2 ^ B') =
        16 * ((s * 2 ^ Fintype.card (PSG h j)) * (41 * 2 ^ B')) := by ring
    rw [e1, e2]
    obtain ⟨X, hX⟩ : ∃ X, X = s * 2 ^ Fintype.card (PSG h j) := ⟨_, rfl⟩
    rw [← hX] at h5 ⊢
    have hm := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ X by linarith)
    have hY : (0 : ℝ) ≤ X * (41 * 2 ^ B') := by positivity
    nlinarith
  · -- `aT`
    show 0 ≤ 3 * ((csOf h).length : ℝ) * (codedAffT C hTw.toTriple (S.toCoded hTw) fT
      (Fintype.card (PSG h j))).a + 16 + 4 * libK h j C.Dw nb
    unfold codedAffT
    have := hI.aT
    simp only [TripleW.toTriple]
    positivity
  · -- `bT`
    rw [nodeAffT_b]
    have := hI.bT
    positivity
  · -- `cT`
    show 0 ≤ 3 * ((csOf h).length : ℝ) * (codedAffT C hTw.toTriple (S.toCoded hTw) fT
      (Fintype.card (PSG h j))).c + ((csOf h).length : ℝ) * stepK h j C.W +
      12 * ((csOf h).length : ℝ) * ((S.R * S.qt : ℕ) : ℝ) + 6 * libK h j C.Dw nb
    unfold codedAffT
    have := hI.cT
    have hst : 0 ≤ stepK h j C.W := by rw [stepK_eq]; positivity
    simp only [TripleW.toTriple]
    positivity
  · -- `aW`
    show 0 ≤ 3 * ((csOf h).length : ℝ) * (codedAffW C hTw.toTriple (S.toCoded hTw) fW
      (Fintype.card (PSG h j))).a + 3
    unfold codedAffW
    have := hI.aW
    positivity
  · -- `bW`
    rw [nodeAffW_b]
    have := hI.bW
    positivity
  · -- `cW`
    show 0 ≤ 3 * ((csOf h).length : ℝ) * (codedAffW C hTw.toTriple (S.toCoded hTw) fW
      (Fintype.card (PSG h j))).c + ((csOf h).length : ℝ) * wstepK h j C.W +
      (7 + 2 * libK h j C.Dw nb)
    unfold codedAffW
    have := hI.cW
    have hst : 0 ≤ wstepK h j C.W := by rw [wstepK_eq]; positivity
    simp only [TripleW.toTriple]
    positivity

/-! ### The large leaf -/

/-- **In the tower's regime the leaf width is `2^ah`**: if `K ≤ 2^κ` (`κ = 2 bexp + 12`) and
`2 al + κ ≤ ah + al`, then `2^al K ≤ 2^ah`, so `max (2^ah) (2^al K) = 2^ah`. -/
lemma leaf_width_eq {bexp K ah al : ℕ} (hKle : K ≤ 2 ^ (2 * bexp + 12))
    (hal : al + (2 * bexp + 12) ≤ ah) : wd ah al K = 2 ^ ah := by
  have hlo : 2 ^ al * K ≤ 2 ^ ah := by
    calc 2 ^ al * K ≤ 2 ^ al * 2 ^ (2 * bexp + 12) := Nat.mul_le_mul_left _ hKle
      _ = 2 ^ (al + (2 * bexp + 12)) := (pow_add 2 al _).symm
      _ ≤ 2 ^ ah := Nat.pow_le_pow_right (by norm_num) hal
  exact max_eq_left hlo

set_option maxHeartbeats 4000000 in
/-- **The large leaf has the invariant**: its `2|cs|` triples have the width `max (2^ah) (2^al K)`
of the split lookup table (`w = max(M/μ, μK)` as in Eq. (186) of the paper), with `2^al K ≤ 2^ah`
(so the width is `2^ah`, `leaf_width_eq`) and `ah ≈ (log₂ M + κ)/2`, `K ≤ 2^κ`, `κ = 2 bexp + 12`.
-/
theorem leaf_inv {bexp m K h j nb ah al : ℕ} (hK1 : 1 ≤ K) (hKle : K ≤ 2 ^ (2 * bexp + 12))
    (hah : ah + al = h + 2 * j) (hal : 2 * al + (2 * bexp + 12) ≤ h + 2 * j)
    (hal2 : h + 2 * j ≤ 2 * al + (2 * bexp + 12) + 1) (hcol : h + 4 ≤ 2 * j + 2 * bexp)
    (hpoly : 10 ^ 5 * (((h + j : ℕ) : ℝ) + (Micro.ipL bexp m K).length +
        Fintype.card (Micro.ScrM bexp m K) + K + Fintype.card (Prog.LW m) +
        libK h j (Fin bexp) nb + 10) ≤ (2 : ℝ) ^ ah) (he : 1 ≤ h + j) :
    LInv (leafAffT bexp m K h j (csOf h) nb ah al) (leafAffW bexp m K h j (csOf h) nb ah al)
      ((csOf h).length * Fintype.card (Fin 2)) (wd ah al K) (bexp + (h + j)) (h + j) 0 := by
  -- the width
  have hlo : 2 ^ al * K ≤ 2 ^ ah := by
    calc 2 ^ al * K ≤ 2 ^ al * 2 ^ (2 * bexp + 12) := Nat.mul_le_mul_left _ hKle
      _ = 2 ^ (al + (2 * bexp + 12)) := (pow_add 2 al _).symm
      _ ≤ 2 ^ ah := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw1 : 2 ^ ah ≤ wd ah al K := le_max_left _ _
  have hw2 : wd ah al K ≤ 2 * 2 ^ ah := max_le (by omega) (by omega)
  have hal1 : 2 ^ al ≤ 2 ^ al * K := Nat.le_mul_of_pos_right _ hK1
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = (wd ah al K : ℝ) := ⟨_, rfl⟩
  have hw1r : (2 : ℝ) ^ ah ≤ w := by rw [hwdef]; exact_mod_cast hw1
  have hw2r : w ≤ 2 * 2 ^ ah := by rw [hwdef]; exact_mod_cast hw2
  have hw0 : (0 : ℝ) ≤ w := le_trans (by positivity) hw1r
  have hpw : 10 ^ 5 * (((h + j : ℕ) : ℝ) + (Micro.ipL bexp m K).length +
      Fintype.card (Micro.ScrM bexp m K) + K + Fintype.card (Prog.LW m) +
      libK h j (Fin bexp) nb + 10) ≤ w := hpoly.trans hw1r
  have hcolw : 256 * (2 : ℝ) ^ h ≤ w := by
    refine le_trans ?_ hw1r
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  -- the colours
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = ((csOf h).length : ℝ) := ⟨_, rfl⟩
  have hs : s = (2 : ℝ) ^ h := by rw [hsdef, length_csOf]; push_cast; ring
  have hs1 : (1 : ℝ) ≤ s := by rw [hs]; exact one_le_pow₀ (by norm_num)
  have hT : (((csOf h).length * Fintype.card (Fin 2) : ℕ) : ℝ) = 2 * s := by
    rw [hsdef, Fintype.card_fin]; push_cast; ring
  have hKC := KC_pos
  have hC := scC_pos
  have hlib0 := libK_nonneg h j (Fin bexp) nb
  have hhj : ((h + j : ℕ) : ℝ) = (h : ℝ) + j := by push_cast; ring
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hipL0 : (0 : ℝ) ≤ (Micro.ipL bexp m K).length := Nat.cast_nonneg _
  have hScr0 : (0 : ℝ) ≤ Fintype.card (Micro.ScrM bexp m K) := Nat.cast_nonneg _
  have hLW0 : (0 : ℝ) ≤ Fintype.card (Prog.LW m) := Nat.cast_nonneg _
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  -- leaf base terms
  have hbase : leafBase bexp m K ah al ≤ 6 * w + 6 * (Micro.ipL bexp m K).length := by
    unfold leafBase
    have h1 : ((2 : ℝ) ^ al) ≤ 2 ^ al * K := by exact_mod_cast hal1
    have h2 : ((2 : ℝ) ^ al) * K ≤ 2 ^ ah := by exact_mod_cast hlo
    linarith
  have hwcl : (wCL bexp m K ah al : ℝ) ≤ 5 * w + K + Fintype.card (Micro.ScrM bexp m K) + 6 := by
    unfold wCL
    have h1 : ((2 : ℝ) ^ al) ≤ 2 ^ al * K := by exact_mod_cast hal1
    have h2 : ((2 : ℝ) ^ al) * K ≤ 2 ^ ah := by exact_mod_cast hlo
    push_cast
    linarith
  constructor
  · -- `T_pos`
    rw [length_csOf, Fintype.card_fin]; have := Nat.one_le_two_pow (n := h); omega
  · -- `w_pos`
    exact le_trans Nat.one_le_two_pow hw1
  · -- `area_lo`
    rw [hT, ← hwdef]
    have h1 : (4 : ℝ) ^ (bexp + (h + j)) ≤ 2 * s * (2 ^ ah) ^ 2 := by
      rw [hs, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
        show (2 : ℝ) * 2 ^ h * 2 ^ (ah * 2) = 2 ^ (1 + h + ah * 2) by
          rw [pow_add, pow_add, pow_one]]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) * s * (2 ^ ah) ^ 2 ≤ 2 * s * w ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hw1r 2
      gcongr
    linarith
  · -- `area_hi`
    rw [hT, ← hwdef]
    have h1 : 2 * s * w ^ 2 ≤ 2 * s * (2 * 2 ^ ah) ^ 2 := by
      have := pow_le_pow_left₀ hw0 hw2r 2
      gcongr
    have h2 : (2 : ℝ) * s * (2 * 2 ^ ah) ^ 2 ≤ CA * 4 ^ (bexp + (h + j)) := by
      have e1 : (2 : ℝ) * s * (2 * 2 ^ ah) ^ 2 = 2 ^ (3 + h + 2 * ah) := by
        rw [hs]; ring
      have e2 : CA * (4 : ℝ) ^ (bexp + (h + j)) = 2 ^ (16 + 2 * (bexp + (h + j))) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; unfold CA; ring
      rw [e1, e2]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (1 : ℝ) ≤ Real.exp (4 * Kγ / ((h + j : ℕ) : ℝ)) := by
      apply Real.one_le_exp
      have := Kγ_pos
      positivity
    have h4 : (0 : ℝ) ≤ CA * 4 ^ (bexp + (h + j)) := by unfold CA; positivity
    nlinarith
  · -- `costT`
    rw [hT, ← hwdef]
    unfold leafAffT
    simp only []
    rw [← hsdef, ← hwdef]
    have hst : stepK h j (Prog.LW m) ≤ w / 2 + w / 100 := by
      rw [stepK_eq]
      have : (106 * h + 34 * j + 526 + 28 * Fintype.card (Prog.LW m) : ℝ) ≤ w / 100 := by
        nlinarith
      linarith
    have h1 : 3 * s * leafBase bexp m K ah al ≤ 3 * s * (6 * w + 6 * (Micro.ipL bexp m K).length) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    have h2 : s * stepK h j (Prog.LW m) ≤ s * (w / 2 + w / 100) :=
      mul_le_mul_of_nonneg_left hst (by positivity)
    have h3 : 18 * (Micro.ipL bexp m K).length ≤ w / 100 := by nlinarith
    have h4 : 36 + 10 * libK h j (Fin bexp) nb + 18 ≤ w / 100 := by nlinarith
    have h5 : s * (18 * (Micro.ipL bexp m K).length) ≤ s * (w / 100) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : (36 + 10 * libK h j (Fin bexp) nb + 18) ≤ s * (w / 100) := by
      have : w / 100 ≤ s * (w / 100) := le_mul_of_one_le_left (by positivity) hs1
      linarith
    have hsw : 0 ≤ s * w := by positivity
    unfold KC
    nlinarith
  · -- `costW`
    rw [hT, ← hwdef]
    unfold leafAffW
    simp only []
    rw [← hsdef]
    have hst : wstepK h j (Prog.LW m) ≤ w / 4 + w / 100 := by
      rw [wstepK_eq]
      have : (25 * h + 5 * j + 160 + 5 * Fintype.card (Prog.LW m) : ℝ) ≤ w / 100 := by
        nlinarith
      linarith
    have h1 : 3 * s * (wCL bexp m K ah al : ℝ) ≤
        3 * s * (5 * w + K + Fintype.card (Micro.ScrM bexp m K) + 6) :=
      mul_le_mul_of_nonneg_left hwcl (by positivity)
    have h2 : s * wstepK h j (Prog.LW m) ≤ s * (w / 4 + w / 100) :=
      mul_le_mul_of_nonneg_left hst (by positivity)
    have h3 : 3 * ((K : ℝ) + Fintype.card (Micro.ScrM bexp m K) + 6) ≤ w / 100 := by nlinarith
    have h5 : s * (3 * ((K : ℝ) + Fintype.card (Micro.ScrM bexp m K) + 6)) ≤ s * (w / 100) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h4 : 4 + (7 + 2 * libK h j (Fin bexp) nb) ≤ s * (w / 100) := by
      have : w / 100 ≤ s * (w / 100) := le_mul_of_one_le_left (by positivity) hs1
      nlinarith
    have hsw : 0 ≤ s * w := by positivity
    unfold KC
    nlinarith
  · -- `indT`
    show (38 : ℝ) + 3 ≤ 41 * 2 ^ 0
    norm_num
  · -- `indW`
    show (10 : ℝ) + 3 ≤ 41 * 2 ^ 0
    norm_num
  · -- `aT`
    show 0 ≤ 36 * ((csOf h).length : ℝ) * (2 * (wd ah al K : ℝ) + 1) +
      4 * libK h j (Fin bexp) nb + 18
    positivity
  · show (0 : ℝ) ≤ 38
    norm_num
  · -- `cT`
    show 0 ≤ 3 * ((csOf h).length : ℝ) * leafBase bexp m K ah al +
      ((csOf h).length : ℝ) * stepK h j (Prog.LW m) + 24 * ((csOf h).length : ℝ) * (wd ah al K : ℝ) +
      6 * libK h j (Fin bexp) nb
    have hst : 0 ≤ stepK h j (Prog.LW m) := by rw [stepK_eq]; positivity
    have hb : 0 ≤ leafBase bexp m K ah al := by unfold leafBase; positivity
    positivity
  · show (0 : ℝ) ≤ 4
    norm_num
  · show (0 : ℝ) ≤ 10
    norm_num
  · -- `cW`
    show 0 ≤ 3 * ((csOf h).length : ℝ) * (wCL bexp m K ah al : ℝ) +
      ((csOf h).length : ℝ) * wstepK h j (Prog.LW m) + (7 + 2 * libK h j (Fin bexp) nb)
    have hst : 0 ≤ wstepK h j (Prog.LW m) := by rw [wstepK_eq]; positivity
    positivity

end Count

end Graded
