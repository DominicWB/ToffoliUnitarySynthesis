import GradedSynthesis.Count.Step

/-!
# The tower counts: the facts of the schedule used by the counts

For the explicit schedule `sched e₀ n` (`e₀ ≥ 179`, all large `n`), `sched_ratios` records:

* every level is at least the prefix start: `e₀ ≤ e_j`;
* successive ratios: `4 e_j ≤ 3 e_{j+1}` always, `2 e_{j+1} ≤ 3 e_j` up to the transition and
  `5 e_{j+1} ≤ 14 e_j` after it (the ratios `[51/20, 14/5]` of the dimension fit), in particular
  `51 e_{L−2} ≤ 20 e_{L−1}` for the final split;
* the large leaf's ratio `e_{L−1} = zexp n − bexp`.

From these and the colour formulas: the colour bounds `5 f_j ≤ 4 e_j` (`f_le`), the gap
`20 (f_j + f_{j+1}) ≤ 39 e_j + 1640` (`ff_gap`), `5 f_{j+1} ≤ 7 e_j + 205` (`f_next`), the
and the dimension of the child `5 e_{L−1−H} ≤ 2 hexp H` (`hexp_ge`). (The indicator sum
`Σ_{j ≤ L−2} (f_j + 2 e_j + 6) ≤ n − 1` is `Count.Bs_le_hexp`, in `Count/Final.lean`.)

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Finset Filter

set_option linter.unusedSectionVars false

namespace Graded

namespace Count

open Sec4

/-- The ratio facts of the schedule. -/
structure SchedRatios (S : Sched) (e₀ : ℕ) : Prop where
  e_ge : ∀ j < S.L, e₀ ≤ S.e j
  lo : ∀ j, j + 1 < S.L → 4 * S.e j ≤ 3 * S.e (j + 1)
  hi_pre : ∀ j, j + 1 < S.L → j ≤ S.J → 2 * S.e (j + 1) ≤ 3 * S.e j
  hi_late : ∀ j, j + 1 < S.L → S.J < j → 5 * S.e (j + 1) ≤ 14 * S.e j
  last : 51 * S.e (S.L - 2) ≤ 20 * S.e (S.L - 1)
  leaf_e : S.e (S.L - 1) + S.bexp = zexp S.n

/-- **The ratio facts hold for all large `n`.** -/
theorem sched_ratios (e₀ : ℕ) (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in atTop, (sched e₀ n).OK ∧ SchedRatios (sched e₀ n) e₀ := by
  filter_upwards [sched_OK e₀ he, eventually_ge_atTop 2, ev_log_ge 2] with n hOK hn2 hl2
  obtain ⟨hS, hFS⟩ := hOK
  refine ⟨hS, ?_⟩
  set J := Jn e₀ n with hJdef
  set k := (kt e₀ n).1 with hkdef
  set t := (kt e₀ n).2 with htdef
  set x := xn e₀ n with hxdef
  have hk33 := hFS.hk
  have hext_ge : ∀ i, (x : ℝ) ≤ extL x t i := by
    intro i
    induction i with
    | zero => have := hFS.first.1; have : (0 : ℝ) ≤ x := Nat.cast_nonneg _; linarith
    | succ i ih =>
      have := (hFS.adj i).1
      have : (0 : ℝ) ≤ extL x t i := Nat.cast_nonneg _
      linarith
  have hxe : e₀ ≤ x := pre_ge e₀ _
  have hbex := bexpn_log n hn2 hl2
  obtain ⟨hbz, hlast1, hlast2⟩ := hFS.last (bexpn n) hbex
  have hL : (sched e₀ n).L = J + 3 + k := rfl
  have hJ : (sched e₀ n).J = J := rfl
  have hEe : ∀ j, (sched e₀ n).e j = eC e₀ n j := fun _ => rfl
  -- the last two levels
  have hlast : (sched e₀ n).e ((sched e₀ n).L - 1) = zexp n - bexpn n := by
    rw [hEe, hL, show J + 3 + k - 1 = J + 2 + k by omega, eC_last]
  have hprev : (sched e₀ n).e ((sched e₀ n).L - 2) = extL x t (k - 1) := by
    rw [hEe, hL, show J + 3 + k - 2 = J + 2 + (k - 1) by omega, eC_ext (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `e₀ ≤ e_j`
    intro j hj
    rw [hL] at hj
    rw [hEe]
    rcases Nat.lt_or_ge j (J + 2) with h1 | h1
    · rw [eC_pre (by omega)]; exact pre_ge e₀ j
    · rcases Nat.lt_or_ge j (J + 2 + k) with h2 | h2
      · obtain ⟨i, rfl⟩ : ∃ i, j = J + 2 + i := ⟨j - (J + 2), by omega⟩
        rw [eC_ext (by omega)]
        have := hext_ge i
        have : (e₀ : ℝ) ≤ x := by exact_mod_cast hxe
        exact_mod_cast (by linarith : (e₀ : ℝ) ≤ extL x t i)
      · obtain rfl : j = J + 2 + k := by omega
        rw [eC_last]
        have h1 := hext_ge (k - 1)
        have : (e₀ : ℝ) ≤ x := by exact_mod_cast hxe
        have h0 : (0 : ℝ) ≤ extL x t (k - 1) := Nat.cast_nonneg _
        have : (e₀ : ℝ) ≤ ((zexp n - bexpn n : ℕ) : ℝ) := by linarith
        exact_mod_cast this
  · -- `4 e_j ≤ 3 e_{j+1}`
    intro j hj
    rw [hL] at hj
    rw [hEe, hEe]
    rcases Nat.lt_or_ge j (J + 1) with h1 | h1
    · rw [eC_pre (by omega), eC_pre (by omega)]; exact pre_low e₀ j (by omega)
    · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · subst h2
        rw [eC_pre le_rfl, show J + 1 + 1 = J + 2 + 0 by ring, eC_ext (by omega)]
        have := hFS.first.1
        have : (4 : ℝ) * x ≤ 3 * extL x t 0 := by
          have : (0 : ℝ) ≤ x := Nat.cast_nonneg _
          linarith
        exact_mod_cast this
      · rcases Nat.lt_or_ge (j + 1) (J + 2 + k) with h3 | h3
        · obtain ⟨i, rfl⟩ : ∃ i, j = J + 2 + i := ⟨j - (J + 2), by omega⟩
          rw [show J + 2 + i + 1 = J + 2 + (i + 1) by ring, eC_ext (by omega), eC_ext (by omega)]
          have := (hFS.adj i).1
          have : (4 : ℝ) * extL x t i ≤ 3 * extL x t (i + 1) := by
            have : (0 : ℝ) ≤ extL x t i := Nat.cast_nonneg _
            linarith
          exact_mod_cast this
        · obtain rfl : j = J + 2 + (k - 1) := by omega
          rw [show J + 2 + (k - 1) + 1 = J + 2 + k by omega, eC_last, eC_ext (by omega)]
          have : (4 : ℝ) * extL x t (k - 1) ≤ 3 * ((zexp n - bexpn n : ℕ) : ℝ) := by
            have : (0 : ℝ) ≤ extL x t (k - 1) := Nat.cast_nonneg _
            linarith
          exact_mod_cast this
  · -- the prefix ratio
    intro j hj hjJ
    rw [hJ] at hjJ
    rw [hEe, hEe, eC_pre (by omega), eC_pre (by omega)]
    exact pre_up e₀ j
  · -- the late ratio
    intro j hj hjJ
    rw [hJ] at hjJ
    rw [hL] at hj
    rw [hEe, hEe]
    rcases Nat.eq_or_lt_of_le (show J + 1 ≤ j by omega) with h | h
    · subst h
      rw [eC_pre le_rfl, show J + 1 + 1 = J + 2 + 0 by ring, eC_ext (by omega)]
      have := hFS.first.2
      have : (5 : ℝ) * extL x t 0 ≤ 14 * x := by linarith
      exact_mod_cast this
    · rcases Nat.lt_or_ge (j + 1) (J + 2 + k) with h2 | h2
      · obtain ⟨i, rfl⟩ : ∃ i, j = J + 2 + i := ⟨j - (J + 2), by omega⟩
        rw [show J + 2 + i + 1 = J + 2 + (i + 1) by ring, eC_ext (by omega), eC_ext (by omega)]
        have := (hFS.adj i).2
        have : (5 : ℝ) * extL x t (i + 1) ≤ 14 * extL x t i := by linarith
        exact_mod_cast this
      · obtain rfl : j = J + 2 + (k - 1) := by omega
        rw [show J + 2 + (k - 1) + 1 = J + 2 + k by omega, eC_last, eC_ext (by omega)]
        have : (5 : ℝ) * ((zexp n - bexpn n : ℕ) : ℝ) ≤ 14 * extL x t (k - 1) := by linarith
        exact_mod_cast this
  · -- the final split
    rw [hlast, hprev]
    have : (51 : ℝ) * extL x t (k - 1) ≤ 20 * ((zexp n - bexpn n : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  · -- the leaf ratio
    rw [hlast]
    show zexp n - bexpn n + bexpn n = zexp n
    omega

section Facts

variable {S : Sched} {e₀ : ℕ} (hS : S.OK) (hR : SchedRatios S e₀)

include hS hR

/-- `5 f_j ≤ 4 e_j`. -/
lemma f_le (he₀ : 10 ^ 4 ≤ e₀) {j : ℕ} (hj : j < S.L) : 5 * S.f j ≤ 4 * S.e j := by
  have h1 := hR.e_ge j hj
  rcases Nat.lt_or_ge S.J j with h | h
  · rw [hS.f_late j h]; unfold pσ; omega
  · rw [hS.f_pre j h]; unfold pσ; omega

/-- **The gap**: `20 (f_j + f_{j+1}) ≤ 39 e_j + 1640`. -/
lemma ff_gap {j : ℕ} (hj : j + 1 < S.L) :
    20 * (S.f j + S.f (j + 1)) ≤ 39 * S.e j + 1640 := by
  rcases Nat.lt_or_ge (j + 1) (S.J + 1) with h1 | h1
  · -- both in the prefix
    rw [hS.f_pre j (by omega), hS.f_pre (j + 1) (by omega)]
    have := hR.hi_pre j hj (by omega)
    unfold pσ; omega
  · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
    · -- the transition
      have hjJ : j = S.J := by omega
      rw [hS.f_pre j (by omega), hS.f_late (j + 1) (by omega)]
      have := hR.hi_pre j hj (by omega)
      unfold pσ; omega
    · -- both late
      rw [hS.f_late j (by omega), hS.f_late (j + 1) (by omega)]
      have := hR.hi_late j hj (by omega)
      unfold pσ; omega

/-- `5 f_{j+1} ≤ 7 e_j + 205`. -/
lemma f_next {j : ℕ} (hj : j + 1 < S.L) : 5 * S.f (j + 1) ≤ 7 * S.e j + 205 := by
  rcases Nat.lt_or_ge (j + 1) (S.J + 1) with h1 | h1
  · rw [hS.f_pre (j + 1) (by omega)]
    have := hR.hi_pre j hj (by omega)
    unfold pσ; omega
  · rw [hS.f_late (j + 1) (by omega)]
    rcases Nat.lt_or_ge S.J j with h2 | h2
    · have := hR.hi_late j hj h2
      unfold pσ; omega
    · have := hR.hi_pre j hj h2
      unfold pσ; omega

/-- **The child dimension**: `5 e_{L−1−H} ≤ 2 hexp H` for `1 ≤ H < L`. -/
lemma hexp_ge {H : ℕ} (h1 : 1 ≤ H) (h2 : H + 1 ≤ S.L) : 5 * S.e (S.L - 1 - H) ≤ 2 * S.hexp H := by
  unfold Sched.hexp
  rcases Nat.eq_or_lt_of_le h1 with h | h
  · subst h
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    have := hR.last
    rw [show S.L - 1 - 1 = S.L - 2 by omega]
    omega
  · -- two terms of the sum
    have hsub : ({H - 1, H - 2} : Finset ℕ) ⊆ range H := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [mem_range]; omega
    have hsum := Finset.sum_le_sum_of_subset (f := fun i => S.e (S.L - 1 - i)) hsub
    rw [Finset.sum_pair (by omega)] at hsum
    have e1 : S.L - 1 - (H - 1) = S.L - 1 - H + 1 := by omega
    have e2 : S.L - 1 - (H - 2) = S.L - 1 - H + 1 + 1 := by omega
    rw [e1, e2] at hsum
    have r1 := hR.lo (S.L - 1 - H) (by omega)
    have r2 := hR.lo (S.L - 1 - H + 1) (by omega)
    omega

end Facts

end Count

end Graded
