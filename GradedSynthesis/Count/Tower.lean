import GradedSynthesis.Count.Sched
import GradedSynthesis.Tower.Ident

/-!
# The tower counts: the invariant along the tower

For a schedule `S` satisfying the ratio facts, with polynomial local terms below the dimension
of every child (`hpc`, `hpl`) and the leaf's address split possible (`hl1`, `hl2`),
**`tower_levels`** builds the tower level by level (the large leaf at height `1`, then coded
graded node levels with the bank specs of `coded_step`) and proves the invariant `LInv` at every
height `H`, with `Z = hexp H`, own ratio `e_{L−H}`, and indicator exponent
`Bs H = Σ_{L−H ≤ j < L−1} (f_j + 2e_j + 6)`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Finset

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Count

open Node Call Prog LeafCall Tower Sec4

variable (S : Sched)

/-- The indicator exponent of the tower at height `H`. -/
def Bs (H : ℕ) : ℕ := ∑ jd ∈ Finset.Ico (S.L - H) (S.L - 1), (S.f jd + 2 * S.e jd + 6)

/-- The low part of the large leaf's address split. -/
def alL : ℕ := (S.hc 0 + 2 * jcS S 0 - (2 * S.bexp + 12)) / 2

/-- The high part of the large leaf's address split. -/
def ahL : ℕ := S.hc 0 + 2 * jcS S 0 - alL S

/-- The microleaf program length of the concrete tower, `K = O(b²)`. -/
abbrev KS : ℕ := KOf S.bexp (Prog.k2 S.bexp + 10)

lemma KS_le : KS S ≤ 2 ^ (2 * S.bexp + 12) := by
  unfold KS KOf Prog.k2
  have h1 : 2 ^ (2 * S.bexp + 12) = 4096 * 2 ^ (2 * S.bexp) := by rw [pow_add]; ring
  have h2 : 2 ^ (2 * S.bexp + 1 + 10) = 2048 * 2 ^ (2 * S.bexp) := by rw [pow_add]; ring
  have h3 : 2 ^ (2 * S.bexp + 1) = 2 * 2 ^ (2 * S.bexp) := by rw [pow_add]; ring
  rw [h1, h2, h3]; omega

lemma KS_pos : 1 ≤ KS S := by
  unfold KS KOf; have := Nat.one_le_two_pow (n := Prog.k2 S.bexp + 10); omega

variable {S}

lemma hc_jc (hS : S.OK) {H : ℕ} (hH : H < S.L) : S.hc H + jcS S H = S.e (S.L - 1 - H) := by
  have := S.f_le_e hS (S.L - 1 - H) (by omega)
  unfold Sched.hc jcS
  rw [if_pos hH, if_pos hH]
  omega

lemma hexp_succ' {H : ℕ} : S.hexp (H + 1) = S.hexp H + S.e (S.L - 1 - H) := by
  unfold Sched.hexp; rw [Finset.sum_range_succ]; ring

lemma Bs_one : Bs S 1 = 0 := by unfold Bs; simp

lemma Bs_succ (hS : S.OK) {H : ℕ} (h1 : 1 ≤ H) (h2 : H + 1 ≤ S.L) :
    Bs S (H + 1) = Bs S H + (S.f (S.L - 1 - H) + 2 * S.e (S.L - 1 - H) + 6) := by
  unfold Bs
  rw [show S.L - (H + 1) = S.L - 1 - H by omega,
    Finset.sum_eq_sum_Ico_succ_bot (show S.L - 1 - H < S.L - 1 by omega),
    show S.L - 1 - H + 1 = S.L - H by omega]
  ring

lemma LInv.congr {fT fW : Aff} {T w Z Z' e e' B B' : ℕ} (h : LInv fT fW T w Z e B)
    (hZ : Z = Z') (he : e = e') (hB : B = B') : LInv fT fW T w Z' e' B' := by
  subst hZ he hB; exact h

variable (m nb : ℕ)

set_option maxHeartbeats 4000000 in
/-- **The invariant along the tower.** -/
theorem tower_levels (hS : S.OK) (hR : SchedRatios S eStart)
    (hpc : ∀ H, 1 ≤ H → H + 1 ≤ S.L →
      10 ^ 5 * (((S.hc H + jcS S H : ℕ) : ℝ) + Fintype.card (WW m S.hc (jcS S) H) +
        libK (S.hc H) (jcS S H) (DW S.bexp S.hc (jcS S) H) nb + 10) ≤ (2 : ℝ) ^ S.hexp H)
    (hl1 : 2 * S.bexp + 12 ≤ S.hc 0 + 2 * jcS S 0)
    (hl2 : S.hc 0 + 4 ≤ 2 * jcS S 0 + 2 * S.bexp)
    (hpl : 10 ^ 5 * (((S.hc 0 + jcS S 0 : ℕ) : ℝ) + (Micro.ipL S.bexp m (KS S)).length +
        Fintype.card (Micro.ScrM S.bexp m (KS S)) + KS S + Fintype.card (Prog.LW m) +
        libK (S.hc 0) (jcS S 0) (Fin S.bexp) nb + 10) ≤ (2 : ℝ) ^ ahL S) :
    ∀ H, 1 ≤ H → H ≤ S.L → ∃ (T w : ℕ) (D : TD (KS S) S.hc (jcS S) H T w),
      T ≤ 2 * 2 ^ S.hc (H - 1) ∧
      LInv (towerAffT S.bexp m nb D) (towerAffW S.bexp m nb D) T w (S.hexp H)
        (S.e (S.L - H)) (Bs S H) := by
  have hL1 : 1 ≤ S.L := by have := hS.JL; omega
  have hBig : ∀ j < S.L, BigE (S.e j) := fun j hj =>
    bigE_of_ge (le_trans eBig_le_eStart (hR.e_ge j hj))
  have he4 : 10 ^ 4 ≤ eStart := le_trans (le_trans (by norm_num) (bigE_of_ge le_rfl).1)
    eBig_le_eStart
  intro H hH1 hHL
  induction H, hH1 using Nat.le_induction with
  | base =>
    -- the large leaf
    have hcj := hc_jc hS (H := 0) (by omega)
    have hcard : Fintype.card (AdG (S.hc 0) (jcS S 0)) = ahL S + alL S := by
      simp [AdG, FW, Fintype.card_sum]
      unfold ahL alL; omega
    refine ⟨_, _, TD.leaf (ahL S) (alL S) (Fintype.equivOfCardEq (by rw [hcard]; simp)), ?_, ?_⟩
    · rw [length_csOf, Fintype.card_fin, Nat.sub_self]; omega
    · have hI := leaf_inv (bexp := S.bexp) (m := m) (K := KS S) (h := S.hc 0) (j := jcS S 0)
        (nb := nb) (ah := ahL S) (al := alL S) (KS_pos S) (KS_le S)
        (by unfold ahL alL; omega) (by unfold alL; omega) (by unfold alL; omega) hl2
        (by unfold ahL; exact hpl)
        (by rw [hcj]; have := (hBig (S.L - 1 - 0) (by omega)).1; omega)
      refine hI.congr ?_ ?_ Bs_one.symm
      · unfold Sched.hexp; simp [hcj]
      · rw [hcj]; rfl
  | succ H hH ih =>
    obtain ⟨T, w, D, hT, hI⟩ := ih (by omega)
    have hjd : S.L - 1 - H + 1 = S.L - H := by omega
    have hcj := hc_jc hS (H := H) (by omega)
    have hcj' := hc_jc hS (H := H - 1) (by omega)
    rw [show S.L - 1 - (H - 1) = S.L - H by omega] at hcj'
    have hfH : S.hc H = S.f (S.L - 1 - H) := by unfold Sched.hc; rw [if_pos (by omega)]
    have hfH' : S.hc (H - 1) = S.f (S.L - H) := by
      unfold Sched.hc; rw [if_pos (by omega)]; congr 1; omega
    -- the conditions of the step
    have hB := hBig (S.L - 1 - H) (by omega)
    rw [← hcj] at hB
    have hf : 5 * S.hc H ≤ 4 * (S.hc H + jcS S H) := by
      rw [hcj, hfH]; exact f_le hS hR he4 (by omega)
    have hff : 20 * (S.hc H + S.hc (H - 1)) ≤ 39 * (S.hc H + jcS S H) + 1640 := by
      rw [hcj, hfH, hfH', ← hjd]; exact ff_gap hS hR (by omega)
    have hf' : 5 * S.hc (H - 1) ≤ 7 * (S.hc H + jcS S H) + 205 := by
      rw [hcj, hfH', ← hjd]; exact f_next hS hR (by omega)
    have he' : 4 * (S.hc H + jcS S H) ≤ 3 * S.e (S.L - H) := by
      rw [hcj, ← hjd]; exact hR.lo _ (by omega)
    have hZ : 5 * (S.hc H + jcS S H) ≤ 2 * S.hexp H := by
      rw [hcj]; exact hexp_ge hS hR hH (by omega)
    have hp := hpc H hH (by omega)
    have hW : Fintype.card (tower S.bexp m nb D).W = Fintype.card (WW m S.hc (jcS S) H) := rfl
    have hDw : libK (S.hc H) (jcS S H) (tower S.bexp m nb D).Dw nb =
        libK (S.hc H) (jcS S H) (DW S.bexp S.hc (jcS S) H) nb := rfl
    rw [← hW, ← hDw] at hp
    obtain ⟨S', hM', hI'⟩ := coded_step (towerTriple S.bexp m nb D) (nb := nb) hI hB hT hf hff hf'
      he' hZ hp
    refine ⟨_, _, TD.node D S' hM', ?_, ?_⟩
    · rw [length_csOf, show H + 1 - 1 = H by omega]; omega
    · refine hI'.congr ?_ ?_ ?_
      · rw [hexp_succ', hcj]
      · rw [hcj]; congr 1; omega
      · rw [Bs_succ hS hH (by omega), ← hfH, ← hcj]; ring

end Count

end Graded
