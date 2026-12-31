import GradedSynthesis.Count.Final
import GradedSynthesis.Exact.Sched

/-!
# The sharp indicator bound of the address lemma for the explicit schedule

The indicator volume of one root invocation of the tower (the coefficient `b` of `2^{l_w}` in
`towerAffT` and `towerAffW`, `Count/Affine`) satisfies `b + 3 ≤ 41 · 2^B` with the root exponent
`B = Bs S S.L = Σ_{j ≤ L−2} (f_j + 2e_j + 6)` (`LInv.indT`, `LInv.indW`). This file proves the
bound `d^{15/16} poly(n) = o(d)` of the description for it (the proof of the address lemma and
the tower counts), `d = 2^{n−1}`:

* `Bs_le_sharp`: `16 B ≤ 15 (n − 1) + 744 L + 8 Σ_{j ≤ J} e_j` for every schedule with `S.OK`;
* `Bs_sched_sharp`: `(2^B)^{16} ≤ d^{15} n^{3816}` for the explicit schedule with prefix start
  `e₀ ≥ 179` and all large `n`
  (`2^L ≤ n⁵`, `2^{Σ_{j ≤ J} e_j} ≤ n^{12}`);
* **`towerVolumes_ind`**: for one `C` and all `q ≥ q₀`, some tower of `Sq q` (`d = 2^q`; in the
  proof, the concrete tower) satisfies `TowerVolumesInd`,
  the data of `TowerVolumes` together with `b + 3 ≤ 41 · 2^B` and
  `(b + 3)^{16} ≤ 41^{16} d^{15} (q + 1)^{3816}` for both affine forms.

The endpoint uses instead the weaker bound `Bs_le_hexp` (`B ≤ n − 1`, hence `2^B ≤ d`
and `b + 3 ≤ 41 d`), which
`Count/Final` proves on its own, from `S.OK`, the ratio facts `SchedRatios` and
`744 L + 8 P + 1 ≤ n` for a bound `P` on `Σ_{j ≤ J} e_j`.
The proof of `graded_uniform` does not use the sharper estimate proved here.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Finset Filter

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Count

open Node Call Prog LeafCall Tower Sec4 Sec4.Sched Root

variable {S : Sched}

/-- **The sharp indicator exponent of the root**: for `S.OK`,
`16 Σ_{j ≤ L−2} (f_j + 2e_j + 6) ≤
15 (n − 1) + 744 L + 8 Σ_{j ≤ J} e_j` (per level `2 (f_j + 2e_j + 6) ≤ 5 e_j + 93 + [j ≤ J] e_j`,
and `Σ_{j ≤ L−2} e_j ≤ Tint n` with `8 Tint n + 3 ≤ 3n`). -/
lemma Bs_le_sharp (hS : S.OK) :
    16 * Bs S S.L ≤ 15 * (S.n - 1) + 744 * S.L + 8 * ∑ j ∈ range (S.J + 1), S.e j := by
  have hL := hS.JL
  have hterm : ∀ j ∈ range (S.L - 1), 2 * (S.f j + 2 * S.e j + 6) ≤
      5 * S.e j + 93 + (if j ≤ S.J then S.e j else 0) := by
    intro j hj
    rw [mem_range] at hj
    by_cases hjJ : j ≤ S.J
    · rw [if_pos hjJ]; have := S.f_le_e hS j (by omega); omega
    · rw [if_neg hjJ, hS.f_late j (by omega)]; unfold pσ; omega
  have h1 : 2 * ∑ j ∈ range (S.L - 1), (S.f j + 2 * S.e j + 6) ≤
      5 * ∑ j ∈ range (S.L - 1), S.e j + 93 * (S.L - 1) +
        ∑ j ∈ range (S.L - 1), (if j ≤ S.J then S.e j else 0) := by
    have h93 : 93 * (S.L - 1) = ∑ j ∈ range (S.L - 1), 93 := by
      rw [sum_const, card_range, smul_eq_mul, mul_comm]
    rw [mul_sum, mul_sum, h93, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum hterm
  have hfil : ∑ j ∈ range (S.L - 1), (if j ≤ S.J then S.e j else 0) =
      ∑ j ∈ range (S.J + 1), S.e j := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · intro h; omega
    · intro h; omega
  rw [hfil] at h1
  have hint := hS.int_le
  have hT := Tint_hi S.n (by have := hS.n_ge; omega)
  have hBs : Bs S S.L = ∑ j ∈ range (S.L - 1), (S.f j + 2 * S.e j + 6) := by
    unfold Bs; rw [Nat.sub_self, range_eq_Ico]
  rw [hBs]
  omega

set_option exponentiation.threshold 4000 in
/-- **The indicator exponent of the root of the explicit schedule is `d^{15/16} poly(n)`**:
for `e₀ ≥ 179` and all large `n`, `(2^B)^{16} ≤ d^{15} n^{3816}` with `B = Bs S S.L` and
`d = 2^{n−1}`; so the indicator volume `41 · 2^B` is `o(d)`. -/
theorem Bs_sched_sharp {e₀ : ℕ} (he : 179 ≤ e₀) :
    ∀ᶠ n : ℕ in atTop, (sched e₀ n).OK ∧
      (2 ^ Bs (sched e₀ n) (sched e₀ n).L) ^ 16 ≤ (2 ^ (n - 1)) ^ 15 * n ^ 3816 := by
  filter_upwards [sched_OK e₀ he, Exact.pow_L_sched_le he, Exact.pow_prefix_sched_le he] with
    n hOK hL hP
  refine ⟨hOK.1, ?_⟩
  have h1 : 16 * Bs (sched e₀ n) (sched e₀ n).L ≤ 15 * (n - 1) + 744 * (sched e₀ n).L +
      8 * ∑ j ∈ range ((sched e₀ n).J + 1), (sched e₀ n).e j := Bs_le_sharp hOK.1
  have hL' : (2 ^ (sched e₀ n).L) ^ 744 ≤ n ^ 3720 := by
    rw [show 3720 = 5 * 744 from rfl, pow_mul]; exact Nat.pow_le_pow_left hL _
  have hP' : (2 ^ ∑ j ∈ range ((sched e₀ n).J + 1), (sched e₀ n).e j) ^ 8 ≤ n ^ 96 := by
    rw [show 96 = 12 * 8 from rfl, pow_mul]; exact Nat.pow_le_pow_left hP _
  calc (2 ^ Bs (sched e₀ n) (sched e₀ n).L) ^ 16
      = 2 ^ (16 * Bs (sched e₀ n) (sched e₀ n).L) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (15 * (n - 1) + 744 * (sched e₀ n).L +
          8 * ∑ j ∈ range ((sched e₀ n).J + 1), (sched e₀ n).e j) :=
        Nat.pow_le_pow_right (by norm_num) h1
    _ = (2 ^ (n - 1)) ^ 15 * (2 ^ (sched e₀ n).L) ^ 744 *
          (2 ^ ∑ j ∈ range ((sched e₀ n).J + 1), (sched e₀ n).e j) ^ 8 := by
        rw [pow_add, pow_add, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    _ ≤ (2 ^ (n - 1)) ^ 15 * n ^ 3720 * n ^ 96 :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl hL') hP'
    _ = (2 ^ (n - 1)) ^ 15 * n ^ 3816 := by rw [mul_assoc, ← pow_add]

/-- **`TowerVolumes` with the sharp indicator bound** (constant `C`, `d = 2^q`): the data of
`TowerVolumes q C` for one tower `D` of `Sq q`, and for the same `D` the indicator coefficient
`b` of `towerAffT` and of `towerAffW` (the volume of the indicators of the decoded part, summed
over all invocations inside one root call) satisfies `b + 3 ≤ 41 · 2^B` with the root exponent
`B = Bs (Sq q) (Sq q).L` and `(b + 3)^{16} ≤ 41^{16} d^{15} (q + 1)^{3816}`,
that is `b + 3 ≤ 41 d^{15/16} (q + 1)^{477/2} = o(d)`. -/
def TowerVolumesInd (q : ℕ) (C : ℝ) : Prop :=
  ∃ (T w : ℕ) (D : TDq q T w),
    AffLe (towq D).tcost (towerAffT (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D) ∧
    AffLe (towq D).wcost (towerAffW (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D) ∧
    (towerAffT (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D).CoeffLe (C * 2 ^ q) ∧
    (towerAffW (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D).CoeffLe (C * 2 ^ q) ∧
    (Fintype.card (towq D).Ev : ℝ) ≤ C ∧ (towq D).area ≤ C * 4 ^ q ∧
    (towerAffT (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D).b + 3 ≤
      41 * 2 ^ Bs (Sq q) (Sq q).L ∧
    (towerAffW (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D).b + 3 ≤
      41 * 2 ^ Bs (Sq q) (Sq q).L ∧
    ((towerAffT (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D).b + 3) ^ 16 ≤
      41 ^ 16 * ((2 : ℝ) ^ q) ^ 15 * ((q : ℝ) + 1) ^ 3816 ∧
    ((towerAffW (Sq q).bexp ((Sq q).gexp cC) (nbW (Sq q).n) D).b + 3) ^ 16 ≤
      41 ^ 16 * ((2 : ℝ) ^ q) ^ 15 * ((q : ℝ) + 1) ^ 3816

/-- `TowerVolumesInd` contains `TowerVolumes`. -/
lemma TowerVolumesInd.towerVolumes {q : ℕ} {C : ℝ} (h : TowerVolumesInd q C) :
    TowerVolumes q C := by
  obtain ⟨T, w, D, h1, h2, h3, h4, h5, h6, -, -, -, -⟩ := h
  exact ⟨T, w, D, h1, h2, h3, h4, h5, h6⟩

/-- From `b + 3 ≤ 41 · 2^B` with `b ≥ 0` and `(2^B)^{16} ≤ Y`: `(b + 3)^{16} ≤ 41^{16} Y`. -/
lemma ind_pow_le {b Y : ℝ} {B : ℕ} (hb : 0 ≤ b) (h : b + 3 ≤ 41 * 2 ^ B)
    (hB : ((2 : ℝ) ^ B) ^ 16 ≤ Y) : (b + 3) ^ 16 ≤ 41 ^ 16 * Y := by
  calc (b + 3) ^ 16 ≤ (41 * (2 : ℝ) ^ B) ^ 16 := pow_le_pow_left₀ (by linarith) h 16
    _ = 41 ^ 16 * ((2 : ℝ) ^ B) ^ 16 := mul_pow _ _ _
    _ ≤ 41 ^ 16 * Y := mul_le_mul_of_nonneg_left hB (by norm_num)

/-- **The counts of the fixed-accuracy proposition with the sharp indicator bound of the address
lemma**: for one constant `C` and every `q ≥ q₀`, `TowerVolumesInd q C` holds (some tower of `Sq q`;
in the proof, the concrete tower): both indicator coefficients satisfy `b + 3 ≤ 41 · 2^B` and
`(b + 3)^{16} ≤ 41^{16} d^{15} (q + 1)^{3816}`. -/
theorem towerVolumes_ind : ∃ (q₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q, q₀ ≤ q → TowerVolumesInd q C := by
  obtain ⟨Mc, hMc⟩ := exists_pow_lt_of_lt_one (cAmp_pos kStart) (by norm_num : (1 / 2 : ℝ) < 1)
  have hcC : 0 < cC := cAmp_pos kStart
  have he3 : 3 ≤ eStart := le_trans (by norm_num) eStart_ge
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((sched_ratios eStart eStart_ge).and
    ((prefix_bounds eStart he3).and ((ev_log_le 224 1 (by norm_num : (0 : ℝ) < 1 / 2)).and
    ((ev_log_le 8 0 (by norm_num : (0 : ℝ) < 1 / 10)).and ((ev_log_ge 2).and
    ((ev_polyN Mc).and ((eventually_ge_atTop 1000).and (Bs_sched_sharp eStart_ge))))))))
  refine ⟨N, Croot Froot, Croot_nonneg _, fun q hq => ?_⟩
  obtain ⟨⟨hS, hR⟩, ⟨hPn, -, -⟩, hl224, hl8, hl2, hpoly, hn, -, hsharp⟩ := hN (q + 1) (by omega)
  have hn2 : 2 ≤ q + 1 := by omega
  have hbx := bexpn_log (q + 1) hn2 hl2
  have hb : 10 * (Sq q).bexp ≤ (Sq q).n := by
    have h1 : ((10 * bexpn (q + 1) : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      push_cast at hl8 hbx ⊢; linarith
    exact_mod_cast h1
  have hP : ∑ j ∈ range ((Sq q).J + 1), (Sq q).e j ≤ Pn eStart (q + 1) := by
    show ∑ j ∈ range (Jn eStart (q + 1) + 1), eC eStart (q + 1) j ≤
      ∑ j ∈ range (Jn eStart (q + 1) + 2), pre eStart j
    have hc : ∀ j ∈ range (Jn eStart (q + 1) + 1), eC eStart (q + 1) j = pre eStart j :=
      fun j hj => eC_pre (by rw [mem_range] at hj; omega)
    rw [sum_congr rfl hc]
    exact sum_le_sum_of_subset (range_subset_range.2 (by omega))
  have hPn' : 2 * (8 * Pn eStart (q + 1) + 1) ≤ (Sq q).n := by
    have h1 : ((2 * (8 * Pn eStart (q + 1) + 1) : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      push_cast at hl224 hPn ⊢; linarith
    exact_mod_cast h1
  have he0 : (Sq q).e 0 = eStart := by
    show eC eStart (q + 1) 0 = eStart
    rw [eC_pre (by omega), pre_zero]
  obtain ⟨T, w, D, hT, hI, hBZ⟩ := towerSched_root (S := Sq q) hS hR (gexp_le hS hcC hMc.le)
    hpoly hn hb hP hPn' he0
  have he' : 4 * Kγ ≤ (((Sq q).e ((Sq q).L - (Sq q).L) : ℕ) : ℝ) := by
    rw [Nat.sub_self, he0]; exact (bigE_of_ge eBig_le_eStart).2.2.2
  obtain ⟨-, -, h3, h4⟩ := root_bound hI hT hBZ he'
  have hTw := root_Tw hI hT he'
  have cT := Aff.coeffLe_root hI.aT hI.bT hI.cT hI.costT hI.indT hBZ hTw
  have cW := Aff.coeffLe_root hI.aW hI.bW hI.cW hI.costW hI.indW hBZ hTw
  have hq1 : (Sq q).n - 1 = q := by show q + 1 - 1 = q; omega
  rw [hq1] at cT cW h4
  have hcE : Fintype.card (towq D).Ev = T * 3 := (towerTriple _ _ _ D).card_Ev
  have hA : (towq D).area = ((T * 3 : ℕ) : ℝ) * (w : ℝ) ^ 2 := (towerTriple _ _ _ D).area_eq
  -- the sharp indicator bound: `(2^B)^{16} ≤ d^{15} (q + 1)^{3816}` with `d = 2^q`
  have hsh : (2 ^ Bs (Sq q) (Sq q).L) ^ 16 ≤ (2 ^ q) ^ 15 * (q + 1) ^ 3816 := by
    have h := hsharp; rwa [show q + 1 - 1 = q by omega] at h
  have hshR :
      ((2 : ℝ) ^ Bs (Sq q) (Sq q).L) ^ 16 ≤ ((2 : ℝ) ^ q) ^ 15 * ((q : ℝ) + 1) ^ 3816 := by
    exact_mod_cast hsh
  refine ⟨T, w, D, tower_tcost_le _ _ _ D, tower_wcost_le _ _ _ D, cT, cW, ?_, ?_, hI.indT, hI.indW,
    by rw [mul_assoc]; exact ind_pow_le hI.bT hI.indT hshR,
    by rw [mul_assoc]; exact ind_pow_le hI.bW hI.indW hshR⟩
  · rw [hcE]; exact h3
  · rw [hA]; exact h4

end Count

end Graded
