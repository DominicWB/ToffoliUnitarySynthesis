import GradedSynthesis.Walsh.Compare
import GradedSynthesis.Round.NodeWires

/-!
# The explicit seed family (A4) at the layout

`Round.walshFamily hl` is a `Round.SeedFamily l`: at every internal height `h + 1` with
`h < kk l + 1`, the seeds are the `(8t + 1) 2t (u + β)` bits of the word (A4) with
`t = 2n = 2(l + 1)` (`Walsh.walshUB`) on the qubits of Lemma 5.2, relabelled to the node's data
wires by `Round.eW`. Above the root the word is the identity.

* `walshFamily_r_le`: at most `68 n³` seed bits per word, `n = l + 1`.
* `walshFamily_V`: the words are the relabelled `Walsh.walshUB`; they are unitary, real and
  dyadic on the qubits of Lemma 5.2 (`Walsh.walshUB_mem_unitary`, `Walsh.walshUB_real`,
  `Walsh.walshUB_isDyadic`), and their tensor moment of order `2t` is
  `(Π H^{⊗2t} Π)^{8t}` (`Walsh.EM_tensPow_walshUB`).
* `seedProb_walshFamily`, `absSupply_walshFamily`: **the qubit tests of Lemma 5.2 for the words
  (A4) give `SeedProb` and `AbsSupply` for this family**, through `Round.relOK_prob`. The
  probability estimate itself (Eq. (A6) and the tests (A2)–(A3) of Appendix A) is the hypothesis
  `hP`; it is proved in `Walsh/Balance.lean` (`Round.walsh_hP`), which gives
  `Round.seedProb_walsh` and `Round.absSupply_walsh` with no hypothesis.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Round

open Prog Logical Sec5 Depth Precision
open Walsh

variable {l : ℕ}

/-- The moment parameter `t = 2n` with `n = l + 1`. -/
def tW (l : ℕ) : ℕ := 2 * (l + 1)

lemma qW_ne_zero (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1) : uB l h + bB l h ≠ 0 := by
  have := (bal_conds hl hh).2.1
  omega

/-- **The explicit seed family (A4) at the layout `l`.** -/
noncomputable def walshFamily (hl : 4095 ≤ l) : SeedFamily l where
  r h := seedLen (8 * tW l) (2 * tW l) (uB l h + bB l h)
  V h s := if hh : h < kk l + 1 then
      liftOp (eW hl hh.le) (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) s) else 1
  V_mem h s := by
    split_ifs with hh
    · exact liftOp_mem_unitaryGroup (eW hl hh.le).injective (walshUB_mem_unitary _ _ s)
    · exact Submonoid.one_mem _

lemma walshFamily_V (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1)
    (s : Bits (Fin ((walshFamily hl).r h))) :
    (walshFamily hl).V h s =
      liftOp (eW hl hh.le) (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) s) := by
  simp only [walshFamily, dif_pos hh]

/-- **The seed count**: at most `68 n³` bits per word, `n = l + 1`. -/
lemma walshFamily_r_le (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1) :
    (walshFamily hl).r h ≤ 68 * (l + 1) ^ 3 := by
  have hq : uB l h + bB l h ≤ l + 1 := by have := (bal_conds hl hh).2.2; omega
  exact seedLen_le hq

/-- **From the qubit tests to `SeedProb`.** If two independent seeds of the word (A4) pass the
qubit tests of Lemma 5.2 with probability at least `1/2` for every target at every internal
height, then the family satisfies `SeedProb`. -/
theorem seedProb_walshFamily (hl : 4095 ≤ l)
    (hP : ∀ h (hh : h < kk l + 1), ∀ A : Op (Fin (uB l h) ⊕ Fin (bB l h)),
      (1 / 2 : ℝ) ≤ ((bitsLaw ((walshFamily hl).r h)).prod (bitsLaw ((walshFamily hl).r h))).P
        {ω | ∀ i j : Bits (Fin (uB l h)),
          ‖cell (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) ω.1 * A *
            (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) ω.2)ᴴ) i j‖ ≤
              16 / Real.sqrt (2 ^ uB l h) * ‖A‖ ∧
          tauNorm (cell (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) ω.1 * A *
            (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) ω.2)ᴴ) i j) ≤
              (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ uB l h) * tauNorm A}) :
    SeedProb (walshFamily hl) hl := by
  intro h hh A
  simp only [RelTests, walshFamily, dif_pos hh]
  exact relOK_prob hl hh.le (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l)) (hP h hh) A

/-- **The compiler's local tests for the family (A4)**, under the same hypothesis. -/
theorem absSupply_walshFamily (hl : 4095 ≤ l)
    (hP : ∀ h (hh : h < kk l + 1), ∀ A : Op (Fin (uB l h) ⊕ Fin (bB l h)),
      (1 / 2 : ℝ) ≤ ((bitsLaw ((walshFamily hl).r h)).prod (bitsLaw ((walshFamily hl).r h))).P
        {ω | ∀ i j : Bits (Fin (uB l h)),
          ‖cell (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) ω.1 * A *
            (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) ω.2)ᴴ) i j‖ ≤
              16 / Real.sqrt (2 ^ uB l h) * ‖A‖ ∧
          tauNorm (cell (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) ω.1 * A *
            (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) ω.2)ᴴ) i j) ≤
              (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ uB l h) * tauNorm A}) :
    AbsSupply (walshFamily hl) hl :=
  absSupply_of_rel _ hl (relSupply_of_prob _ hl (seedProb_walshFamily hl hP))

lemma two_pow_ge_aux : ∀ L, 9 ≤ L → 32 * L + 97 ≤ 2 ^ L
  | 9, _ => by norm_num
  | L + 1, h => by
    rcases Nat.lt_or_ge L 9 with hL | hL
    · interval_cases L <;> omega
    · have := two_pow_ge_aux L hL
      rw [pow_succ]
      omega

/-- **The numerical condition of (A6) at the layout**: `(4t²)^8 ≤ z` with `t = 2(l + 1)` and
`z = 2^{u+β}`. -/
lemma walsh_numeric (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1) :
    (4 * ((tW l : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ (uB l h + bB l h) := by
  have hq := (bal_conds hl hh).2.1
  set L := Nat.log 2 (l + 1) with hLdef
  have hL1 : 2 ^ L ≤ l + 1 := Nat.pow_log_le_self 2 (by omega)
  have hL2 : l + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hL9 : 9 ≤ L := by
    by_contra hc
    push Not at hc
    have : 2 ^ (L + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have haux := two_pow_ge_aux L hL9
  have hnat : 2 ^ 32 * (l + 1) ^ 16 ≤ 2 ^ (uB l h + bB l h) := by
    have h1 : (l + 1) ^ 16 ≤ (2 ^ (L + 1)) ^ 16 := Nat.pow_le_pow_left hL2.le 16
    have h2 : 2 ^ 32 * (2 ^ (L + 1)) ^ 16 = 2 ^ (16 * L + 48) := by
      rw [← pow_mul, ← pow_add]; ring_nf
    have h3 : 16 * L + 48 ≤ uB l h + bB l h := by omega
    calc 2 ^ 32 * (l + 1) ^ 16 ≤ 2 ^ 32 * (2 ^ (L + 1)) ^ 16 := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (16 * L + 48) := h2
      _ ≤ 2 ^ (uB l h + bB l h) := Nat.pow_le_pow_right (by norm_num) h3
  have hreal : (4 * ((tW l : ℕ) : ℝ) ^ 2) ^ 8 = ((2 ^ 32 * (l + 1) ^ 16 : ℕ) : ℝ) := by
    simp only [tW]
    push_cast
    ring
  rw [hreal]
  exact_mod_cast hnat

/-- **(A6) at every internal node of the layout.** For the word (A4) on the `q = u + β` qubits of
Lemma 5.2 with `t = 2(l + 1)`: if `v = u + w` with `u` in the span of the pairing indicators and
`w` orthogonal to it, then `𝔼 V^{⊗2t} v = u + r` with `‖r‖ ≤ z^{-3t} ‖w‖`. -/
theorem walsh_A2 (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1)
    (cf : Pairing (Fin (2 * tW l)) → ℂ) (w : (Fin (2 * tW l) → Bits (Fin (uB l h + bB l h))) → ℂ)
    (hw : ∀ π : Pairing (Fin (2 * tW l)), ∑ j ∈ Eset π.1, w j = 0) :
    ∃ r : (Fin (2 * tW l) → Bits (Fin (uB l h + bB l h))) → ℂ,
      (bitsLaw (seedLen (8 * tW l) (2 * tW l) (uB l h + bB l h))).EM
          (fun ω => tensPow (2 * tW l) (walshWord (uB l h + bB l h) (qW_ne_zero hl hh) (tW l) ω)) *ᵥ
          ((∑ π, cf π • ind π) + w) = (∑ π, cf π • ind π) + r ∧
      Walsh.nsq r ≤ ((((2 : ℝ) ^ (uB l h + bB l h)) ^ tW l)⁻¹ ^ 3) ^ 2 * Walsh.nsq w :=
  EM_walshWord_split_le (qW_ne_zero hl hh) (by unfold tW; omega) (walsh_numeric hl hh) cf w hw

end Round

end Graded
