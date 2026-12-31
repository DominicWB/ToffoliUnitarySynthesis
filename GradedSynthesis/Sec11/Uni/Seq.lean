import GradedSynthesis.Sec11.Uni.Block

/-!
# The coin-selected family of a sequence of programs (the graded endgame for a compiler run)

A run of the compiler of the construction with a cubic amplification step (a fixed-error form of
Theorem 2.2) compiles its programs one after the other: the program
of stage `j` is compiled for the residual target `X_j` (`X₀` the scaled input,
`X_{j+1} = 2 (X_j − B_j / c)` with the actual block `B_j` of stage `j`). Each stage has its own
program, even when two targets coincide, so the programs form a sequence `pr j`, not a
function of the target as in `Sec11/Uni/Block.lean`.

* `cblk`: the clean block of a program; `residS c B X₀`: the residual targets of the blocks
  `B j`;
* `residS_sum`: `∑_{j<Q} 2^{−j−1} B_j = (c/2)(X₀ − 2^{−Q} X_Q)` for every `Q` (an identity of the
  recursion);
* `residS_contr`: if `‖B_j − c X_j‖ ≤ c/4` for `j ≤ P`, the targets `X_j`, `j ≤ P + 1`, are
  contractions and `‖X_{j+1}‖ ≤ 1/2`;
* `labW pr P L x = pr (min (labelDec x) P)`: label `j ≤ P` selects the program of stage `j`;
  the coin string `s` selects `pr (firstOne P s)` (`labW_binEnc`);
* **`block_closeS`**: the clean block of the coin selection is within `(c/2) 2^{−P}` of
  `(c/2) X₀`: it is `(c/2)(X₀ − 2^{−P} X_P) + 2^{−P} B_P`, and
  `‖B_P − (c/2) X_P‖ ≤ c/4 + c/4`.

**Terminal target.** In this compiler the all-zero coin string selects the program
for the full residual `X_P`. The compiler of the description uses the half residual `X_P/2` and
records this difference. The zero-matrix terminal is treated separately in `Sec11/Uni/Block.lean`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Layout

variable {k a : ℕ}

/-- The clean block of a program on `Q k a`. -/
noncomputable def cblk (pr : Op (Q k a)) : Op (Fin k) := ιQᴴ * pr * ιQ

/-- **The residual targets of a sequence of blocks**: `X₀`, `X_{j+1} = 2 (X_j − B_j / c)`. -/
noncomputable def residS (c : ℝ) (B : ℕ → Op (Fin k)) (X₀ : Op (Fin k)) : ℕ → Op (Fin k)
  | 0 => X₀
  | j + 1 => (2 : ℂ) • (residS c B X₀ j - ((c⁻¹ : ℝ) : ℂ) • B j)

/-- **The telescoping identity** of the residuals. -/
theorem residS_sum {c : ℝ} (hc : 0 < c) (B : ℕ → Op (Fin k)) (X₀ : Op (Fin k)) (Q : ℕ) :
    ∑ j ∈ Finset.range Q, (((2 : ℝ) ^ (j + 1))⁻¹ : ℂ) • B j =
      ((c / 2 : ℝ) : ℂ) • (X₀ - (((2 : ℝ) ^ Q)⁻¹ : ℂ) • residS c B X₀ Q) := by
  induction Q with
  | zero => simp [residS]
  | succ Q ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [residS]
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast
    field_simp
    ring

/-- One step of the residuals: a contraction with an accurate block has a residual of norm at
most `1/2`. -/
lemma residS_step {c : ℝ} (hc : 0 < c) {X B : Op (Fin k)}
    (hB : ‖B - ((c : ℝ) : ℂ) • X‖ ≤ c / 4) :
    ‖(2 : ℂ) • (X - ((c⁻¹ : ℝ) : ℂ) • B)‖ ≤ 1 / 2 := by
  have e : (2 : ℂ) • (X - ((c⁻¹ : ℝ) : ℂ) • B) = ((2 * c⁻¹ : ℝ) : ℂ) • (((c : ℝ) : ℂ) • X - B) := by
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast
    field_simp
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    norm_sub_rev]
  calc 2 * c⁻¹ * ‖B - ((c : ℝ) : ℂ) • X‖ ≤ 2 * c⁻¹ * (c / 4) := by gcongr
    _ = 1 / 2 := by field_simp; ring

/-- **The residuals of accurate blocks are contractions** (the residual bound of Section 3.1, for a
sequence). -/
theorem residS_contr {c : ℝ} (hc : 0 < c) (B : ℕ → Op (Fin k)) {X₀ : Op (Fin k)}
    (hX₀ : ‖X₀‖ ≤ 1) {P : ℕ}
    (hB : ∀ j ≤ P, ‖B j - ((c : ℝ) : ℂ) • residS c B X₀ j‖ ≤ c / 4) :
    (∀ j ≤ P + 1, ‖residS c B X₀ j‖ ≤ 1) ∧ ∀ j ≤ P, ‖residS c B X₀ (j + 1)‖ ≤ 1 / 2 := by
  have half : ∀ j ≤ P, ‖residS c B X₀ (j + 1)‖ ≤ 1 / 2 := fun j hj => residS_step hc (hB j hj)
  refine ⟨fun j hj => ?_, half⟩
  rcases j with _ | j
  · exact hX₀
  · exact (half j (by omega)).trans (by norm_num)

/-- **The program selected by a label**: the program of stage `min (labelDec x) P`. -/
noncomputable def labW (pr : ℕ → Op (Q k a)) (P L : ℕ) (x : Bits (Fin L)) : Op (Q k a) :=
  pr (min (labelDec x) P)

lemma labW_binEnc {pr : ℕ → Op (Q k a)} {P L : ℕ} (hPL : P < 2 ^ L) (s : Bits (Fin P)) :
    labW pr P L (binEnc L (firstOne P s)) = pr (firstOne P s) := by
  have hq : firstOne P s < 2 ^ L := lt_of_le_of_lt (firstOne_le P s) hPL
  unfold labW
  rw [labelDec_binEnc hq, min_eq_left (firstOne_le P s)]

/-- **The block formula for a sequence**: the clean block of the coin selection is
`∑_{j<P} 2^{−j−1} B_j + 2^{−P} B_P`. -/
theorem block_formulaS {pr : ℕ → Op (Q k a)} {P L : ℕ} (hPL : P < 2 ^ L) :
    ((1 / 2 : ℂ) ^ P) • (ιQᴴ * (∑ s : Bits (Fin P), labW pr P L (binEnc L (firstOne P s))) * ιQ) =
      ∑ j ∈ Finset.range P, (((2 : ℝ) ^ (j + 1))⁻¹ : ℂ) • cblk (pr j) +
        ((1 / 2 : ℂ) ^ P) • cblk (pr P) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [labW_binEnc hPL]
  have e : ∀ s : Bits (Fin P), ιQᴴ * pr (firstOne P s) * ιQ = cblk (pr (firstOne P s)) :=
    fun _ => rfl
  simp_rw [e]
  rw [sum_firstOne P (fun j => cblk (pr j)), smul_add, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  have hq' : q < P := Finset.mem_range.1 hq
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  push_cast
  obtain ⟨m, hm⟩ : ∃ m, P = q + 1 + m := ⟨P - q - 1, by omega⟩
  have hm' : P - q - 1 = m := by omega
  rw [hm', hm, pow_add, one_div, inv_pow, inv_pow, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero m (two_ne_zero : (2 : ℂ) ≠ 0)), mul_one]

/-- **The coin selection of a run is within `(c/2) 2^{−P}` of `(c/2) X₀`** (the residual bound and
the first-one weights for a sequence of programs, with the terminal `X_P` in place of the `X_P/2`
of the description): if every stage `j ≤ P` has an accurate block, `‖B_j − c X_j‖ ≤ c/4`. -/
theorem block_closeS {c : ℝ} (hc : 0 < c) {pr : ℕ → Op (Q k a)} {X₀ : Op (Fin k)}
    (hX₀ : ‖X₀‖ ≤ 1) {P L : ℕ} (hP : 1 ≤ P) (hPL : P < 2 ^ L)
    (hB : ∀ j ≤ P, ‖cblk (pr j) - ((c : ℝ) : ℂ) • residS c (fun j => cblk (pr j)) X₀ j‖ ≤ c / 4) :
    ‖((1 / 2 : ℂ) ^ P) • (ιQᴴ * (∑ s : Bits (Fin P), labW pr P L (binEnc L (firstOne P s))) * ιQ) -
        ((c / 2 : ℝ) : ℂ) • X₀‖ ≤ c / 2 * (1 / 2) ^ P := by
  set B : ℕ → Op (Fin k) := fun j => cblk (pr j) with hBdef
  set X := residS c B X₀ with hXdef
  rw [block_formulaS hPL, residS_sum hc B X₀ P]
  have hXP : ‖X P‖ ≤ 1 / 2 := by
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    exact (residS_contr hc B hX₀ hB).2 P' (by omega)
  have hBP : ‖B P - ((c : ℝ) : ℂ) • X P‖ ≤ c / 4 := hB P le_rfl
  have e : ((c / 2 : ℝ) : ℂ) • (X₀ - (((2 : ℝ) ^ P)⁻¹ : ℂ) • X P) + ((1 / 2 : ℂ) ^ P) • B P -
      ((c / 2 : ℝ) : ℂ) • X₀ =
      ((1 / 2 : ℂ) ^ P) • ((B P - ((c : ℝ) : ℂ) • X P) + ((c / 2 : ℝ) : ℂ) • X P) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast
    simp only [one_div, inv_pow]
    ring
  rw [e, norm_smul]
  have hpow : ‖((1 / 2 : ℂ) ^ P)‖ = (1 / 2 : ℝ) ^ P := by rw [norm_pow]; norm_num
  have hc2 : ‖((c / 2 : ℝ) : ℂ)‖ = c / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hpow]
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ P := by positivity
  calc (1 / 2 : ℝ) ^ P * ‖(B P - ((c : ℝ) : ℂ) • X P) + ((c / 2 : ℝ) : ℂ) • X P‖
      ≤ (1 / 2) ^ P * (‖B P - ((c : ℝ) : ℂ) • X P‖ + ‖((c / 2 : ℝ) : ℂ) • X P‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hp0
    _ ≤ (1 / 2) ^ P * (c / 4 + c / 2 * (1 / 2)) := by
        rw [norm_smul, hc2]
        gcongr
    _ = c / 2 * (1 / 2) ^ P := by ring

end Layout

end Graded
