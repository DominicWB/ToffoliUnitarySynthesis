import GradedSynthesis.Sec11.Uni.Collapse
import GradedSynthesis.Sec11.Interface

/-!
# The clean block of the coin-selected family

This is the block of the construction with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md).
Labels are binary encodings of `q ∈ {0, …, P}`. Label `q < P` selects the program compiled for the
residual target `X_q` of Eq. (30) with `R_q = c X_q` (`X₀ = Ū`, `X_{q+1} = 2(X_q − B_q/c)` with the
*actual* blocks `B_q`). Every other label, in particular the all-zero coin string `q = P`, selects
the program compiled for the zero matrix. With the first-one coin weights (Section 9.2) the clean
block is

`F = ∑_{q<P} 2^{-q-1} B_q + 2^{-P} B_⋆ = (c/2)(Ū − 2^{-P} X_P) + 2^{-P} B_⋆`,

where `‖B_⋆‖ ≤ c/4` and `‖X_P‖ ≤ 1/2`. Hence `‖F − (c/2) Ū‖ ≤ (c/2) 2^{-P}`, the bound of
that construction.

**Terminal target.** This construction selects the program for zero on the all-zero coin
string. Its description uses the target `X_P/2`, formalised in `Sec11/Uni/HalfResidual.lean`.
Its block error bound is `(c/4) 2^{-P}`, including at `P = 0`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

/-! ### Binary labels -/

/-- Decoding of a binary label (inverse of `binEnc` below `2^L`). -/
def labelDec {L : ℕ} (x : Bits (Fin L)) : ℕ :=
  (finFunctionFinEquiv (fun i => if x i then (1 : Fin 2) else 0) : ℕ)

lemma labelDec_binEnc {L q : ℕ} (hq : q < 2 ^ L) : labelDec (binEnc L q) = q := by
  have h : (fun i : Fin L => if binEnc L q i then (1 : Fin 2) else 0) =
      finFunctionFinEquiv.symm ⟨q, hq⟩ := by
    funext i
    apply Fin.ext
    rw [finFunctionFinEquiv_symm_apply_val]
    simp only [binEnc, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hb : q / 2 ^ (i : ℕ) % 2 = 1
    · simp [hb]
    · have : q / 2 ^ (i : ℕ) % 2 = 0 := by omega
      simp [hb, this]
  unfold labelDec
  rw [h, Equiv.apply_symm_apply]

namespace Layout

variable {k a : ℕ}

/-- The data embedding `Bits (Fin k) → Bits (Q k a)` with clean work. -/
noncomputable def ιQ : Matrix (Bits (Q k a)) (Bits (Fin k)) ℂ := cleanEmb (Fin k) (Fin a)

lemma ιQ_isometry :
    (ιQ : Matrix (Bits (Q k a)) (Bits (Fin k)) ℂ)ᴴ * (ιQ : Matrix (Bits (Q k a)) (Bits (Fin k)) ℂ) =
      1 :=
  cleanEmb_isometry _ _

variable (prog : Op (Fin k) → Op (Q k a))

/-- The actual clean block of the program compiled for `X`. -/
noncomputable def blk (X : Op (Fin k)) : Op (Fin k) := ιQᴴ * prog X * ιQ

variable (c : ℝ) (Ub : Op (Fin k)) (P L : ℕ)

/-- The residual targets `X_q` (Eq. (30) with `R_q = c X_q`). -/
noncomputable def Xr (q : ℕ) : Op (Fin k) := resid c (blk prog) Ub q

/-- The target assigned to a label: `X_q` for `q < P`, the zero matrix otherwise. -/
noncomputable def tgt (x : Bits (Fin L)) : Op (Fin k) :=
  if labelDec x < P then Xr prog c Ub (labelDec x) else 0

/-- The program selected by the coin string `s`. -/
noncomputable def Ms (s : Bits (Fin P)) : Op (Q k a) :=
  prog (tgt prog c Ub P L (binEnc L (firstOne P s)))

/-- The block for the label position `q`. -/
noncomputable def gq (q : ℕ) : Op (Fin k) :=
  if q < P then blk prog (Xr prog c Ub q) else blk prog 0

variable {prog c Ub P L}

lemma block_Ms (hPL : P < 2 ^ L) (s : Bits (Fin P)) :
    ιQᴴ * Ms prog c Ub P L s * ιQ = gq prog c Ub P (firstOne P s) := by
  have hq : firstOne P s < 2 ^ L := lt_of_le_of_lt (firstOne_le P s) hPL
  simp only [Ms, tgt, gq, labelDec_binEnc hq]
  split_ifs <;> rfl

/-- The targets are contractions. -/
lemma norm_tgt_le (hc : 0 < c) (hprog : ∀ X : Op (Fin k), ‖X‖ ≤ 1 →
      ‖blk prog X - ((c : ℝ) : ℂ) • X‖ ≤ c / 4) (hUb : ‖Ub‖ ≤ 1) (x : Bits (Fin L)) :
    ‖tgt prog c Ub P L x‖ ≤ 1 := by
  unfold tgt
  split_ifs
  · exact (residual_telescope hc (blk prog) hprog Ub hUb).1 _
  · simp

/-- **The block formula.** -/
theorem block_formula (hP : 1 ≤ P) (hPL : P < 2 ^ L) :
    ((1 / 2 : ℂ) ^ P) • (ιQᴴ * (∑ s, Ms prog c Ub P L s) * ιQ) =
      ∑ q ∈ Finset.range P, (((2 : ℝ) ^ (q + 1))⁻¹ : ℂ) • blk prog (Xr prog c Ub q) +
        ((1 / 2 : ℂ) ^ P) • blk prog 0 := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [block_Ms hPL]
  rw [sum_firstOne P (gq prog c Ub P), smul_add, Finset.smul_sum]
  have hgP : gq prog c Ub P P = blk prog 0 := by simp [gq]
  rw [hgP]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  have hq' : q < P := Finset.mem_range.1 hq
  have hg : gq prog c Ub P q = blk prog (Xr prog c Ub q) := by simp [gq, hq']
  rw [hg, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  push_cast
  obtain ⟨m, hm⟩ : ∃ m, P = q + 1 + m := ⟨P - q - 1, by omega⟩
  have hm' : P - q - 1 = m := by omega
  rw [hm', hm, pow_add, one_div, inv_pow, inv_pow, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero m (two_ne_zero : (2 : ℂ) ≠ 0)), mul_one]

/-- **The block is within `(c/2) 2^{-P}` of `(c/2) Ū`.** -/
theorem block_close (hc : 0 < c)
    (hprog : ∀ X : Op (Fin k), ‖X‖ ≤ 1 → ‖blk prog X - ((c : ℝ) : ℂ) • X‖ ≤ c / 4)
    (hUb : ‖Ub‖ ≤ 1) (hP : 1 ≤ P) (hPL : P < 2 ^ L) :
    ‖((1 / 2 : ℂ) ^ P) • (ιQᴴ * (∑ s, Ms prog c Ub P L s) * ιQ) - ((c / 2 : ℝ) : ℂ) • Ub‖ ≤
      c / 2 * (1 / 2) ^ P := by
  obtain ⟨-, hhalf, htel⟩ := residual_telescope hc (blk prog) hprog Ub hUb
  rw [block_formula hP hPL]
  have hT := htel P
  simp only [Xr] at hT ⊢
  rw [hT]
  have hXP : ‖resid c (blk prog) Ub P‖ ≤ 1 / 2 := by
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    exact hhalf P'
  have hB0 : ‖blk prog 0‖ ≤ c / 4 := by
    have := hprog 0 (by simp)
    simpa using this
  have e : ((c / 2 : ℝ) : ℂ) • (Ub - (((2 : ℝ) ^ P)⁻¹ : ℂ) • resid c (blk prog) Ub P) +
      ((1 / 2 : ℂ) ^ P) • blk prog 0 - ((c / 2 : ℝ) : ℂ) • Ub =
      ((1 / 2 : ℂ) ^ P) • blk prog 0 -
        ((c / 2 : ℝ) : ℂ) • ((((2 : ℝ) ^ P)⁻¹ : ℂ) • resid c (blk prog) Ub P) := by
    rw [smul_sub]; abel
  rw [e]
  have hpow : ‖((1 / 2 : ℂ) ^ P)‖ = (1 / 2 : ℝ) ^ P := by
    rw [norm_pow]; norm_num
  have hinv : ‖((((2 : ℝ) ^ P)⁻¹ : ℝ) : ℂ)‖ = (1 / 2 : ℝ) ^ P := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_pow]
  have hc2 : ‖((c / 2 : ℝ) : ℂ)‖ = c / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ P := by positivity
  calc ‖((1 / 2 : ℂ) ^ P) • blk prog 0 -
        ((c / 2 : ℝ) : ℂ) • ((((2 : ℝ) ^ P)⁻¹ : ℂ) • resid c (blk prog) Ub P)‖
      ≤ ‖((1 / 2 : ℂ) ^ P) • blk prog 0‖ +
        ‖((c / 2 : ℝ) : ℂ) • ((((2 : ℝ) ^ P)⁻¹ : ℂ) • resid c (blk prog) Ub P)‖ := norm_sub_le _ _
    _ = (1 / 2) ^ P * ‖blk prog 0‖ + c / 2 * ((1 / 2) ^ P * ‖resid c (blk prog) Ub P‖) := by
        rw [norm_smul, norm_smul, norm_smul, hpow, hc2]
        congr 2
        rw [show ((((2 : ℝ) ^ P)⁻¹ : ℂ)) = ((((2 : ℝ) ^ P)⁻¹ : ℝ) : ℂ) by push_cast; rfl, hinv]
    _ ≤ (1 / 2) ^ P * (c / 4) + c / 2 * ((1 / 2) ^ P * (1 / 2)) := by
        gcongr
    _ = c / 2 * (1 / 2) ^ P := by ring

end Layout

end Graded
