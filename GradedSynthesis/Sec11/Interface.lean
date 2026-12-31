import GradedSynthesis.Endpoint
import GradedSynthesis.Prob.RandMat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The fixed-accuracy compiler with the amplitude `c = 2 sin(π/(2·3^k))`

This is the interface of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md); the corresponding statement of the paper is Proposition 3.1.

**Amplitude and dimension threshold.**
The interface `FixedAccuracyCompiler` uses the accuracy and work clauses of that construction's
fixed-accuracy proposition. It specifies a **fixed integer `k ≥ 1`** and a **dyadic threshold
`d₀ = 2^{q₀}`**, neither depending on the target or on the requested accuracy, such that for every
dyadic `d ≥ d₀` and every contraction `X` the phase-specified program `V_X` of the common public
template satisfies `‖Jᴴ V_X J - cX‖ ≤ c/4` with `c = cAmp k = 2 sin(π/(2·3^k))`. The schedule of
that construction justifies this order of choices: `k` is chosen large enough that `c = cAmp k`
meets the smallness conditions of the schedule (`cAmp_le`: `cAmp k ≤ π/3^k → 0`), and then `d₀`.

The interface also records the coherent selection of any finite family of these programs,
forward and actual adjoint, with cost `O(d√m)` (as in Proposition 3.1, Eq. (43)).

Proved here (independently of the construction):
* `sin_iter`, `cubic_iter_cAmp`: `k` rounds of `f(x) = 3x - 4x³` take `c/2` to `1` exactly, and
  `k - 1` rounds take it to `1/2` (`f(sin θ) = sin 3θ`);
* `cubic_unitary`: `f(sin θ · U) = sin 3θ · U` for unitary `U` (`f(B) = 3B - 4BBᴴB`);
* `residual_telescope` (Eqs. (31) and (33) with `R_q = c X_q`): the dyadic residuals of the *actual*
  blocks telescope, `∑_{q<P} 2^{-q-1} B_q = (c/2)(U - 2^{-P} X_P)` with `‖X_P‖ ≤ 1/2`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

/-- The root amplitude `c = 2 sin(π/(2·3^k))`. -/
noncomputable def cAmp (k : ℕ) : ℝ := 2 * Real.sin (Real.pi / (2 * 3 ^ k))

lemma cAmp_angle_pos (k : ℕ) : 0 < Real.pi / (2 * 3 ^ k) := by positivity

lemma cAmp_angle_le (k : ℕ) : Real.pi / (2 * 3 ^ k) ≤ Real.pi / 2 := by
  have : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
  linarith

lemma cAmp_pos (k : ℕ) : 0 < cAmp k := by
  unfold cAmp
  have h := cAmp_angle_pos k
  have h2 : Real.pi / (2 * 3 ^ k) < Real.pi := by
    have := cAmp_angle_le k; linarith [Real.pi_pos]
  have := Real.sin_pos_of_pos_of_lt_pi h h2
  linarith

/-- `cAmp k ≤ π / 3^k`: the amplitudes tend to zero. -/
lemma cAmp_le (k : ℕ) : cAmp k ≤ Real.pi / 3 ^ k := by
  unfold cAmp
  have := Real.sin_le (cAmp_angle_pos k).le
  have e : 2 * (Real.pi / (2 * 3 ^ k)) = Real.pi / 3 ^ k := by field_simp
  linarith

lemma cAmp_le_one {k : ℕ} (hk : 2 ≤ k) : cAmp k ≤ 1 := by
  refine (cAmp_le k).trans ?_
  have h9 : (9 : ℝ) ≤ 3 ^ k := by
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
  rw [div_le_one (by positivity)]
  linarith [Real.pi_le_four]

/-- The cubic map of one amplification round, on amplitudes. -/
noncomputable def cubic (x : ℝ) : ℝ := 3 * x - 4 * x ^ 3

lemma sin_iter (θ : ℝ) : ∀ j : ℕ, cubic^[j] (Real.sin θ) = Real.sin (3 ^ j * θ)
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', sin_iter θ j, cubic, ← Real.sin_three_mul]
    congr 1
    ring

/-- **`k` cubic rounds take the ideal amplitude `c/2` to one**, and `k - 1` rounds to `1/2`. -/
theorem cubic_iter_cAmp (k : ℕ) (hk : 1 ≤ k) :
    cubic^[k] (cAmp k / 2) = 1 ∧ cubic^[k - 1] (cAmp k / 2) = 1 / 2 := by
  have h2 : cAmp k / 2 = Real.sin (Real.pi / (2 * 3 ^ k)) := by unfold cAmp; ring
  rw [h2, sin_iter, sin_iter]
  constructor
  · have : (3 : ℝ) ^ k * (Real.pi / (2 * 3 ^ k)) = Real.pi / 2 := by field_simp
    rw [this, Real.sin_pi_div_two]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have : (3 : ℝ) ^ (j + 1 - 1) * (Real.pi / (2 * 3 ^ (j + 1))) = Real.pi / 6 := by
      rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
    rw [this, Real.sin_pi_div_six]

/-- The cubic map on blocks: `f(B) = 3B - 4BBᴴB` (the clean block of `-V S Vᴴ S V`). -/
noncomputable def cubicM {n : Type*} [Fintype n] (B : Matrix n n ℂ) : Matrix n n ℂ :=
  (3 : ℂ) • B - (4 : ℂ) • (B * Bᴴ * B)

/-- `f(sin θ · U) = sin 3θ · U` for unitary `U`. -/
theorem cubic_unitary {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (s : ℝ) :
    cubicM (((s : ℝ) : ℂ) • U) = ((cubic s : ℝ) : ℂ) • U := by
  have hUU : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact (Matrix.mem_unitaryGroup_iff).1 hU
  have hB : (((s : ℝ) : ℂ) • U) * (((s : ℝ) : ℂ) • U)ᴴ * (((s : ℝ) : ℂ) • U) =
      (((s ^ 3 : ℝ)) : ℂ) • U := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUU, Matrix.one_mul]
    congr 1; push_cast; ring
  unfold cubicM cubic
  rw [hB, smul_smul, smul_smul, ← sub_smul]
  congr 1; push_cast; ring

/-! ### Eqs. (31) and (33): dyadic residuals of actual blocks -/

/-- The residual sequence `X₀ = U`, `X_{q+1} = 2 (X_q - B_q / c)` of actual blocks
`B_q = blkOf X_q`. -/
noncomputable def resid {n : Type*} [Fintype n] (c : ℝ) (blkOf : Matrix n n ℂ → Matrix n n ℂ)
    (U : Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => U
  | q + 1 => (2 : ℂ) • (resid c blkOf U q - ((c⁻¹ : ℝ) : ℂ) • blkOf (resid c blkOf U q))

/-- **Eqs. (31) and (33)** (with `R_q = c X_q`): if every contraction `X` has a program whose
actual block is within `c/4` of `cX`, the residuals stay contractions and the actual blocks
telescope. -/
theorem residual_telescope {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : 0 < c)
    (blkOf : Matrix n n ℂ → Matrix n n ℂ)
    (hblk : ∀ X : Matrix n n ℂ, ‖X‖ ≤ 1 → ‖blkOf X - ((c : ℝ) : ℂ) • X‖ ≤ c / 4)
    (U : Matrix n n ℂ) (hU : ‖U‖ ≤ 1) :
    (∀ q, ‖resid c blkOf U q‖ ≤ 1) ∧ (∀ q, ‖resid c blkOf U (q + 1)‖ ≤ 1 / 2) ∧
    ∀ P : ℕ, ∑ q ∈ Finset.range P, (((2 : ℝ) ^ (q + 1))⁻¹ : ℂ) • blkOf (resid c blkOf U q) =
      ((c / 2 : ℝ) : ℂ) • (U - (((2 : ℝ) ^ P)⁻¹ : ℂ) • resid c blkOf U P) := by
  -- one step: a contraction gives a residual of norm at most `1/2`
  have step : ∀ X : Matrix n n ℂ, ‖X‖ ≤ 1 →
      ‖(2 : ℂ) • (X - ((c⁻¹ : ℝ) : ℂ) • blkOf X)‖ ≤ 1 / 2 := by
    intro X hX
    have e : (2 : ℂ) • (X - ((c⁻¹ : ℝ) : ℂ) • blkOf X) =
        ((2 * c⁻¹ : ℝ) : ℂ) • (((c : ℝ) : ℂ) • X - blkOf X) := by
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      push_cast
      field_simp
    rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      norm_sub_rev]
    calc 2 * c⁻¹ * ‖blkOf X - ((c : ℝ) : ℂ) • X‖ ≤ 2 * c⁻¹ * (c / 4) := by
          gcongr; exact hblk X hX
      _ = 1 / 2 := by field_simp; ring
  have hall : ∀ q, ‖resid c blkOf U q‖ ≤ 1 := by
    intro q
    induction q with
    | zero => exact hU
    | succ q ih => exact (step _ ih).trans (by norm_num)
  refine ⟨hall, fun q => step _ (hall q), fun P => ?_⟩
  induction P with
  | zero => simp [resid]
  | succ P ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [resid]
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast
    field_simp
    ring

/-! ### The interface -/

/-- **Accuracy and work, with the two directions of the coherent selection** (as in
Proposition 3.1). There are a fixed `k ≥ 1` and a dyadic threshold `d₀ = 2^{q₀}` such that, with
`c = cAmp k = 2 sin(π/(2·3^k))`:

* for every data wire set `D` (dimension `d = 2^{|D|} ≥ d₀`) there is one public template of
  persistent work `work |D|` (fixed before any target is chosen), and for every contraction `X`
  a phase-specified program with logical unitary `prog D X`, whose actual clean block satisfies
  `‖Jᴴ (prog D X) J - cX‖ ≤ c/4` (`prog_close`, as in Eq. (42));
* (the coherent selection) for every label width `L` and every family of contraction targets,
  forward and actual-adjoint circuits implement the coherent selection `∑ₓ |x⟩⟨x| ⊗ prog D X_x`
  in the phase-specified sense, with worst-record non-Clifford count and total width at most
  `C₀ d √m` (`m = 2^L`).

Neither `k` nor `q₀` depends on the target or on the accuracy. -/
structure FixedAccuracyCompiler : Type 1 where
  k : ℕ
  one_le_k : 1 ≤ k
  q₀ : ℕ
  C₀ : ℝ
  work : ℕ → ℕ
  work_le : ∀ q, (work q : ℝ) ≤ C₀ * 2 ^ q
  prog : ∀ (D : Type) [Fintype D] [DecidableEq D],
    Matrix (Bits D) (Bits D) ℂ → Op (D ⊕ Fin (work (Fintype.card D)))
  prog_unitary : ∀ (D : Type) [Fintype D] [DecidableEq D] (X : Matrix (Bits D) (Bits D) ℂ),
    prog D X ∈ Matrix.unitaryGroup (Bits (D ⊕ Fin (work (Fintype.card D)))) ℂ
  prog_close : ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
    ∀ X : Matrix (Bits D) (Bits D) ℂ, ‖X‖ ≤ 1 →
      ‖(cleanEmb D (Fin (work (Fintype.card D))))ᴴ * prog D X *
          cleanEmb D (Fin (work (Fintype.card D))) - ((cAmp k : ℝ) : ℂ) • X‖ ≤ cAmp k / 4
  family : ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
    ∀ (L : ℕ) (tgt : Bits (Fin L) → Matrix (Bits D) (Bits D) ℂ), (∀ x, ‖tgt x‖ ≤ 1) →
    ∃ (t : ℕ) (cf ca : Circ ((Fin L ⊕ (D ⊕ Fin (work (Fintype.card D)))) ⊕ Fin t)),
      Implements cf (cleanEmb (Fin L ⊕ (D ⊕ Fin (work (Fintype.card D)))) (Fin t))
        (selectOp fun x => prog D (tgt x)) ∧
      Implements ca (cleanEmb (Fin L ⊕ (D ⊕ Fin (work (Fintype.card D)))) (Fin t))
        (selectOp fun x => prog D (tgt x))ᴴ ∧
      (cf.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
      (ca.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
      (Fintype.card ((Fin L ⊕ (D ⊕ Fin (work (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
        C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L))

end Graded
