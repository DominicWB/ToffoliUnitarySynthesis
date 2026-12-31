import GradedSynthesis.Closures.BitMachine.Language.BitWhile
import GradedSynthesis.Closures.BitMachine.Language.Codecs
import GradedSynthesis.Closures.BitMachine.Language.BitLib
import GradedSynthesis.Closures.BitMachine.Language.DyadicMach
import GradedSynthesis.Closures.BitMachine.Compiler.PSDMath
import GradedSynthesis.Closures.BitMachine.Compiler.BlockAndSine
import GradedSynthesis.Analysis.RootTest
import GradedSynthesis.Precision.Scale
import GradedSynthesis.Round.Schedule
import GradedSynthesis.Round.Final

/-!
# Certified `BitWhile` exact Faddeev–LeVerrier PSD, operator-norm, root, and child-envelope tests

Provides composable, register-framed `BitWhile.DetProg` subroutines with proved `DetSpec`
correctness and explicit polynomial bit-cost bounds for exact Section 8 certification:

* `progRealLiftNeg`: clears denominators for a dyadic matrix `Y` and rational threshold `aNum / aDen`
  (`0 ≤ aNum`, `0 < aDen`) to construct `-CompilerMath.dyadicDefectInt (aNum / aDen) e Yr Yi`.
* `progFaddeevLeVerrierPSD`: executes exact integer Faddeev–LeVerrier (`M_1 = A`,
  `c_k = -tr(M_k) / k`, `M_{k+1} = A (M_k + c_k I)`) using `progIntMatMul`, `progIntMatTrace`,
  and `CompilerMath.fl_natAbs_lt_two_pow`, returning `1` iff every `flCoeffs A k` is nonnegative.
* `progOpNormSqTest`: exact decision procedure for `‖Y.toMat‖^2 ≤ aNum / aDen` via
  `CompilerMath.dyadic_norm_sq_le_iff_flCoeffs_nonneg`.
* `progRootTest`: exact decision procedure for `Graded.rootAcc Graded.Precision.cRad (B - A)`
  (`‖B.toMat - A.toMat‖ ≤ 2^{-12}`).
* `progChildEnvTest`: exact decision procedure for both absolute child envelopes
  (`‖T_c‖ ≤ Round.aS l h` and `Round.tau ((Round.shp l).dim h) T_c ≤ Round.tauS l h`).
-/

open Matrix Graded.BitWhile
open scoped BigOperators Matrix.Norms.L2Operator Graded.BitWhile

set_option linter.unusedSectionVars false

namespace Graded.CompileV3

/-! ### Section 1: Pure mathematical bridges and `evalExpr` / bit-width helpers -/

/-- Boolean flag convention: `v` is `1` or `0`, and `v = 1` iff `P` holds. -/
def IsBoolFlag (v : Val) (P : Prop) : Prop :=
  (v = .int 1 ∨ v = .int 0) ∧ (v = .int 1 ↔ P)

lemma IsBoolFlag.iff {v : Val} {P Q : Prop} (h : IsBoolFlag v P) (heq : P ↔ Q) :
    IsBoolFlag v Q :=
  ⟨h.1, h.2.trans heq⟩

lemma IsBoolFlag.toBool_eq_true_iff {v : Val} {P : Prop} (h : IsBoolFlag v P) :
    v.toBool = true ↔ P := by
  rcases h.1 with rfl | rfl
  · simp [Val.toBool, ← h.2]
  · simp [Val.toBool, ← h.2]

lemma IsBoolFlag.eq_zero_iff {v : Val} {P : Prop} (h : IsBoolFlag v P) :
    v = .int 0 ↔ ¬ P := by
  rcases h.1 with rfl | rfl
  · simp [← h.2]
  · simp [← h.2]

lemma IsBoolFlag.bitLen_le {v : Val} {P : Prop} (h : IsBoolFlag v P) :
    v.bitLen ≤ 3 := by
  rcases h.1 with rfl | rfl
  · change (1 : ℕ).size + 2 ≤ 3
    rw [nat_size_one]
  · simp

private lemma detSpec_seq_frame {s₁ s₂ : DetProg}
    {P₁ P₂ P₃ : (ℕ → Val) → Prop} {B₁ B₂ : ℕ}
    (h₁ : DetSpec s₁ P₁ (fun _ e' => P₂ e') (fun _ => B₁))
    (h₂ : DetSpec s₂ P₂ (fun _ e' => P₃ e') (fun _ => B₂)) :
    DetSpec (s₁ ;; s₂) P₁ (fun _ e' => P₃ e') (fun _ => 1 + B₁ + B₂) :=
  detSpec_seq_const h₁ h₂ (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)

private lemma partialRow_valOfFinVec_eq {α : Type*} {n k : ℕ} (enc : α → Val) (f : Fin n → α)
    (hk : k ≤ n) (heq : k = n) :
    partialRow (fun j => enc (f j)) k hk = valOfFinVec enc f := by
  subst heq
  exact partialRow_valOfFinVec enc f

private lemma evalExpr_eq_nat (env : ℕ → Val) (e₁ e₂ : Expr) (a b : ℕ)
    (h₁ : (evalExpr env e₁).1 = valOfNat a) (h₂ : (evalExpr env e₂).1 = valOfNat b) :
    (evalExpr env (.eq e₁ e₂)).1 = (if a = b then .int 1 else .int 0) ∧
    (evalExpr env (.eq e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfNat a).bitLen + (valOfNat b).bitLen := by
  simp only [evalExpr, h₁, h₂, valOfNat]
  refine ⟨?_, trivial⟩
  by_cases hab : a = b
  · subst hab; simp
  · have hne : (Val.int (a : ℤ)) ≠ Val.int (b : ℤ) := by
      intro h; injection h with h'; exact hab (by omega)
    simp [hab, hne]

private lemma evalExpr_mod_nat (env : ℕ → Val) (e₁ e₂ : Expr) (a b : ℕ)
    (h₁ : (evalExpr env e₁).1 = valOfNat a) (h₂ : (evalExpr env e₂).1 = valOfNat b) :
    (evalExpr env (.mod e₁ e₂)).1 = valOfNat (a % b) ∧
    (evalExpr env (.mod e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfNat a).bitLen * (valOfNat b).bitLen := by
  simp only [evalExpr, h₁, h₂, valOfNat]
  exact ⟨rfl, trivial⟩

private lemma evalExpr_shiftL_nat (env : ℕ → Val) (e₁ e₂ : Expr) (a k : ℕ)
    (h₁ : (evalExpr env e₁).1 = valOfNat a) (h₂ : (evalExpr env e₂).1 = valOfNat k) :
    (evalExpr env (.shiftL e₁ e₂)).1 = valOfNat (a * 2 ^ k) ∧
    (evalExpr env (.shiftL e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfNat a).bitLen + k + 1 := by
  simp only [evalExpr, h₁, h₂, valOfNat, Int.toNat_natCast]
  exact ⟨by push_cast; rfl, trivial⟩

private lemma evalExpr_get_valOfTriple_0 (env : ℕ → Val) (e : Expr) (v₀ v₁ v₂ : Val)
    (hx : (evalExpr env e).1 = valOfTriple v₀ v₁ v₂) :
    (evalExpr env (.get e (.const 0))).1 = v₀ ∧
    (evalExpr env (.get e (.const 0))).2 = (evalExpr env e).2 + (valOfTriple v₀ v₁ v₂).bitLen + 4 := by
  unfold valOfTriple at hx ⊢
  have h0 : (evalExpr env (.const 0)).1 = valOfNat 0 := rfl
  obtain ⟨hv, hc⟩ := evalExpr_get_arr env e (.const 0) [v₀, v₁, v₂] 0 hx h0
  refine ⟨hv, ?_⟩
  rw [hc]
  simp only [evalExpr, bitLen_valOfNat, Nat.size_zero, Int.natAbs_zero, zero_add]
  omega

private lemma evalExpr_get_valOfTriple_1 (env : ℕ → Val) (e : Expr) (v₀ v₁ v₂ : Val)
    (hx : (evalExpr env e).1 = valOfTriple v₀ v₁ v₂) :
    (evalExpr env (.get e (.const 1))).1 = v₁ ∧
    (evalExpr env (.get e (.const 1))).2 = (evalExpr env e).2 + (valOfTriple v₀ v₁ v₂).bitLen + 6 := by
  unfold valOfTriple at hx ⊢
  have h1 : (evalExpr env (.const 1)).1 = valOfNat 1 := rfl
  obtain ⟨hv, hc⟩ := evalExpr_get_arr env e (.const 1) [v₀, v₁, v₂] 1 hx h1
  refine ⟨hv, ?_⟩
  rw [hc]
  have h1s : (1 : ℕ).size = 1 := nat_size_one
  have h1a : (1 : ℤ).natAbs = 1 := rfl
  simp only [evalExpr, bitLen_valOfNat, h1a, h1s]
  omega

private lemma evalExpr_get_valOfTriple_2 (env : ℕ → Val) (e : Expr) (v₀ v₁ v₂ : Val)
    (hx : (evalExpr env e).1 = valOfTriple v₀ v₁ v₂) :
    (evalExpr env (.get e (.const 2))).1 = v₂ ∧
    (evalExpr env (.get e (.const 2))).2 = (evalExpr env e).2 + (valOfTriple v₀ v₁ v₂).bitLen + 8 := by
  unfold valOfTriple at hx ⊢
  have h2 : (evalExpr env (.const 2)).1 = valOfNat 2 := rfl
  obtain ⟨hv, hc⟩ := evalExpr_get_arr env e (.const 2) [v₀, v₁, v₂] 2 hx h2
  refine ⟨hv, ?_⟩
  rw [hc]
  have h2s : (2 : ℕ).size = 2 := nat_size_two
  have h2a : (2 : ℤ).natAbs = 2 := rfl
  simp only [evalExpr, bitLen_valOfNat, h2a, h2s]
  omega

private lemma bitLen_valOfDyadicRow_le_aux {N : ℕ} (row : Fin N → DyadicC) {b : ℕ}
    (hb : ∀ j : Fin N, (row j).coordBitLen ≤ b) :
    (valOfFinVec valOfDyadicC row).bitLen ≤ 1 + N * (3 * b + 8) := by
  have h := bitLen_valOfFinVec_le (enc := valOfDyadicC) (f := row) (B := 3 * b + 7)
    (fun j => le_trans (bitLen_valOfDyadicC_le (row j)) (by have := hb j; omega))
  simpa [show 1 + (3 * b + 7) = 3 * b + 8 by omega] using h

private lemma bitLen_valOfDyadicMat_bound_aux {N : ℕ} (M : DyadicMat N) {b : ℕ}
    (hb : M.maxBitLen ≤ b) :
    (valOfDyadicMat M).bitLen ≤ 1 + 2 * N + N * N * (3 * b + 8) := by
  have h := bitLen_valOfDyadicMat_le M
  have h2 : N * N * (3 * M.maxBitLen + 8) ≤ N * N * (3 * b + 8) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private lemma sum_fin_int_size_le {k : ℕ} (f : Fin k → ℤ) {w : ℕ}
    (hf : ∀ t : Fin k, (f t).natAbs.size ≤ w) :
    (∑ t : Fin k, f t).natAbs.size ≤ k.size + w := by
  apply Nat.size_le.mpr
  have h1 : (∑ t : Fin k, f t).natAbs ≤ ∑ t : Fin k, (f t).natAbs := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      exact le_trans (Int.natAbs_add_le _ _)
        (Nat.add_le_add_right (ih _ (fun t => hf t.castSucc)) _)
  have h2 : ∑ t : Fin k, (f t).natAbs ≤ k * (2 ^ w - 1) := by
    have hle : ∀ t : Fin k, (f t).natAbs ≤ 2 ^ w - 1 := fun t => by
      have := Nat.size_le.mp (hf t); omega
    calc ∑ t : Fin k, (f t).natAbs ≤ ∑ _t : Fin k, (2 ^ w - 1) :=
          Finset.sum_le_sum fun t _ => hle t
      _ = k * (2 ^ w - 1) := by simp
  have h3 : k * (2 ^ w - 1) < 2 ^ (k.size + w) := by
    rw [pow_add]
    have hk : k < 2 ^ k.size := nat_lt_two_pow_size k
    have hw : 2 ^ w - 1 < 2 ^ w := by have : 1 ≤ 2 ^ w := Nat.one_le_two_pow; omega
    calc k * (2 ^ w - 1) ≤ k * 2 ^ w := Nat.mul_le_mul_left k (Nat.sub_le _ _)
      _ < 2 ^ k.size * 2 ^ w := Nat.mul_lt_mul_of_pos_right hk (by positivity)
  omega

lemma intMatMaxBits_le_iff {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intMatMaxBits A ≤ b ↔ ∀ i j, (A i j).natAbs.size ≤ b := by
  unfold intMatMaxBits
  constructor
  · intro h i j
    exact le_trans (Finset.le_sup (f := fun p : Fin m × Fin n => (A p.1 p.2).natAbs.size)
      (Finset.mem_univ (i, j))) h
  · intro h
    exact Finset.sup_le fun p _ => h p.1 p.2

lemma intMatMaxBits_transpose {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    intMatMaxBits A.transpose = intMatMaxBits A := by
  apply le_antisymm
  · rw [intMatMaxBits_le_iff]; intro i j; exact natAbs_size_le_intMatMaxBits A j i
  · rw [intMatMaxBits_le_iff]; intro i j; exact natAbs_size_le_intMatMaxBits A.transpose j i

lemma intMatMaxBits_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    intMatMaxBits (A + B) ≤ max (intMatMaxBits A) (intMatMaxBits B) + 1 := by
  rw [intMatMaxBits_le_iff]; intro i j
  simp only [Matrix.add_apply]
  have h1 := int_natAbs_add_size_le (A i j) (B i j)
  have h2 := natAbs_size_le_intMatMaxBits A i j
  have h3 := natAbs_size_le_intMatMaxBits B i j
  omega

lemma intMatMaxBits_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    intMatMaxBits (A - B) ≤ max (intMatMaxBits A) (intMatMaxBits B) + 1 := by
  rw [intMatMaxBits_le_iff]; intro i j
  simp only [Matrix.sub_apply]
  have h1 := int_natAbs_sub_size_le (A i j) (B i j)
  have h2 := natAbs_size_le_intMatMaxBits A i j
  have h3 := natAbs_size_le_intMatMaxBits B i j
  omega

lemma intMatMaxBits_scale_le {m n : ℕ} (c : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    intMatMaxBits (c • A) ≤ c.natAbs.size + intMatMaxBits A := by
  rw [intMatMaxBits_le_iff]; intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  have h1 := int_natAbs_mul_size_le c (A i j)
  have h2 := natAbs_size_le_intMatMaxBits A i j
  omega

lemma intMatMaxBits_mul_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) :
    intMatMaxBits (A * B) ≤ m.size + intMatMaxBits A + intMatMaxBits B := by
  rw [intMatMaxBits_le_iff]; intro i j
  rw [Matrix.mul_apply]
  have h := sum_fin_int_size_le (fun k : Fin m => A i k * B k j)
    (w := intMatMaxBits A + intMatMaxBits B) (fun k => by
      have hm := int_natAbs_mul_size_le (A i k) (B k j)
      have ha := natAbs_size_le_intMatMaxBits A i k
      have hb := natAbs_size_le_intMatMaxBits B k j
      omega)
  omega

lemma intMatMaxBits_addDiag_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (c : ℤ) :
    intMatMaxBits (A + c • (1 : Matrix (Fin m) (Fin m) ℤ)) ≤
      max (intMatMaxBits A) c.natAbs.size + 1 := by
  rw [intMatMaxBits_le_iff]; intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    have h1 := int_natAbs_add_size_le (A i i) c
    have h2 := natAbs_size_le_intMatMaxBits A i i
    omega
  · simp only [hij, ↓reduceIte, mul_zero, add_zero]
    have h2 := natAbs_size_le_intMatMaxBits A i j
    omega

lemma trace_natAbs_size_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    (Matrix.trace A).natAbs.size ≤ m.size + intMatMaxBits A := by
  simpa [Matrix.trace, Matrix.diag] using
    sum_fin_int_size_le (fun i : Fin m => A i i) (w := intMatMaxBits A)
      (fun i => natAbs_size_le_intMatMaxBits A i i)

/-- Common exponent of an aligned `DyadicMat`. -/
def dyadicMatExp {m : ℕ} (Y : DyadicMat m) : ℕ := matMaxExp Y

/-- Integer real-part matrix of `matAlignD Y`. -/
def dyadicMatRe {m : ℕ} (Y : DyadicMat m) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => (matAlignD Y i j).re

/-- Integer imaginary-part matrix of `matAlignD Y`. -/
def dyadicMatIm {m : ℕ} (Y : DyadicMat m) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => (matAlignD Y i j).im

lemma ofDyadicIntMat_dyadicMat {m : ℕ} (Y : DyadicMat m) :
    CompilerMath.ofDyadicIntMat (dyadicMatExp Y) (dyadicMatRe Y) (dyadicMatIm Y) = Y.toMat := by
  ext i j
  have h1 : (matAlignD Y).toMat i j = Y.toMat i j := congrFun (congrFun (matAlignD_toMat Y) i) j
  rw [← h1]
  simp only [CompilerMath.ofDyadicIntMat, dyadicMatExp, dyadicMatRe, dyadicMatIm,
    Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
    DyadicMat.toMat, DyadicC.toComplex, matAlignD_e Y i j]
  rw [div_eq_inv_mul, mul_comm Complex.I]

lemma intMatMaxBits_dyadicMatRe_le {m : ℕ} (Y : DyadicMat m) :
    intMatMaxBits (dyadicMatRe Y) ≤ 2 * Y.maxBitLen := by
  rw [intMatMaxBits_le_iff]; intro i j
  have h1 : (matAlignD Y i j).re.natAbs.size + 1 ≤ (matAlignD Y i j).coordBitLen :=
    dyadicC_re_size_le _
  have h2 := (matAlignD Y).coordBitLen_le_maxBitLen i j
  have h3 := matAlignD_maxBitLen_le Y
  dsimp only [dyadicMatRe, Matrix.of_apply]
  omega

lemma intMatMaxBits_dyadicMatIm_le {m : ℕ} (Y : DyadicMat m) :
    intMatMaxBits (dyadicMatIm Y) ≤ 2 * Y.maxBitLen := by
  rw [intMatMaxBits_le_iff]; intro i j
  have h1 : (matAlignD Y i j).im.natAbs.size + 1 ≤ (matAlignD Y i j).coordBitLen :=
    dyadicC_im_size_le _
  have h2 := (matAlignD Y).coordBitLen_le_maxBitLen i j
  have h3 := matAlignD_maxBitLen_le Y
  dsimp only [dyadicMatIm, Matrix.of_apply]
  omega

/-- Exact rational numerator/denominator reduction via `Nat.gcd` for `0 ≤ aNum`, `0 < aDen`. -/
lemma rat_num_den_of_gcd {aNum aDen : ℤ} (hN : 0 ≤ aNum) (hD : 0 < aDen) :
    let g : ℕ := Nat.gcd aNum.natAbs aDen.natAbs
    let a : ℚ := (aNum : ℚ) / (aDen : ℚ)
    a.num = aNum / (g : ℤ) ∧
    (a.den : ℤ) = aDen / (g : ℤ) ∧
    0 ≤ a ∧
    a.num.natAbs.size ≤ aNum.natAbs.size ∧
    a.den.size ≤ aDen.natAbs.size := by
  intro g a
  have hDabs : 0 < aDen.natAbs := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_right aNum.natAbs hDabs
  set p : ℕ := aNum.natAbs / g
  set q : ℕ := aDen.natAbs / g
  have hgp : g * p = aNum.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgq : g * q = aDen.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 => by
    rw [hq0, mul_zero] at hgq
    exact hDabs.ne' hgq.symm
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg
  let r : ℚ := ⟨(p : ℤ), q, hq.ne', by simpa using hcop⟩
  have hNcast : aNum = ((g * p : ℕ) : ℤ) := by
    rw [hgp]; exact (Int.natAbs_of_nonneg hN).symm
  have hDcast : aDen = ((g * q : ℕ) : ℤ) := by
    rw [hgq]; exact (Int.natAbs_of_nonneg hD.le).symm
  have har : a = r := by
    have hr : r = (p : ℚ) / (q : ℚ) := by
      simpa [r] using (Rat.num_div_den r).symm
    rw [hr]
    dsimp only [a]
    rw [hNcast, hDcast]
    push_cast
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    field_simp [hgQ, hqQ]
  have hnum : a.num = (p : ℤ) := by rw [har]
  have hden : a.den = q := by rw [har]
  have hdivN : aNum / (g : ℤ) = (p : ℤ) := by
    rw [hNcast]; push_cast
    exact Int.mul_ediv_cancel_left (p : ℤ) (Int.natCast_ne_zero.mpr hg.ne')
  have hdivD : aDen / (g : ℤ) = (q : ℤ) := by
    rw [hDcast]; push_cast
    exact Int.mul_ediv_cancel_left (q : ℤ) (Int.natCast_ne_zero.mpr hg.ne')
  refine ⟨by rw [hnum, hdivN], by rw [hden, hdivD], ?_, ?_, ?_⟩
  · dsimp only [a]; positivity
  · rw [hnum, Int.natAbs_natCast]
    exact nat_size_mono (Nat.div_le_self aNum.natAbs g)
  · rw [hden]
    exact nat_size_mono (Nat.div_le_self aDen.natAbs g)

/-! ### Block-index lemmas for `CompilerMath.intRealLift` and `-CompilerMath.dyadicDefectInt` -/

private def liftEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (two_mul m).symm)

private lemma liftEquiv_symm_lt {m i : ℕ} (hi : i < m) :
    (liftEquiv m).symm ⟨i, by omega⟩ = Sum.inl ⟨i, hi⟩ := by
  apply (liftEquiv m).symm_apply_eq.mpr
  apply Fin.ext
  simp [liftEquiv]

private lemma liftEquiv_symm_add {m i : ℕ} (hi : i < m) :
    (liftEquiv m).symm ⟨m + i, by omega⟩ = Sum.inr ⟨i, hi⟩ := by
  apply (liftEquiv m).symm_apply_eq.mpr
  apply Fin.ext
  simp [liftEquiv, Nat.add_comm]

lemma intRealLift_apply_lt_lt {m : ℕ} (Hr Hi : Matrix (Fin m) (Fin m) ℤ)
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    CompilerMath.intRealLift Hr Hi ⟨i, by omega⟩ ⟨j, by omega⟩ = Hr ⟨i, hi⟩ ⟨j, hj⟩ := by
  change Matrix.fromBlocks Hr (-Hi) Hi Hr ((liftEquiv m).symm ⟨i, by omega⟩)
    ((liftEquiv m).symm ⟨j, by omega⟩) = _
  rw [liftEquiv_symm_lt hi, liftEquiv_symm_lt hj]
  simp

lemma intRealLift_apply_lt_add {m : ℕ} (Hr Hi : Matrix (Fin m) (Fin m) ℤ)
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    CompilerMath.intRealLift Hr Hi ⟨i, by omega⟩ ⟨m + j, by omega⟩ = -Hi ⟨i, hi⟩ ⟨j, hj⟩ := by
  change Matrix.fromBlocks Hr (-Hi) Hi Hr ((liftEquiv m).symm ⟨i, by omega⟩)
    ((liftEquiv m).symm ⟨m + j, by omega⟩) = _
  rw [liftEquiv_symm_lt hi, liftEquiv_symm_add hj]
  simp

lemma intRealLift_apply_add_lt {m : ℕ} (Hr Hi : Matrix (Fin m) (Fin m) ℤ)
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    CompilerMath.intRealLift Hr Hi ⟨m + i, by omega⟩ ⟨j, by omega⟩ = Hi ⟨i, hi⟩ ⟨j, hj⟩ := by
  change Matrix.fromBlocks Hr (-Hi) Hi Hr ((liftEquiv m).symm ⟨m + i, by omega⟩)
    ((liftEquiv m).symm ⟨j, by omega⟩) = _
  rw [liftEquiv_symm_add hi, liftEquiv_symm_lt hj]
  simp

lemma intRealLift_apply_add_add {m : ℕ} (Hr Hi : Matrix (Fin m) (Fin m) ℤ)
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    CompilerMath.intRealLift Hr Hi ⟨m + i, by omega⟩ ⟨m + j, by omega⟩ = Hr ⟨i, hi⟩ ⟨j, hj⟩ := by
  change Matrix.fromBlocks Hr (-Hi) Hi Hr ((liftEquiv m).symm ⟨m + i, by omega⟩)
    ((liftEquiv m).symm ⟨m + j, by omega⟩) = _
  rw [liftEquiv_symm_add hi, liftEquiv_symm_add hj]
  simp

lemma neg_intRealLift {m : ℕ} (Hr Hi : Matrix (Fin m) (Fin m) ℤ) :
    -CompilerMath.intRealLift Hr Hi = CompilerMath.intRealLift (-Hr) (-Hi) := by
  ext p q
  change -(Matrix.fromBlocks Hr (-Hi) Hi Hr ((liftEquiv m).symm p) ((liftEquiv m).symm q)) =
    Matrix.fromBlocks (-Hr) (-(-Hi)) (-Hi) (-Hr) ((liftEquiv m).symm p) ((liftEquiv m).symm q)
  rcases (liftEquiv m).symm p with i | i <;> rcases (liftEquiv m).symm q with j | j <;> simp

lemma intMatMaxBits_intRealLift_le {m : ℕ} (Hr Hi : Matrix (Fin m) (Fin m) ℤ) :
    intMatMaxBits (CompilerMath.intRealLift Hr Hi) ≤
      max (intMatMaxBits Hr) (intMatMaxBits Hi) := by
  rw [intMatMaxBits_le_iff]
  intro p q
  change (Matrix.fromBlocks Hr (-Hi) Hi Hr ((liftEquiv m).symm p)
    ((liftEquiv m).symm q)).natAbs.size ≤ _
  rcases (liftEquiv m).symm p with i | i <;> rcases (liftEquiv m).symm q with j | j
  · simp only [Matrix.fromBlocks_apply₁₁]
    exact le_trans (natAbs_size_le_intMatMaxBits Hr i j) (le_max_left _ _)
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Int.natAbs_neg]
    exact le_trans (natAbs_size_le_intMatMaxBits Hi i j) (le_max_right _ _)
  · simp only [Matrix.fromBlocks_apply₂₁]
    exact le_trans (natAbs_size_le_intMatMaxBits Hi i j) (le_max_right _ _)
  · simp only [Matrix.fromBlocks_apply₂₂]
    exact le_trans (natAbs_size_le_intMatMaxBits Hr i j) (le_max_left _ _)

lemma neg_dyadicDefectInt_eq {m : ℕ} (a : ℚ) (e : ℕ) (Yr Yi : Matrix (Fin m) (Fin m) ℤ) :
    -CompilerMath.dyadicDefectInt a e Yr Yi =
      CompilerMath.intRealLift
        ((a.den : ℤ) • (Yrᵀ * Yr + Yiᵀ * Yi) + (-(a.num * (2 : ℤ) ^ (2 * e))) • (1 : Matrix (Fin m) (Fin m) ℤ))
        ((a.den : ℤ) • (Yrᵀ * Yi - Yiᵀ * Yr)) := by
  unfold CompilerMath.dyadicDefectInt
  rw [neg_intRealLift]
  congr 1
  · ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring

lemma intMatMaxBits_neg_dyadicDefectInt_le {m : ℕ} (a : ℚ) (e : ℕ)
    (Yr Yi : Matrix (Fin m) (Fin m) ℤ) {b : ℕ}
    (hYr : intMatMaxBits Yr ≤ 2 * b) (hYi : intMatMaxBits Yi ≤ 2 * b) (he : e ≤ b) :
    intMatMaxBits (-CompilerMath.dyadicDefectInt a e Yr Yi) ≤
      a.num.natAbs.size + a.den.size + m.size + 4 * b + 2 := by
  rw [neg_dyadicDefectInt_eq]
  refine le_trans (intMatMaxBits_intRealLift_le _ _) (max_le ?_ ?_)
  · have hm1 := intMatMaxBits_mul_le Yrᵀ Yr
    have hm2 := intMatMaxBits_mul_le Yiᵀ Yi
    rw [intMatMaxBits_transpose] at hm1 hm2
    have hadd := intMatMaxBits_add_le (Yrᵀ * Yr) (Yiᵀ * Yi)
    have hsc := intMatMaxBits_scale_le (a.den : ℤ) (Yrᵀ * Yr + Yiᵀ * Yi)
    have hd := intMatMaxBits_addDiag_le ((a.den : ℤ) • (Yrᵀ * Yr + Yiᵀ * Yi))
      (-(a.num * (2 : ℤ) ^ (2 * e)))
    have hsh : (-(a.num * (2 : ℤ) ^ (2 * e))).natAbs.size ≤ a.num.natAbs.size + 2 * e := by
      rw [Int.natAbs_neg]; exact int_natAbs_mul_two_pow_size_le a.num (2 * e)
    have hds : ((a.den : ℤ)).natAbs.size = a.den.size := rfl
    omega
  · have hm1 := intMatMaxBits_mul_le Yrᵀ Yi
    have hm2 := intMatMaxBits_mul_le Yiᵀ Yr
    rw [intMatMaxBits_transpose] at hm1 hm2
    have hsub := intMatMaxBits_sub_le (Yrᵀ * Yi) (Yiᵀ * Yr)
    have hsc := intMatMaxBits_scale_le (a.den : ℤ) (Yrᵀ * Yi - Yiᵀ * Yr)
    have hds : ((a.den : ℤ)).natAbs.size = a.den.size := rfl
    omega

/-! ### Faddeev–LeVerrier bit-width bound -/

/-- Explicit quadratic bit-width bound for all Faddeev–LeVerrier intermediate matrices and
coefficients of an `n × n` integer matrix with entry bit width `≤ b`. -/
def flMaxBits (n b : ℕ) : ℕ :=
  2 * n * (Nat.clog 2 (n + 1) + b + 3)

lemma flMaxBits_le_quad (n b : ℕ) : flMaxBits n b ≤ 2 * n * (n + b + 3) := by
  unfold flMaxBits
  have hclog : Nat.clog 2 (n + 1) ≤ n := by
    rw [nat_clog_two_eq_size_pred]
    simpa using nat_size_le_self n
  exact Nat.mul_le_mul_left (2 * n) (by omega)

lemma fl_bits_bound {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) {k : ℕ} (hk : k ≤ n) :
    intMatMaxBits (CompilerMath.flMat A k) ≤ flMaxBits n (intMatMaxBits A) ∧
    (CompilerMath.flState A k).2.natAbs.size ≤ flMaxBits n (intMatMaxBits A) := by
  set b := intMatMaxBits A
  set B : ℕ := 2 ^ b
  have hA : ∀ i j, |A i j| ≤ (B : ℤ) := by
    intro i j
    have h1 : (A i j).natAbs < 2 ^ b := Nat.size_le.mp (natAbs_size_le_intMatMaxBits A i j)
    have h2 : ((A i j).natAbs : ℤ) ≤ (B : ℤ) := by exact_mod_cast le_of_lt h1
    simpa [Int.natCast_natAbs] using h2
  obtain ⟨hM, hc⟩ := CompilerMath.fl_natAbs_lt_two_pow hn A hA hk
  have hclogB : Nat.clog 2 (B + 1) ≤ b + 1 := by
    apply Nat.clog_le_of_le_pow
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    rw [pow_succ, mul_two]
    dsimp only [B]; omega
  have hExp : 2 * n * (Nat.clog 2 (n + 1) + Nat.clog 2 (B + 1) + 2) ≤ flMaxBits n b := by
    unfold flMaxBits
    exact Nat.mul_le_mul_left (2 * n) (by omega)
  constructor
  · rw [intMatMaxBits_le_iff]; intro i j
    apply Nat.size_le.mpr
    exact lt_of_lt_of_le (hM i j) (Nat.pow_le_pow_right (by decide) hExp)
  · apply Nat.size_le.mpr
    exact lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hExp)

/-! ### Exact rational square-exponent formulas for `aS` and `tauS` -/

private lemma two_mul_ff_ge (u : ℕ) : u + 12 ≤ 2 * Depth.ff u := by
  have h := Depth.le_ff u
  omega

/-- Exact denominator exponent of `(Depth.lam u j) ^ 2 = 2 ^ (-(lamSqDenExp u j))`. -/
def lamSqDenExp (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 20
  | j + 1 => lamSqDenExp u j + (2 * Depth.ff (u j) - u j - 4)

/-- Exact denominator exponent of `(Depth.aa u j) ^ 2 = 2 ^ (-(aSqDenExp u j))`. -/
def aSqDenExp (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 20
  | j + 1 => aSqDenExp u j + (2 * Depth.ff (u j) - u j - 12)

lemma aSqDenExp_add_eq_lamSqDenExp (u : ℕ → ℕ) (j : ℕ) :
    aSqDenExp u j + 8 * j = lamSqDenExp u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [aSqDenExp, lamSqDenExp]
    have h := two_mul_ff_ge (u j)
    omega

lemma aSqDenExp_le_lamSqDenExp (u : ℕ → ℕ) (j : ℕ) :
    aSqDenExp u j ≤ lamSqDenExp u j := by
  have h := aSqDenExp_add_eq_lamSqDenExp u j; omega

lemma lam_sq_eq (u : ℕ → ℕ) (j : ℕ) :
    (Depth.lam u j) ^ 2 = (1 : ℝ) / (2 : ℝ) ^ (lamSqDenExp u j) := by
  induction j with
  | zero =>
    simp only [Depth.lam, lamSqDenExp]
    norm_num
  | succ j ih =>
    simp only [Depth.lam, lamSqDenExp]
    rw [mul_pow, div_pow, Depth.sg_sq, ih]
    have hge : u j + 4 ≤ 2 * Depth.ff (u j) := by have := two_mul_ff_ge (u j); omega
    have hpow : (2 : ℝ) ^ (2 * Depth.ff (u j)) =
        (2 : ℝ) ^ (u j + 4) * (2 : ℝ) ^ (2 * Depth.ff (u j) - u j - 4) := by
      rw [← pow_add]; congr 1; omega
    have h16 : (4 : ℝ) ^ 2 = (2 : ℝ) ^ 4 := by norm_num
    rw [h16, div_div_eq_mul_div, ← pow_add, add_comm 4 (u j), hpow,
      pow_add (2 : ℝ) (lamSqDenExp u j)]
    have hne1 : (2 : ℝ) ^ (u j + 4) ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ (2 * Depth.ff (u j) - u j - 4) ≠ 0 := by positivity
    have hne3 : (2 : ℝ) ^ (lamSqDenExp u j) ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]

lemma aa_sq_eq (u : ℕ → ℕ) (j : ℕ) :
    (Depth.aa u j) ^ 2 = (1 : ℝ) / (2 : ℝ) ^ (aSqDenExp u j) := by
  rw [Depth.aa_eq, mul_pow, lam_sq_eq, ← aSqDenExp_add_eq_lamSqDenExp u j, pow_add]
  have h16 : ((16 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (8 * j) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, ← pow_mul]
    congr 1; ring
  rw [h16]
  have hne1 : (2 : ℝ) ^ (aSqDenExp u j) ≠ 0 := by positivity
  have hne2 : (2 : ℝ) ^ (8 * j) ≠ 0 := by positivity
  field_simp [hne1, hne2]

lemma aS_sq_eq (l h : ℕ) :
    (Round.aS l h) ^ 2 = (1 : ℝ) / (2 : ℝ) ^ (aSqDenExp (Depth.uu l) (Depth.kk l + 1 - h)) :=
  aa_sq_eq (Depth.uu l) (Depth.kk l + 1 - h)

lemma tauS_sq_eq (l h : ℕ) :
    let j := Depth.kk l + 1 - h
    (Round.tauS l h) ^ 2 =
      (((l + 2) ^ (2 * j) : ℕ) : ℝ) /
        ((((l + 1) ^ (2 * j) : ℕ) : ℝ) * (2 : ℝ) ^ (lamSqDenExp (Depth.uu l) j)) := by
  intro j
  unfold Round.tauS
  rw [mul_pow, ← pow_mul, mul_comm j 2]
  have hlam : (Round.lamS l h) ^ 2 = (1 : ℝ) / (2 : ℝ) ^ (lamSqDenExp (Depth.uu l) j) :=
    lam_sq_eq (Depth.uu l) j
  rw [hlam]
  have hfrac : (1 : ℝ) + 1 / ((l + 1 : ℕ) : ℝ) = ((l + 2 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ) := by
    have hne : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    push_cast; ring
  rw [hfrac, div_pow]
  push_cast
  have h1 : (((l + 1 : ℕ) : ℝ) ^ (2 * j)) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (lamSqDenExp (Depth.uu l) j) ≠ 0 := by positivity
  field_simp [h1, h2]

lemma lamSqDenExp_le_sum (u : ℕ → ℕ) (j : ℕ) :
    lamSqDenExp u j ≤ 20 + 2 * ∑ r ∈ Finset.range j, Depth.ff (u r) := by
  induction j with
  | zero => simp [lamSqDenExp]
  | succ j ih =>
    rw [lamSqDenExp, Finset.sum_range_succ]
    omega

lemma lamSqDenExp_le {l j : ℕ} (hl : 4095 ≤ l) (hj : j ≤ Depth.kk l + 1) :
    lamSqDenExp (Depth.uu l) j ≤ 20 * l + 40 := by
  have h1 := lamSqDenExp_le_sum (Depth.uu l) j
  have h2 : ∑ r ∈ Finset.range j, Depth.ff (Depth.uu l r) ≤
      ∑ r ∈ Finset.range (Depth.kk l + 1), Depth.ff (Depth.uu l r) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hj)
  have h3 := CompilerMath.sum_ff_uu_le hl
  have h4 := Depth.two_pow_kk_le l
  have h5 : Depth.kk l < 2 ^ Depth.kk l := Nat.lt_two_pow_self
  omega

lemma childOpNorm_iff {m l h : ℕ} (T : DyadicMat m) :
    ‖T.toMat‖ ≤ Round.aS l h ↔
      ‖T.toMat‖ ^ 2 ≤
        ((1 : ℤ) : ℝ) / (((2 ^ aSqDenExp (Depth.uu l) (Depth.kk l + 1 - h) : ℕ) : ℤ) : ℝ) := by
  have ha0 : 0 ≤ Round.aS l h := (Depth.aa_pos _ _).le
  rw [← sq_le_sq₀ (norm_nonneg _) ha0, aS_sq_eq]
  push_cast
  rfl

lemma childTau_iff {m l h : ℕ} (hm : 0 < m) (T : DyadicMat m) :
    let j := Depth.kk l + 1 - h
    Round.tau m T.toMat ≤ Round.tauS l h ↔
      (matFnormSqD T).re * (((l + 1) ^ (2 * j) : ℕ) : ℤ) *
          (2 : ℤ) ^ (lamSqDenExp (Depth.uu l) j) ≤
        (m : ℤ) * (((l + 2) ^ (2 * j) : ℕ) : ℤ) * (2 : ℤ) ^ (matFnormSqD T).e := by
  intro j
  have htau0 : 0 ≤ Round.tau m T.toMat :=
    div_nonneg (fnorm_nonneg _) (Real.sqrt_nonneg _)
  have htauS0 : 0 ≤ Round.tauS l h := by
    unfold Round.tauS
    have : 0 < Round.lamS l h := Depth.lam_pos _ _
    positivity
  rw [← sq_le_sq₀ htau0 htauS0, tauS_sq_eq]
  have hLHS : (Round.tau m T.toMat) ^ 2 =
      ((matFnormSqD T).re : ℝ) / ((m : ℝ) * (2 : ℝ) ^ (matFnormSqD T).e) := by
    unfold Round.tau
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m), fnorm_sq]
    have hF : ∑ i : Fin m, ∑ k : Fin m, ‖T.toMat i k‖ ^ 2 =
        ((matFnormSqD T).re : ℝ) / (2 : ℝ) ^ (matFnormSqD T).e := by
      simpa [DyadicMat.toMat] using (matFnormSqD_re_div T).symm
    rw [hF, div_div, mul_comm ((2 : ℝ) ^ (matFnormSqD T).e)]
  rw [hLHS]
  have hd1 : (0 : ℝ) < (m : ℝ) * (2 : ℝ) ^ (matFnormSqD T).e := by positivity
  have hd2 : (0 : ℝ) < (((l + 1) ^ (2 * j) : ℕ) : ℝ) *
      (2 : ℝ) ^ (lamSqDenExp (Depth.uu l) j) := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hcast :
      (((matFnormSqD T).re * (((l + 1) ^ (2 * j) : ℕ) : ℤ) *
          (2 : ℤ) ^ (lamSqDenExp (Depth.uu l) j) : ℤ) : ℝ) =
        ((matFnormSqD T).re : ℝ) *
          ((((l + 1) ^ (2 * j) : ℕ) : ℝ) * (2 : ℝ) ^ (lamSqDenExp (Depth.uu l) j)) ∧
      (((m : ℤ) * (((l + 2) ^ (2 * j) : ℕ) : ℤ) * (2 : ℤ) ^ (matFnormSqD T).e : ℤ) : ℝ) =
        (((l + 2) ^ (2 * j) : ℕ) : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (matFnormSqD T).e) := by
    constructor <;> (push_cast; ring)
  rw [← hcast.1, ← hcast.2]
  exact Int.cast_le (R := ℝ)

lemma rootAcc_iff_norm_sq {m : ℕ} (Y : Matrix (Fin m) (Fin m) ℂ) :
    Graded.rootAcc Graded.Precision.cRad Y ↔
      ‖Y‖ ^ 2 ≤ ((1 : ℤ) : ℝ) / ((16777216 : ℤ) : ℝ) := by
  unfold Graded.rootAcc Graded.Precision.cRad
  norm_num

lemma rootAcc_iff_norm_le {m : ℕ} (Y : Matrix (Fin m) (Fin m) ℂ) :
    Graded.rootAcc Graded.Precision.cRad Y ↔ ‖Y‖ ≤ (2⁻¹ : ℝ) ^ 12 := by
  rw [Graded.rootAcc_iff Graded.Precision.cRad_pos.le]
  unfold Graded.Precision.cRad
  norm_num

/-! ### Section 3: Reusable `BitWhile` helper subroutines -/

private lemma nat_gcd_mod (x y : ℕ) : Nat.gcd y (x % y) = Nat.gcd x y := by
  rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec, Nat.gcd_comm]

private lemma nat_size_mod_lt {x y : ℕ} (hy : 0 < y) (hyx : y ≤ x) :
    (x % y).size < x.size := by
  have hx : 0 < x := lt_of_lt_of_le hy hyx
  have h2r : 2 * (x % y) < x := by
    by_cases h2y : 2 * y ≤ x
    · have hlt := Nat.mod_lt x hy; omega
    · have hmod : x % y = x - y := by
        rw [Nat.mod_eq_sub_mod hyx, Nat.mod_eq_of_lt (by omega)]
      omega
  rcases Nat.eq_zero_or_pos (x % y) with hr0 | hrpos
  · rw [hr0, Nat.size_zero]; exact nat_size_pos hx
  · have h1 := nat_two_pow_pred_le hrpos
    have h2 : 2 ^ (x % y).size ≤ 2 * (x % y) := by
      have hs := nat_size_pos hrpos
      have heq : (x % y).size = ((x % y).size - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ']
      exact Nat.mul_le_mul_left 2 h1
    have h3 : 2 ^ (x % y).size < 2 ^ x.size := lt_trans (lt_of_le_of_lt h2 h2r) (nat_lt_two_pow_size x)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3

/-- Euclidean algorithm computing `Nat.gcd a b`. Uses 3 scratch registers `[base, base + 3)`. -/
def progNatGcd (aReg bReg dst base : ℕ) : DetProg :=
  let rA := base
  let rB := base + 1
  let rT := base + 2
  .assign rA (.var aReg) ;;
  .assign rB (.var bReg) ;;
  .while (.var rB) (
    .assign rT (.mod (.var rA) (.var rB)) ;;
    .assign rA (.var rB) ;;
    .assign rB (.var rT)
  ) ;;
  .assign dst (.var rA)

lemma progNatGcd_mods (aReg bReg dst base : ℕ) :
    ∀ r ∈ (progNatGcd aReg bReg dst base).mods, r = dst ∨ InBlock r base 3 := by
  intro r hr
  simp only [progNatGcd, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | (rfl | rfl | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost upper bound for `progNatGcd`. -/
def costNatGcd (a b : ℕ) : ℕ :=
  12 * (a.size + b.size + 2) * (max a.size b.size + 4) ^ 2

theorem progNatGcd_spec (aReg bReg dst base a b : ℕ) (hbReg : OutBlock bReg base 3) :
    DetSpec (progNatGcd aReg bReg dst base)
      (fun env => env aReg = valOfNat a ∧ env bReg = valOfNat b)
      (fun _ env' => env' dst = valOfNat (Nat.gcd a b))
      (fun _ => costNatGcd a b) := by
  unfold progNatGcd
  set rA := base
  set rB := base + 1
  set rT := base + 2
  set s := max a.size b.size + 4
  have hb_ne : bReg ≠ rA := outBlock_ne_inBlock hbReg ⟨by omega, by omega⟩
  have hmax_size : (max a b).size ≤ max a.size b.size := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_max_right _ _
    · rw [max_eq_left hba]; exact le_max_left _ _
  have ha_bl : (valOfNat a).bitLen ≤ s := by
    simp only [bitLen_valOfNat]; have := le_max_left a.size b.size; omega
  have hb_bl : (valOfNat b).bitLen ≤ s := by
    simp only [bitLen_valOfNat]; have := le_max_right a.size b.size; omega
  set Inv : (ℕ → Val) → Prop := fun env =>
    ∃ x y : ℕ, env rA = valOfNat x ∧ env rB = valOfNat y ∧
      Nat.gcd x y = Nat.gcd a b ∧ x ≤ max a b ∧ y ≤ max a b
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rA), natOfVal (env rB) with
    | some x, some y => x.size + y.size + if x < y then 1 else 0
    | _, _ => 0
  set body : DetProg :=
    .assign rT (.mod (.var rA) (.var rB)) ;;
    .assign rA (.var rB) ;;
    .assign rB (.var rT)
  have hBody : DetSpec body
      (fun env => Inv env ∧ (evalExpr env (.var rB)).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => 1 + (2 * s + s * s) + (1 + s + s)) := by
    intro env ⟨⟨x, y, hA, hB, hG, hx, hy⟩, hcond⟩
    have hypos : 0 < y := by
      simp only [evalExpr, hB, valOfNat, Val.toBool_int, decide_eq_true_eq] at hcond
      omega
    have hxs : x.size + 2 ≤ s := by
      have := le_trans (nat_size_mono hx) hmax_size; omega
    have hys : y.size + 2 ≤ s := by
      have := le_trans (nat_size_mono hy) hmax_size; omega
    have hrm : x % y ≤ max a b := le_trans (le_of_lt (Nat.mod_lt x hypos)) hy
    have hrs : (x % y).size + 2 ≤ s := by
      have := le_trans (nat_size_mono hrm) hmax_size; omega
    have h1 : DetSpec (.assign rT (.mod (.var rA) (.var rB)))
        (fun e => e rA = valOfNat x ∧ e rB = valOfNat y)
        (fun _ e' => e' rA = valOfNat x ∧ e' rB = valOfNat y ∧ e' rT = valOfNat (x % y))
        (fun _ => 2 * s + s * s) := by
      refine detSpec_weaken (detSpec_assign_const rT _ _ (fun _ => valOfNat (x % y))
        (2 * s + s * s)
        (fun e ⟨h1, h2⟩ => (evalExpr_mod_nat e (.var rA) (.var rB) x y h1 h2).1)
        (fun e ⟨h1, h2⟩ => by
          have hc := (evalExpr_mod_nat e (.var rA) (.var rB) x y h1 h2).2
          rw [hc]; simp only [evalExpr, h1, h2, bitLen_valOfNat]
          have hm : (x.size + 2) * (y.size + 2) ≤ s * s := Nat.mul_le_mul hxs hys
          omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, h2⟩ he' _
      exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
        by rw [he', envSet_ne _ (by omega)]; exact h2, by rw [he', envSet_self]⟩
    have h2 : DetSpec (.assign rA (.var rB))
        (fun e => e rA = valOfNat x ∧ e rB = valOfNat y ∧ e rT = valOfNat (x % y))
        (fun _ e' => e' rA = valOfNat y ∧ e' rT = valOfNat (x % y))
        (fun _ => s) := by
      refine detSpec_weaken (detSpec_assign_const rA (.var rB) _ (fun _ => valOfNat y) s
        (fun e ⟨_, h2, _⟩ => by simp [evalExpr, h2])
        (fun e ⟨_, h2, _⟩ => by simp [evalExpr, h2, bitLen_valOfNat]; omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨_, _, h3⟩ he' _
      exact ⟨by rw [he', envSet_self], by rw [he', envSet_ne _ (by omega)]; exact h3⟩
    have h3 : DetSpec (.assign rB (.var rT))
        (fun e => e rA = valOfNat y ∧ e rT = valOfNat (x % y))
        (fun _ e' => e' rA = valOfNat y ∧ e' rB = valOfNat (x % y))
        (fun _ => s) := by
      refine detSpec_weaken (detSpec_assign_const rB (.var rT) _ (fun _ => valOfNat (x % y)) s
        (fun e ⟨_, h3⟩ => by simp [evalExpr, h3])
        (fun e ⟨_, h3⟩ => by simp [evalExpr, h3, bitLen_valOfNat]; omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨h1, _⟩ he' _
      exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1, by rw [he', envSet_self]⟩
    have hAll := detSpec_seq_frame h1 (detSpec_seq_frame h2 h3)
    obtain ⟨n, hd, ⟨hA', hB'⟩, hfr, hcost⟩ := hAll env ⟨hA, hB⟩
    refine ⟨n, hd, ⟨⟨y, x % y, hA', hB', (nat_gcd_mod x y).trans hG, hy, hrm⟩, ?_⟩, hfr, hcost⟩
    dsimp only [V, body]
    simp only [hA, hB, hA', hB', natOfVal_valOfNat]
    have hlt : ¬ (y < x % y) := not_lt.mpr (le_of_lt (Nat.mod_lt x hypos))
    rw [if_neg hlt]
    by_cases hxy : x < y
    · rw [if_pos hxy, Nat.mod_eq_of_lt hxy]; omega
    · rw [if_neg hxy]
      have hsz := nat_size_mod_lt hypos (not_lt.mp hxy)
      omega
  have hWhile := detSpec_while_const (.var rB) body Inv V
    (2 * max a.size b.size + 1) (1 + (2 * s + s * s) + (1 + s + s)) s
    (fun e ⟨x, y, hA, hB, _, hx, hy⟩ => by
      dsimp only [V]
      simp only [hA, hB, natOfVal_valOfNat]
      have h1 := le_trans (nat_size_mono hx) hmax_size
      have h2 := le_trans (nat_size_mono hy) hmax_size
      split_ifs <;> omega)
    hBody
    (fun e ⟨_, y, _, hB, _, _, hy⟩ _ => by
      simp only [evalExpr, hB, bitLen_valOfNat]
      have := le_trans (nat_size_mono hy) hmax_size; omega)
    (fun e ⟨_, y, _, hB, _, _, hy⟩ _ => by
      simp only [evalExpr, hB, bitLen_valOfNat]
      have := le_trans (nat_size_mono hy) hmax_size; omega)
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun e => e aReg = valOfNat a ∧ e bReg = valOfNat b)
      (fun _ e' => e' rA = valOfNat a ∧ e' bReg = valOfNat b) (fun _ => s) := by
    refine detSpec_weaken (detSpec_assign_const rA (.var aReg) _ (fun _ => valOfNat a) s
      (fun e ⟨h1, _⟩ => by simp [evalExpr, h1])
      (fun e ⟨h1, _⟩ => by simp [evalExpr, h1]; exact ha_bl))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨_, h2⟩ he' _
    exact ⟨by rw [he', envSet_self], by rw [he', envSet_ne _ hb_ne]; exact h2⟩
  have hI2 : DetSpec (.assign rB (.var bReg))
      (fun e => e rA = valOfNat a ∧ e bReg = valOfNat b)
      (fun _ e' => Inv e') (fun _ => s) := by
    refine detSpec_weaken (detSpec_assign_const rB (.var bReg) _ (fun _ => valOfNat b) s
      (fun e ⟨_, h2⟩ => by simp [evalExpr, h2])
      (fun e ⟨_, h2⟩ => by simp [evalExpr, h2]; exact hb_bl))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _⟩ he' _
    exact ⟨a, b, by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_self], rfl, le_max_left _ _, le_max_right _ _⟩
  have hFin : DetSpec (.assign dst (.var rA))
      (fun e => Inv e ∧ (evalExpr e (.var rB)).1.toBool = false)
      (fun _ e' => e' dst = valOfNat (Nat.gcd a b)) (fun _ => s) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rA) _ (fun _ => valOfNat (Nat.gcd a b)) s
      (fun e ⟨⟨x, y, hA, hB, hG, _, _⟩, hcond⟩ => by
        simp only [evalExpr, hB, valOfNat, Val.toBool_int, decide_eq_false_iff_not,
          not_not] at hcond
        have hy0 : y = 0 := by omega
        subst hy0
        rw [Nat.gcd_zero_right] at hG
        simp [evalExpr, hA, hG])
      (fun e ⟨⟨x, _, hA, _, _, hx, _⟩, _⟩ => by
        simp only [evalExpr, hA, bitLen_valOfNat]
        have := le_trans (nat_size_mono hx) hmax_size; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hAll := detSpec_seq_frame hI1 (detSpec_seq_frame hI2 (detSpec_seq_frame hWhile hFin))
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costNatGcd
  have hstep : s + (1 + (2 * s + s * s) + (1 + s + s)) ≤ 3 * s ^ 2 := by
    have : 4 ≤ s := by dsimp only [s]; omega
    nlinarith
  have hiter : (2 * max a.size b.size + 1) * (s + (1 + (2 * s + s * s) + (1 + s + s))) ≤
      (2 * (a.size + b.size) + 1) * (3 * s ^ 2) :=
    Nat.mul_le_mul (by omega) hstep
  have h4s : 4 * s + 3 ≤ 2 * s ^ 2 := by
    have : 4 ≤ s := by dsimp only [s]; omega
    nlinarith
  change _ ≤ 12 * (a.size + b.size + 2) * s ^ 2
  nlinarith only [hiter, h4s]

/-- Add scalar `c` to every diagonal entry of a square integer matrix: `A + c • 1`.
Uses 8 scratch registers `[base, base + 8)`. -/
def progIntMatAddDiag (aReg cReg dst base : ℕ) : DetProg :=
  let rA := base
  let rC := base + 1
  let rN := base + 2
  let rI := base + 3
  let rJ := base + 4
  let rRow := base + 5
  let rOutRow := base + 6
  let rOut := base + 7
  .assign rA (.var aReg) ;;
  .assign rC (.var cReg) ;;
  .assign rN (.len (.var rA)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rN (
    .assign rRow (.get (.var rA) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rN (
      .ite (.eq (.var rI) (.var rJ))
        (.assign rOutRow (.push (.var rOutRow) (.add (.get (.var rRow) (.var rJ)) (.var rC))))
        (.assign rOutRow (.push (.var rOutRow) (.get (.var rRow) (.var rJ))))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  ) ;;
  .assign dst (.var rOut)

lemma progIntMatAddDiag_mods (aReg cReg dst base : ℕ) :
    ∀ r ∈ (progIntMatAddDiag aReg cReg dst base).mods, r = dst ∨ InBlock r base 8 := by
  intro r hr
  simp only [progIntMatAddDiag, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | (rfl | rfl | rfl | (rfl | rfl | rfl) | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost upper bound for `progIntMatAddDiag`. -/
def costIntMatAddDiag (n b : ℕ) : ℕ :=
  100 * (n + 1) ^ 3 * (b + 6)

theorem progIntMatAddDiag_spec (aReg cReg dst base n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) (hcReg : OutBlock cReg base 8) :
    DetSpec (progIntMatAddDiag aReg cReg dst base)
      (fun env => env aReg = valOfIntMat A ∧ env cReg = valOfInt c)
      (fun _ env' => env' dst = valOfIntMat (A + c • (1 : Matrix (Fin n) (Fin n) ℤ)))
      (fun _ => costIntMatAddDiag n (max (intMatMaxBits A) c.natAbs.size)) := by
  unfold progIntMatAddDiag
  set rA := base
  set rC := base + 1
  set rN := base + 2
  set rI := base + 3
  set rJ := base + 4
  set rRow := base + 5
  set rOutRow := base + 6
  set rOut := base + 7
  set b := max (intMatMaxBits A) c.natAbs.size
  set D : Matrix (Fin n) (Fin n) ℤ := A + c • (1 : Matrix (Fin n) (Fin n) ℤ)
  have hc_ne : cReg ≠ rA := outBlock_ne_inBlock hcReg ⟨by omega, by omega⟩
  have hAb : ∀ i j, (A i j).natAbs.size ≤ b :=
    fun i j => le_trans (natAbs_size_le_intMatMaxBits A i j) (le_max_left _ _)
  have hcb : c.natAbs.size ≤ b := le_max_right _ _
  have hDb : ∀ i j, (D i j).natAbs.size ≤ b + 1 :=
    fun i j => le_trans (natAbs_size_le_intMatMaxBits D i j) (intMatMaxBits_addDiag_le A c)
  set R := 1 + n * (b + 4)
  set M_sz := 1 + 2 * n + n * n * (b + 4)
  have hLenA : (valOfIntMat A).bitLen ≤ M_sz :=
    bitLen_valOfIntMat_le A (fun i j => le_trans (hAb i j) (by omega))
  have hLenD : (valOfIntMat D).bitLen ≤ M_sz :=
    bitLen_valOfIntMat_le D hDb
  have hRowA_bl : ∀ i : Fin n, (valOfFinVec valOfInt (A i)).bitLen ≤ R :=
    fun i => bitLen_valOfIntRow_le (A i) (fun j => le_trans (hAb i j) (by omega))
  have hRowD_bl : ∀ i : Fin n, (valOfFinVec valOfInt (D i)).bitLen ≤ R :=
    fun i => bitLen_valOfIntRow_le (D i) (hDb i)
  have hns : n.size ≤ n := nat_size_le_self n
  set B_in : ℕ := 8 * R + 12 * n + 18 * (b + 6)
  set B_forJ : ℕ := 1 + 2 + (n * ((5 * n.size + 17) + (1 + B_in + (2 * n.size + 10))) + (5 * n.size + 17))
  set B_outer : ℕ := 1 + (2 * M_sz + 2 * n + 6) + (1 + 1 + (1 + B_forJ + (2 * M_sz + 2 * R)))
  set rowF : Fin n → Val := fun i => valOfFinVec valOfInt (D i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ n, env rA = valOfIntMat A ∧ env rC = valOfInt c ∧ env rOut = partialRow rowF i hi
  set bodyJ : DetProg :=
    .ite (.eq (.var rI) (.var rJ))
      (.assign rOutRow (.push (.var rOutRow) (.add (.get (.var rRow) (.var rJ)) (.var rC))))
      (.assign rOutRow (.push (.var rOutRow) (.get (.var rRow) (.var rJ))))
  set bodyI : DetProg :=
    .assign rRow (.get (.var rA) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rN bodyJ ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  have hForI := detSpec_for rI rN n bodyI OuterInv B_outer (by omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (fun i env v ⟨hi, h1, h2, h3⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3⟩)
    (fun i hi => by
      set iF : Fin n := ⟨i, hi⟩
      set colF : Fin n → Val := fun j => valOfInt (D iF j)
      have his : i.size ≤ n := le_trans (nat_size_le_self i) (le_of_lt hi)
      have hG1 : DetSpec (.assign rRow (.get (.var rA) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat n)
          (fun _ e' => OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rN = valOfNat n ∧
            e' rRow = valOfFinVec valOfInt (A iF))
          (fun _ => 2 * M_sz + 2 * n + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRow _ _
          (fun _ => valOfFinVec valOfInt (A iF)) (2 * M_sz + 2 * n + 6)
          (fun e ⟨⟨_, hA, _, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfIntMat A e (.var rA) (.var rI) hi hA hI).1)
          (fun e ⟨⟨_, hA, _, _⟩, hI, _⟩ => by
            have hc := (evalExpr_get_valOfIntMat A e (.var rA) (.var rI) hi hA hI).2
            rw [hc]; simp only [evalExpr, hA, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hC, hO⟩, hI, hN⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hC,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hN, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.assign rOutRow .emptyArr)
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat n ∧
            e rRow = valOfFinVec valOfInt (A iF))
          (fun _ e' => (OuterInv i e' ∧ e' rI = valOfNat i ∧
            e' rRow = valOfFinVec valOfInt (A iF) ∧
            e' rOutRow = partialRow colF 0 (Nat.zero_le n)) ∧ e' rN = valOfNat n)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rOutRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hC, hO⟩, hI, hN, hRw⟩ he' _
        exact ⟨⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hC,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hRw,
          by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN⟩
      set InnerInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ n, OuterInv i e ∧ e rI = valOfNat i ∧
          e rRow = valOfFinVec valOfInt (A iF) ∧ e rOutRow = partialRow colF j hj
      have hForJ := detSpec_for rJ rN n bodyJ InnerInv B_in (by omega)
        (by simp [bodyJ, Stmt.mods]; omega) (by simp [bodyJ, Stmt.mods]; omega)
        (fun j e v ⟨hj, ⟨hi', hA, hC, hO⟩, hI, hRw, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact hA,
            by rw [envSet_ne _ (by omega)]; exact hC,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hI,
            by rw [envSet_ne _ (by omega)]; exact hRw,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          set jF : Fin n := ⟨j, hj⟩
          have hjs : j.size ≤ n := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hOR_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ R := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj) (B := b + 3)
              (fun k => by simp only [colF, bitLen_valOfInt]; have := hDb iF k; omega)
            have h2 : j * (1 + (b + 3)) ≤ n * (b + 4) := by
              rw [show 1 + (b + 3) = b + 4 by omega]; exact Nat.mul_le_mul_right _ (le_of_lt hj)
            omega
          have hGuard : ∀ e, (InnerInv j e ∧ e rJ = valOfNat j ∧ e rN = valOfNat n) →
              (evalExpr e (.eq (.var rI) (.var rJ))).1 = (if i = j then .int 1 else .int 0) ∧
              (evalExpr e (.eq (.var rI) (.var rJ))).2 ≤ 4 * n + 8 := by
            intro e ⟨⟨_, _, hI, _, _⟩, hJ, _⟩
            obtain ⟨hv, hc⟩ := evalExpr_eq_nat e (.var rI) (.var rJ) i j hI hJ
            refine ⟨hv, ?_⟩
            rw [hc]; simp only [evalExpr, hI, hJ, bitLen_valOfNat]; omega
          have hBranchT : DetSpec
              (.assign rOutRow (.push (.var rOutRow) (.add (.get (.var rRow) (.var rJ)) (.var rC))))
              (fun e => (InnerInv j e ∧ e rJ = valOfNat j ∧ e rN = valOfNat n) ∧
                (evalExpr e (.eq (.var rI) (.var rJ))).1.toBool = true)
              (fun _ e' => InnerInv (j + 1) e')
              (fun _ => 6 * R + 4 * n + 14 * (b + 6)) := by
            refine detSpec_weaken (detSpec_assign_const rOutRow _ _
              (fun _ => partialRow colF (j + 1) hj) (6 * R + 4 * n + 14 * (b + 6)) ?_ ?_)
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            · intro e ⟨hPre, ht⟩
              obtain ⟨hge, _⟩ := hGuard e hPre
              rw [hge] at ht
              have hij : i = j := by by_contra hne; rw [if_neg hne] at ht; simp at ht
              obtain ⟨⟨_, ⟨_, _, hC, _⟩, _, hRw, hOR⟩, hJ, _⟩ := hPre
              obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRow) (.var rJ) hj hRw hJ
              obtain ⟨h2, _⟩ := evalExpr_add_int e (.get (.var rRow) (.var rJ)) (.var rC) (A iF jF) c h1 hC
              have hEq : valOfInt (A iF jF + c) = colF jF := by
                have hF : iF = jF := Fin.ext hij
                simp only [colF, D, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hF,
                  ↓reduceIte, smul_eq_mul, mul_one]
              rw [hEq] at h2
              exact (evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h2).1
            · intro e ⟨hPre, ht⟩
              obtain ⟨hge, _⟩ := hGuard e hPre
              rw [hge] at ht
              have hij : i = j := by by_contra hne; rw [if_neg hne] at ht; simp at ht
              obtain ⟨⟨_, ⟨_, _, hC, _⟩, _, hRw, hOR⟩, hJ, _⟩ := hPre
              obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRow) (.var rJ) hj hRw hJ
              obtain ⟨h2, c2⟩ := evalExpr_add_int e (.get (.var rRow) (.var rJ)) (.var rC) (A iF jF) c h1 hC
              have hEq : valOfInt (A iF jF + c) = colF jF := by
                have hF : iF = jF := Fin.ext hij
                simp only [colF, D, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hF,
                  ↓reduceIte, smul_eq_mul, mul_one]
              rw [hEq] at h2
              obtain ⟨_, c3⟩ := evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h2
              have hR1 := hRowA_bl iF
              have ha1 : (A iF jF).natAbs.size ≤ b := hAb iF jF
              have ha2 : (A iF ⟨j, hj⟩).natAbs.size ≤ b := hAb iF ⟨j, hj⟩
              have hcb : (colF ⟨j, hj⟩).bitLen ≤ b + 3 := by
                simp only [colF, bitLen_valOfInt]; have := hDb iF ⟨j, hj⟩; omega
              rw [c3, c2, c1]
              simp only [evalExpr, hOR, hRw, hJ, hC, bitLen_valOfNat, bitLen_valOfInt]
              omega
            · intro e e' ⟨⟨⟨_, ⟨hi', hA, hC, hO⟩, hI, hRw, _⟩, _, _⟩, _⟩ he' _
              exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
                by rw [he', envSet_ne _ (by omega)]; exact hC,
                by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
                by rw [he', envSet_ne _ (by omega)]; exact hI,
                by rw [he', envSet_ne _ (by omega)]; exact hRw, by rw [he', envSet_self]⟩
          have hBranchF : DetSpec
              (.assign rOutRow (.push (.var rOutRow) (.get (.var rRow) (.var rJ))))
              (fun e => (InnerInv j e ∧ e rJ = valOfNat j ∧ e rN = valOfNat n) ∧
                (evalExpr e (.eq (.var rI) (.var rJ))).1.toBool = false)
              (fun _ e' => InnerInv (j + 1) e')
              (fun _ => 6 * R + 4 * n + 14 * (b + 6)) := by
            refine detSpec_weaken (detSpec_assign_const rOutRow _ _
              (fun _ => partialRow colF (j + 1) hj) (6 * R + 4 * n + 14 * (b + 6)) ?_ ?_)
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            · intro e ⟨hPre, hf⟩
              obtain ⟨hge, _⟩ := hGuard e hPre
              rw [hge] at hf
              have hij : i ≠ j := by intro heq; rw [if_pos heq] at hf; simp at hf
              obtain ⟨⟨_, _, _, hRw, hOR⟩, hJ, _⟩ := hPre
              obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRow) (.var rJ) hj hRw hJ
              have hEq : valOfInt (A iF jF) = colF jF := by
                have hF : iF ≠ jF := fun h => hij (congrArg Fin.val h)
                simp only [colF, D, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hF,
                  ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
              rw [hEq] at h1
              exact (evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h1).1
            · intro e ⟨hPre, hf⟩
              obtain ⟨hge, _⟩ := hGuard e hPre
              rw [hge] at hf
              have hij : i ≠ j := by intro heq; rw [if_pos heq] at hf; simp at hf
              obtain ⟨⟨_, _, _, hRw, hOR⟩, hJ, _⟩ := hPre
              obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfInt (A iF) e (.var rRow) (.var rJ) hj hRw hJ
              have hEq : valOfInt (A iF jF) = colF jF := by
                have hF : iF ≠ jF := fun h => hij (congrArg Fin.val h)
                simp only [colF, D, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hF,
                  ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
              rw [hEq] at h1
              obtain ⟨_, c2⟩ := evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h1
              have hR1 := hRowA_bl iF
              have hcb : (colF ⟨j, hj⟩).bitLen ≤ b + 3 := by
                simp only [colF, bitLen_valOfInt]; have := hDb iF ⟨j, hj⟩; omega
              rw [c2, c1]
              simp only [evalExpr, hOR, hRw, hJ, bitLen_valOfNat, bitLen_valOfInt]
              omega
            · intro e e' ⟨⟨⟨_, ⟨hi', hA, hC, hO⟩, hI, hRw, _⟩, _, _⟩, _⟩ he' _
              exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
                by rw [he', envSet_ne _ (by omega)]; exact hC,
                by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
                by rw [he', envSet_ne _ (by omega)]; exact hI,
                by rw [he', envSet_ne _ (by omega)]; exact hRw, by rw [he', envSet_self]⟩
          refine detSpec_weaken (detSpec_ite_const (fun e h => (hGuard e h).2) hBranchT hBranchF)
            (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
          intro _ _; rw [max_self]; dsimp only [B_in]; omega)
      have hPushOut : DetSpec (.assign rOut (.push (.var rOut) (.var rOutRow)))
          (fun e => InnerInv n e ∧ e rJ = valOfNat n ∧ e rN = valOfNat n)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * M_sz + 2 * R) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => partialRow rowF (i + 1) hi)
          (2 * M_sz + 2 * R)
          (fun e ⟨⟨_, ⟨_, _, _, hO⟩, _, _, hOR⟩, _, _⟩ =>
            (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO
              (hOR.trans (partialRow_valOfFinVec valOfInt (D iF)))).1)
          (fun e ⟨⟨_, ⟨hi', _, _, hO⟩, _, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF ⟨i, hi⟩ :=
              hOR.trans (partialRow_valOfFinVec valOfInt (D iF))
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO hOR').2
            have h1 := bitLen_partialRow_le rowF i hi' (B := R) hRowD_bl
            have h2 : i * (1 + R) ≤ n * (1 + R) := Nat.mul_le_mul_right _ hi'
            have h3 : 1 + n * (1 + R) = M_sz := by dsimp only [R, M_sz]; ring
            have h4 : (rowF ⟨i, hi⟩).bitLen ≤ R := hRowD_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hOR']; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, hA, hC, _⟩, _, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hC, by rw [he', envSet_self]⟩
      exact detSpec_seq_frame hG1 (detSpec_seq_frame
        (detSpec_weaken hG2 (fun _ h => h) (fun _ _ _ ⟨h1, h2⟩ _ => ⟨⟨Nat.zero_le n, h1⟩, h2⟩)
          (fun _ _ => le_rfl))
        (detSpec_seq_frame hForJ hPushOut)))
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun e => e aReg = valOfIntMat A ∧ e cReg = valOfInt c)
      (fun _ e' => e' rA = valOfIntMat A ∧ e' cReg = valOfInt c) (fun _ => M_sz) := by
    refine detSpec_weaken (detSpec_assign_const rA (.var aReg) _ (fun _ => valOfIntMat A) M_sz
      (fun e ⟨h1, _⟩ => by simp [evalExpr, h1])
      (fun e ⟨h1, _⟩ => by simp [evalExpr, h1]; exact hLenA))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨_, h2⟩ he' _
    exact ⟨by rw [he', envSet_self], by rw [he', envSet_ne _ hc_ne]; exact h2⟩
  have hI2 : DetSpec (.assign rC (.var cReg))
      (fun e => e rA = valOfIntMat A ∧ e cReg = valOfInt c)
      (fun _ e' => e' rA = valOfIntMat A ∧ e' rC = valOfInt c) (fun _ => b + 2) := by
    refine detSpec_weaken (detSpec_assign_const rC (.var cReg) _ (fun _ => valOfInt c) (b + 2)
      (fun e ⟨_, h2⟩ => by simp [evalExpr, h2])
      (fun e ⟨_, h2⟩ => by simp [evalExpr, h2, bitLen_valOfInt]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1, by rw [he', envSet_self]⟩
  have hI3 : DetSpec (.assign rN (.len (.var rA)))
      (fun e => e rA = valOfIntMat A ∧ e rC = valOfInt c)
      (fun _ e' => e' rA = valOfIntMat A ∧ e' rC = valOfInt c ∧ e' rN = valOfNat n)
      (fun _ => 2 * M_sz) := by
    refine detSpec_weaken (detSpec_assign_const rN (.len (.var rA)) _ (fun _ => valOfNat n) (2 * M_sz)
      (fun e ⟨h1, _⟩ => (evalExpr_len_valOfIntMat A e (.var rA) h1).1)
      (fun e ⟨h1, _⟩ => by
        have hc := (evalExpr_len_valOfIntMat A e (.var rA) h1).2
        rw [hc]; simp only [evalExpr, h1]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2, by rw [he', envSet_self]⟩
  have hI4 : DetSpec (.assign rOut .emptyArr)
      (fun e => e rA = valOfIntMat A ∧ e rC = valOfInt c ∧ e rN = valOfNat n)
      (fun _ e' => OuterInv 0 e' ∧ e' rN = valOfNat n) (fun _ => 1) := by
    refine detSpec_weaken (detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3⟩ he' _
    exact ⟨⟨Nat.zero_le n, by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2, by rw [he', envSet_self]; rfl⟩,
      by rw [he', envSet_ne _ (by omega)]; exact h3⟩
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun e => OuterInv n e ∧ e rI = valOfNat n ∧ e rN = valOfNat n)
      (fun _ e' => e' dst = valOfIntMat D) (fun _ => M_sz) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfIntMat D) M_sz
      (fun e ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        simp only [evalExpr, hO]
        exact partialRow_valOfFinVec (fun i : Fin n => valOfFinVec valOfInt (D i)) id)
      (fun e ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hEq : partialRow rowF n le_rfl = valOfIntMat D :=
          partialRow_valOfFinVec (fun i : Fin n => valOfFinVec valOfInt (D i)) id
        simp only [evalExpr, hO, hEq]; exact hLenD))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hAll := detSpec_seq_frame hI1 (detSpec_seq_frame hI2 (detSpec_seq_frame hI3
    (detSpec_seq_frame hI4 (detSpec_seq_frame hForI hFin))))
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costIntMatAddDiag
  set N1 := n + 1
  set B6 := b + 6
  set X1 := N1 * B6
  set X2 := N1 ^ 2 * B6
  set X3 := N1 ^ 3 * B6
  have hX12 : X1 ≤ X2 := Nat.mul_le_mul_right B6 (Nat.le_self_pow (by decide) N1)
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right B6 (Nat.pow_le_pow_right (by omega) (by decide))
  have h6N_X1 : 6 * N1 ≤ X1 := by rw [mul_comm]; exact Nat.mul_le_mul_left N1 (by omega)
  have hB6_X1 : B6 ≤ X1 := Nat.le_mul_of_pos_left B6 (by omega)
  have hR_le : R ≤ X1 := by dsimp only [R, X1, N1, B6]; nlinarith
  have hM_le : M_sz ≤ X2 := by dsimp only [M_sz, X2, N1, B6]; nlinarith
  have hBin_le : B_in ≤ 30 * X1 := by dsimp only [B_in]; omega
  have hForJ_le : B_forJ ≤ 40 * X2 := by
    dsimp only [B_forJ]
    have h1 : (5 * n.size + 17) + (1 + B_in + (2 * n.size + 10)) ≤ 36 * X1 := by omega
    have h2 : n * ((5 * n.size + 17) + (1 + B_in + (2 * n.size + 10))) ≤ 36 * X2 := by
      calc n * ((5 * n.size + 17) + (1 + B_in + (2 * n.size + 10)))
          ≤ N1 * (36 * X1) := Nat.mul_le_mul (by omega) h1
        _ = 36 * X2 := by dsimp only [X1, X2]; ring
    omega
  have hOut_le : B_outer ≤ 52 * X2 := by dsimp only [B_outer]; omega
  have hStep_le : (5 * n.size + 17) + (1 + B_outer + (2 * n.size + 10)) ≤ 60 * X2 := by omega
  have hnStep : n * ((5 * n.size + 17) + (1 + B_outer + (2 * n.size + 10))) ≤ 60 * X3 := by
    calc n * ((5 * n.size + 17) + (1 + B_outer + (2 * n.size + 10)))
        ≤ N1 * (60 * X2) := Nat.mul_le_mul (by omega) hStep_le
      _ = 60 * X3 := by dsimp only [X2, X3]; ring
  rw [show 100 * (n + 1) ^ 3 * (b + 6) = 100 * X3 by dsimp only [X3, N1, B6]; ring]
  omega

/-- Extract integer real-part (`isIm = false`) or imaginary-part (`isIm = true`) matrix from a
`DyadicMat m`. Uses 7 scratch registers `[base, base + 7)`. -/
def progDyadicMatPart (isIm : Bool) (yReg dst base : ℕ) : DetProg :=
  let rY := base
  let rM := base + 1
  let rI := base + 2
  let rJ := base + 3
  let rRow := base + 4
  let rOutRow := base + 5
  let rOut := base + 6
  .assign rY (.var yReg) ;;
  .assign rM (.len (.var rY)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rM (
    .assign rRow (.get (.var rY) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rM (
      .assign rOutRow (.push (.var rOutRow)
        (.get (.get (.var rRow) (.var rJ)) (.const (if isIm then 1 else 0))))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  ) ;;
  .assign dst (.var rOut)

lemma progDyadicMatPart_mods (isIm : Bool) (yReg dst base : ℕ) :
    ∀ r ∈ (progDyadicMatPart isIm yReg dst base).mods, r = dst ∨ InBlock r base 7 := by
  intro r hr
  simp only [progDyadicMatPart, progFor_mods, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, or_assoc] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost upper bound for `progDyadicMatPart`. -/
def costDyadicMatPart (m b : ℕ) : ℕ :=
  160 * (m + 1) ^ 3 * (b + 6)

theorem progDyadicMatPart_spec (isIm : Bool) (yReg dst base m : ℕ) (Y : DyadicMat m) :
    DetSpec (progDyadicMatPart isIm yReg dst base)
      (fun env => env yReg = valOfDyadicMat Y)
      (fun _ env' => env' dst =
        valOfIntMat (Matrix.of fun i j => if isIm then (Y i j).im else (Y i j).re))
      (fun _ => costDyadicMatPart m Y.maxBitLen) := by
  unfold progDyadicMatPart
  set rY := base
  set rM := base + 1
  set rI := base + 2
  set rJ := base + 3
  set rRow := base + 4
  set rOutRow := base + 5
  set rOut := base + 6
  set b := Y.maxBitLen
  set P : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun i j => if isIm then (Y i j).im else (Y i j).re
  have hPb : ∀ i j, (P i j).natAbs.size ≤ b := by
    intro i j
    have hcb := Y.coordBitLen_le_maxBitLen i j
    cases isIm
    · have := dyadicC_re_size_le (Y i j)
      simp only [P, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte]; omega
    · have := dyadicC_im_size_le (Y i j)
      simp only [P, Matrix.of_apply, ↓reduceIte]; omega
  set R_dy := 1 + m * (3 * b + 8)
  set M_dy := 1 + 2 * m + m * m * (3 * b + 8)
  set R_int := 1 + m * (b + 3)
  set M_int := 1 + 2 * m + m * m * (b + 3)
  have hLenY : (valOfDyadicMat Y).bitLen ≤ M_dy := bitLen_valOfDyadicMat_bound_aux Y le_rfl
  have hLenP : (valOfIntMat P).bitLen ≤ M_int := bitLen_valOfIntMat_le P hPb
  have hRowY_bl : ∀ i : Fin m, (valOfFinVec valOfDyadicC (Y i)).bitLen ≤ R_dy :=
    fun i => bitLen_valOfDyadicRow_le_aux (Y i) (fun j => Y.coordBitLen_le_maxBitLen i j)
  have hRowP_bl : ∀ i : Fin m, (valOfFinVec valOfInt (P i)).bitLen ≤ R_int :=
    fun i => bitLen_valOfIntRow_le (P i) (hPb i)
  have hms : m.size ≤ m := nat_size_le_self m
  set B_in : ℕ := 6 * R_dy + 4 * m + 16 * (b + 6)
  set B_forJ : ℕ := 1 + 2 + (m * ((5 * m.size + 17) + (1 + B_in + (2 * m.size + 10))) + (5 * m.size + 17))
  set B_outer : ℕ := 1 + (2 * M_dy + 2 * m + 6) + (1 + 1 + (1 + B_forJ + (2 * M_int + 2 * R_int)))
  set rowF : Fin m → Val := fun i => valOfFinVec valOfInt (P i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ m, env rY = valOfDyadicMat Y ∧ env rOut = partialRow rowF i hi
  set bodyJ : DetProg :=
    .assign rOutRow (.push (.var rOutRow)
      (.get (.get (.var rRow) (.var rJ)) (.const (if isIm then 1 else 0))))
  set bodyI : DetProg :=
    .assign rRow (.get (.var rY) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rM bodyJ ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  have hForI := detSpec_for rI rM m bodyI OuterInv B_outer (by omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (fun i env v ⟨hi, h1, h2⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h1, by rw [envSet_ne _ (by omega)]; exact h2⟩)
    (fun i hi => by
      set iF : Fin m := ⟨i, hi⟩
      set colF : Fin m → Val := fun j => valOfInt (P iF j)
      have his : i.size ≤ m := le_trans (nat_size_le_self i) (le_of_lt hi)
      have hG1 : DetSpec (.assign rRow (.get (.var rY) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m)
          (fun _ e' => OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRow = valOfFinVec valOfDyadicC (Y iF))
          (fun _ => 2 * M_dy + 2 * m + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRow _ _
          (fun _ => valOfFinVec valOfDyadicC (Y iF)) (2 * M_dy + 2 * m + 6)
          (fun e ⟨⟨_, hY, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfDyadicMat Y e (.var rY) (.var rI) hi hY hI).1)
          (fun e ⟨⟨_, hY, _⟩, hI, _⟩ => by
            have hc := (evalExpr_get_valOfDyadicMat Y e (.var rY) (.var rI) hi hY hI).2
            rw [hc]; simp only [evalExpr, hY, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hY, hO⟩, hI, hM⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hY,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.assign rOutRow .emptyArr)
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
            e rRow = valOfFinVec valOfDyadicC (Y iF))
          (fun _ e' => (OuterInv i e' ∧ e' rI = valOfNat i ∧
            e' rRow = valOfFinVec valOfDyadicC (Y iF) ∧
            e' rOutRow = partialRow colF 0 (Nat.zero_le m)) ∧ e' rM = valOfNat m)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rOutRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hY, hO⟩, hI, hM, hRw⟩ he' _
        exact ⟨⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hY,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hRw,
          by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hM⟩
      set InnerInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ m, OuterInv i e ∧ e rI = valOfNat i ∧
          e rRow = valOfFinVec valOfDyadicC (Y iF) ∧ e rOutRow = partialRow colF j hj
      have hForJ := detSpec_for rJ rM m bodyJ InnerInv B_in (by omega)
        (by simp [bodyJ, Stmt.mods]; omega) (by simp [bodyJ, Stmt.mods]; omega)
        (fun j e v ⟨hj, ⟨hi', hY, hO⟩, hI, hRw, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact hY,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hI,
            by rw [envSet_ne _ (by omega)]; exact hRw,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          set jF : Fin m := ⟨j, hj⟩
          have hjs : j.size ≤ m := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hOR_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ R_int := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj) (B := b + 2)
              (fun k => by simp only [colF, bitLen_valOfInt]; have := hPb iF k; omega)
            have h2 : j * (1 + (b + 2)) ≤ m * (b + 3) := by
              rw [show 1 + (b + 2) = b + 3 by omega]; exact Nat.mul_le_mul_right _ (le_of_lt hj)
            omega
          have hR_le : R_int ≤ R_dy := by
            dsimp only [R_int, R_dy]
            have : m * (b + 3) ≤ m * (3 * b + 8) := Nat.mul_le_mul_left m (by omega)
            omega
          refine detSpec_weaken (detSpec_assign_const rOutRow _ _
            (fun _ => partialRow colF (j + 1) hj) B_in ?_ ?_)
            (fun _ h => h) ?_ (fun _ _ => le_rfl)
          · intro e ⟨⟨_, _, _, hRw, hOR⟩, hJ, _⟩
            obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfDyadicC (Y iF) e (.var rRow) (.var rJ) hj hRw hJ
            cases isIm
            · obtain ⟨h2, _⟩ := evalExpr_get_valOfDyadicC_0 e _ (Y iF jF) h1
              exact (evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h2).1
            · obtain ⟨h2, _⟩ := evalExpr_get_valOfDyadicC_1 e _ (Y iF jF) h1
              exact (evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h2).1
          · intro e ⟨⟨_, _, _, hRw, hOR⟩, hJ, _⟩
            obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfDyadicC (Y iF) e (.var rRow) (.var rJ) hj hRw hJ
            have hR1 := hRowY_bl iF
            have hDbl : (valOfDyadicC (Y iF jF)).bitLen ≤ 3 * b + 7 :=
              le_trans (bitLen_valOfDyadicC_le (Y iF jF))
                (by have := Y.coordBitLen_le_maxBitLen iF jF; omega)
            have hcf : (colF ⟨j, hj⟩).bitLen ≤ b + 2 := by
              simp only [colF, bitLen_valOfInt]; have := hPb iF ⟨j, hj⟩; omega
            cases isIm
            · obtain ⟨h2, c2⟩ := evalExpr_get_valOfDyadicC_0 e _ (Y iF jF) h1
              obtain ⟨_, c3⟩ := evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h2
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [c3, c2, c1]; simp only [evalExpr, hOR, hRw, hJ, bitLen_valOfNat]; omega
            · obtain ⟨h2, c2⟩ := evalExpr_get_valOfDyadicC_1 e _ (Y iF jF) h1
              obtain ⟨_, c3⟩ := evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR h2
              simp only [↓reduceIte]
              rw [c3, c2, c1]; simp only [evalExpr, hOR, hRw, hJ, bitLen_valOfNat]; omega
          · intro e e' ⟨⟨_, ⟨hi', hY, hO⟩, hI, hRw, _⟩, _, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hY,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI,
              by rw [he', envSet_ne _ (by omega)]; exact hRw, by rw [he', envSet_self]⟩)
      have hPushOut : DetSpec (.assign rOut (.push (.var rOut) (.var rOutRow)))
          (fun e => InnerInv m e ∧ e rJ = valOfNat m ∧ e rM = valOfNat m)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * M_int + 2 * R_int) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => partialRow rowF (i + 1) hi)
          (2 * M_int + 2 * R_int)
          (fun e ⟨⟨_, ⟨_, _, hO⟩, _, _, hOR⟩, _, _⟩ =>
            (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO
              (hOR.trans (partialRow_valOfFinVec valOfInt (P iF)))).1)
          (fun e ⟨⟨_, ⟨hi', _, hO⟩, _, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF ⟨i, hi⟩ :=
              hOR.trans (partialRow_valOfFinVec valOfInt (P iF))
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO hOR').2
            have h1 := bitLen_partialRow_le rowF i hi' (B := R_int) hRowP_bl
            have h2 : i * (1 + R_int) ≤ m * (1 + R_int) := Nat.mul_le_mul_right _ hi'
            have h3 : 1 + m * (1 + R_int) = M_int := by dsimp only [R_int, M_int]; ring
            have h4 : (rowF ⟨i, hi⟩).bitLen ≤ R_int := hRowP_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hOR']; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, hY, _⟩, _, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hY, by rw [he', envSet_self]⟩
      exact detSpec_seq_frame hG1 (detSpec_seq_frame
        (detSpec_weaken hG2 (fun _ h => h) (fun _ _ _ ⟨h1, h2⟩ _ => ⟨⟨Nat.zero_le m, h1⟩, h2⟩)
          (fun _ _ => le_rfl))
        (detSpec_seq_frame hForJ hPushOut)))
  have hI1 : DetSpec (.assign rY (.var yReg))
      (fun e => e yReg = valOfDyadicMat Y)
      (fun _ e' => e' rY = valOfDyadicMat Y) (fun _ => M_dy) :=
    detSpec_weaken (detSpec_assign_const rY (.var yReg) _ (fun _ => valOfDyadicMat Y) M_dy
      (fun e h => by simp [evalExpr, h]) (fun e h => by simp [evalExpr, h]; exact hLenY))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hI2 : DetSpec (.assign rM (.len (.var rY)))
      (fun e => e rY = valOfDyadicMat Y)
      (fun _ e' => e' rY = valOfDyadicMat Y ∧ e' rM = valOfNat m) (fun _ => 2 * M_dy) := by
    refine detSpec_weaken (detSpec_assign_const rM (.len (.var rY)) _ (fun _ => valOfNat m) (2 * M_dy)
      (fun e h => (evalExpr_len_valOfDyadicMat Y e (.var rY) h).1)
      (fun e h => by
        have hc := (evalExpr_len_valOfDyadicMat Y e (.var rY) h).2
        rw [hc]
        dsimp only [evalExpr] at h ⊢
        rw [h]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' hY he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hY, by rw [he', envSet_self]⟩
  have hI3 : DetSpec (.assign rOut .emptyArr)
      (fun e => e rY = valOfDyadicMat Y ∧ e rM = valOfNat m)
      (fun _ e' => OuterInv 0 e' ∧ e' rM = valOfNat m) (fun _ => 1) := by
    refine detSpec_weaken (detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨hY, hM⟩ he' _
    exact ⟨⟨Nat.zero_le m, by rw [he', envSet_ne _ (by omega)]; exact hY,
      by rw [he', envSet_self]; rfl⟩, by rw [he', envSet_ne _ (by omega)]; exact hM⟩
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun e => OuterInv m e ∧ e rI = valOfNat m ∧ e rM = valOfNat m)
      (fun _ e' => e' dst = valOfIntMat P) (fun _ => M_int) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfIntMat P) M_int
      (fun e ⟨⟨_, _, hO⟩, _, _⟩ => by
        simp only [evalExpr, hO]
        exact partialRow_valOfFinVec (fun i : Fin m => valOfFinVec valOfInt (P i)) id)
      (fun e ⟨⟨_, _, hO⟩, _, _⟩ => by
        have hEq : partialRow rowF m le_rfl = valOfIntMat P :=
          partialRow_valOfFinVec (fun i : Fin m => valOfFinVec valOfInt (P i)) id
        simp only [evalExpr, hO, hEq]; exact hLenP))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hAll := detSpec_seq_frame hI1 (detSpec_seq_frame hI2 (detSpec_seq_frame hI3
    (detSpec_seq_frame hForI hFin)))
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costDyadicMatPart
  set M1 := m + 1
  set B6 := b + 6
  set X1 := M1 * B6
  set X2 := M1 ^ 2 * B6
  set X3 := M1 ^ 3 * B6
  have hX12 : X1 ≤ X2 := Nat.mul_le_mul_right B6 (Nat.le_self_pow (by decide) M1)
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right B6 (Nat.pow_le_pow_right (by omega) (by decide))
  have h6M_X1 : 6 * M1 ≤ X1 := by rw [mul_comm]; exact Nat.mul_le_mul_left M1 (by omega)
  have hB6_X1 : B6 ≤ X1 := Nat.le_mul_of_pos_left B6 (by omega)
  have hRdy_le : R_dy ≤ 3 * X1 := by dsimp only [R_dy, X1, M1, B6]; nlinarith
  have hMdy_le : M_dy ≤ 3 * X2 := by dsimp only [M_dy, X2, M1, B6]; nlinarith
  have hRint_le : R_int ≤ X1 := by dsimp only [R_int, X1, M1, B6]; nlinarith
  have hMint_le : M_int ≤ X2 := by dsimp only [M_int, X2, M1, B6]; nlinarith
  have hBin_le : B_in ≤ 40 * X1 := by dsimp only [B_in]; omega
  have hForJ_le : B_forJ ≤ 52 * X2 := by
    dsimp only [B_forJ]
    have h1 : (5 * m.size + 17) + (1 + B_in + (2 * m.size + 10)) ≤ 46 * X1 := by omega
    have h2 : m * ((5 * m.size + 17) + (1 + B_in + (2 * m.size + 10))) ≤ 46 * X2 := by
      calc m * ((5 * m.size + 17) + (1 + B_in + (2 * m.size + 10)))
          ≤ M1 * (46 * X1) := Nat.mul_le_mul (by omega) h1
        _ = 46 * X2 := by dsimp only [X1, X2]; ring
    omega
  have hOut_le : B_outer ≤ 72 * X2 := by dsimp only [B_outer]; omega
  have hStep_le : (5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10)) ≤ 80 * X2 := by omega
  have hmStep : m * ((5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10))) ≤ 80 * X3 := by
    calc m * ((5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10)))
        ≤ M1 * (80 * X2) := Nat.mul_le_mul (by omega) hStep_le
      _ = 80 * X3 := by dsimp only [X2, X3]; ring
  rw [show 160 * (m + 1) ^ 3 * (b + 6) = 160 * X3 by dsimp only [X3, M1, B6]; ring]
  omega

/-- Build the `2m × 2m` integer symmetric lift `CompilerMath.intRealLift Hr Hi = [[Hr, -Hi], [Hi, Hr]]`.
Uses 9 scratch registers `[base, base + 9)`. -/
def progIntRealLift (hrReg hiReg dst base : ℕ) : DetProg :=
  let rHr := base
  let rHi := base + 1
  let rM := base + 2
  let rI := base + 3
  let rJ := base + 4
  let rRowR := base + 5
  let rRowI := base + 6
  let rOutRow := base + 7
  let rOut := base + 8
  .assign rHr (.var hrReg) ;;
  .assign rHi (.var hiReg) ;;
  .assign rM (.len (.var rHr)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rM (
    .assign rRowR (.get (.var rHr) (.var rI)) ;;
    .assign rRowI (.get (.var rHi) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rM (
      .assign rOutRow (.push (.var rOutRow) (.get (.var rRowR) (.var rJ)))
    ) ;;
    progFor rJ rM (
      .assign rOutRow (.push (.var rOutRow) (eNeg (.get (.var rRowI) (.var rJ))))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  ) ;;
  progFor rI rM (
    .assign rRowI (.get (.var rHi) (.var rI)) ;;
    .assign rRowR (.get (.var rHr) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rM (
      .assign rOutRow (.push (.var rOutRow) (.get (.var rRowI) (.var rJ)))
    ) ;;
    progFor rJ rM (
      .assign rOutRow (.push (.var rOutRow) (.get (.var rRowR) (.var rJ)))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  ) ;;
  .assign dst (.var rOut)

lemma progIntRealLift_mods (hrReg hiReg dst base : ℕ) :
    ∀ r ∈ (progIntRealLift hrReg hiReg dst base).mods, r = dst ∨ InBlock r base 9 := by
  intro r hr
  simp only [progIntRealLift, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl |
      (rfl | rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl) | rfl) |
      (rfl | rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl) | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost upper bound for `progIntRealLift`. -/
def costIntRealLift (m b : ℕ) : ℕ :=
  400 * (m + 1) ^ 3 * (b + 6)

theorem progIntRealLift_spec (hrReg hiReg dst base m : ℕ)
    (Hr Hi : Matrix (Fin m) (Fin m) ℤ) (hhiReg : OutBlock hiReg base 9) :
    DetSpec (progIntRealLift hrReg hiReg dst base)
      (fun env => env hrReg = valOfIntMat Hr ∧ env hiReg = valOfIntMat Hi)
      (fun _ env' => env' dst = valOfIntMat (CompilerMath.intRealLift Hr Hi))
      (fun _ => costIntRealLift m (max (intMatMaxBits Hr) (intMatMaxBits Hi))) := by
  unfold progIntRealLift
  set rHr := base
  set rHi := base + 1
  set rM := base + 2
  set rI := base + 3
  set rJ := base + 4
  set rRowR := base + 5
  set rRowI := base + 6
  set rOutRow := base + 7
  set rOut := base + 8
  set b := max (intMatMaxBits Hr) (intMatMaxBits Hi)
  set L : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := CompilerMath.intRealLift Hr Hi
  have hhi_ne : hiReg ≠ rHr := outBlock_ne_inBlock hhiReg ⟨by omega, by omega⟩
  have hHrb : ∀ i j, (Hr i j).natAbs.size ≤ b :=
    fun i j => le_trans (natAbs_size_le_intMatMaxBits Hr i j) (le_max_left _ _)
  have hHib : ∀ i j, (Hi i j).natAbs.size ≤ b :=
    fun i j => le_trans (natAbs_size_le_intMatMaxBits Hi i j) (le_max_right _ _)
  have hLb : ∀ p q, (L p q).natAbs.size ≤ b :=
    fun p q => le_trans (natAbs_size_le_intMatMaxBits L p q) (intMatMaxBits_intRealLift_le Hr Hi)
  set R_m := 1 + m * (b + 3)
  set R_2m := 1 + (2 * m) * (b + 3)
  set M_m := 1 + 2 * m + m * m * (b + 3)
  set M_2m := 1 + 2 * (2 * m) + (2 * m) * (2 * m) * (b + 3)
  have hLenHr : (valOfIntMat Hr).bitLen ≤ M_m := bitLen_valOfIntMat_le Hr hHrb
  have hLenHi : (valOfIntMat Hi).bitLen ≤ M_m := bitLen_valOfIntMat_le Hi hHib
  have hLenL : (valOfIntMat L).bitLen ≤ M_2m := bitLen_valOfIntMat_le L hLb
  have hRowHr_bl : ∀ i : Fin m, (valOfFinVec valOfInt (Hr i)).bitLen ≤ R_m :=
    fun i => bitLen_valOfIntRow_le (Hr i) (hHrb i)
  have hRowHi_bl : ∀ i : Fin m, (valOfFinVec valOfInt (Hi i)).bitLen ≤ R_m :=
    fun i => bitLen_valOfIntRow_le (Hi i) (hHib i)
  have hRowL_bl : ∀ p : Fin (2 * m), (valOfFinVec valOfInt (L p)).bitLen ≤ R_2m :=
    fun p => bitLen_valOfIntRow_le (L p) (hLb p)
  have hms : m.size ≤ m := nat_size_le_self m
  set B_in : ℕ := 6 * R_2m + 4 * m + 14 * (b + 6)
  set B_forJ : ℕ := 1 + 2 + (m * ((5 * m.size + 17) + (1 + B_in + (2 * m.size + 10))) + (5 * m.size + 17))
  set B_outer : ℕ := 1 + (2 * M_m + 2 * m + 6) + (1 + (2 * M_m + 2 * m + 6) +
    (1 + 1 + (1 + B_forJ + (1 + B_forJ + (2 * M_2m + 2 * R_2m)))))
  set rowF : Fin (2 * m) → Val := fun p => valOfFinVec valOfInt (L p)
  set OuterInv1 : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ m, env rHr = valOfIntMat Hr ∧ env rHi = valOfIntMat Hi ∧
      env rOut = partialRow rowF i (by omega)
  set OuterInv2 : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ m, env rHr = valOfIntMat Hr ∧ env rHi = valOfIntMat Hi ∧
      env rOut = partialRow rowF (m + i) (by omega)
  set body1 : DetProg :=
    .assign rRowR (.get (.var rHr) (.var rI)) ;;
    .assign rRowI (.get (.var rHi) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rM (.assign rOutRow (.push (.var rOutRow) (.get (.var rRowR) (.var rJ)))) ;;
    progFor rJ rM (.assign rOutRow (.push (.var rOutRow) (eNeg (.get (.var rRowI) (.var rJ))))) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  set body2 : DetProg :=
    .assign rRowI (.get (.var rHi) (.var rI)) ;;
    .assign rRowR (.get (.var rHr) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rM (.assign rOutRow (.push (.var rOutRow) (.get (.var rRowI) (.var rJ)))) ;;
    progFor rJ rM (.assign rOutRow (.push (.var rOutRow) (.get (.var rRowR) (.var rJ)))) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  have hFor1 := detSpec_for rI rM m body1 OuterInv1 B_outer (by omega)
    (by simp [body1, progFor_mods, Stmt.mods]; omega)
    (by simp [body1, progFor_mods, Stmt.mods]; omega)
    (fun i env v ⟨hi, h1, h2, h3⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3⟩)
    (fun i hi => by
      set iF : Fin m := ⟨i, hi⟩
      set pF : Fin (2 * m) := ⟨i, by omega⟩
      set colF : Fin (2 * m) → Val := fun q => valOfInt (L pF q)
      have his : i.size ≤ m := le_trans (nat_size_le_self i) (le_of_lt hi)
      have hG1 : DetSpec (.assign rRowR (.get (.var rHr) (.var rI)))
          (fun e => OuterInv1 i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m)
          (fun _ e' => OuterInv1 i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowR = valOfFinVec valOfInt (Hr iF))
          (fun _ => 2 * M_m + 2 * m + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRowR _ _
          (fun _ => valOfFinVec valOfInt (Hr iF)) (2 * M_m + 2 * m + 6)
          (fun e ⟨⟨_, h1, _, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfIntMat Hr e (.var rHr) (.var rI) hi h1 hI).1)
          (fun e ⟨⟨_, h1, _, _⟩, hI, _⟩ => by
            have hc := (evalExpr_get_valOfIntMat Hr e (.var rHr) (.var rI) hi h1 hI).2
            rw [hc]; simp only [evalExpr, h1, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', h1, h2, hO⟩, hI, hM⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.assign rRowI (.get (.var rHi) (.var rI)))
          (fun e => OuterInv1 i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
            e rRowR = valOfFinVec valOfInt (Hr iF))
          (fun _ e' => OuterInv1 i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowR = valOfFinVec valOfInt (Hr iF) ∧ e' rRowI = valOfFinVec valOfInt (Hi iF))
          (fun _ => 2 * M_m + 2 * m + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRowI _ _
          (fun _ => valOfFinVec valOfInt (Hi iF)) (2 * M_m + 2 * m + 6)
          (fun e ⟨⟨_, _, h2, _⟩, hI, _, _⟩ =>
            (evalExpr_get_valOfIntMat Hi e (.var rHi) (.var rI) hi h2 hI).1)
          (fun e ⟨⟨_, _, h2, _⟩, hI, _, _⟩ => by
            have hc := (evalExpr_get_valOfIntMat Hi e (.var rHi) (.var rI) hi h2 hI).2
            rw [hc]; simp only [evalExpr, h2, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', h1, h2, hO⟩, hI, hM, hRR⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hRR, by rw [he', envSet_self]⟩
      have hG3 : DetSpec (.assign rOutRow .emptyArr)
          (fun e => OuterInv1 i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
            e rRowR = valOfFinVec valOfInt (Hr iF) ∧ e rRowI = valOfFinVec valOfInt (Hi iF))
          (fun _ e' => (∃ hj : 0 ≤ m, OuterInv1 i e' ∧ e' rI = valOfNat i ∧
            e' rRowR = valOfFinVec valOfInt (Hr iF) ∧ e' rRowI = valOfFinVec valOfInt (Hi iF) ∧
            e' rOutRow = partialRow colF 0 (Nat.zero_le _)) ∧ e' rM = valOfNat m)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rOutRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', h1, h2, hO⟩, hI, hM, hRR, hRI⟩ he' _
        exact ⟨⟨Nat.zero_le m, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hRR,
          by rw [he', envSet_ne _ (by omega)]; exact hRI, by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hM⟩
      set In1 : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ m, OuterInv1 i e ∧ e rI = valOfNat i ∧
          e rRowR = valOfFinVec valOfInt (Hr iF) ∧ e rRowI = valOfFinVec valOfInt (Hi iF) ∧
          e rOutRow = partialRow colF j (by omega)
      set In2 : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ m, OuterInv1 i e ∧ e rI = valOfNat i ∧
          e rRowR = valOfFinVec valOfInt (Hr iF) ∧ e rRowI = valOfFinVec valOfInt (Hi iF) ∧
          e rOutRow = partialRow colF (m + j) (by omega)
      have hForJ1 := detSpec_for rJ rM m
        (.assign rOutRow (.push (.var rOutRow) (.get (.var rRowR) (.var rJ)))) In1 B_in (by omega)
        (by simp [Stmt.mods]; omega) (by simp [Stmt.mods]; omega)
        (fun j e v ⟨hj, ⟨hi', h1, h2, hO⟩, hI, hRR, hRI, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact h1,
            by rw [envSet_ne _ (by omega)]; exact h2,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hI,
            by rw [envSet_ne _ (by omega)]; exact hRR,
            by rw [envSet_ne _ (by omega)]; exact hRI,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          have hjs : j.size ≤ m := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hj2 : j < 2 * m := by omega
          have hOR_bl : (partialRow colF j (le_of_lt hj2)).bitLen ≤ R_2m := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj2) (B := b + 2)
              (fun k => by simp only [colF, bitLen_valOfInt]; have := hLb pF k; omega)
            have h2 : j * (1 + (b + 2)) ≤ (2 * m) * (b + 3) := by
              rw [show 1 + (b + 2) = b + 3 by omega]; exact Nat.mul_le_mul_right _ (by omega)
            omega
          refine detSpec_weaken (detSpec_assign_const rOutRow _ _
            (fun _ => partialRow colF (j + 1) hj2) B_in ?_ ?_)
            (fun _ h => h) ?_ (fun _ _ => le_rfl)
          · intro e ⟨⟨_, _, _, hRR, _, hOR⟩, hJ, _⟩
            obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfInt (Hr iF) e (.var rRowR) (.var rJ) hj hRR hJ
            have hEq : valOfInt (Hr iF ⟨j, hj⟩) = colF ⟨j, hj2⟩ := by
              simp only [colF, L, pF, iF, intRealLift_apply_lt_lt Hr Hi hi hj]
            rw [hEq] at h1
            exact (evalExpr_push_partialRow colF hj2 e (.var rOutRow) _ hOR h1).1
          · intro e ⟨⟨_, _, _, hRR, _, hOR⟩, hJ, _⟩
            obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfInt (Hr iF) e (.var rRowR) (.var rJ) hj hRR hJ
            have hEq : valOfInt (Hr iF ⟨j, hj⟩) = colF ⟨j, hj2⟩ := by
              simp only [colF, L, pF, iF, intRealLift_apply_lt_lt Hr Hi hi hj]
            rw [hEq] at h1
            obtain ⟨_, c2⟩ := evalExpr_push_partialRow colF hj2 e (.var rOutRow) _ hOR h1
            have hR1 := hRowHr_bl iF
            have hRm_le : R_m ≤ R_2m := by
              dsimp only [R_m, R_2m]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 1
            have hcf : (colF ⟨j, hj2⟩).bitLen ≤ b + 2 := by
              simp only [colF, bitLen_valOfInt]; have := hLb pF ⟨j, hj2⟩; omega
            rw [c2, c1]; simp only [evalExpr, hOR, hRR, hJ, bitLen_valOfNat]; omega
          · intro e e' ⟨⟨_, ⟨hi', h1, h2, hO⟩, hI, hRR, hRI, _⟩, _, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact h1,
              by rw [he', envSet_ne _ (by omega)]; exact h2,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI,
              by rw [he', envSet_ne _ (by omega)]; exact hRR,
              by rw [he', envSet_ne _ (by omega)]; exact hRI, by rw [he', envSet_self]⟩)
      have hForJ2 := detSpec_for rJ rM m
        (.assign rOutRow (.push (.var rOutRow) (eNeg (.get (.var rRowI) (.var rJ))))) In2 B_in (by omega)
        (by simp [Stmt.mods]; omega) (by simp [Stmt.mods]; omega)
        (fun j e v ⟨hj, ⟨hi', h1, h2, hO⟩, hI, hRR, hRI, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact h1,
            by rw [envSet_ne _ (by omega)]; exact h2,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hI,
            by rw [envSet_ne _ (by omega)]; exact hRR,
            by rw [envSet_ne _ (by omega)]; exact hRI,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          have hjs : j.size ≤ m := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hj2 : m + j < 2 * m := by omega
          have hOR_bl : (partialRow colF (m + j) (le_of_lt hj2)).bitLen ≤ R_2m := by
            have h1 := bitLen_partialRow_le colF (m + j) (le_of_lt hj2) (B := b + 2)
              (fun k => by simp only [colF, bitLen_valOfInt]; have := hLb pF k; omega)
            have h2 : (m + j) * (1 + (b + 2)) ≤ (2 * m) * (b + 3) := by
              rw [show 1 + (b + 2) = b + 3 by omega]; exact Nat.mul_le_mul_right _ (by omega)
            omega
          refine detSpec_weaken (detSpec_assign_const rOutRow _ _
            (fun _ => partialRow colF (m + j + 1) hj2) B_in ?_ ?_)
            (fun _ h => h) ?_ (fun _ _ => le_rfl)
          · intro e ⟨⟨_, _, _, _, hRI, hOR⟩, hJ, _⟩
            obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfInt (Hi iF) e (.var rRowI) (.var rJ) hj hRI hJ
            obtain ⟨h2, _⟩ := evalExpr_neg_int e _ (Hi iF ⟨j, hj⟩) h1
            have hEq : valOfInt (-Hi iF ⟨j, hj⟩) = colF ⟨m + j, hj2⟩ := by
              simp only [colF, L, pF, iF, intRealLift_apply_lt_add Hr Hi hi hj]
            rw [hEq] at h2
            exact (evalExpr_push_partialRow colF hj2 e (.var rOutRow) _ hOR h2).1
          · intro e ⟨⟨_, _, _, _, hRI, hOR⟩, hJ, _⟩
            obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfInt (Hi iF) e (.var rRowI) (.var rJ) hj hRI hJ
            obtain ⟨h2, c2⟩ := evalExpr_neg_int e _ (Hi iF ⟨j, hj⟩) h1
            have hEq : valOfInt (-Hi iF ⟨j, hj⟩) = colF ⟨m + j, hj2⟩ := by
              simp only [colF, L, pF, iF, intRealLift_apply_lt_add Hr Hi hi hj]
            rw [hEq] at h2
            obtain ⟨_, c3⟩ := evalExpr_push_partialRow colF hj2 e (.var rOutRow) _ hOR h2
            have hR1 := hRowHi_bl iF; have ha := hHib iF ⟨j, hj⟩
            have hRm_le : R_m ≤ R_2m := by
              dsimp only [R_m, R_2m]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 1
            have hcf : (colF ⟨m + j, hj2⟩).bitLen ≤ b + 2 := by
              simp only [colF, bitLen_valOfInt]; have := hLb pF ⟨m + j, hj2⟩; omega
            rw [c3, c2, c1]; simp only [evalExpr, hOR, hRI, hJ, bitLen_valOfNat, bitLen_valOfInt]; omega
          · intro e e' ⟨⟨_, ⟨hi', h1, h2, hO⟩, hI, hRR, hRI, _⟩, _, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact h1,
              by rw [he', envSet_ne _ (by omega)]; exact h2,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI,
              by rw [he', envSet_ne _ (by omega)]; exact hRR,
              by rw [he', envSet_ne _ (by omega)]; exact hRI,
              by rw [he', envSet_self]; rfl⟩)
      have hPushOut : DetSpec (.assign rOut (.push (.var rOut) (.var rOutRow)))
          (fun e => In2 m e ∧ e rJ = valOfNat m ∧ e rM = valOfNat m)
          (fun _ e' => OuterInv1 (i + 1) e')
          (fun _ => 2 * M_2m + 2 * R_2m) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => partialRow rowF (i + 1) (by omega))
          (2 * M_2m + 2 * R_2m)
          (fun e ⟨⟨_, ⟨_, _, _, hO⟩, _, _, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF pF := by
              rw [hOR]
              exact partialRow_valOfFinVec_eq valOfInt (L pF) (by omega) (two_mul m).symm
            exact (evalExpr_push_partialRow rowF (by omega) e (.var rOut) (.var rOutRow) hO hOR').1)
          (fun e ⟨⟨_, ⟨hi', _, _, hO⟩, _, _, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF pF := by
              rw [hOR]
              exact partialRow_valOfFinVec_eq valOfInt (L pF) (by omega) (two_mul m).symm
            have hc := (evalExpr_push_partialRow rowF (by omega) e (.var rOut) (.var rOutRow) hO hOR').2
            have h1 := bitLen_partialRow_le rowF i (by omega) (B := R_2m) hRowL_bl
            have h2 : i * (1 + R_2m) ≤ (2 * m) * (1 + R_2m) := Nat.mul_le_mul_right _ (by omega)
            have h3 : 1 + (2 * m) * (1 + R_2m) = M_2m := by dsimp only [R_2m, M_2m]; ring
            have h4 : (rowF ⟨i, by omega⟩).bitLen ≤ R_2m := hRowL_bl ⟨i, by omega⟩
            have h4' : (rowF pF).bitLen ≤ R_2m := hRowL_bl pF
            rw [hc]; simp only [evalExpr, hO, hOR']; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, h1, h2, _⟩, _, _, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2, by rw [he', envSet_self]⟩
      have hForJ1' : DetSpec (progFor rJ rM (.assign rOutRow (.push (.var rOutRow) (.get (.var rRowR) (.var rJ)))))
          (fun e => In1 0 e ∧ e rM = valOfNat m)
          (fun _ e' => In2 0 e' ∧ e' rM = valOfNat m) (fun _ => B_forJ) :=
        detSpec_weaken hForJ1 (fun _ h => h)
          (fun _ _ _ ⟨⟨_, hO, hI, hRR, hRI, hOR⟩, _, hM⟩ _ =>
            ⟨⟨Nat.zero_le m, hO, hI, hRR, hRI, by simpa using hOR⟩, hM⟩)
          (fun _ _ => le_rfl)
      exact detSpec_seq_frame hG1 (detSpec_seq_frame hG2 (detSpec_seq_frame hG3
        (detSpec_seq_frame hForJ1' (detSpec_seq_frame hForJ2 hPushOut)))))
  have hFor2 := detSpec_for rI rM m body2 OuterInv2 B_outer (by omega)
    (by simp [body2, progFor_mods, Stmt.mods]; omega)
    (by simp [body2, progFor_mods, Stmt.mods]; omega)
    (fun i env v ⟨hi, h1, h2, h3⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3⟩)
    (fun i hi => by
      set iF : Fin m := ⟨i, hi⟩
      set pF : Fin (2 * m) := ⟨m + i, by omega⟩
      set colF : Fin (2 * m) → Val := fun q => valOfInt (L pF q)
      have his : i.size ≤ m := le_trans (nat_size_le_self i) (le_of_lt hi)
      have hG1 : DetSpec (.assign rRowI (.get (.var rHi) (.var rI)))
          (fun e => OuterInv2 i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m)
          (fun _ e' => OuterInv2 i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowI = valOfFinVec valOfInt (Hi iF))
          (fun _ => 2 * M_m + 2 * m + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRowI _ _
          (fun _ => valOfFinVec valOfInt (Hi iF)) (2 * M_m + 2 * m + 6)
          (fun e ⟨⟨_, _, h2, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfIntMat Hi e (.var rHi) (.var rI) hi h2 hI).1)
          (fun e ⟨⟨_, _, h2, _⟩, hI, _⟩ => by
            have hc := (evalExpr_get_valOfIntMat Hi e (.var rHi) (.var rI) hi h2 hI).2
            rw [hc]; simp only [evalExpr, h2, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', h1, h2, hO⟩, hI, hM⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.assign rRowR (.get (.var rHr) (.var rI)))
          (fun e => OuterInv2 i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
            e rRowI = valOfFinVec valOfInt (Hi iF))
          (fun _ e' => OuterInv2 i e' ∧ e' rI = valOfNat i ∧ e' rM = valOfNat m ∧
            e' rRowI = valOfFinVec valOfInt (Hi iF) ∧ e' rRowR = valOfFinVec valOfInt (Hr iF))
          (fun _ => 2 * M_m + 2 * m + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRowR _ _
          (fun _ => valOfFinVec valOfInt (Hr iF)) (2 * M_m + 2 * m + 6)
          (fun e ⟨⟨_, h1, _, _⟩, hI, _, _⟩ =>
            (evalExpr_get_valOfIntMat Hr e (.var rHr) (.var rI) hi h1 hI).1)
          (fun e ⟨⟨_, h1, _, _⟩, hI, _, _⟩ => by
            have hc := (evalExpr_get_valOfIntMat Hr e (.var rHr) (.var rI) hi h1 hI).2
            rw [hc]; simp only [evalExpr, h1, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', h1, h2, hO⟩, hI, hM, hRI⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_ne _ (by omega)]; exact hRI, by rw [he', envSet_self]⟩
      have hG3 : DetSpec (.assign rOutRow .emptyArr)
          (fun e => OuterInv2 i e ∧ e rI = valOfNat i ∧ e rM = valOfNat m ∧
            e rRowI = valOfFinVec valOfInt (Hi iF) ∧ e rRowR = valOfFinVec valOfInt (Hr iF))
          (fun _ e' => (∃ hj : 0 ≤ m, OuterInv2 i e' ∧ e' rI = valOfNat i ∧
            e' rRowI = valOfFinVec valOfInt (Hi iF) ∧ e' rRowR = valOfFinVec valOfInt (Hr iF) ∧
            e' rOutRow = partialRow colF 0 (Nat.zero_le _)) ∧ e' rM = valOfNat m)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rOutRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', h1, h2, hO⟩, hI, hM, hRI, hRR⟩ he' _
        exact ⟨⟨Nat.zero_le m, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hRI,
          by rw [he', envSet_ne _ (by omega)]; exact hRR, by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hM⟩
      set In1 : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ m, OuterInv2 i e ∧ e rI = valOfNat i ∧
          e rRowI = valOfFinVec valOfInt (Hi iF) ∧ e rRowR = valOfFinVec valOfInt (Hr iF) ∧
          e rOutRow = partialRow colF j (by omega)
      set In2 : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ m, OuterInv2 i e ∧ e rI = valOfNat i ∧
          e rRowI = valOfFinVec valOfInt (Hi iF) ∧ e rRowR = valOfFinVec valOfInt (Hr iF) ∧
          e rOutRow = partialRow colF (m + j) (by omega)
      have hForJ1 := detSpec_for rJ rM m
        (.assign rOutRow (.push (.var rOutRow) (.get (.var rRowI) (.var rJ)))) In1 B_in (by omega)
        (by simp [Stmt.mods]; omega) (by simp [Stmt.mods]; omega)
        (fun j e v ⟨hj, ⟨hi', h1, h2, hO⟩, hI, hRI, hRR, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact h1,
            by rw [envSet_ne _ (by omega)]; exact h2,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hI,
            by rw [envSet_ne _ (by omega)]; exact hRI,
            by rw [envSet_ne _ (by omega)]; exact hRR,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          have hjs : j.size ≤ m := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hj2 : j < 2 * m := by omega
          have hOR_bl : (partialRow colF j (le_of_lt hj2)).bitLen ≤ R_2m := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj2) (B := b + 2)
              (fun k => by simp only [colF, bitLen_valOfInt]; have := hLb pF k; omega)
            have h2 : j * (1 + (b + 2)) ≤ (2 * m) * (b + 3) := by
              rw [show 1 + (b + 2) = b + 3 by omega]; exact Nat.mul_le_mul_right _ (by omega)
            omega
          refine detSpec_weaken (detSpec_assign_const rOutRow _ _
            (fun _ => partialRow colF (j + 1) hj2) B_in ?_ ?_)
            (fun _ h => h) ?_ (fun _ _ => le_rfl)
          · intro e ⟨⟨_, _, _, hRI, _, hOR⟩, hJ, _⟩
            obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfInt (Hi iF) e (.var rRowI) (.var rJ) hj hRI hJ
            have hEq : valOfInt (Hi iF ⟨j, hj⟩) = colF ⟨j, hj2⟩ := by
              simp only [colF, L, pF, iF, intRealLift_apply_add_lt Hr Hi hi hj]
            rw [hEq] at h1
            exact (evalExpr_push_partialRow colF hj2 e (.var rOutRow) _ hOR h1).1
          · intro e ⟨⟨_, _, _, hRI, _, hOR⟩, hJ, _⟩
            obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfInt (Hi iF) e (.var rRowI) (.var rJ) hj hRI hJ
            have hEq : valOfInt (Hi iF ⟨j, hj⟩) = colF ⟨j, hj2⟩ := by
              simp only [colF, L, pF, iF, intRealLift_apply_add_lt Hr Hi hi hj]
            rw [hEq] at h1
            obtain ⟨_, c2⟩ := evalExpr_push_partialRow colF hj2 e (.var rOutRow) _ hOR h1
            have hR1 := hRowHi_bl iF
            have hRm_le : R_m ≤ R_2m := by
              dsimp only [R_m, R_2m]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 1
            have hcf : (colF ⟨j, hj2⟩).bitLen ≤ b + 2 := by
              simp only [colF, bitLen_valOfInt]; have := hLb pF ⟨j, hj2⟩; omega
            rw [c2, c1]; simp only [evalExpr, hOR, hRI, hJ, bitLen_valOfNat]; omega
          · intro e e' ⟨⟨_, ⟨hi', h1, h2, hO⟩, hI, hRI, hRR, _⟩, _, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact h1,
              by rw [he', envSet_ne _ (by omega)]; exact h2,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI,
              by rw [he', envSet_ne _ (by omega)]; exact hRI,
              by rw [he', envSet_ne _ (by omega)]; exact hRR, by rw [he', envSet_self]⟩)
      have hForJ2 := detSpec_for rJ rM m
        (.assign rOutRow (.push (.var rOutRow) (.get (.var rRowR) (.var rJ)))) In2 B_in (by omega)
        (by simp [Stmt.mods]; omega) (by simp [Stmt.mods]; omega)
        (fun j e v ⟨hj, ⟨hi', h1, h2, hO⟩, hI, hRI, hRR, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact h1,
            by rw [envSet_ne _ (by omega)]; exact h2,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hI,
            by rw [envSet_ne _ (by omega)]; exact hRI,
            by rw [envSet_ne _ (by omega)]; exact hRR,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          have hjs : j.size ≤ m := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hj2 : m + j < 2 * m := by omega
          have hOR_bl : (partialRow colF (m + j) (le_of_lt hj2)).bitLen ≤ R_2m := by
            have h1 := bitLen_partialRow_le colF (m + j) (le_of_lt hj2) (B := b + 2)
              (fun k => by simp only [colF, bitLen_valOfInt]; have := hLb pF k; omega)
            have h2 : (m + j) * (1 + (b + 2)) ≤ (2 * m) * (b + 3) := by
              rw [show 1 + (b + 2) = b + 3 by omega]; exact Nat.mul_le_mul_right _ (by omega)
            omega
          refine detSpec_weaken (detSpec_assign_const rOutRow _ _
            (fun _ => partialRow colF (m + j + 1) hj2) B_in ?_ ?_)
            (fun _ h => h) ?_ (fun _ _ => le_rfl)
          · intro e ⟨⟨_, _, _, _, hRR, hOR⟩, hJ, _⟩
            obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfInt (Hr iF) e (.var rRowR) (.var rJ) hj hRR hJ
            have hEq : valOfInt (Hr iF ⟨j, hj⟩) = colF ⟨m + j, hj2⟩ := by
              simp only [colF, L, pF, iF, intRealLift_apply_add_add Hr Hi hi hj]
            rw [hEq] at h1
            exact (evalExpr_push_partialRow colF hj2 e (.var rOutRow) _ hOR h1).1
          · intro e ⟨⟨_, _, _, _, hRR, hOR⟩, hJ, _⟩
            obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfInt (Hr iF) e (.var rRowR) (.var rJ) hj hRR hJ
            have hEq : valOfInt (Hr iF ⟨j, hj⟩) = colF ⟨m + j, hj2⟩ := by
              simp only [colF, L, pF, iF, intRealLift_apply_add_add Hr Hi hi hj]
            rw [hEq] at h1
            obtain ⟨_, c2⟩ := evalExpr_push_partialRow colF hj2 e (.var rOutRow) _ hOR h1
            have hR1 := hRowHr_bl iF
            have hRm_le : R_m ≤ R_2m := by
              dsimp only [R_m, R_2m]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 1
            have hcf : (colF ⟨m + j, hj2⟩).bitLen ≤ b + 2 := by
              simp only [colF, bitLen_valOfInt]; have := hLb pF ⟨m + j, hj2⟩; omega
            rw [c2, c1]; simp only [evalExpr, hOR, hRR, hJ, bitLen_valOfNat]; omega
          · intro e e' ⟨⟨_, ⟨hi', h1, h2, hO⟩, hI, hRI, hRR, _⟩, _, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact h1,
              by rw [he', envSet_ne _ (by omega)]; exact h2,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI,
              by rw [he', envSet_ne _ (by omega)]; exact hRI,
              by rw [he', envSet_ne _ (by omega)]; exact hRR,
              by rw [he', envSet_self]; rfl⟩)
      have hPushOut : DetSpec (.assign rOut (.push (.var rOut) (.var rOutRow)))
          (fun e => In2 m e ∧ e rJ = valOfNat m ∧ e rM = valOfNat m)
          (fun _ e' => OuterInv2 (i + 1) e')
          (fun _ => 2 * M_2m + 2 * R_2m) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _
          (fun _ => partialRow rowF (m + i + 1) (by omega))
          (2 * M_2m + 2 * R_2m)
          (fun e ⟨⟨_, ⟨_, _, _, hO⟩, _, _, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF pF := by
              rw [hOR]
              exact partialRow_valOfFinVec_eq valOfInt (L pF) (by omega) (two_mul m).symm
            exact (evalExpr_push_partialRow rowF (by omega) e (.var rOut) (.var rOutRow) hO hOR').1)
          (fun e ⟨⟨_, ⟨hi', _, _, hO⟩, _, _, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF pF := by
              rw [hOR]
              exact partialRow_valOfFinVec_eq valOfInt (L pF) (by omega) (two_mul m).symm
            have hc := (evalExpr_push_partialRow rowF (by omega) e (.var rOut) (.var rOutRow) hO hOR').2
            have h1 := bitLen_partialRow_le rowF (m + i) (by omega) (B := R_2m) hRowL_bl
            have h2 : (m + i) * (1 + R_2m) ≤ (2 * m) * (1 + R_2m) := Nat.mul_le_mul_right _ (by omega)
            have h3 : 1 + (2 * m) * (1 + R_2m) = M_2m := by dsimp only [R_2m, M_2m]; ring
            have h4 : (rowF ⟨m + i, by omega⟩).bitLen ≤ R_2m := hRowL_bl ⟨m + i, by omega⟩
            have h4' : (rowF pF).bitLen ≤ R_2m := hRowL_bl pF
            rw [hc]; simp only [evalExpr, hO, hOR']; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, h1, h2, _⟩, _, _, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2, by rw [he', envSet_self]; rfl⟩
      have hForJ1' : DetSpec (progFor rJ rM (.assign rOutRow (.push (.var rOutRow) (.get (.var rRowI) (.var rJ)))))
          (fun e => In1 0 e ∧ e rM = valOfNat m)
          (fun _ e' => In2 0 e' ∧ e' rM = valOfNat m) (fun _ => B_forJ) :=
        detSpec_weaken hForJ1 (fun _ h => h)
          (fun _ _ _ ⟨⟨_, hO, hI, hRI, hRR, hOR⟩, _, hM⟩ _ =>
            ⟨⟨Nat.zero_le m, hO, hI, hRI, hRR, by simpa using hOR⟩, hM⟩)
          (fun _ _ => le_rfl)
      exact detSpec_seq_frame hG1 (detSpec_seq_frame hG2 (detSpec_seq_frame hG3
        (detSpec_seq_frame hForJ1' (detSpec_seq_frame hForJ2 hPushOut)))))
  have hI1 : DetSpec (.assign rHr (.var hrReg))
      (fun e => e hrReg = valOfIntMat Hr ∧ e hiReg = valOfIntMat Hi)
      (fun _ e' => e' rHr = valOfIntMat Hr ∧ e' hiReg = valOfIntMat Hi) (fun _ => M_m) := by
    refine detSpec_weaken (detSpec_assign_const rHr (.var hrReg) _ (fun _ => valOfIntMat Hr) M_m
      (fun e ⟨h1, _⟩ => by simp [evalExpr, h1])
      (fun e ⟨h1, _⟩ => by simp [evalExpr, h1]; exact hLenHr))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨_, h2⟩ he' _
    exact ⟨by rw [he', envSet_self], by rw [he', envSet_ne _ hhi_ne]; exact h2⟩
  have hI2 : DetSpec (.assign rHi (.var hiReg))
      (fun e => e rHr = valOfIntMat Hr ∧ e hiReg = valOfIntMat Hi)
      (fun _ e' => e' rHr = valOfIntMat Hr ∧ e' rHi = valOfIntMat Hi) (fun _ => M_m) := by
    refine detSpec_weaken (detSpec_assign_const rHi (.var hiReg) _ (fun _ => valOfIntMat Hi) M_m
      (fun e ⟨_, h2⟩ => by simp [evalExpr, h2])
      (fun e ⟨_, h2⟩ => by simp [evalExpr, h2]; exact hLenHi))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1, by rw [he', envSet_self]⟩
  have hI3 : DetSpec (.assign rM (.len (.var rHr)))
      (fun e => e rHr = valOfIntMat Hr ∧ e rHi = valOfIntMat Hi)
      (fun _ e' => e' rHr = valOfIntMat Hr ∧ e' rHi = valOfIntMat Hi ∧ e' rM = valOfNat m)
      (fun _ => 2 * M_m) := by
    refine detSpec_weaken (detSpec_assign_const rM (.len (.var rHr)) _ (fun _ => valOfNat m) (2 * M_m)
      (fun e ⟨h1, _⟩ => (evalExpr_len_valOfIntMat Hr e (.var rHr) h1).1)
      (fun e ⟨h1, _⟩ => by
        have hc := (evalExpr_len_valOfIntMat Hr e (.var rHr) h1).2
        rw [hc]; simp only [evalExpr, h1]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2, by rw [he', envSet_self]⟩
  have hI4 : DetSpec (.assign rOut .emptyArr)
      (fun e => e rHr = valOfIntMat Hr ∧ e rHi = valOfIntMat Hi ∧ e rM = valOfNat m)
      (fun _ e' => OuterInv1 0 e' ∧ e' rM = valOfNat m) (fun _ => 1) := by
    refine detSpec_weaken (detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3⟩ he' _
    exact ⟨⟨Nat.zero_le m, by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2, by rw [he', envSet_self]; rfl⟩,
      by rw [he', envSet_ne _ (by omega)]; exact h3⟩
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun e => OuterInv2 m e ∧ e rI = valOfNat m ∧ e rM = valOfNat m)
      (fun _ e' => e' dst = valOfIntMat L) (fun _ => M_2m) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfIntMat L) M_2m
      (fun e ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        simp only [evalExpr, hO]
        exact partialRow_valOfFinVec_eq (fun p : Fin (2 * m) => valOfFinVec valOfInt (L p)) id
          (by omega) (two_mul m).symm)
      (fun e ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hEq : partialRow rowF (m + m) (by omega) = valOfIntMat L :=
          partialRow_valOfFinVec_eq (fun p : Fin (2 * m) => valOfFinVec valOfInt (L p)) id
            (by omega) (two_mul m).symm
        simp only [evalExpr, hO, hEq]; exact hLenL))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hFor1' : DetSpec (progFor rI rM body1)
      (fun e => OuterInv1 0 e ∧ e rM = valOfNat m)
      (fun _ e' => OuterInv2 0 e' ∧ e' rM = valOfNat m)
      (fun _ => 1 + 2 + (m * ((5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10))) + (5 * m.size + 17))) :=
    detSpec_weaken hFor1 (fun _ h => h)
      (fun _ _ _ ⟨⟨_, h1, h2, hO⟩, _, hM⟩ _ => ⟨⟨Nat.zero_le m, h1, h2, by simpa using hO⟩, hM⟩)
      (fun _ _ => le_rfl)
  have hAll := detSpec_seq_frame hI1 (detSpec_seq_frame hI2 (detSpec_seq_frame hI3
    (detSpec_seq_frame hI4 (detSpec_seq_frame hFor1' (detSpec_seq_frame hFor2 hFin)))))
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costIntRealLift
  set M1 := m + 1
  set B6 := b + 6
  set X1 := M1 * B6
  set X2 := M1 ^ 2 * B6
  set X3 := M1 ^ 3 * B6
  have hX12 : X1 ≤ X2 := Nat.mul_le_mul_right B6 (Nat.le_self_pow (by decide) M1)
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right B6 (Nat.pow_le_pow_right (by omega) (by decide))
  have h6M_X1 : 6 * M1 ≤ X1 := by rw [mul_comm]; exact Nat.mul_le_mul_left M1 (by omega)
  have hB6_X1 : B6 ≤ X1 := Nat.le_mul_of_pos_left B6 (by omega)
  have hR2m_le : R_2m ≤ 2 * X1 := by dsimp only [R_2m, X1, M1, B6]; nlinarith
  have hMm_le : M_m ≤ X2 := by dsimp only [M_m, X2, M1, B6]; nlinarith
  have hM2m_le : M_2m ≤ 4 * X2 := by dsimp only [M_2m, X2, M1, B6]; nlinarith
  have hBin_le : B_in ≤ 30 * X1 := by dsimp only [B_in]; omega
  have hForJ_le : B_forJ ≤ 40 * X2 := by
    dsimp only [B_forJ]
    have h1 : (5 * m.size + 17) + (1 + B_in + (2 * m.size + 10)) ≤ 36 * X1 := by omega
    have h2 : m * ((5 * m.size + 17) + (1 + B_in + (2 * m.size + 10))) ≤ 36 * X2 := by
      calc m * ((5 * m.size + 17) + (1 + B_in + (2 * m.size + 10)))
          ≤ M1 * (36 * X1) := Nat.mul_le_mul (by omega) h1
        _ = 36 * X2 := by dsimp only [X1, X2]; ring
    omega
  have hOut_le : B_outer ≤ 110 * X2 := by dsimp only [B_outer]; omega
  have hStep_le : (5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10)) ≤ 120 * X2 := by omega
  have hmStep : m * ((5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10))) ≤ 120 * X3 := by
    calc m * ((5 * m.size + 17) + (1 + B_outer + (2 * m.size + 10)))
        ≤ M1 * (120 * X2) := Nat.mul_le_mul (by omega) hStep_le
      _ = 120 * X3 := by dsimp only [X2, X3]; ring
  rw [show 400 * (m + 1) ^ 3 * (b + 6) = 400 * X3 by dsimp only [X3, M1, B6]; ring]
  omega

/-! ### Section 4: `progRealLiftNeg` — exact denominator-cleared real symmetric defect lift -/

/-- Exact `BitWhile.DetProg` building `-CompilerMath.dyadicDefectInt ((aNum : ℚ) / aDen) e Yr Yi`
for a dyadic matrix `Y` (`e = dyadicMatExp Y`, `Yr = dyadicMatRe Y`, `Yi = dyadicMatIm Y`) and
rational threshold `aNum / aDen` (`0 ≤ aNum`, `0 < aDen`).
Uses 36 scratch registers `[base, base + 36)`. -/
def progRealLiftNeg (yReg aNumReg aDenReg dst base : ℕ) : DetProg :=
  let rY := base
  let rNum := base + 1
  let rDen := base + 2
  let rG := base + 3
  let rP := base + 4
  let rQ := base + 5
  let rE := base + 6
  let rY' := base + 7
  let rYr := base + 8
  let rYi := base + 9
  let rYrT := base + 10
  let rYiT := base + 11
  let rT1 := base + 12
  let rT2 := base + 13
  let rNegHr := base + 14
  let rNegHi := base + 15
  let rNegS := base + 16
  let sub := base + 17
  .assign rY (.var yReg) ;;
  .assign rNum (.var aNumReg) ;;
  .assign rDen (.var aDenReg) ;;
  progNatGcd rNum rDen rG sub ;;
  .assign rP (.div (.var rNum) (.var rG)) ;;
  .assign rQ (.div (.var rDen) (.var rG)) ;;
  progMatMaxExpD rY rE sub ;;
  progMatAlignToD rY rE rY' sub ;;
  progDyadicMatPart false rY' rYr sub ;;
  progDyadicMatPart true rY' rYi sub ;;
  progIntMatTranspose rYr rYrT sub ;;
  progIntMatTranspose rYi rYiT sub ;;
  progIntMatMul rYrT rYr rT1 sub ;;
  progIntMatMul rYiT rYi rT2 sub ;;
  progIntMatAdd rT1 rT2 rNegHr sub ;;
  progIntMatScale rQ rNegHr rT1 sub ;;
  .assign rNegS (eNeg (.shiftL (.var rP) (.add (.var rE) (.var rE)))) ;;
  progIntMatAddDiag rT1 rNegS rNegHr sub ;;
  progIntMatMul rYrT rYi rT1 sub ;;
  progIntMatMul rYiT rYr rT2 sub ;;
  progIntMatSub rT1 rT2 rNegHi sub ;;
  progIntMatScale rQ rNegHi rT1 sub ;;
  progIntRealLift rNegHr rT1 dst sub

lemma progRealLiftNeg_mods (yReg aNumReg aDenReg dst base : ℕ) :
    ∀ r ∈ (progRealLiftNeg yReg aNumReg aDenReg dst base).mods, r = dst ∨ InBlock r base 36 := by
  intro r hr
  simp only [progRealLiftNeg, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | h1 | rfl | rfl | h2 | h3 | h4 | h5 | h6 | h7 |
      h8 | h9 | h10 | h11 | rfl | h12 | h13 | h14 | h15 | h16 | h17
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progNatGcd_mods _ _ _ _ r h1 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progMatMaxExpD_mods _ _ _ r h2 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progMatAlignToD_mods _ _ _ _ r h3 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progDyadicMatPart_mods _ _ _ _ r h4 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progDyadicMatPart_mods _ _ _ _ r h5 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatTranspose_mods _ _ _ r h6 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatTranspose_mods _ _ _ r h7 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatMul_mods _ _ _ _ r h8 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatMul_mods _ _ _ _ r h9 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatAdd_mods _ _ _ _ r h10 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatScale_mods _ _ _ _ r h11 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatAddDiag_mods _ _ _ _ r h12 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatMul_mods _ _ _ _ r h13 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatMul_mods _ _ _ _ r h14 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatSub_mods _ _ _ _ r h15 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatScale_mods _ _ _ _ r h16 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntRealLift_mods _ _ _ _ r h17 with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost upper bound for `progRealLiftNeg`. -/
def costRealLiftNeg (m bY bNum bDen : ℕ) : ℕ :=
  let D := bNum + bDen + m.size + 4 * bY + 12
  2400 * (m + 1) ^ 4 * D + 800 * (m + 1) ^ 3 * D ^ 2 + 40 * D ^ 3

private lemma not_mem_of_mods_inBlock {s : DetProg} {dst base w r : ℕ}
    (hmods : ∀ x ∈ s.mods, x = dst ∨ InBlock x base w)
    (hr_dst : r ≠ dst) (hr_out : OutBlock r base w) : r ∉ s.mods := by
  intro hm
  rcases hmods r hm with rfl | hin
  · exact hr_dst rfl
  · exact outBlock_ne_inBlock hr_out hin rfl

private lemma progRealLiftNeg_tail_spec (dst base m : ℕ)
    (Y : DyadicMat m) (aNum aDen : ℤ) (haNum : 0 ≤ aNum) (haDen : 0 < aDen) :
    let rP := base + 4
    let rQ := base + 5
    let rE := base + 6
    let rYr := base + 8
    let rYi := base + 9
    let rYrT := base + 10
    let rYiT := base + 11
    let rT1 := base + 12
    let rT2 := base + 13
    let rNegHr := base + 14
    let rNegHi := base + 15
    let rNegS := base + 16
    let sub := base + 17
    let a : ℚ := (aNum : ℚ) / (aDen : ℚ)
    let D := aNum.natAbs.size + aDen.natAbs.size + m.size + 4 * Y.maxBitLen + 12
    DetSpec
      (progIntMatMul rYrT rYr rT1 sub ;;
       progIntMatMul rYiT rYi rT2 sub ;;
       progIntMatAdd rT1 rT2 rNegHr sub ;;
       progIntMatScale rQ rNegHr rT1 sub ;;
       .assign rNegS (eNeg (.shiftL (.var rP) (.add (.var rE) (.var rE)))) ;;
       progIntMatAddDiag rT1 rNegS rNegHr sub ;;
       progIntMatMul rYrT rYi rT1 sub ;;
       progIntMatMul rYiT rYr rT2 sub ;;
       progIntMatSub rT1 rT2 rNegHi sub ;;
       progIntMatScale rQ rNegHi rT1 sub ;;
       progIntRealLift rNegHr rT1 dst sub)
      (fun env => env rP = valOfInt a.num ∧ env rQ = valOfInt (a.den : ℤ) ∧
        env rE = valOfNat (dyadicMatExp Y) ∧
        env rYr = valOfIntMat (dyadicMatRe Y) ∧ env rYi = valOfIntMat (dyadicMatIm Y) ∧
        env rYrT = valOfIntMat (dyadicMatRe Y)ᵀ ∧ env rYiT = valOfIntMat (dyadicMatIm Y)ᵀ)
      (fun _ env' => env' dst = valOfIntMat
        (-CompilerMath.dyadicDefectInt a (dyadicMatExp Y) (dyadicMatRe Y) (dyadicMatIm Y)))
      (fun _ => 1500 * (m + 1) ^ 4 * D + 600 * (m + 1) ^ 3 * D ^ 2) := by
  intro rP rQ rE rYr rYi rYrT rYiT rT1 rT2 rNegHr rNegHi rNegS sub a D
  set bY := Y.maxBitLen
  set bN := aNum.natAbs.size
  set bD := aDen.natAbs.size
  obtain ⟨_, _, _, hAnumSz0, hAdenSz0⟩ := rat_num_den_of_gcd haNum haDen
  have hAnumSz : a.num.natAbs.size ≤ bN := hAnumSz0
  have hAdenSz : a.den.size ≤ bD := hAdenSz0
  set e := dyadicMatExp Y
  set Yr := dyadicMatRe Y
  set Yi := dyadicMatIm Y
  have he_le : e ≤ bY := matMaxExp_le_maxBitLen Y
  have hYrb : intMatMaxBits Yr ≤ 2 * bY := intMatMaxBits_dyadicMatRe_le Y
  have hYib : intMatMaxBits Yi ≤ 2 * bY := intMatMaxBits_dyadicMatIm_le Y
  have hYrTb : intMatMaxBits Yrᵀ ≤ 2 * bY := by rw [intMatMaxBits_transpose]; exact hYrb
  have hYiTb : intMatMaxBits Yiᵀ ≤ 2 * bY := by rw [intMatMaxBits_transpose]; exact hYib
  set G1 := Yrᵀ * Yr
  set G2 := Yiᵀ * Yi
  set Gr := G1 + G2
  set QGr := (a.den : ℤ) • Gr
  set negS : ℤ := -(a.num * (2 : ℤ) ^ (2 * e))
  set NegHr := QGr + negS • (1 : Matrix (Fin m) (Fin m) ℤ)
  set G3 := Yrᵀ * Yi
  set G4 := Yiᵀ * Yr
  set Gi := G3 - G4
  set NegHi := (a.den : ℤ) • Gi
  have hG1b : intMatMaxBits G1 ≤ m.size + 4 * bY := by
    have := intMatMaxBits_mul_le Yrᵀ Yr; dsimp only [G1]; omega
  have hG2b : intMatMaxBits G2 ≤ m.size + 4 * bY := by
    have := intMatMaxBits_mul_le Yiᵀ Yi; dsimp only [G2]; omega
  have hGrb : intMatMaxBits Gr ≤ m.size + 4 * bY + 1 := by
    have := intMatMaxBits_add_le G1 G2; dsimp only [Gr]; omega
  have hQGrb : intMatMaxBits QGr ≤ bD + m.size + 4 * bY + 1 := by
    have := intMatMaxBits_scale_le (a.den : ℤ) Gr
    have hds : ((a.den : ℤ)).natAbs.size = a.den.size := rfl
    dsimp only [QGr]; omega
  have hNegSsz : negS.natAbs.size ≤ bN + 2 * bY := by
    dsimp only [negS]; rw [Int.natAbs_neg]
    have := int_natAbs_mul_two_pow_size_le a.num (2 * e)
    omega
  have hNegHrb : intMatMaxBits NegHr ≤ bN + bD + m.size + 4 * bY + 2 := by
    have := intMatMaxBits_addDiag_le QGr negS; dsimp only [NegHr]; omega
  have hG3b : intMatMaxBits G3 ≤ m.size + 4 * bY := by
    have := intMatMaxBits_mul_le Yrᵀ Yi; dsimp only [G3]; omega
  have hG4b : intMatMaxBits G4 ≤ m.size + 4 * bY := by
    have := intMatMaxBits_mul_le Yiᵀ Yr; dsimp only [G4]; omega
  have hGib : intMatMaxBits Gi ≤ m.size + 4 * bY + 1 := by
    have := intMatMaxBits_sub_le G3 G4; dsimp only [Gi]; omega
  have hNegHib : intMatMaxBits NegHi ≤ bD + m.size + 4 * bY + 1 := by
    have := intMatMaxBits_scale_le (a.den : ℤ) Gi
    have hds : ((a.den : ℤ)).natAbs.size = a.den.size := rfl
    dsimp only [NegHi]; omega
  set BaseState : (ℕ → Val) → Prop := fun env =>
    env rP = valOfInt a.num ∧ env rQ = valOfInt (a.den : ℤ) ∧ env rE = valOfNat e ∧
    env rYr = valOfIntMat Yr ∧ env rYi = valOfIntMat Yi ∧
    env rYrT = valOfIntMat Yrᵀ ∧ env rYiT = valOfIntMat Yiᵀ
  have hBasePres : ∀ (s : DetProg) (d : ℕ), (∀ r ∈ s.mods, r = d ∨ InBlock r sub 19) →
      base + 12 ≤ d → ∀ env e', (∀ r ∉ s.mods, e' r = env r) → BaseState env → BaseState e' := by
    intro s d hm hd env e' hfr ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨by rw [hfr rP (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h1,
      by rw [hfr rQ (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h2,
      by rw [hfr rE (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3,
      by rw [hfr rYr (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h4,
      by rw [hfr rYi (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h5,
      by rw [hfr rYrT (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h6,
      by rw [hfr rYiT (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h7⟩
  have hS13 : DetSpec (progIntMatMul rYrT rYr rT1 sub)
      BaseState (fun _ e' => BaseState e' ∧ e' rT1 = valOfIntMat G1)
      (fun _ => costIntMatMul m (max (intMatMaxBits Yrᵀ) (intMatMaxBits Yr))) := by
    refine detSpec_weaken (progIntMatMul_spec rYrT rYr rT1 sub m Yrᵀ Yr (Or.inl (by omega)))
      (fun _ h => ⟨h.2.2.2.2.2.1, h.2.2.2.1⟩) ?_ (fun _ _ => le_rfl)
    intro env e' hB hp hfr
    exact ⟨hBasePres _ rT1 (progIntMatMul_mods _ _ _ _) (by omega) env e' hfr hB, hp⟩
  have hS14 : DetSpec (progIntMatMul rYiT rYi rT2 sub)
      (fun env => BaseState env ∧ env rT1 = valOfIntMat G1)
      (fun _ e' => BaseState e' ∧ e' rT1 = valOfIntMat G1 ∧ e' rT2 = valOfIntMat G2)
      (fun _ => costIntMatMul m (max (intMatMaxBits Yiᵀ) (intMatMaxBits Yi))) := by
    refine detSpec_weaken (progIntMatMul_spec rYiT rYi rT2 sub m Yiᵀ Yi (Or.inl (by omega)))
      (fun _ h => ⟨h.1.2.2.2.2.2.2, h.1.2.2.2.2.1⟩) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨hB, hT1⟩ hp hfr
    have hm := progIntMatMul_mods rYiT rYi rT2 sub
    exact ⟨hBasePres _ rT2 hm (by omega) env e' hfr hB,
      by rw [hfr rT1 (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hT1, hp⟩
  have hS15 : DetSpec (progIntMatAdd rT1 rT2 rNegHr sub)
      (fun env => BaseState env ∧ env rT1 = valOfIntMat G1 ∧ env rT2 = valOfIntMat G2)
      (fun _ e' => BaseState e' ∧ e' rNegHr = valOfIntMat Gr)
      (fun _ => costIntMatBinOp m m (max (intMatMaxBits G1) (intMatMaxBits G2))) := by
    refine detSpec_weaken (progIntMatAdd_spec rT1 rT2 rNegHr sub m m G1 G2 (Or.inl (by omega)))
      (fun _ h => h.2) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨hB, _⟩ hp hfr
    have hm : ∀ r ∈ (progIntMatAdd rT1 rT2 rNegHr sub).mods, r = rNegHr ∨ InBlock r sub 19 :=
      fun r hr => (progIntMatAdd_mods _ _ _ _ r hr).imp id fun ⟨h1, h2⟩ => ⟨h1, by omega⟩
    exact ⟨hBasePres _ rNegHr hm (by omega) env e' hfr hB, hp⟩
  have hS16 : DetSpec (progIntMatScale rQ rNegHr rT1 sub)
      (fun env => BaseState env ∧ env rNegHr = valOfIntMat Gr)
      (fun _ e' => BaseState e' ∧ e' rT1 = valOfIntMat QGr)
      (fun _ => costIntMatScale m m ((a.den : ℤ)).natAbs.size (intMatMaxBits Gr)) := by
    refine detSpec_weaken (progIntMatScale_spec rQ rNegHr rT1 sub m m (a.den : ℤ) Gr (Or.inl (by omega)))
      (fun _ h => ⟨h.1.2.1, h.2⟩) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨hB, _⟩ hp hfr
    have hm : ∀ r ∈ (progIntMatScale rQ rNegHr rT1 sub).mods, r = rT1 ∨ InBlock r sub 19 :=
      fun r hr => (progIntMatScale_mods _ _ _ _ r hr).imp id fun ⟨h1, h2⟩ => ⟨h1, by omega⟩
    exact ⟨hBasePres _ rT1 hm (by omega) env e' hfr hB, hp⟩
  have hS17 : DetSpec (.assign rNegS (eNeg (.shiftL (.var rP) (.add (.var rE) (.var rE)))))
      (fun env => BaseState env ∧ env rT1 = valOfIntMat QGr)
      (fun _ e' => BaseState e' ∧ e' rT1 = valOfIntMat QGr ∧ e' rNegS = valOfInt negS)
      (fun _ => 10 * D) := by
    refine detSpec_weaken (detSpec_assign_const rNegS _ _ (fun _ => valOfInt negS) (10 * D)
      (fun env ⟨hB, _⟩ => by
        obtain ⟨h1, _⟩ := evalExpr_add_nat env (.var rE) (.var rE) e e hB.2.2.1 hB.2.2.1
        rw [← two_mul] at h1
        obtain ⟨h2, _⟩ := evalExpr_shiftL_int env (.var rP) _ a.num (2 * e) hB.1 h1
        exact (evalExpr_neg_int env _ _ h2).1)
      (fun env ⟨hB, _⟩ => by
        obtain ⟨h1, c1⟩ := evalExpr_add_nat env (.var rE) (.var rE) e e hB.2.2.1 hB.2.2.1
        have h1' : (evalExpr env (.add (.var rE) (.var rE))).1 = valOfNat (2 * e) := by
          rw [two_mul]; exact h1
        obtain ⟨h2, c2⟩ := evalExpr_shiftL_int env (.var rP) _ a.num (2 * e) hB.1 h1'
        obtain ⟨_, c3⟩ := evalExpr_neg_int env _ _ h2
        have hEs : e.size ≤ e := nat_size_le_self e
        have hP2e : (a.num * (2 : ℤ) ^ (2 * e)).natAbs.size ≤ bN + 2 * bY := by
          have := int_natAbs_mul_two_pow_size_le a.num (2 * e); omega
        rw [c3, c2, c1]
        simp only [evalExpr, hB.1, hB.2.2.1, bitLen_valOfNat, bitLen_valOfInt]
        dsimp only [D, bN, bY] at *; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨hB, hT1⟩ he' _
    have hm : ∀ r ∈ (Stmt.assign (r := false) rNegS
        (eNeg (.shiftL (.var rP) (.add (.var rE) (.var rE))))).mods,
        r = rNegS ∨ InBlock r sub 19 := fun r hr => by
      simp only [Stmt.mods, Finset.mem_singleton] at hr; exact Or.inl hr
    have hfr : ∀ r ∉ (Stmt.assign (r := false) rNegS
        (eNeg (.shiftL (.var rP) (.add (.var rE) (.var rE))))).mods, e' r = env r := by
      intro r hr; simp only [Stmt.mods, Finset.mem_singleton] at hr; rw [he', envSet_ne _ hr]
    exact ⟨hBasePres _ rNegS hm (by omega) env e' hfr hB,
      by rw [he', envSet_ne _ (by omega)]; exact hT1, by rw [he', envSet_self]⟩
  have hS18 : DetSpec (progIntMatAddDiag rT1 rNegS rNegHr sub)
      (fun env => BaseState env ∧ env rT1 = valOfIntMat QGr ∧ env rNegS = valOfInt negS)
      (fun _ e' => BaseState e' ∧ e' rNegHr = valOfIntMat NegHr)
      (fun _ => costIntMatAddDiag m (max (intMatMaxBits QGr) negS.natAbs.size)) := by
    refine detSpec_weaken (progIntMatAddDiag_spec rT1 rNegS rNegHr sub m QGr negS (Or.inl (by omega)))
      (fun _ h => h.2) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨hB, _⟩ hp hfr
    have hm : ∀ r ∈ (progIntMatAddDiag rT1 rNegS rNegHr sub).mods, r = rNegHr ∨ InBlock r sub 19 :=
      fun r hr => (progIntMatAddDiag_mods _ _ _ _ r hr).imp id fun ⟨h1, h2⟩ => ⟨h1, by omega⟩
    exact ⟨hBasePres _ rNegHr hm (by omega) env e' hfr hB, hp⟩
  have hS19 : DetSpec (progIntMatMul rYrT rYi rT1 sub)
      (fun env => BaseState env ∧ env rNegHr = valOfIntMat NegHr)
      (fun _ e' => BaseState e' ∧ e' rNegHr = valOfIntMat NegHr ∧ e' rT1 = valOfIntMat G3)
      (fun _ => costIntMatMul m (max (intMatMaxBits Yrᵀ) (intMatMaxBits Yi))) := by
    refine detSpec_weaken (progIntMatMul_spec rYrT rYi rT1 sub m Yrᵀ Yi (Or.inl (by omega)))
      (fun _ h => ⟨h.1.2.2.2.2.2.1, h.1.2.2.2.2.1⟩) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨hB, hNHr⟩ hp hfr
    have hm := progIntMatMul_mods rYrT rYi rT1 sub
    exact ⟨hBasePres _ rT1 hm (by omega) env e' hfr hB,
      by rw [hfr rNegHr (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hNHr, hp⟩
  have hS20 : DetSpec (progIntMatMul rYiT rYr rT2 sub)
      (fun env => BaseState env ∧ env rNegHr = valOfIntMat NegHr ∧ env rT1 = valOfIntMat G3)
      (fun _ e' => BaseState e' ∧ e' rNegHr = valOfIntMat NegHr ∧ e' rT1 = valOfIntMat G3 ∧
        e' rT2 = valOfIntMat G4)
      (fun _ => costIntMatMul m (max (intMatMaxBits Yiᵀ) (intMatMaxBits Yr))) := by
    refine detSpec_weaken (progIntMatMul_spec rYiT rYr rT2 sub m Yiᵀ Yr (Or.inl (by omega)))
      (fun _ h => ⟨h.1.2.2.2.2.2.2, h.1.2.2.2.1⟩) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨hB, hNHr, hT1⟩ hp hfr
    have hm := progIntMatMul_mods rYiT rYr rT2 sub
    exact ⟨hBasePres _ rT2 hm (by omega) env e' hfr hB,
      by rw [hfr rNegHr (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hNHr,
      by rw [hfr rT1 (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hT1, hp⟩
  have hS21 : DetSpec (progIntMatSub rT1 rT2 rNegHi sub)
      (fun env => BaseState env ∧ env rNegHr = valOfIntMat NegHr ∧ env rT1 = valOfIntMat G3 ∧
        env rT2 = valOfIntMat G4)
      (fun _ e' => BaseState e' ∧ e' rNegHr = valOfIntMat NegHr ∧ e' rNegHi = valOfIntMat Gi)
      (fun _ => costIntMatBinOp m m (max (intMatMaxBits G3) (intMatMaxBits G4))) := by
    refine detSpec_weaken (progIntMatSub_spec rT1 rT2 rNegHi sub m m G3 G4 (Or.inl (by omega)))
      (fun _ h => h.2.2) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨hB, hNHr, _, _⟩ hp hfr
    have hm : ∀ r ∈ (progIntMatSub rT1 rT2 rNegHi sub).mods, r = rNegHi ∨ InBlock r sub 19 :=
      fun r hr => (progIntMatSub_mods _ _ _ _ r hr).imp id fun ⟨h1, h2⟩ => ⟨h1, by omega⟩
    exact ⟨hBasePres _ rNegHi hm (by omega) env e' hfr hB,
      by rw [hfr rNegHr (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hNHr, hp⟩
  have hS22 : DetSpec (progIntMatScale rQ rNegHi rT1 sub)
      (fun env => BaseState env ∧ env rNegHr = valOfIntMat NegHr ∧ env rNegHi = valOfIntMat Gi)
      (fun _ e' => e' rNegHr = valOfIntMat NegHr ∧ e' rT1 = valOfIntMat NegHi)
      (fun _ => costIntMatScale m m ((a.den : ℤ)).natAbs.size (intMatMaxBits Gi)) := by
    refine detSpec_weaken (progIntMatScale_spec rQ rNegHi rT1 sub m m (a.den : ℤ) Gi (Or.inl (by omega)))
      (fun _ h => ⟨h.1.2.1, h.2.2⟩) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨_, hNHr, _⟩ hp hfr
    have hm := progIntMatScale_mods rQ rNegHi rT1 sub
    exact ⟨by rw [hfr rNegHr (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hNHr, hp⟩
  have hS23 : DetSpec (progIntRealLift rNegHr rT1 dst sub)
      (fun env => env rNegHr = valOfIntMat NegHr ∧ env rT1 = valOfIntMat NegHi)
      (fun _ e' => e' dst = valOfIntMat (-CompilerMath.dyadicDefectInt a e Yr Yi))
      (fun _ => costIntRealLift m (max (intMatMaxBits NegHr) (intMatMaxBits NegHi))) := by
    refine detSpec_weaken (progIntRealLift_spec rNegHr rT1 dst sub m NegHr NegHi (Or.inl (by omega)))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro _ e' _ hp _
    rw [hp, neg_dyadicDefectInt_eq]
  have hTail :=
    detSpec_seq_frame hS13 (detSpec_seq_frame hS14 (detSpec_seq_frame hS15
    (detSpec_seq_frame hS16 (detSpec_seq_frame hS17 (detSpec_seq_frame hS18
    (detSpec_seq_frame hS19 (detSpec_seq_frame hS20 (detSpec_seq_frame hS21
    (detSpec_seq_frame hS22 hS23)))))))))
  refine detSpec_weaken hTail (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  set M1 := m + 1
  set P4 := M1 ^ 4 * D
  set P3 := M1 ^ 3 * D ^ 2
  have hM1 : 1 ≤ M1 := by omega
  have hM3_le_M4 : M1 ^ 3 ≤ M1 ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
  have hD_le_P4 : D ≤ P4 := Nat.le_mul_of_pos_left D (by positivity)
  have h1_le_P4 : 1 ≤ P4 := le_trans (by dsimp only [D]; omega) hD_le_P4
  have hMulLe : ∀ k, k ≤ 2 * bY → costIntMatMul m k ≤ 160 * P4 + 80 * P3 := by
    intro k hk
    unfold costIntMatMul
    have hkd : k + m.size + 6 ≤ D := by dsimp only [D, bY]; omega
    have h1 : 160 * M1 ^ 4 * (k + m.size + 6) ≤ 160 * P4 :=
      calc 160 * M1 ^ 4 * (k + m.size + 6) ≤ 160 * M1 ^ 4 * D := Nat.mul_le_mul_left _ hkd
        _ = 160 * P4 := by dsimp only [P4]; ring
    have h2 : 80 * M1 ^ 3 * (k + m.size + 6) ^ 2 ≤ 80 * P3 :=
      calc 80 * M1 ^ 3 * (k + m.size + 6) ^ 2 ≤ 80 * M1 ^ 3 * D ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkd 2)
        _ = 80 * P3 := by dsimp only [P3]; ring
    exact Nat.add_le_add h1 h2
  have hM13 := hMulLe (max (intMatMaxBits Yrᵀ) (intMatMaxBits Yr)) (max_le hYrTb hYrb)
  have hM14 := hMulLe (max (intMatMaxBits Yiᵀ) (intMatMaxBits Yi)) (max_le hYiTb hYib)
  have hM19 := hMulLe (max (intMatMaxBits Yrᵀ) (intMatMaxBits Yi)) (max_le hYrTb hYib)
  have hM20 := hMulLe (max (intMatMaxBits Yiᵀ) (intMatMaxBits Yr)) (max_le hYiTb hYrb)
  have hBinLe : ∀ k, k ≤ m.size + 4 * bY → costIntMatBinOp m m k ≤ 128 * P4 := by
    intro k hk
    unfold costIntMatBinOp
    have hkd : k + 6 ≤ D := by dsimp only [D, bY]; omega
    have h2m : m + m + 2 = 2 * M1 := by dsimp only [M1]; omega
    rw [h2m]
    calc 64 * M1 * M1 * (2 * M1) * (k + 6) = 128 * M1 ^ 3 * (k + 6) := by ring
      _ ≤ 128 * M1 ^ 4 * D := Nat.mul_le_mul (Nat.mul_le_mul_left 128 hM3_le_M4) hkd
      _ = 128 * P4 := by dsimp only [P4]; ring
  have hB15 := hBinLe (max (intMatMaxBits G1) (intMatMaxBits G2)) (max_le hG1b hG2b)
  have hB21 := hBinLe (max (intMatMaxBits G3) (intMatMaxBits G4)) (max_le hG3b hG4b)
  have hScLe : ∀ k, k ≤ m.size + 4 * bY + 1 →
      costIntMatScale m m ((a.den : ℤ)).natAbs.size k ≤ 120 * P3 := by
    intro k hk
    unfold costIntMatScale
    have hds : ((a.den : ℤ)).natAbs.size = a.den.size := rfl
    have hkd : ((a.den : ℤ)).natAbs.size + k + 6 ≤ D := by rw [hds]; dsimp only [D, bD, bY] at *; omega
    have h2m : m + m + 2 = 2 * M1 := by dsimp only [M1]; omega
    rw [h2m]
    calc 60 * M1 * M1 * (2 * M1) * (((a.den : ℤ)).natAbs.size + k + 6) ^ 2
        = 120 * M1 ^ 3 * (((a.den : ℤ)).natAbs.size + k + 6) ^ 2 := by ring
      _ ≤ 120 * M1 ^ 3 * D ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkd 2)
      _ = 120 * P3 := by dsimp only [P3]; ring
  have hSc16 := hScLe (intMatMaxBits Gr) hGrb
  have hSc22 := hScLe (intMatMaxBits Gi) hGib
  have hAddD : costIntMatAddDiag m (max (intMatMaxBits QGr) negS.natAbs.size) ≤ 100 * P4 := by
    unfold costIntMatAddDiag
    have hkd : max (intMatMaxBits QGr) negS.natAbs.size + 6 ≤ D := by
      dsimp only [D, bN, bD, bY] at *; omega
    calc 100 * M1 ^ 3 * (max (intMatMaxBits QGr) negS.natAbs.size + 6)
        ≤ 100 * M1 ^ 4 * D := Nat.mul_le_mul (Nat.mul_le_mul_left 100 hM3_le_M4) hkd
      _ = 100 * P4 := by dsimp only [P4]; ring
  have hLift : costIntRealLift m (max (intMatMaxBits NegHr) (intMatMaxBits NegHi)) ≤ 400 * P4 := by
    unfold costIntRealLift
    have hkd : max (intMatMaxBits NegHr) (intMatMaxBits NegHi) + 6 ≤ D := by
      dsimp only [D, bN, bD, bY] at *; omega
    calc 400 * M1 ^ 3 * (max (intMatMaxBits NegHr) (intMatMaxBits NegHi) + 6)
        ≤ 400 * M1 ^ 4 * D := Nat.mul_le_mul (Nat.mul_le_mul_left 400 hM3_le_M4) hkd
      _ = 400 * P4 := by dsimp only [P4]; ring
  have hGoal : 1500 * (m + 1) ^ 4 * D + 600 * (m + 1) ^ 3 * D ^ 2 = 1500 * P4 + 600 * P3 := by
    dsimp only [P4, P3, M1]; ring
  rw [hGoal]
  linarith only [hM13, hM14, hB15, hSc16, hD_le_P4, hAddD, hM19, hM20, hB21, hSc22, hLift, h1_le_P4]

theorem progRealLiftNeg_spec (yReg aNumReg aDenReg dst base m : ℕ)
    (Y : DyadicMat m) (aNum aDen : ℤ) (haNum : 0 ≤ aNum) (haDen : 0 < aDen)
    (hNumReg : OutBlock aNumReg base 36) (hDenReg : OutBlock aDenReg base 36) :
    DetSpec (progRealLiftNeg yReg aNumReg aDenReg dst base)
      (fun env => env yReg = valOfDyadicMat Y ∧ env aNumReg = valOfInt aNum ∧
        env aDenReg = valOfInt aDen)
      (fun _ env' => env' dst = valOfIntMat
        (-CompilerMath.dyadicDefectInt ((aNum : ℚ) / (aDen : ℚ))
          (dyadicMatExp Y) (dyadicMatRe Y) (dyadicMatIm Y)))
      (fun _ => costRealLiftNeg m Y.maxBitLen aNum.natAbs.size aDen.natAbs.size) := by
  unfold progRealLiftNeg
  set rY := base
  set rNum := base + 1
  set rDen := base + 2
  set rG := base + 3
  set rP := base + 4
  set rQ := base + 5
  set rE := base + 6
  set rY' := base + 7
  set rYr := base + 8
  set rYi := base + 9
  set rYrT := base + 10
  set rYiT := base + 11
  set sub := base + 17
  set bY := Y.maxBitLen
  set bN := aNum.natAbs.size
  set bD := aDen.natAbs.size
  set D := bN + bD + m.size + 4 * bY + 12
  set a : ℚ := (aNum : ℚ) / (aDen : ℚ)
  set g : ℕ := Nat.gcd aNum.natAbs aDen.natAbs
  obtain ⟨hAnum, hAden, _, _, _⟩ := rat_num_den_of_gcd haNum haDen
  have hNumVal : valOfInt aNum = valOfNat aNum.natAbs := by
    simp [valOfInt, valOfNat, Int.natAbs_of_nonneg haNum]
  have hDenVal : valOfInt aDen = valOfNat aDen.natAbs := by
    simp [valOfInt, valOfNat, Int.natAbs_of_nonneg haDen.le]
  have hGsz : g.size ≤ bD :=
    nat_size_mono (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right aNum.natAbs aDen.natAbs))
  set e := dyadicMatExp Y
  set Y' := matAlignD Y
  set Yr := dyadicMatRe Y
  set Yi := dyadicMatIm Y
  have he_le : e ≤ bY := matMaxExp_le_maxBitLen Y
  have hY'b : Y'.maxBitLen ≤ 2 * bY := matAlignD_maxBitLen_le Y
  have hYrb : intMatMaxBits Yr ≤ 2 * bY := intMatMaxBits_dyadicMatRe_le Y
  have hYib : intMatMaxBits Yi ≤ 2 * bY := intMatMaxBits_dyadicMatIm_le Y
  have hNum_ne_rY : aNumReg ≠ rY := outBlock_ne_inBlock hNumReg ⟨by omega, by omega⟩
  have hDen_ne_rY : aDenReg ≠ rY := outBlock_ne_inBlock hDenReg ⟨by omega, by omega⟩
  have hDen_ne_rNum : aDenReg ≠ rNum := outBlock_ne_inBlock hDenReg ⟨by omega, by omega⟩
  set M_dy := 1 + 2 * m + m * m * (3 * bY + 8)
  have hLenY : (valOfDyadicMat Y).bitLen ≤ M_dy := bitLen_valOfDyadicMat_bound_aux Y le_rfl
  -- Step 1..3: copy inputs
  have hS1 : DetSpec (.assign rY (.var yReg))
      (fun e => e yReg = valOfDyadicMat Y ∧ e aNumReg = valOfInt aNum ∧ e aDenReg = valOfInt aDen)
      (fun _ e' => e' rY = valOfDyadicMat Y ∧ e' aNumReg = valOfInt aNum ∧ e' aDenReg = valOfInt aDen)
      (fun _ => M_dy) := by
    refine detSpec_weaken (detSpec_assign_const rY (.var yReg) _ (fun _ => valOfDyadicMat Y) M_dy
      (fun e h => by simp [evalExpr, h.1]) (fun e h => by simp [evalExpr, h.1]; exact hLenY))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨_, h2, h3⟩ he' _
    exact ⟨by rw [he', envSet_self], by rw [he', envSet_ne _ hNum_ne_rY]; exact h2,
      by rw [he', envSet_ne _ hDen_ne_rY]; exact h3⟩
  have hS2 : DetSpec (.assign rNum (.var aNumReg))
      (fun e => e rY = valOfDyadicMat Y ∧ e aNumReg = valOfInt aNum ∧ e aDenReg = valOfInt aDen)
      (fun _ e' => e' rY = valOfDyadicMat Y ∧ e' rNum = valOfInt aNum ∧ e' aDenReg = valOfInt aDen)
      (fun _ => D) := by
    refine detSpec_weaken (detSpec_assign_const rNum (.var aNumReg) _ (fun _ => valOfInt aNum) D
      (fun e h => by simp [evalExpr, h.2.1])
      (fun e h => by simp [evalExpr, h.2.1, bitLen_valOfInt]; dsimp only [D, bN]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _, h3⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1, by rw [he', envSet_self],
      by rw [he', envSet_ne _ hDen_ne_rNum]; exact h3⟩
  have hS3 : DetSpec (.assign rDen (.var aDenReg))
      (fun e => e rY = valOfDyadicMat Y ∧ e rNum = valOfInt aNum ∧ e aDenReg = valOfInt aDen)
      (fun _ e' => e' rY = valOfDyadicMat Y ∧ e' rNum = valOfInt aNum ∧ e' rDen = valOfInt aDen)
      (fun _ => D) := by
    refine detSpec_weaken (detSpec_assign_const rDen (.var aDenReg) _ (fun _ => valOfInt aDen) D
      (fun e h => by simp [evalExpr, h.2.2])
      (fun e h => by simp [evalExpr, h.2.2, bitLen_valOfInt]; dsimp only [D, bD]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, _⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2, by rw [he', envSet_self]⟩
  -- Step 4: gcd
  have hS4 : DetSpec (progNatGcd rNum rDen rG sub)
      (fun e => e rY = valOfDyadicMat Y ∧ e rNum = valOfInt aNum ∧ e rDen = valOfInt aDen)
      (fun _ e' => e' rY = valOfDyadicMat Y ∧ e' rNum = valOfInt aNum ∧ e' rDen = valOfInt aDen ∧
        e' rG = valOfNat g)
      (fun _ => costNatGcd aNum.natAbs aDen.natAbs) := by
    refine detSpec_weaken (progNatGcd_spec rNum rDen rG sub aNum.natAbs aDen.natAbs (Or.inl (by omega)))
      (fun e ⟨_, h2, h3⟩ => ⟨h2.trans hNumVal, h3.trans hDenVal⟩) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3⟩ hp hfr
    have hm := progNatGcd_mods rNum rDen rG sub
    exact ⟨by rw [hfr rY (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h1,
      by rw [hfr rNum (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h2,
      by rw [hfr rDen (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3, hp⟩
  -- Step 5..6: rP = a.num, rQ = a.den
  have hS5 : DetSpec (.assign rP (.div (.var rNum) (.var rG)))
      (fun e => e rY = valOfDyadicMat Y ∧ e rNum = valOfInt aNum ∧ e rDen = valOfInt aDen ∧
        e rG = valOfNat g)
      (fun _ e' => e' rY = valOfDyadicMat Y ∧ e' rDen = valOfInt aDen ∧ e' rG = valOfNat g ∧
        e' rP = valOfInt a.num)
      (fun _ => 2 * D + D * D) := by
    refine detSpec_weaken (detSpec_assign_const rP _ _ (fun _ => valOfInt a.num) (2 * D + D * D)
      (fun e ⟨_, h2, _, h4⟩ => by
        have h4' : e rG = valOfInt (g : ℤ) := h4
        rw [hAnum]; exact (evalExpr_div_int e (.var rNum) (.var rG) aNum (g : ℤ) h2 h4').1)
      (fun e ⟨_, h2, _, h4⟩ => by
        have h4' : e rG = valOfInt (g : ℤ) := h4
        have hc := (evalExpr_div_int e (.var rNum) (.var rG) aNum (g : ℤ) h2 h4').2
        rw [hc]; simp only [evalExpr, h2, h4', bitLen_valOfInt, Int.natAbs_natCast]
        have hbN_D : aNum.natAbs.size + 2 ≤ D := by dsimp only [D, bN]; omega
        have hg_D : g.size + 2 ≤ D := by dsimp only [D, bD] at hGsz ⊢; omega
        have hmul := Nat.mul_le_mul hbN_D hg_D
        omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _, h3, h4⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4, by rw [he', envSet_self]⟩
  have hS6 : DetSpec (.assign rQ (.div (.var rDen) (.var rG)))
      (fun e => e rY = valOfDyadicMat Y ∧ e rDen = valOfInt aDen ∧ e rG = valOfNat g ∧
        e rP = valOfInt a.num)
      (fun _ e' => e' rY = valOfDyadicMat Y ∧ e' rP = valOfInt a.num ∧ e' rQ = valOfInt (a.den : ℤ))
      (fun _ => 2 * D + D * D) := by
    refine detSpec_weaken (detSpec_assign_const rQ _ _ (fun _ => valOfInt (a.den : ℤ)) (2 * D + D * D)
      (fun e ⟨_, h2, h3, _⟩ => by
        have h3' : e rG = valOfInt (g : ℤ) := h3
        rw [hAden]; exact (evalExpr_div_int e (.var rDen) (.var rG) aDen (g : ℤ) h2 h3').1)
      (fun e ⟨_, h2, h3, _⟩ => by
        have h3' : e rG = valOfInt (g : ℤ) := h3
        have hc := (evalExpr_div_int e (.var rDen) (.var rG) aDen (g : ℤ) h2 h3').2
        rw [hc]; simp only [evalExpr, h2, h3', bitLen_valOfInt, Int.natAbs_natCast]
        have hbD_D : aDen.natAbs.size + 2 ≤ D := by dsimp only [D, bD]; omega
        have hg_D : g.size + 2 ≤ D := by dsimp only [D, bD] at hGsz ⊢; omega
        have hmul := Nat.mul_le_mul hbD_D hg_D
        omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _, _, h4⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h4, by rw [he', envSet_self]⟩
  -- Step 7..8: maxExp and alignToD
  have hS7 : DetSpec (progMatMaxExpD rY rE sub)
      (fun env => env rY = valOfDyadicMat Y ∧ env rP = valOfInt a.num ∧ env rQ = valOfInt (a.den : ℤ))
      (fun _ e' => e' rY = valOfDyadicMat Y ∧ e' rP = valOfInt a.num ∧ e' rQ = valOfInt (a.den : ℤ) ∧
        e' rE = valOfNat e)
      (fun _ => costMatMaxExpD m bY) := by
    refine detSpec_weaken (progMatMaxExpD_spec rY rE sub m Y) (fun _ h => h.1) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨h1, h2, h3⟩ hp hfr
    have hm := progMatMaxExpD_mods rY rE sub
    exact ⟨by rw [hfr rY (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h1,
      by rw [hfr rP (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h2,
      by rw [hfr rQ (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3, hp⟩
  have hS8 : DetSpec (progMatAlignToD rY rE rY' sub)
      (fun env => env rY = valOfDyadicMat Y ∧ env rP = valOfInt a.num ∧ env rQ = valOfInt (a.den : ℤ) ∧
        env rE = valOfNat e)
      (fun _ e' => e' rP = valOfInt a.num ∧ e' rQ = valOfInt (a.den : ℤ) ∧
        e' rE = valOfNat e ∧ e' rY' = valOfDyadicMat Y')
      (fun _ => costMatAlignToD m bY e) := by
    refine detSpec_weaken (progMatAlignToD_spec rY rE rY' sub m Y e (Or.inl (by omega)))
      (fun _ h => ⟨h.1, h.2.2.2⟩) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨_, h2, h3, h4⟩ hp hfr
    have hm := progMatAlignToD_mods rY rE rY' sub
    exact ⟨by rw [hfr rP (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h2,
      by rw [hfr rQ (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3,
      by rw [hfr rE (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h4, hp⟩
  -- Step 9..10: extract Yr, Yi
  have hS9 : DetSpec (progDyadicMatPart false rY' rYr sub)
      (fun env => env rP = valOfInt a.num ∧ env rQ = valOfInt (a.den : ℤ) ∧
        env rE = valOfNat e ∧ env rY' = valOfDyadicMat Y')
      (fun _ e' => e' rP = valOfInt a.num ∧ e' rQ = valOfInt (a.den : ℤ) ∧
        e' rE = valOfNat e ∧ e' rY' = valOfDyadicMat Y' ∧ e' rYr = valOfIntMat Yr)
      (fun _ => costDyadicMatPart m Y'.maxBitLen) := by
    refine detSpec_weaken (progDyadicMatPart_spec false rY' rYr sub m Y')
      (fun _ h => h.2.2.2) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨h1, h2, h3, h4⟩ hp hfr
    have hm := progDyadicMatPart_mods false rY' rYr sub
    exact ⟨by rw [hfr rP (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h1,
      by rw [hfr rQ (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h2,
      by rw [hfr rE (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3,
      by rw [hfr rY' (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h4, hp⟩
  have hS10 : DetSpec (progDyadicMatPart true rY' rYi sub)
      (fun env => env rP = valOfInt a.num ∧ env rQ = valOfInt (a.den : ℤ) ∧
        env rE = valOfNat e ∧ env rY' = valOfDyadicMat Y' ∧ env rYr = valOfIntMat Yr)
      (fun _ e' => e' rP = valOfInt a.num ∧ e' rQ = valOfInt (a.den : ℤ) ∧
        e' rE = valOfNat e ∧ e' rYr = valOfIntMat Yr ∧ e' rYi = valOfIntMat Yi)
      (fun _ => costDyadicMatPart m Y'.maxBitLen) := by
    refine detSpec_weaken (progDyadicMatPart_spec true rY' rYi sub m Y')
      (fun _ h => h.2.2.2.1) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨h1, h2, h3, _, h5⟩ hp hfr
    have hm := progDyadicMatPart_mods true rY' rYi sub
    exact ⟨by rw [hfr rP (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h1,
      by rw [hfr rQ (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h2,
      by rw [hfr rE (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3,
      by rw [hfr rYr (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h5, hp⟩
  -- Step 11..12: transposes
  have hS11 : DetSpec (progIntMatTranspose rYr rYrT sub)
      (fun env => env rP = valOfInt a.num ∧ env rQ = valOfInt (a.den : ℤ) ∧
        env rE = valOfNat e ∧ env rYr = valOfIntMat Yr ∧ env rYi = valOfIntMat Yi)
      (fun _ e' => e' rP = valOfInt a.num ∧ e' rQ = valOfInt (a.den : ℤ) ∧
        e' rE = valOfNat e ∧ e' rYr = valOfIntMat Yr ∧ e' rYi = valOfIntMat Yi ∧
        e' rYrT = valOfIntMat Yrᵀ)
      (fun _ => costIntMatTranspose m (intMatMaxBits Yr)) := by
    refine detSpec_weaken (progIntMatTranspose_spec rYr rYrT sub m Yr)
      (fun _ h => h.2.2.2.1) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨h1, h2, h3, h4, h5⟩ hp hfr
    have hm := progIntMatTranspose_mods rYr rYrT sub
    exact ⟨by rw [hfr rP (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h1,
      by rw [hfr rQ (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h2,
      by rw [hfr rE (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3,
      by rw [hfr rYr (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h4,
      by rw [hfr rYi (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h5, hp⟩
  have hS12 : DetSpec (progIntMatTranspose rYi rYiT sub)
      (fun env => env rP = valOfInt a.num ∧ env rQ = valOfInt (a.den : ℤ) ∧
        env rE = valOfNat e ∧ env rYr = valOfIntMat Yr ∧ env rYi = valOfIntMat Yi ∧
        env rYrT = valOfIntMat Yrᵀ)
      (fun _ e' => e' rP = valOfInt a.num ∧ e' rQ = valOfInt (a.den : ℤ) ∧
        e' rE = valOfNat e ∧ e' rYr = valOfIntMat Yr ∧ e' rYi = valOfIntMat Yi ∧
        e' rYrT = valOfIntMat Yrᵀ ∧ e' rYiT = valOfIntMat Yiᵀ)
      (fun _ => costIntMatTranspose m (intMatMaxBits Yi)) := by
    refine detSpec_weaken (progIntMatTranspose_spec rYi rYiT sub m Yi)
      (fun _ h => h.2.2.2.2.1) ?_ (fun _ _ => le_rfl)
    intro env e' ⟨h1, h2, h3, h4, h5, h6⟩ hp hfr
    have hm := progIntMatTranspose_mods rYi rYiT sub
    exact ⟨by rw [hfr rP (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h1,
      by rw [hfr rQ (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h2,
      by rw [hfr rE (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3,
      by rw [hfr rYr (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h4,
      by rw [hfr rYi (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h5,
      by rw [hfr rYrT (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h6, hp⟩
  have hTail := progRealLiftNeg_tail_spec dst base m Y aNum aDen haNum haDen
  have hAll :=
    detSpec_seq_frame hS1 (detSpec_seq_frame hS2 (detSpec_seq_frame hS3
    (detSpec_seq_frame hS4 (detSpec_seq_frame hS5 (detSpec_seq_frame hS6
    (detSpec_seq_frame hS7 (detSpec_seq_frame hS8 (detSpec_seq_frame hS9
    (detSpec_seq_frame hS10 (detSpec_seq_frame hS11 (detSpec_seq_frame hS12 hTail)))))))))))
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costRealLiftNeg
  set M1 := m + 1
  set P4 := M1 ^ 4 * D
  set P3 := M1 ^ 3 * D ^ 2
  set P0 := D ^ 3
  have hM1 : 1 ≤ M1 := by omega
  have hM2_le_M4 : M1 ^ 2 ≤ M1 ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
  have hM3_le_M4 : M1 ^ 3 ≤ M1 ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
  have hD_le_P4 : D ≤ P4 := Nat.le_mul_of_pos_left D (by positivity)
  have hD2_le_P3 : D ^ 2 ≤ P3 := Nat.le_mul_of_pos_left (D ^ 2) (by positivity)
  have h1_le_P4 : 1 ≤ P4 := le_trans (by dsimp only [D]; omega) hD_le_P4
  have hMdy : M_dy ≤ 3 * P4 := by
    have h1 : M_dy ≤ 3 * M1 ^ 2 * D := by
      have hm1 : 1 + 2 * m + m * m * (3 * bY + 8) ≤ 3 * (m + 1) ^ 2 * (3 * bY + 8) := by
        nlinarith only []
      have hm2 : 3 * bY + 8 ≤ D := by dsimp only [D]; omega
      calc M_dy ≤ 3 * M1 ^ 2 * (3 * bY + 8) := hm1
        _ ≤ 3 * M1 ^ 2 * D := Nat.mul_le_mul_left _ hm2
    calc M_dy ≤ 3 * M1 ^ 2 * D := h1
      _ ≤ 3 * M1 ^ 4 * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 3 hM2_le_M4)
      _ = 3 * P4 := by dsimp only [P4]; ring
  have hGcd : costNatGcd aNum.natAbs aDen.natAbs ≤ 12 * P0 := by
    unfold costNatGcd
    have h1 : bN + bD + 2 ≤ D := by dsimp only [D]; omega
    have h2 : max bN bD + 4 ≤ D := by dsimp only [D]; omega
    calc 12 * (bN + bD + 2) * (max bN bD + 4) ^ 2
        ≤ 12 * D * D ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 12 h1) (Nat.pow_le_pow_left h2 2)
      _ = 12 * P0 := by dsimp only [P0]; ring
  have hMaxE : costMatMaxExpD m bY ≤ 80 * P4 := by
    unfold costMatMaxExpD
    calc 80 * M1 ^ 3 * (bY + 4) ≤ 80 * M1 ^ 4 * D :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 80 hM3_le_M4) (by dsimp only [D]; omega)
      _ = 80 * P4 := by dsimp only [P4]; ring
  have hAl : costMatAlignToD m bY e ≤ 240 * P4 := by
    unfold costMatAlignToD
    calc 240 * M1 ^ 3 * (bY + e + 4) ≤ 240 * M1 ^ 4 * D :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 240 hM3_le_M4) (by dsimp only [D]; omega)
      _ = 240 * P4 := by dsimp only [P4]; ring
  have hPart : costDyadicMatPart m Y'.maxBitLen ≤ 160 * P4 := by
    unfold costDyadicMatPart
    calc 160 * M1 ^ 3 * (Y'.maxBitLen + 6) ≤ 160 * M1 ^ 4 * D :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 160 hM3_le_M4) (by dsimp only [D]; omega)
      _ = 160 * P4 := by dsimp only [P4]; ring
  have hTr1 : costIntMatTranspose m (intMatMaxBits Yr) ≤ 60 * P4 := by
    unfold costIntMatTranspose
    calc 60 * M1 ^ 4 * (intMatMaxBits Yr + 6) ≤ 60 * M1 ^ 4 * D :=
          Nat.mul_le_mul_left _ (by dsimp only [D]; omega)
      _ = 60 * P4 := by dsimp only [P4]; ring
  have hTr2 : costIntMatTranspose m (intMatMaxBits Yi) ≤ 60 * P4 := by
    unfold costIntMatTranspose
    calc 60 * M1 ^ 4 * (intMatMaxBits Yi + 6) ≤ 60 * M1 ^ 4 * D :=
          Nat.mul_le_mul_left _ (by dsimp only [D]; omega)
      _ = 60 * P4 := by dsimp only [P4]; ring
  have hDD : D * D = D ^ 2 := (sq D).symm
  have hGoal :
      2400 * (m + 1) ^ 4 * (aNum.natAbs.size + aDen.natAbs.size + m.size + 4 * Y.maxBitLen + 12) +
      800 * (m + 1) ^ 3 * (aNum.natAbs.size + aDen.natAbs.size + m.size + 4 * Y.maxBitLen + 12) ^ 2 +
      40 * (aNum.natAbs.size + aDen.natAbs.size + m.size + 4 * Y.maxBitLen + 12) ^ 3 =
      2400 * P4 + 800 * P3 + 40 * P0 := by
    dsimp only [P4, P3, P0, M1, D, bN, bD, bY]; ring
  have hTcost' :
      1500 * (m + 1) ^ 4 * (aNum.natAbs.size + aDen.natAbs.size + m.size + 4 * Y.maxBitLen + 12) +
      600 * (m + 1) ^ 3 * (aNum.natAbs.size + aDen.natAbs.size + m.size + 4 * Y.maxBitLen + 12) ^ 2 =
      1500 * P4 + 600 * P3 := by
    dsimp only [P4, P3, M1, D, bN, bD, bY]; ring
  dsimp only
  rw [hGoal, hTcost']
  linarith only [hMdy, hD_le_P4, hGcd, hD2_le_P3, hDD, hMaxE, hAl, hPart, hTr1, hTr2, h1_le_P4]

/-! ### Section 5: `progFaddeevLeVerrierPSD` — exact integer Faddeev–LeVerrier PSD decision -/

/-- Exact integer Faddeev–LeVerrier PSD test on an `n × n` integer matrix `A`:
computes `M_1 = A`, `c_k = (-tr M_k) / k`, `M_{k+1} = A * (M_k + c_k I)`, and outputs `1` iff
`∀ k : Fin (n + 1), 0 ≤ CompilerMath.flCoeffs A k` (otherwise `0`).
Uses 27 scratch registers `[base, base + 27)`. -/
def progFaddeevLeVerrierPSD (aReg dst base : ℕ) : DetProg :=
  let rA := base
  let rN := base + 1
  let rK := base + 2
  let rM := base + 3
  let rC := base + 4
  let rTmp := base + 5
  let rTr := base + 6
  let rOk := base + 7
  let sub := base + 8
  .assign rA (.var aReg) ;;
  .assign rN (.len (.var rA)) ;;
  .assign rM (.var rA) ;;
  .assign rC (.const 1) ;;
  .assign rOk (.const 1) ;;
  progFor rK rN (
    .ite (.eq (.var rK) (.const 0))
      (.assign rM (.var rA))
      (progIntMatAddDiag rM rC rTmp sub ;;
       progIntMatMul rA rTmp rM sub) ;;
    progIntMatTrace rM rTr sub ;;
    .assign rC (.div (eNeg (.var rTr)) (.add (.var rK) (.const 1))) ;;
    .ite (.le (.const 0) (.var rC))
      .skip
      (.assign rOk (.const 0))
  ) ;;
  .assign dst (.var rOk)

lemma progFaddeevLeVerrierPSD_mods (aReg dst base : ℕ) :
    ∀ r ∈ (progFaddeevLeVerrierPSD aReg dst base).mods, r = dst ∨ InBlock r base 27 := by
  intro r hr
  simp only [progFaddeevLeVerrierPSD, progFor_mods, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.notMem_empty, or_false, false_or] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl |
      (rfl | (rfl | (hD | hM)) | hT | rfl | rfl) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatAddDiag_mods _ _ _ _ r hD with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatMul_mods _ _ _ _ r hM with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
  · rcases progIntMatTrace_mods _ _ _ r hT with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Polynomial bit-cost upper bound for `progFaddeevLeVerrierPSD` (via `flMaxBits`). -/
def costFaddeevLeVerrierPSD (n b : ℕ) : ℕ :=
  let D := flMaxBits n b + b + n.size + 8
  500 * (n + 1) ^ 5 * D + 150 * (n + 1) ^ 4 * D ^ 2

theorem progFaddeevLeVerrierPSD_spec (aReg dst base n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    DetSpec (progFaddeevLeVerrierPSD aReg dst base)
      (fun env => env aReg = valOfIntMat A)
      (fun _ env' => IsBoolFlag (env' dst) (∀ k : Fin (n + 1), 0 ≤ CompilerMath.flCoeffs A k))
      (fun _ => costFaddeevLeVerrierPSD n (intMatMaxBits A)) := by
  unfold progFaddeevLeVerrierPSD
  set rA := base
  set rN := base + 1
  set rK := base + 2
  set rM := base + 3
  set rC := base + 4
  set rTmp := base + 5
  set rTr := base + 6
  set rOk := base + 7
  set sub := base + 8
  set b := intMatMaxBits A
  set W := flMaxBits n b
  set D := W + b + n.size + 8
  set M1 := n + 1
  set M_A := 1 + 2 * n + n * n * (b + 3)
  have hLenA : (valOfIntMat A).bitLen ≤ M_A := bitLen_valOfIntMat_maxBits A
  have hns : n.size ≤ n := nat_size_le_self n
  have hMA_le : M_A ≤ M1 ^ 2 * D := by dsimp only [M_A, M1, D]; nlinarith
  set B_body : ℕ := 320 * M1 ^ 4 * D + 100 * M1 ^ 3 * D ^ 2
  set Inv : ℕ → (ℕ → Val) → Prop := fun k env =>
    k ≤ n ∧ env rA = valOfIntMat A ∧
    (1 ≤ k → env rM = valOfIntMat (CompilerMath.flMat A k) ∧
      env rC = valOfInt (CompilerMath.flState A k).2) ∧
    IsBoolFlag (env rOk) (∀ j ≤ k, 0 ≤ (CompilerMath.flState A j).2)
  set bodyK : DetProg :=
    .ite (.eq (.var rK) (.const 0))
      (.assign rM (.var rA))
      (progIntMatAddDiag rM rC rTmp sub ;;
       progIntMatMul rA rTmp rM sub) ;;
    progIntMatTrace rM rTr sub ;;
    .assign rC (.div (eNeg (.var rTr)) (.add (.var rK) (.const 1))) ;;
    .ite (.le (.const 0) (.var rC))
      .skip
      (.assign rOk (.const 0))
  have hK_notin : rK ∉ bodyK.mods := by
    intro hm
    simp only [bodyK, Stmt.mods, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
      or_false, false_or] at hm
    dsimp only [rK, rM, rC, rOk, sub] at hm
    rcases hm with (h1 | (h2 | h3)) | h4 | h5 | h6
    · omega
    · rcases progIntMatAddDiag_mods _ _ _ _ rK h2 with h | ⟨ha, _⟩ <;> dsimp only [rK, rTmp, sub] at * <;> omega
    · rcases progIntMatMul_mods _ _ _ _ rK h3 with h | ⟨ha, _⟩ <;> dsimp only [rK, rM, sub] at * <;> omega
    · rcases progIntMatTrace_mods _ _ _ rK h4 with h | ⟨ha, _⟩ <;> dsimp only [rK, rTr, sub] at * <;> omega
    · omega
    · omega
  have hN_notin : rN ∉ bodyK.mods := by
    intro hm
    simp only [bodyK, Stmt.mods, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
      or_false, false_or] at hm
    dsimp only [rN, rM, rC, rOk, sub] at hm
    rcases hm with (h1 | (h2 | h3)) | h4 | h5 | h6
    · omega
    · rcases progIntMatAddDiag_mods _ _ _ _ rN h2 with h | ⟨ha, _⟩ <;> dsimp only [rN, rTmp, sub] at * <;> omega
    · rcases progIntMatMul_mods _ _ _ _ rN h3 with h | ⟨ha, _⟩ <;> dsimp only [rN, rM, sub] at * <;> omega
    · rcases progIntMatTrace_mods _ _ _ rN h4 with h | ⟨ha, _⟩ <;> dsimp only [rN, rTr, sub] at * <;> omega
    · omega
    · omega
  have hForK := detSpec_for rK rN n bodyK Inv B_body (by omega) hK_notin hN_notin
    (fun k env v ⟨hk, hA, hMC, hOk⟩ => ⟨hk,
      by rw [envSet_ne _ (by omega)]; exact hA,
      fun h1 => by rw [envSet_ne _ (by omega), envSet_ne _ (by omega)]; exact hMC h1,
      by rw [envSet_ne _ (by omega)]; exact hOk⟩)
    (fun k hk => by
      have hn1 : 1 ≤ n := by omega
      have hks : k.size ≤ n.size := nat_size_mono (le_of_lt hk)
      obtain ⟨hM1_b, hC1_b⟩ := fl_bits_bound hn1 A (show k + 1 ≤ n by omega)
      have hM1_W : intMatMaxBits (CompilerMath.flMat A (k + 1)) ≤ W := hM1_b
      have hC1_W : (CompilerMath.flState A (k + 1)).2.natAbs.size ≤ W := hC1_b
      have hMk_b : intMatMaxBits (CompilerMath.flMat A k) ≤ W :=
        (fl_bits_bound hn1 A (le_of_lt hk)).1
      have hCk_b : (CompilerMath.flState A k).2.natAbs.size ≤ W :=
        (fl_bits_bound hn1 A (le_of_lt hk)).2
      have hM1_tr : (Matrix.trace (CompilerMath.flMat A (k + 1))).natAbs.size ≤ n.size + W := by
        have := trace_natAbs_size_le (CompilerMath.flMat A (k + 1)); omega
      have hG_cond : ∀ e, (Inv k e ∧ e rK = valOfNat k ∧ e rN = valOfNat n) →
          (evalExpr e (.eq (.var rK) (.const 0))).1 = (if k = 0 then .int 1 else .int 0) ∧
          (evalExpr e (.eq (.var rK) (.const 0))).2 ≤ 2 * n.size + 8 := by
        intro e ⟨_, hK, _⟩
        have h0 : (evalExpr e (.const 0)).1 = valOfNat 0 := rfl
        obtain ⟨hv, hc⟩ := evalExpr_eq_nat e (.var rK) (.const 0) k 0 hK h0
        refine ⟨hv, ?_⟩
        rw [hc]; simp only [evalExpr, hK, bitLen_valOfNat, Int.natAbs_zero, Nat.size_zero]; omega
      -- Step A: update rM to flMat A (k + 1)
      have hBrT : DetSpec (.assign rM (.var rA))
          (fun e => (Inv k e ∧ e rK = valOfNat k ∧ e rN = valOfNat n) ∧
            (evalExpr e (.eq (.var rK) (.const 0))).1.toBool = true)
          (fun _ e' => e' rA = valOfIntMat A ∧ e' rK = valOfNat k ∧
            e' rM = valOfIntMat (CompilerMath.flMat A (k + 1)) ∧
            IsBoolFlag (e' rOk) (∀ j ≤ k, 0 ≤ (CompilerMath.flState A j).2))
          (fun _ => M_A) := by
        refine detSpec_weaken (detSpec_assign_const rM (.var rA) _ (fun _ => valOfIntMat A) M_A
          (fun e ⟨⟨⟨_, hA, _, _⟩, _, _⟩, _⟩ => by simp [evalExpr, hA])
          (fun e ⟨⟨⟨_, hA, _, _⟩, _, _⟩, _⟩ => by simp [evalExpr, hA]; exact hLenA))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hPre, ht⟩ he' _
        obtain ⟨hge, _⟩ := hG_cond e hPre
        rw [hge] at ht
        have hk0 : k = 0 := by by_contra hne; rw [if_neg hne] at ht; simp at ht
        obtain ⟨⟨_, hA, _, hOk⟩, hK, _⟩ := hPre
        refine ⟨by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hK, ?_,
          by rw [he', envSet_ne _ (by omega)]; exact hOk⟩
        rw [he', envSet_self, hk0, Nat.zero_add, CompilerMath.flMat_one]
      set Mk := CompilerMath.flMat A k
      set ck := (CompilerMath.flState A k).2
      set Bk := Mk + ck • (1 : Matrix (Fin n) (Fin n) ℤ)
      have hBkb : intMatMaxBits Bk ≤ W + 1 := by
        have := intMatMaxBits_addDiag_le Mk ck; dsimp only [Bk]; omega
      have hBrF_1 : DetSpec (progIntMatAddDiag rM rC rTmp sub)
          (fun e => (Inv k e ∧ e rK = valOfNat k ∧ e rN = valOfNat n) ∧
            (evalExpr e (.eq (.var rK) (.const 0))).1.toBool = false)
          (fun _ e' => e' rA = valOfIntMat A ∧ e' rK = valOfNat k ∧
            e' rTmp = valOfIntMat Bk ∧
            IsBoolFlag (e' rOk) (∀ j ≤ k, 0 ≤ (CompilerMath.flState A j).2))
          (fun _ => costIntMatAddDiag n (max (intMatMaxBits Mk) ck.natAbs.size)) := by
        refine detSpec_weaken (progIntMatAddDiag_spec rM rC rTmp sub n Mk ck (Or.inl (by omega)))
          (fun e ⟨hPre, hf⟩ => by
            obtain ⟨hge, _⟩ := hG_cond e hPre
            rw [hge] at hf
            have hk1 : 1 ≤ k := by
              by_contra h0; have : k = 0 := by omega
              rw [if_pos this] at hf; simp at hf
            exact hPre.1.2.2.1 hk1)
          ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨⟨_, hA, _, hOk⟩, hK, _⟩, _⟩ hp hfr
        have hm := progIntMatAddDiag_mods rM rC rTmp sub
        exact ⟨by rw [hfr rA (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hA,
          by rw [hfr rK (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hK,
          hp, by rw [hfr rOk (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hOk⟩
      have hBrF_2 : DetSpec (progIntMatMul rA rTmp rM sub)
          (fun e => e rA = valOfIntMat A ∧ e rK = valOfNat k ∧ e rTmp = valOfIntMat Bk ∧
            IsBoolFlag (e rOk) (∀ j ≤ k, 0 ≤ (CompilerMath.flState A j).2))
          (fun _ e' => e' rA = valOfIntMat A ∧ e' rK = valOfNat k ∧
            e' rM = valOfIntMat (CompilerMath.flMat A (k + 1)) ∧
            IsBoolFlag (e' rOk) (∀ j ≤ k, 0 ≤ (CompilerMath.flState A j).2))
          (fun _ => costIntMatMul n (max (intMatMaxBits A) (intMatMaxBits Bk))) := by
        refine detSpec_weaken (progIntMatMul_spec rA rTmp rM sub n A Bk (Or.inl (by omega)))
          (fun _ h => ⟨h.1, h.2.2.1⟩) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hA, hK, _, hOk⟩ hp hfr
        have hm := progIntMatMul_mods rA rTmp rM sub
        exact ⟨by rw [hfr rA (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hA,
          by rw [hfr rK (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hK,
          hp, by rw [hfr rOk (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hOk⟩
      have hBrF := detSpec_seq_frame hBrF_1 hBrF_2
      have hStepA := detSpec_ite_const (fun e h => (hG_cond e h).2) hBrT hBrF
      -- Step B: trace
      have hStepB : DetSpec (progIntMatTrace rM rTr sub)
          (fun e => e rA = valOfIntMat A ∧ e rK = valOfNat k ∧
            e rM = valOfIntMat (CompilerMath.flMat A (k + 1)) ∧
            IsBoolFlag (e rOk) (∀ j ≤ k, 0 ≤ (CompilerMath.flState A j).2))
          (fun _ e' => e' rA = valOfIntMat A ∧ e' rK = valOfNat k ∧
            e' rM = valOfIntMat (CompilerMath.flMat A (k + 1)) ∧
            e' rTr = valOfInt (Matrix.trace (CompilerMath.flMat A (k + 1))) ∧
            IsBoolFlag (e' rOk) (∀ j ≤ k, 0 ≤ (CompilerMath.flState A j).2))
          (fun _ => costIntMatTrace n (intMatMaxBits (CompilerMath.flMat A (k + 1)))) := by
        refine detSpec_weaken (progIntMatTrace_spec rM rTr sub n (CompilerMath.flMat A (k + 1)))
          (fun _ h => h.2.2.1) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hA, hK, hM, hOk⟩ hp hfr
        have hm := progIntMatTrace_mods rM rTr sub
        exact ⟨by rw [hfr rA (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hA,
          by rw [hfr rK (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hK,
          by rw [hfr rM (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hM,
          hp, by rw [hfr rOk (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hOk⟩
      -- Step C: c_{k+1} = (-tr M_{k+1}) / (k + 1)
      have hStepC : DetSpec (.assign rC (.div (eNeg (.var rTr)) (.add (.var rK) (.const 1))))
          (fun e => e rA = valOfIntMat A ∧ e rK = valOfNat k ∧
            e rM = valOfIntMat (CompilerMath.flMat A (k + 1)) ∧
            e rTr = valOfInt (Matrix.trace (CompilerMath.flMat A (k + 1))) ∧
            IsBoolFlag (e rOk) (∀ j ≤ k, 0 ≤ (CompilerMath.flState A j).2))
          (fun _ e' => e' rA = valOfIntMat A ∧
            e' rM = valOfIntMat (CompilerMath.flMat A (k + 1)) ∧
            e' rC = valOfInt (CompilerMath.flState A (k + 1)).2 ∧
            IsBoolFlag (e' rOk) (∀ j ≤ k, 0 ≤ (CompilerMath.flState A j).2))
          (fun _ => 5 * D + D * D) := by
        refine detSpec_weaken (detSpec_assign_const rC _ _
          (fun _ => valOfInt (CompilerMath.flState A (k + 1)).2) (5 * D + D * D)
          (fun e ⟨_, hK, _, hTr, _⟩ => by
            obtain ⟨h1, _⟩ := evalExpr_neg_int e (.var rTr) _ hTr
            have h1c : (evalExpr e (.const 1)).1 = valOfInt 1 := rfl
            have hK' : (evalExpr e (.var rK)).1 = valOfInt (k : ℤ) := hK
            obtain ⟨h2, _⟩ := evalExpr_add_int e (.var rK) (.const 1) (k : ℤ) 1 hK' h1c
            have hcast : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [hcast] at h2
            exact (evalExpr_div_int e _ _ _ _ h1 h2).1)
          (fun e ⟨_, hK, _, hTr, _⟩ => by
            obtain ⟨h1, c1⟩ := evalExpr_neg_int e (.var rTr) _ hTr
            have h1c : (evalExpr e (.const 1)).1 = valOfInt 1 := rfl
            have hK' : (evalExpr e (.var rK)).1 = valOfInt (k : ℤ) := hK
            obtain ⟨h2, c2⟩ := evalExpr_add_int e (.var rK) (.const 1) (k : ℤ) 1 hK' h1c
            have hcast : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [hcast] at h2
            obtain ⟨_, c3⟩ := evalExpr_div_int e _ _ _ _ h1 h2
            have h1s : (1 : ℕ).size = 1 := nat_size_one
            have h1a : (1 : ℤ).natAbs = 1 := rfl
            have hk1s : (k + 1).size ≤ n.size := nat_size_mono hk
            rw [c3, c2, c1]
            simp only [evalExpr, hTr, hK, bitLen_valOfInt, bitLen_valOfNat, Int.natAbs_neg,
              Int.natAbs_natCast, h1a, h1s]
            have hTr_D : (Matrix.trace (CompilerMath.flMat A (k + 1))).natAbs.size + 2 ≤ D := by
              dsimp only [D]; omega
            have hk1_D : (k + 1).size + 2 ≤ D := by dsimp only [D]; omega
            have hks_D : k.size ≤ D := by dsimp only [D]; omega
            have h8_D : 8 ≤ D := by dsimp only [D]; omega
            have hm : ((Matrix.trace (CompilerMath.flMat A (k + 1))).natAbs.size + 2) *
                ((k + 1).size + 2) ≤ D * D := Nat.mul_le_mul hTr_D hk1_D
            omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hA, _, hM, _, hOk⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hM,
          by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; exact hOk⟩
      -- Step D: check 0 ≤ c_{k+1}
      have hCondD : ∀ e, (e rA = valOfIntMat A ∧
            e rM = valOfIntMat (CompilerMath.flMat A (k + 1)) ∧
            e rC = valOfInt (CompilerMath.flState A (k + 1)).2 ∧
            IsBoolFlag (e rOk) (∀ j ≤ k, 0 ≤ (CompilerMath.flState A j).2)) →
          (evalExpr e (.le (.const 0) (.var rC))).1 =
            (if 0 ≤ (CompilerMath.flState A (k + 1)).2 then .int 1 else .int 0) ∧
          (evalExpr e (.le (.const 0) (.var rC))).2 ≤ 2 * D + 6 := by
        intro e ⟨_, _, hC, _⟩
        have h0 : (evalExpr e (.const 0)).1 = valOfInt 0 := rfl
        obtain ⟨hv, hc⟩ := evalExpr_le_int e (.const 0) (.var rC) 0 _ h0 hC
        refine ⟨hv, ?_⟩
        rw [hc]; simp only [evalExpr, hC, bitLen_valOfInt, Int.natAbs_zero, Nat.size_zero]
        dsimp only [D]; omega
      have hDT : DetSpec .skip
          (fun e => (e rA = valOfIntMat A ∧ e rM = valOfIntMat (CompilerMath.flMat A (k + 1)) ∧
            e rC = valOfInt (CompilerMath.flState A (k + 1)).2 ∧
            IsBoolFlag (e rOk) (∀ j ≤ k, 0 ≤ (CompilerMath.flState A j).2)) ∧
            (evalExpr e (.le (.const 0) (.var rC))).1.toBool = true)
          (fun _ e' => Inv (k + 1) e') (fun _ => 1) := by
        refine detSpec_weaken (detSpec_skip _) (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hP, ht⟩ he' _
        obtain ⟨hge, _⟩ := hCondD e hP
        rw [hge] at ht
        have hc0 : 0 ≤ (CompilerMath.flState A (k + 1)).2 := by
          by_contra hneg; rw [if_neg hneg] at ht; simp at ht
        obtain ⟨hA, hM, hC, hOk⟩ := hP
        rw [he']
        refine ⟨hk, hA, fun _ => ⟨hM, hC⟩, hOk.iff ?_⟩
        constructor
        · intro hall j hj
          rcases Nat.lt_or_eq_of_le hj with hlt | rfl
          · exact hall j (by omega)
          · exact hc0
        · intro hall j hj; exact hall j (by omega)
      have hDF : DetSpec (.assign rOk (.const 0))
          (fun e => (e rA = valOfIntMat A ∧ e rM = valOfIntMat (CompilerMath.flMat A (k + 1)) ∧
            e rC = valOfInt (CompilerMath.flState A (k + 1)).2 ∧
            IsBoolFlag (e rOk) (∀ j ≤ k, 0 ≤ (CompilerMath.flState A j).2)) ∧
            (evalExpr e (.le (.const 0) (.var rC))).1.toBool = false)
          (fun _ e' => Inv (k + 1) e') (fun _ => 2) := by
        refine detSpec_weaken (detSpec_assign_const rOk (.const 0) _ (fun _ => .int 0) 2
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hP, hf⟩ he' _
        obtain ⟨hge, _⟩ := hCondD e hP
        rw [hge] at hf
        have hneg : ¬ (0 ≤ (CompilerMath.flState A (k + 1)).2) := by
          intro hc0; rw [if_pos hc0] at hf; simp at hf
        obtain ⟨hA, hM, hC, _⟩ := hP
        refine ⟨hk, by rw [he', envSet_ne _ (by omega)]; exact hA,
          fun _ => ⟨by rw [he', envSet_ne _ (by omega)]; exact hM,
            by rw [he', envSet_ne _ (by omega)]; exact hC⟩, ?_⟩
        rw [he', envSet_self]
        exact ⟨Or.inr rfl, ⟨fun h => absurd h (by decide), fun hall => absurd (hall (k + 1) le_rfl) hneg⟩⟩
      have hStepD := detSpec_ite_const (fun e h => (hCondD e h).2) hDT hDF
      have hBodyAll := detSpec_seq_frame hStepA (detSpec_seq_frame hStepB
        (detSpec_seq_frame hStepC hStepD))
      refine detSpec_weaken hBodyAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
      intro _ _
      set Q4 := M1 ^ 4 * D
      set Q3 := M1 ^ 3 * D ^ 2
      have hM1 : 1 ≤ M1 := by omega
      have hM3_le_M4 : M1 ^ 3 ≤ M1 ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
      have hM2_le_M4 : M1 ^ 2 ≤ M1 ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
      have hD_le : D ≤ Q4 := Nat.le_mul_of_pos_left D (by positivity)
      have hD2_le : D ^ 2 ≤ Q3 := Nat.le_mul_of_pos_left (D ^ 2) (by positivity)
      have hMA_4 : M_A ≤ Q4 := le_trans hMA_le (Nat.mul_le_mul_right D hM2_le_M4)
      have h1_4 : 1 ≤ Q4 := Nat.succ_le_of_lt (by dsimp only [Q4, M1, D]; positivity)
      have hAD : costIntMatAddDiag n (max (intMatMaxBits Mk) ck.natAbs.size) ≤ 100 * Q4 := by
        unfold costIntMatAddDiag
        calc 100 * M1 ^ 3 * (max (intMatMaxBits Mk) ck.natAbs.size + 6) ≤ 100 * M1 ^ 4 * D :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 100 hM3_le_M4) (by dsimp only [D]; omega)
          _ = 100 * Q4 := by dsimp only [Q4]; ring
      have hMM : costIntMatMul n (max (intMatMaxBits A) (intMatMaxBits Bk)) ≤
          160 * Q4 + 80 * Q3 := by
        unfold costIntMatMul
        have hkd : max (intMatMaxBits A) (intMatMaxBits Bk) + n.size + 6 ≤ D := by
          dsimp only [D, b]; omega
        have h1 : 160 * M1 ^ 4 * (max (intMatMaxBits A) (intMatMaxBits Bk) + n.size + 6) ≤
            160 * Q4 :=
          calc 160 * M1 ^ 4 * (max (intMatMaxBits A) (intMatMaxBits Bk) + n.size + 6)
              ≤ 160 * M1 ^ 4 * D := Nat.mul_le_mul_left _ hkd
            _ = 160 * Q4 := by dsimp only [Q4]; ring
        have h2 : 80 * M1 ^ 3 * (max (intMatMaxBits A) (intMatMaxBits Bk) + n.size + 6) ^ 2 ≤
            80 * Q3 :=
          calc 80 * M1 ^ 3 * (max (intMatMaxBits A) (intMatMaxBits Bk) + n.size + 6) ^ 2
              ≤ 80 * M1 ^ 3 * D ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkd 2)
            _ = 80 * Q3 := by dsimp only [Q3]; ring
        exact Nat.add_le_add h1 h2
      have hTr : costIntMatTrace n (intMatMaxBits (CompilerMath.flMat A (k + 1))) ≤ 30 * Q4 := by
        unfold costIntMatTrace
        calc 30 * M1 ^ 3 * (intMatMaxBits (CompilerMath.flMat A (k + 1)) + 6) ≤ 30 * M1 ^ 4 * D :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 30 hM3_le_M4) (by dsimp only [D]; omega)
          _ = 30 * Q4 := by dsimp only [Q4]; ring
      have hMaxBr : max M_A (1 + costIntMatAddDiag n (max (intMatMaxBits Mk) ck.natAbs.size) +
          costIntMatMul n (max (intMatMaxBits A) (intMatMaxBits Bk))) ≤
          261 * Q4 + 80 * Q3 :=
        max_le (by omega) (by omega)
      have hDD : D * D = D ^ 2 := (sq D).symm
      have hMaxD : max 1 2 = 2 := by decide
      rw [hMaxD]
      have h8 : 8 ≤ D := by dsimp only [D]; omega
      have hns_D : n.size ≤ D := by dsimp only [D]; omega
      have hBb : B_body = 320 * Q4 + 100 * Q3 := by dsimp only [B_body, Q4, Q3]; ring
      rw [hBb]
      omega)
  -- Initialization + finalization
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun e => e aReg = valOfIntMat A) (fun _ e' => e' rA = valOfIntMat A) (fun _ => M_A) :=
    detSpec_weaken (detSpec_assign_const rA (.var aReg) _ (fun _ => valOfIntMat A) M_A
      (fun e h => by simp [evalExpr, h]) (fun e h => by simp [evalExpr, h]; exact hLenA))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hI2 : DetSpec (.assign rN (.len (.var rA)))
      (fun e => e rA = valOfIntMat A) (fun _ e' => e' rA = valOfIntMat A ∧ e' rN = valOfNat n)
      (fun _ => 2 * M_A) := by
    refine detSpec_weaken (detSpec_assign_const rN (.len (.var rA)) _ (fun _ => valOfNat n) (2 * M_A)
      (fun e h => (evalExpr_len_valOfIntMat A e (.var rA) h).1)
      (fun e h => by
        have hc := (evalExpr_len_valOfIntMat A e (.var rA) h).2
        rw [hc]
        dsimp only [evalExpr] at h ⊢
        rw [h]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' hA he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hA, by rw [he', envSet_self]⟩
  have hI3 : DetSpec (.assign rM (.var rA))
      (fun e => e rA = valOfIntMat A ∧ e rN = valOfNat n)
      (fun _ e' => e' rA = valOfIntMat A ∧ e' rN = valOfNat n) (fun _ => M_A) := by
    refine detSpec_weaken (detSpec_assign_const rM (.var rA) _ (fun _ => valOfIntMat A) M_A
      (fun e h => by simp [evalExpr, h.1]) (fun e h => by simp [evalExpr, h.1]; exact hLenA))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨hA, hN⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_ne _ (by omega)]; exact hN⟩
  have hI4 : DetSpec (.assign rC (.const 1))
      (fun e => e rA = valOfIntMat A ∧ e rN = valOfNat n)
      (fun _ e' => e' rA = valOfIntMat A ∧ e' rN = valOfNat n) (fun _ => 3) := by
    refine detSpec_weaken (detSpec_assign_const rC (.const 1) _ (fun _ => .int 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨hA, hN⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_ne _ (by omega)]; exact hN⟩
  have hI5 : DetSpec (.assign rOk (.const 1))
      (fun e => e rA = valOfIntMat A ∧ e rN = valOfNat n)
      (fun _ e' => Inv 0 e' ∧ e' rN = valOfNat n) (fun _ => 3) := by
    refine detSpec_weaken (detSpec_assign_const rOk (.const 1) _ (fun _ => .int 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨hA, hN⟩ he' _
    refine ⟨⟨Nat.zero_le n, by rw [he', envSet_ne _ (by omega)]; exact hA,
      fun h => absurd h (by omega), ?_⟩, by rw [he', envSet_ne _ (by omega)]; exact hN⟩
    rw [he', envSet_self]
    refine ⟨Or.inl rfl, ⟨fun _ j hj => ?_, fun _ => rfl⟩⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp [CompilerMath.flState]
  have hFin : DetSpec (.assign dst (.var rOk))
      (fun e => Inv n e ∧ e rK = valOfNat n ∧ e rN = valOfNat n)
      (fun _ e' => IsBoolFlag (e' dst) (∀ k : Fin (n + 1), 0 ≤ CompilerMath.flCoeffs A k))
      (fun _ => 3) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOk) _ (fun e => e rOk) 3
      (fun _ _ => rfl) (fun e ⟨⟨_, _, _, hOk⟩, _, _⟩ => by simp [evalExpr]; exact hOk.bitLen_le))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨_, _, _, hOk⟩, _, _⟩ he' _
    rw [he', envSet_self]
    exact hOk.iff ⟨fun h k => h k.1 (Nat.lt_succ_iff.mp k.2),
      fun h j hj => h ⟨j, Nat.lt_succ_of_le hj⟩⟩
  have hAll := detSpec_seq_frame hI1 (detSpec_seq_frame hI2 (detSpec_seq_frame hI3
    (detSpec_seq_frame hI4 (detSpec_seq_frame hI5 (detSpec_seq_frame hForK hFin)))))
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costFaddeevLeVerrierPSD
  set P5 := M1 ^ 5 * D
  set P4 := M1 ^ 4 * D ^ 2
  have hM1 : 1 ≤ M1 := by omega
  have hM2_5 : M1 ^ 2 ≤ M1 ^ 5 := Nat.pow_le_pow_right hM1 (by decide)
  have hM4_5 : M1 ^ 4 ≤ M1 ^ 5 := Nat.pow_le_pow_right hM1 (by decide)
  have hMA_5 : M_A ≤ P5 := le_trans hMA_le (Nat.mul_le_mul_right D hM2_5)
  have hD_le : 8 ≤ D := by dsimp only [D]; omega
  have h1_P5 : 1 ≤ P5 := Nat.succ_le_of_lt (by dsimp only [P5, M1, D]; positivity)
  have hns_D : n.size + 1 ≤ D := by dsimp only [D]; omega
  have hStep : (5 * n.size + 17) + (1 + B_body + (2 * n.size + 10)) ≤
      340 * M1 ^ 4 * D + 100 * M1 ^ 3 * D ^ 2 := by
    have h7 : 7 * n.size + 28 ≤ 20 * M1 ^ 4 * D := by
      have hD4 : n.size + 4 ≤ D := by dsimp only [D]; omega
      have hM4 : 1 ≤ M1 ^ 4 := Nat.one_le_pow 4 M1 (by omega)
      nlinarith only [hD4, hM4]
    dsimp only [B_body]
    linarith only [h7]
  have hnStep : n * ((5 * n.size + 17) + (1 + B_body + (2 * n.size + 10))) ≤
      340 * P5 + 100 * P4 := by
    calc n * ((5 * n.size + 17) + (1 + B_body + (2 * n.size + 10)))
        ≤ M1 * (340 * M1 ^ 4 * D + 100 * M1 ^ 3 * D ^ 2) := Nat.mul_le_mul (by omega) hStep
      _ = 340 * P5 + 100 * P4 := by dsimp only [P5, P4]; ring
  have hExit : 5 * n.size + 17 ≤ 10 * P5 := by
    have hD4 : n.size + 4 ≤ D := by dsimp only [D]; omega
    have hM5 : 1 ≤ M1 ^ 5 := Nat.one_le_pow 5 M1 (by omega)
    dsimp only [P5]; nlinarith only [hD4, hM5]
  have hGoal :
      500 * (n + 1) ^ 5 * (flMaxBits n (intMatMaxBits A) + intMatMaxBits A + n.size + 8) +
      150 * (n + 1) ^ 4 * (flMaxBits n (intMatMaxBits A) + intMatMaxBits A + n.size + 8) ^ 2 =
      500 * P5 + 150 * P4 := by
    dsimp only [P5, P4, M1, D, W, b]; ring
  dsimp only
  rw [hGoal]
  linarith only [hMA_5, h1_P5, hnStep, hExit]

/-! ### Section 6: `progOpNormSqTest` — exact operator-norm-squared decision procedure -/

/-- Exact `BitWhile.DetProg` deciding `‖Y.toMat‖^2 ≤ (aNum : ℝ) / aDen` (`0 ≤ aNum`, `0 < aDen`).
Outputs `1` iff the inequality holds, else `0`.
Uses 37 scratch registers `[base, base + 37)`. -/
def progOpNormSqTest (yReg aNumReg aDenReg dst base : ℕ) : DetProg :=
  let rM := base
  progRealLiftNeg yReg aNumReg aDenReg rM (base + 1) ;;
  progFaddeevLeVerrierPSD rM dst (base + 1)

lemma progOpNormSqTest_mods (yReg aNumReg aDenReg dst base : ℕ) :
    ∀ r ∈ (progOpNormSqTest yReg aNumReg aDenReg dst base).mods, r = dst ∨ InBlock r base 37 := by
  intro r hr
  simp only [progOpNormSqTest, Stmt.mods, Finset.mem_union] at hr
  rcases hr with h1 | h2
  · rcases progRealLiftNeg_mods _ _ _ _ _ r h1 with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
  · rcases progFaddeevLeVerrierPSD_mods _ _ _ r h2 with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost upper bound for `progOpNormSqTest`. -/
def costOpNormSqTest (m bY bNum bDen : ℕ) : ℕ :=
  1 + costRealLiftNeg m bY bNum bDen +
    costFaddeevLeVerrierPSD (2 * m) (bNum + bDen + m.size + 4 * bY + 2)

lemma flMaxBits_mono_right {n b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    flMaxBits n b₁ ≤ flMaxBits n b₂ :=
  Nat.mul_le_mul_left (2 * n) (by omega)

lemma costFaddeevLeVerrierPSD_mono_right {n b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    costFaddeevLeVerrierPSD n b₁ ≤ costFaddeevLeVerrierPSD n b₂ := by
  unfold costFaddeevLeVerrierPSD
  have hfl := flMaxBits_mono_right (n := n) h
  have hD : flMaxBits n b₁ + b₁ + n.size + 8 ≤ flMaxBits n b₂ + b₂ + n.size + 8 := by omega
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hD)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD 2))

lemma costRealLiftNeg_mono {m bY₁ bY₂ bN₁ bN₂ bD₁ bD₂ : ℕ}
    (hY : bY₁ ≤ bY₂) (hN : bN₁ ≤ bN₂) (hD : bD₁ ≤ bD₂) :
    costRealLiftNeg m bY₁ bN₁ bD₁ ≤ costRealLiftNeg m bY₂ bN₂ bD₂ := by
  unfold costRealLiftNeg
  have h : bN₁ + bD₁ + m.size + 4 * bY₁ + 12 ≤ bN₂ + bD₂ + m.size + 4 * bY₂ + 12 := by omega
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3))

lemma costOpNormSqTest_mono {m bY₁ bY₂ bN₁ bN₂ bD₁ bD₂ : ℕ}
    (hY : bY₁ ≤ bY₂) (hN : bN₁ ≤ bN₂) (hD : bD₁ ≤ bD₂) :
    costOpNormSqTest m bY₁ bN₁ bD₁ ≤ costOpNormSqTest m bY₂ bN₂ bD₂ := by
  unfold costOpNormSqTest
  have h1 := costRealLiftNeg_mono (m := m) hY hN hD
  have h2 := costFaddeevLeVerrierPSD_mono_right (n := 2 * m)
    (show bN₁ + bD₁ + m.size + 4 * bY₁ + 2 ≤ bN₂ + bD₂ + m.size + 4 * bY₂ + 2 by omega)
  omega

theorem progOpNormSqTest_spec (yReg aNumReg aDenReg dst base m : ℕ)
    (Y : DyadicMat m) (aNum aDen : ℤ) (haNum : 0 ≤ aNum) (haDen : 0 < aDen)
    (hNumReg : OutBlock aNumReg base 37) (hDenReg : OutBlock aDenReg base 37) :
    DetSpec (progOpNormSqTest yReg aNumReg aDenReg dst base)
      (fun env => env yReg = valOfDyadicMat Y ∧ env aNumReg = valOfInt aNum ∧
        env aDenReg = valOfInt aDen)
      (fun _ env' => IsBoolFlag (env' dst) (‖Y.toMat‖ ^ 2 ≤ (aNum : ℝ) / (aDen : ℝ)))
      (fun _ => costOpNormSqTest m Y.maxBitLen aNum.natAbs.size aDen.natAbs.size) := by
  unfold progOpNormSqTest
  set rM := base
  set a : ℚ := (aNum : ℚ) / (aDen : ℚ)
  set A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ :=
    -CompilerMath.dyadicDefectInt a (dyadicMatExp Y) (dyadicMatRe Y) (dyadicMatIm Y)
  obtain ⟨_, _, ha0, hAnumSz, hAdenSz⟩ := rat_num_den_of_gcd haNum haDen
  have hNumSub : OutBlock aNumReg (base + 1) 36 := outBlock_sub hNumReg (by omega)
  have hDenSub : OutBlock aDenReg (base + 1) 36 := outBlock_sub hDenReg (by omega)
  have h1 := progRealLiftNeg_spec yReg aNumReg aDenReg rM (base + 1) m Y aNum aDen haNum haDen
    hNumSub hDenSub
  have h2 := progFaddeevLeVerrierPSD_spec rM dst (base + 1) (2 * m) A
  have hSeq := detSpec_seq_frame h1 h2
  have hAbits : intMatMaxBits A ≤ aNum.natAbs.size + aDen.natAbs.size + m.size + 4 * Y.maxBitLen + 2 := by
    have hAnumSz' : a.num.natAbs.size ≤ aNum.natAbs.size := hAnumSz
    have hAdenSz' : a.den.size ≤ aDen.natAbs.size := hAdenSz
    have hb := intMatMaxBits_neg_dyadicDefectInt_le a (dyadicMatExp Y) (dyadicMatRe Y) (dyadicMatIm Y)
      (intMatMaxBits_dyadicMatRe_le Y) (intMatMaxBits_dyadicMatIm_le Y) (matMaxExp_le_maxBitLen Y)
    dsimp only [A]; omega
  refine detSpec_weaken hSeq (fun _ h => h) ?_ ?_
  · intro _ e' _ hp _
    refine hp.iff ?_
    have hiff := CompilerMath.dyadic_norm_sq_le_iff_flCoeffs_nonneg ha0
      (dyadicMatExp Y) (dyadicMatRe Y) (dyadicMatIm Y)
    rw [ofDyadicIntMat_dyadicMat Y] at hiff
    have haR : (a : ℝ) = (aNum : ℝ) / (aDen : ℝ) := by
      dsimp only [a]; push_cast; rfl
    rw [← haR]
    exact hiff.symm
  · intro _ _
    unfold costOpNormSqTest
    have hfl := costFaddeevLeVerrierPSD_mono_right (n := 2 * m) hAbits
    omega

/-! ### Section 7: `progRootTest` — exact Section 8 root accuracy test -/

/-- Exact `BitWhile.DetProg` deciding `Graded.rootAcc Graded.Precision.cRad (B.toMat - A.toMat)`
(equivalently `‖B.toMat - A.toMat‖ ≤ 2^{-12}`). Outputs `1` iff accepted, else `0`.
Uses 40 scratch registers `[base, base + 40)`. -/
def progRootTest (aReg bReg dst base : ℕ) : DetProg :=
  let rDiff := base
  let rNum := base + 1
  let rDen := base + 2
  let sub := base + 3
  progMatSubD bReg aReg rDiff sub ;;
  .assign rNum (.const 1) ;;
  .assign rDen (.const 16777216) ;;
  progOpNormSqTest rDiff rNum rDen dst sub

lemma progRootTest_mods (aReg bReg dst base : ℕ) :
    ∀ r ∈ (progRootTest aReg bReg dst base).mods, r = dst ∨ InBlock r base 40 := by
  intro r hr
  simp only [progRootTest, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with h1 | rfl | rfl | h2
  · rcases progMatSubD_mods _ _ _ _ r h1 with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progOpNormSqTest_mods _ _ _ _ _ r h2 with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost upper bound for `progRootTest`. -/
def costRootTest (m b : ℕ) : ℕ :=
  costMatBinOpD m b + costOpNormSqTest m (2 * b) 1 25 + 40

theorem progRootTest_spec (aReg bReg dst base m : ℕ)
    (A B : DyadicMat m) (haReg : OutBlock aReg base 40) :
    DetSpec (progRootTest aReg bReg dst base)
      (fun env => env aReg = valOfDyadicMat A ∧ env bReg = valOfDyadicMat B)
      (fun _ env' => IsBoolFlag (env' dst) (Graded.rootAcc Graded.Precision.cRad (B.toMat - A.toMat)))
      (fun _ => costRootTest m (max A.maxBitLen B.maxBitLen)) := by
  unfold progRootTest
  set rDiff := base
  set rNum := base + 1
  set rDen := base + 2
  set sub := base + 3
  set D := matSubD B A
  have haSub : OutBlock aReg sub 24 := outBlock_sub haReg (by omega)
  have h1 : DetSpec (progMatSubD bReg aReg rDiff sub)
      (fun e => e aReg = valOfDyadicMat A ∧ e bReg = valOfDyadicMat B)
      (fun _ e' => e' rDiff = valOfDyadicMat D)
      (fun _ => costMatBinOpD m (max B.maxBitLen A.maxBitLen)) :=
    detSpec_weaken (progMatSubD_spec bReg aReg rDiff sub m B A haSub)
      (fun _ h => ⟨h.2, h.1⟩) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
  have h2 : DetSpec (.assign rNum (.const 1))
      (fun e => e rDiff = valOfDyadicMat D)
      (fun _ e' => e' rDiff = valOfDyadicMat D ∧ e' rNum = valOfInt 1) (fun _ => 3) := by
    refine detSpec_weaken (detSpec_assign_const rNum (.const 1) _ (fun _ => valOfInt 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' hD he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hD, by rw [he', envSet_self]⟩
  have h16sz : (16777216 : ℤ).natAbs.size = 25 := by decide
  have h3 : DetSpec (.assign rDen (.const 16777216))
      (fun e => e rDiff = valOfDyadicMat D ∧ e rNum = valOfInt 1)
      (fun _ e' => e' rDiff = valOfDyadicMat D ∧ e' rNum = valOfInt 1 ∧ e' rDen = valOfInt 16777216)
      (fun _ => 27) := by
    refine detSpec_weaken (detSpec_assign_const rDen (.const 16777216) _ (fun _ => valOfInt 16777216) 27
      (fun _ _ => rfl) (fun _ _ => by simp only [evalExpr]; decide))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨hD, hN⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hD,
      by rw [he', envSet_ne _ (by omega)]; exact hN, by rw [he', envSet_self]⟩
  have h4 := progOpNormSqTest_spec rDiff rNum rDen dst sub m D 1 16777216
    (by decide) (by decide) (Or.inl (by omega)) (Or.inl (by omega))
  have hAll := detSpec_seq_frame h1 (detSpec_seq_frame h2 (detSpec_seq_frame h3 h4))
  refine detSpec_weaken hAll (fun _ h => h) ?_ ?_
  · intro _ e' _ hp _
    refine hp.iff ?_
    rw [matSubD_toMat B A, ← rootAcc_iff_norm_sq]
  · intro _ _
    unfold costRootTest
    have hDbl : D.maxBitLen ≤ 2 * max A.maxBitLen B.maxBitLen := by
      have := matSubD_maxBitLen_le B A; dsimp only [D]; omega
    have h1le : (1 : ℤ).natAbs.size ≤ 1 := by decide
    have h16le : (16777216 : ℤ).natAbs.size ≤ 25 := by decide
    have hOp := costOpNormSqTest_mono (m := m) hDbl h1le h16le
    rw [max_comm B.maxBitLen A.maxBitLen]
    omega

theorem progRootTest_norm_spec (aReg bReg dst base m : ℕ)
    (A B : DyadicMat m) (haReg : OutBlock aReg base 40) :
    DetSpec (progRootTest aReg bReg dst base)
      (fun env => env aReg = valOfDyadicMat A ∧ env bReg = valOfDyadicMat B)
      (fun _ env' => IsBoolFlag (env' dst) (‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 12))
      (fun _ => costRootTest m (max A.maxBitLen B.maxBitLen)) :=
  detSpec_weaken (progRootTest_spec aReg bReg dst base m A B haReg)
    (fun _ h => h) (fun _ _ _ hp _ => hp.iff (rootAcc_iff_norm_le _)) (fun _ _ => le_rfl)

/-! ### Section 8: `progChildEnvTest` — exact child-envelope decision procedure -/

/-- Compute the triple `[aSqDenExp (uu l) j, lamSqDenExp (uu l) j, j]` for `j = kk l + 1 - h`.
Uses 18 scratch registers `[base, base + 18)`. -/
def progChildEnvExps (lReg hReg dst base : ℕ) : DetProg :=
  let rL := base
  let rH := base + 1
  let rLL := base + 2
  let rKk := base + 3
  let rBexp := base + 4
  let rQ := base + 5
  let rJ := base + 6
  let rR := base + 7
  let rU := base + 8
  let rF := base + 9
  let rAExp := base + 10
  let rLamExp := base + 11
  let rTmp := base + 12
  let rTmp2 := base + 13
  let rPow := base + 14
  let sub := base + 15
  .assign rL (.var lReg) ;;
  .assign rH (.var hReg) ;;
  .assign rLL (.div (.mul (.const 49) (.var rL)) (.const 100)) ;;
  .assign rTmp (.add (.const 1) (.div (.var rLL) (.const 36))) ;;
  progLog2 rTmp rKk sub ;;
  .assign rTmp (.add (.var rL) (.const 1)) ;;
  .assign rTmp2 (.mul (.var rTmp) (.var rTmp)) ;;
  .assign rTmp2 (.mul (.var rTmp2) (.var rTmp2)) ;;
  .assign rTmp (.mul (.var rTmp2) (.var rTmp)) ;;
  progClog2 rTmp rBexp sub ;;
  .assign rQ (.sub (.shiftL (.const 1) (.var rKk)) (.const 1)) ;;
  .assign rJ (.sub (.add (.var rKk) (.const 1)) (.var rH)) ;;
  .assign rAExp (.const 20) ;;
  .assign rLamExp (.const 20) ;;
  .assign rPow (.const 1) ;;
  progFor rR rJ (
    .ite (eLt (.var rR) (.var rKk))
      (.assign rTmp (.div (.mul (.var rLL) (.sub (.var rPow) (.const 1))) (.var rQ)) ;;
       .assign rPow (.add (.var rPow) (.var rPow)) ;;
       .assign rTmp2 (.div (.mul (.var rLL) (.sub (.var rPow) (.const 1))) (.var rQ)) ;;
       .assign rU (.sub (.var rTmp2) (.var rTmp)))
      (.assign rU (.sub (.sub (.var rL) (.var rLL)) (.var rBexp)) ;;
       .assign rPow (.add (.var rPow) (.var rPow))) ;;
    .assign rF (.add (.const 8) (.div (.add (.mul (.const 9) (.var rU)) (.const 13)) (.const 14))) ;;
    .assign rLamExp (.add (.var rLamExp) (.sub (.sub (.add (.var rF) (.var rF)) (.var rU)) (.const 4))) ;;
    .assign rAExp (.add (.var rAExp) (.sub (.sub (.add (.var rF) (.var rF)) (.var rU)) (.const 12)))
  ) ;;
  .assign dst (eTriple (.var rAExp) (.var rLamExp) (.var rJ))

lemma progChildEnvExps_mods (lReg hReg dst base : ℕ) :
    ∀ r ∈ (progChildEnvExps lReg hReg dst base).mods, r = dst ∨ InBlock r base 18 := by
  intro r hr
  simp only [progChildEnvExps, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | h1 | rfl | rfl | rfl | rfl | h2 | rfl | rfl |
      rfl | rfl | rfl | (rfl | ((rfl | rfl | rfl | rfl) | (rfl | rfl)) | rfl | rfl | rfl) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progLog2_mods _ _ _ r h1 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progClog2_mods _ _ _ r h2 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Polylogarithmic bit-cost upper bound for `progChildEnvExps`. -/
def costChildEnvExps (l : ℕ) : ℕ :=
  1600 * (l.size + 10) ^ 3

private lemma kk_le_size (l : ℕ) : Depth.kk l ≤ l.size := by
  have h1 := Depth.two_pow_kk_le l
  have h2 : l + 1 < 2 ^ (l + 1).size := nat_lt_two_pow_size (l + 1)
  have h3 : Depth.kk l < (l + 1).size :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h2)
  have h4 := nat_size_succ_le l
  omega

private lemma progChildEnvExps_bodyR_spec (base l h r : ℕ)
    (hl : 4095 ≤ l) (hr : r < Depth.kk l + 1 - h) :
    let rL := base
    let rH := base + 1
    let rLL := base + 2
    let rKk := base + 3
    let rBexp := base + 4
    let rQ := base + 5
    let rJ := base + 6
    let rR := base + 7
    let rU := base + 8
    let rF := base + 9
    let rAExp := base + 10
    let rLamExp := base + 11
    let rTmp := base + 12
    let rTmp2 := base + 13
    let rPow := base + 14
    let s := l.size + 10
    let k := Depth.kk l
    let L := Depth.LL l
    let be := Depth.bexp l
    let Q := 2 ^ k - 1
    let j := k + 1 - h
    let Ctx : (ℕ → Val) → Prop := fun e =>
      e rL = valOfNat l ∧ e rH = valOfNat h ∧ e rLL = valOfNat L ∧
      e rKk = valOfNat k ∧ e rBexp = valOfNat be ∧ e rQ = valOfNat Q ∧ e rJ = valOfNat j
    let LoopInv : ℕ → (ℕ → Val) → Prop := fun t e =>
      t ≤ j ∧ Ctx e ∧
      e rAExp = valOfNat (aSqDenExp (Depth.uu l) t) ∧
      e rLamExp = valOfNat (lamSqDenExp (Depth.uu l) t) ∧
      e rPow = valOfNat (2 ^ t)
    DetSpec
      (.ite (eLt (.var rR) (.var rKk))
        (.assign rTmp (.div (.mul (.var rLL) (.sub (.var rPow) (.const 1))) (.var rQ)) ;;
         .assign rPow (.add (.var rPow) (.var rPow)) ;;
         .assign rTmp2 (.div (.mul (.var rLL) (.sub (.var rPow) (.const 1))) (.var rQ)) ;;
         .assign rU (.sub (.var rTmp2) (.var rTmp)))
        (.assign rU (.sub (.sub (.var rL) (.var rLL)) (.var rBexp)) ;;
         .assign rPow (.add (.var rPow) (.var rPow))) ;;
       .assign rF (.add (.const 8) (.div (.add (.mul (.const 9) (.var rU)) (.const 13)) (.const 14))) ;;
       .assign rLamExp (.add (.var rLamExp) (.sub (.sub (.add (.var rF) (.var rF)) (.var rU)) (.const 4))) ;;
       .assign rAExp (.add (.var rAExp) (.sub (.sub (.add (.var rF) (.var rF)) (.var rU)) (.const 12))))
      (fun e => LoopInv r e ∧ e rR = valOfNat r ∧ e rJ = valOfNat j)
      (fun _ e' => LoopInv (r + 1) e')
      (fun _ => 180 * s ^ 2) := by
  intro rL rH rLL rKk rBexp rQ rJ rR rU rF rAExp rLamExp rTmp rTmp2 rPow s k L be Q j Ctx LoopInv
  have hL_le : L ≤ l := by have := Depth.LL_le l; omega
  have hbe_L : be + L ≤ l := Depth.bexp_lt hl
  have hbe_le : be ≤ l := by omega
  have hk_ge5 : 5 ≤ k := Depth.five_le_kk hl
  have h2k_le : 2 ^ k ≤ l + 1 := Depth.two_pow_kk_le l
  have h2k_ge : 32 ≤ 2 ^ k := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge5
  have hQ_le : Q ≤ l := by dsimp only [Q]; omega
  have hk_sz : k ≤ l.size := kk_le_size l
  have hj_le : j ≤ k + 1 := Nat.sub_le _ _
  have hl1_sz : (l + 1).size ≤ l.size + 1 := nat_size_succ_le l
  have hL_sz : L.size ≤ l.size := nat_size_mono hL_le
  have hbe_sz : be.size ≤ l.size := nat_size_mono hbe_le
  have hQ_sz : Q.size ≤ l.size := nat_size_mono hQ_le
  have hk_s : k.size ≤ l.size := le_trans (nat_size_le_self k) hk_sz
  have hsz1 : (1 : ℕ).size = 1 := by decide
  have hsz4 : (4 : ℕ).size = 3 := by decide
  have hsz8 : (8 : ℕ).size = 4 := by decide
  have hsz9 : (9 : ℕ).size = 4 := by decide
  have hsz12 : (12 : ℕ).size = 4 := by decide
  have hsz13 : (13 : ℕ).size = 4 := by decide
  have hsz14 : (14 : ℕ).size = 4 := by decide
  have hrk : r ≤ k := by dsimp only [j, k] at hr ⊢; omega
  have h2r_ge : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h2r_le : 2 ^ r ≤ l + 1 := le_trans (Nat.pow_le_pow_right (by decide) hrk) h2k_le
  have h2r1_le : 2 ^ (r + 1) ≤ 2 * (l + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 h2r_le
  have h2r_sz : (2 ^ r).size ≤ l.size + 1 := le_trans (nat_size_mono h2r_le) hl1_sz
  have h2r1_sz : (2 ^ (r + 1)).size ≤ l.size + 2 := by
    have h1 := nat_size_mono h2r1_le
    have h2 := nat_size_two_mul_le (l + 1)
    omega
  have hLam_le : lamSqDenExp (Depth.uu l) r ≤ 20 * l + 40 := lamSqDenExp_le hl (by omega)
  have hA_le : aSqDenExp (Depth.uu l) r ≤ 20 * l + 40 :=
    le_trans (aSqDenExp_le_lamSqDenExp _ _) hLam_le
  have h20l_sz : (20 * l + 40).size ≤ l.size + 6 := by
    have h1 : 20 * l + 40 ≤ 32 * l := by omega
    have h2 := nat_size_mono h1
    have h3 := nat_size_mul_le 32 l
    have h32 : (32 : ℕ).size = 6 := by decide
    omega
  have hLam_sz : (lamSqDenExp (Depth.uu l) r).size ≤ l.size + 6 :=
    le_trans (nat_size_mono hLam_le) h20l_sz
  have hA_sz : (aSqDenExp (Depth.uu l) r).size ≤ l.size + 6 :=
    le_trans (nat_size_mono hA_le) h20l_sz
  have hr_sz : r.size ≤ l.size := le_trans (nat_size_le_self r) (le_trans hrk hk_sz)
  have hu_le : Depth.uu l r ≤ l := by
    unfold Depth.uu
    split_ifs with hlt
    · have hpre := Depth.pre_mono l (show r + 1 ≤ k by omega)
      rw [Depth.pre_kk hl] at hpre
      omega
    · omega
  have hu_sz : (Depth.uu l r).size ≤ l.size := nat_size_mono hu_le
  have hf_le : Depth.ff (Depth.uu l r) ≤ l := by
    have hff := Depth.ff_lt (Depth.uu l r); omega
  have hf_sz : (Depth.ff (Depth.uu l r)).size ≤ l.size := nat_size_mono hf_le
  have h2f_ge := two_mul_ff_ge (Depth.uu l r)
  have hCond : ∀ e, (LoopInv r e ∧ e rR = valOfNat r ∧ e rJ = valOfNat j) →
      (evalExpr e (eLt (.var rR) (.var rKk))).1 = (if r < k then .int 1 else .int 0) ∧
      (evalExpr e (eLt (.var rR) (.var rKk))).2 ≤ 6 * s := by
    intro e ⟨⟨_, hC, _, _, _⟩, hR, _⟩
    have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
    obtain ⟨hadd, cadd⟩ := evalExpr_add_nat e (.var rR) (.const 1) r 1 hR h1c
    obtain ⟨hle, cle⟩ := evalExpr_le_nat e _ (.var rKk) (r + 1) k hadd hC.2.2.2.1
    have hiff : r + 1 ≤ k ↔ r < k := by omega
    refine ⟨?_, ?_⟩
    · dsimp only [eLt]; rw [hle]; by_cases hlt : r < k <;> simp [hlt, hiff]
    · have hr1s : (r + 1).size ≤ l.size + 1 := le_trans (nat_size_succ_le r) (by omega)
      dsimp only [eLt]; rw [cle, cadd]
      simp only [evalExpr, hR, hC.2.2.2.1, bitLen_valOfNat, Int.natAbs_one, hsz1]
      dsimp only [s]; omega
  -- Branch T: r < k
  have hBT : DetSpec
      (.assign rTmp (.div (.mul (.var rLL) (.sub (.var rPow) (.const 1))) (.var rQ)) ;;
       .assign rPow (.add (.var rPow) (.var rPow)) ;;
       .assign rTmp2 (.div (.mul (.var rLL) (.sub (.var rPow) (.const 1))) (.var rQ)) ;;
       .assign rU (.sub (.var rTmp2) (.var rTmp)))
      (fun e => (LoopInv r e ∧ e rR = valOfNat r ∧ e rJ = valOfNat j) ∧
        (evalExpr e (eLt (.var rR) (.var rKk))).1.toBool = true)
      (fun _ e' => Ctx e' ∧ e' rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
        e' rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧
        e' rPow = valOfNat (2 ^ (r + 1)) ∧ e' rU = valOfNat (Depth.uu l r))
      (fun _ => 40 * s ^ 2) := by
    intro env ⟨hPre, ht⟩
    obtain ⟨hge, _⟩ := hCond env hPre
    rw [hge] at ht
    have hlt : r < k := by by_contra hnl; rw [if_neg hnl] at ht; simp at ht
    have hprod1_sz : (L * (2 ^ r - 1)).size ≤ 2 * l.size + 2 := by
      have := nat_size_mul_le L (2 ^ r - 1)
      have hsub : (2 ^ r - 1).size ≤ (2 ^ r).size := nat_size_mono (Nat.sub_le _ _)
      omega
    have hprod2_sz : (L * (2 ^ (r + 1) - 1)).size ≤ 2 * l.size + 3 := by
      have := nat_size_mul_le L (2 ^ (r + 1) - 1)
      have hsub : (2 ^ (r + 1) - 1).size ≤ (2 ^ (r + 1)).size := nat_size_mono (Nat.sub_le _ _)
      omega
    have hpre1_le : Depth.pre l r ≤ L := by
      have := Depth.pre_mono l hrk; rwa [Depth.pre_kk hl] at this
    have hpre2_le : Depth.pre l (r + 1) ≤ L := by
      have := Depth.pre_mono l (show r + 1 ≤ k by omega); rwa [Depth.pre_kk hl] at this
    have hpre1_sz : (Depth.pre l r).size ≤ l.size := le_trans (nat_size_mono hpre1_le) hL_sz
    have hpre2_sz : (Depth.pre l (r + 1)).size ≤ l.size := le_trans (nat_size_mono hpre2_le) hL_sz
    have hs10 : 10 ≤ s := by dsimp only [s]; omega
    have hB1 : DetSpec (.assign rTmp (.div (.mul (.var rLL) (.sub (.var rPow) (.const 1))) (.var rQ)))
        (fun e => Ctx e ∧ e rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
          e rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧ e rPow = valOfNat (2 ^ r))
        (fun _ e' => Ctx e' ∧ e' rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
          e' rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧ e' rPow = valOfNat (2 ^ r) ∧
          e' rTmp = valOfNat (Depth.pre l r))
        (fun _ => 12 * s ^ 2) := by
      refine detSpec_weaken (detSpec_assign_const rTmp _ _ (fun _ => valOfNat (Depth.pre l r))
        (12 * s ^ 2)
        (fun e ⟨hC, _, _, hP⟩ => by
          have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
          obtain ⟨h1, _⟩ := evalExpr_sub_nat e (.var rPow) (.const 1) (2 ^ r) 1 h2r_ge hP h1c
          obtain ⟨h2, _⟩ := evalExpr_mul_nat e (.var rLL) _ L (2 ^ r - 1) hC.2.2.1 h1
          exact (evalExpr_div_nat e _ (.var rQ) _ Q h2 hC.2.2.2.2.2.1).1)
        (fun e ⟨hC, _, _, hP⟩ => by
          have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
          obtain ⟨h1, c1⟩ := evalExpr_sub_nat e (.var rPow) (.const 1) (2 ^ r) 1 h2r_ge hP h1c
          obtain ⟨h2, c2⟩ := evalExpr_mul_nat e (.var rLL) _ L (2 ^ r - 1) hC.2.2.1 h1
          obtain ⟨_, c3⟩ := evalExpr_div_nat e _ (.var rQ) _ Q h2 hC.2.2.2.2.2.1
          have hsub_sz : (2 ^ r - 1).size ≤ (2 ^ r).size := nat_size_mono (Nat.sub_le _ _)
          rw [c3, c2, c1]
          simp only [evalExpr, hC.2.2.1, hP, hC.2.2.2.2.2.1, bitLen_valOfNat, Int.natAbs_one, hsz1]
          have hLs : L.size + 2 ≤ s := by dsimp only [s]; omega
          have hsubs : (2 ^ r - 1).size + 2 ≤ s := by dsimp only [s]; omega
          have h2rs : (2 ^ r).size + 2 ≤ s := by dsimp only [s]; omega
          have hQs : Q.size + 2 ≤ s := by dsimp only [s]; omega
          have hps : (L * (2 ^ r - 1)).size + 2 ≤ 2 * s := by dsimp only [s]; omega
          have hm1 : (L.size + 2) * ((2 ^ r - 1).size + 2) ≤ s * s := Nat.mul_le_mul hLs hsubs
          have hm2 : ((L * (2 ^ r - 1)).size + 2) * (Q.size + 2) ≤ (2 * s) * s := Nat.mul_le_mul hps hQs
          nlinarith only [hs10, hLs, hsubs, h2rs, hQs, hps, hm1, hm2]))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hA, hLa, hP⟩ he' _
      exact ⟨⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
        by rw [he', envSet_ne _ (by omega)]; exact h2,
        by rw [he', envSet_ne _ (by omega)]; exact h3,
        by rw [he', envSet_ne _ (by omega)]; exact h4,
        by rw [he', envSet_ne _ (by omega)]; exact h5,
        by rw [he', envSet_ne _ (by omega)]; exact h6,
        by rw [he', envSet_ne _ (by omega)]; exact h7⟩,
        by rw [he', envSet_ne _ (by omega)]; exact hA,
        by rw [he', envSet_ne _ (by omega)]; exact hLa,
        by rw [he', envSet_ne _ (by omega)]; exact hP, by rw [he', envSet_self]⟩
    have hB2 : DetSpec (.assign rPow (.add (.var rPow) (.var rPow)))
        (fun e => Ctx e ∧ e rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
          e rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧ e rPow = valOfNat (2 ^ r) ∧
          e rTmp = valOfNat (Depth.pre l r))
        (fun _ e' => Ctx e' ∧ e' rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
          e' rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧ e' rPow = valOfNat (2 ^ (r + 1)) ∧
          e' rTmp = valOfNat (Depth.pre l r))
        (fun _ => 4 * s) := by
      refine detSpec_weaken (detSpec_assign_const rPow _ _ (fun _ => valOfNat (2 ^ (r + 1))) (4 * s)
        (fun e ⟨_, _, _, hP, _⟩ => by
          have h1 := (evalExpr_add_nat e (.var rPow) (.var rPow) (2 ^ r) (2 ^ r) hP hP).1
          rwa [← two_mul, ← pow_succ'] at h1)
        (fun e ⟨_, _, _, hP, _⟩ => by
          have hc := (evalExpr_add_nat e (.var rPow) (.var rPow) (2 ^ r) (2 ^ r) hP hP).2
          rw [hc]; simp only [evalExpr, hP, bitLen_valOfNat]; dsimp only [s]; omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hA, hLa, _, hT⟩ he' _
      exact ⟨⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
        by rw [he', envSet_ne _ (by omega)]; exact h2,
        by rw [he', envSet_ne _ (by omega)]; exact h3,
        by rw [he', envSet_ne _ (by omega)]; exact h4,
        by rw [he', envSet_ne _ (by omega)]; exact h5,
        by rw [he', envSet_ne _ (by omega)]; exact h6,
        by rw [he', envSet_ne _ (by omega)]; exact h7⟩,
        by rw [he', envSet_ne _ (by omega)]; exact hA,
        by rw [he', envSet_ne _ (by omega)]; exact hLa,
        by rw [he', envSet_self], by rw [he', envSet_ne _ (by omega)]; exact hT⟩
    have hB3 : DetSpec (.assign rTmp2 (.div (.mul (.var rLL) (.sub (.var rPow) (.const 1))) (.var rQ)))
        (fun e => Ctx e ∧ e rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
          e rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧ e rPow = valOfNat (2 ^ (r + 1)) ∧
          e rTmp = valOfNat (Depth.pre l r))
        (fun _ e' => Ctx e' ∧ e' rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
          e' rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧ e' rPow = valOfNat (2 ^ (r + 1)) ∧
          e' rTmp = valOfNat (Depth.pre l r) ∧ e' rTmp2 = valOfNat (Depth.pre l (r + 1)))
        (fun _ => 12 * s ^ 2) := by
      have h2r1_ge : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
      refine detSpec_weaken (detSpec_assign_const rTmp2 _ _ (fun _ => valOfNat (Depth.pre l (r + 1)))
        (12 * s ^ 2)
        (fun e ⟨hC, _, _, hP, _⟩ => by
          have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
          obtain ⟨h1, _⟩ := evalExpr_sub_nat e (.var rPow) (.const 1) (2 ^ (r + 1)) 1 h2r1_ge hP h1c
          obtain ⟨h2, _⟩ := evalExpr_mul_nat e (.var rLL) _ L (2 ^ (r + 1) - 1) hC.2.2.1 h1
          exact (evalExpr_div_nat e _ (.var rQ) _ Q h2 hC.2.2.2.2.2.1).1)
        (fun e ⟨hC, _, _, hP, _⟩ => by
          have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
          obtain ⟨h1, c1⟩ := evalExpr_sub_nat e (.var rPow) (.const 1) (2 ^ (r + 1)) 1 h2r1_ge hP h1c
          obtain ⟨h2, c2⟩ := evalExpr_mul_nat e (.var rLL) _ L (2 ^ (r + 1) - 1) hC.2.2.1 h1
          obtain ⟨_, c3⟩ := evalExpr_div_nat e _ (.var rQ) _ Q h2 hC.2.2.2.2.2.1
          have hsub_sz : (2 ^ (r + 1) - 1).size ≤ (2 ^ (r + 1)).size := nat_size_mono (Nat.sub_le _ _)
          rw [c3, c2, c1]
          simp only [evalExpr, hC.2.2.1, hP, hC.2.2.2.2.2.1, bitLen_valOfNat, Int.natAbs_one, hsz1]
          have hLs : L.size + 2 ≤ s := by dsimp only [s]; omega
          have hsubs : (2 ^ (r + 1) - 1).size + 2 ≤ s := by dsimp only [s]; omega
          have h2rs : (2 ^ (r + 1)).size + 2 ≤ s := by dsimp only [s]; omega
          have hQs : Q.size + 2 ≤ s := by dsimp only [s]; omega
          have hps : (L * (2 ^ (r + 1) - 1)).size + 2 ≤ 2 * s := by dsimp only [s]; omega
          have hm1 : (L.size + 2) * ((2 ^ (r + 1) - 1).size + 2) ≤ s * s := Nat.mul_le_mul hLs hsubs
          have hm2 : ((L * (2 ^ (r + 1) - 1)).size + 2) * (Q.size + 2) ≤ (2 * s) * s := Nat.mul_le_mul hps hQs
          nlinarith only [hs10, hLs, hsubs, h2rs, hQs, hps, hm1, hm2]))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hA, hLa, hP, hT⟩ he' _
      exact ⟨⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
        by rw [he', envSet_ne _ (by omega)]; exact h2,
        by rw [he', envSet_ne _ (by omega)]; exact h3,
        by rw [he', envSet_ne _ (by omega)]; exact h4,
        by rw [he', envSet_ne _ (by omega)]; exact h5,
        by rw [he', envSet_ne _ (by omega)]; exact h6,
        by rw [he', envSet_ne _ (by omega)]; exact h7⟩,
        by rw [he', envSet_ne _ (by omega)]; exact hA,
        by rw [he', envSet_ne _ (by omega)]; exact hLa,
        by rw [he', envSet_ne _ (by omega)]; exact hP,
        by rw [he', envSet_ne _ (by omega)]; exact hT, by rw [he', envSet_self]⟩
    have hB4 : DetSpec (.assign rU (.sub (.var rTmp2) (.var rTmp)))
        (fun e => Ctx e ∧ e rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
          e rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧ e rPow = valOfNat (2 ^ (r + 1)) ∧
          e rTmp = valOfNat (Depth.pre l r) ∧ e rTmp2 = valOfNat (Depth.pre l (r + 1)))
        (fun _ e' => Ctx e' ∧ e' rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
          e' rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧ e' rPow = valOfNat (2 ^ (r + 1)) ∧
          e' rU = valOfNat (Depth.uu l r))
        (fun _ => 4 * s) := by
      have hpm : Depth.pre l r ≤ Depth.pre l (r + 1) := Depth.pre_mono l (Nat.le_succ r)
      refine detSpec_weaken (detSpec_assign_const rU _ _ (fun _ => valOfNat (Depth.uu l r)) (4 * s)
        (fun e ⟨_, _, _, _, hT1, hT2⟩ => by
          have h1 := (evalExpr_sub_nat e (.var rTmp2) (.var rTmp) _ _ hpm hT2 hT1).1
          simpa [Depth.uu, k, hlt] using h1)
        (fun e ⟨_, _, _, _, hT1, hT2⟩ => by
          have hc := (evalExpr_sub_nat e (.var rTmp2) (.var rTmp) _ _ hpm hT2 hT1).2
          rw [hc]; simp only [evalExpr, hT1, hT2, bitLen_valOfNat]; dsimp only [s]; omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hA, hLa, hP, _, _⟩ he' _
      exact ⟨⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
        by rw [he', envSet_ne _ (by omega)]; exact h2,
        by rw [he', envSet_ne _ (by omega)]; exact h3,
        by rw [he', envSet_ne _ (by omega)]; exact h4,
        by rw [he', envSet_ne _ (by omega)]; exact h5,
        by rw [he', envSet_ne _ (by omega)]; exact h6,
        by rw [he', envSet_ne _ (by omega)]; exact h7⟩,
        by rw [he', envSet_ne _ (by omega)]; exact hA,
        by rw [he', envSet_ne _ (by omega)]; exact hLa,
        by rw [he', envSet_ne _ (by omega)]; exact hP, by rw [he', envSet_self]⟩
    have hBSeq := detSpec_seq_frame hB1 (detSpec_seq_frame hB2 (detSpec_seq_frame hB3 hB4))
    obtain ⟨n, hd, hp, hfr, hcost⟩ := hBSeq env ⟨hPre.1.2.1, hPre.1.2.2⟩
    refine ⟨n, hd, hp, hfr, le_trans hcost ?_⟩
    nlinarith only [hs10]
  -- Branch F: ¬ (r < k)
  have hBF : DetSpec
      (.assign rU (.sub (.sub (.var rL) (.var rLL)) (.var rBexp)) ;;
       .assign rPow (.add (.var rPow) (.var rPow)))
      (fun e => (LoopInv r e ∧ e rR = valOfNat r ∧ e rJ = valOfNat j) ∧
        (evalExpr e (eLt (.var rR) (.var rKk))).1.toBool = false)
      (fun _ e' => Ctx e' ∧ e' rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
        e' rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧
        e' rPow = valOfNat (2 ^ (r + 1)) ∧ e' rU = valOfNat (Depth.uu l r))
      (fun _ => 14 * s) := by
    intro env ⟨hPre, hf⟩
    obtain ⟨hge, _⟩ := hCond env hPre
    rw [hge] at hf
    have hnlt : ¬ (r < k) := by intro hlt; rw [if_pos hlt] at hf; simp at hf
    have hF1 : DetSpec (.assign rU (.sub (.sub (.var rL) (.var rLL)) (.var rBexp)))
        (fun e => Ctx e ∧ e rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
          e rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧ e rPow = valOfNat (2 ^ r))
        (fun _ e' => Ctx e' ∧ e' rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
          e' rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧ e' rPow = valOfNat (2 ^ r) ∧
          e' rU = valOfNat (Depth.uu l r))
        (fun _ => 8 * s) := by
      refine detSpec_weaken (detSpec_assign_const rU _ _ (fun _ => valOfNat (Depth.uu l r)) (8 * s)
        (fun e ⟨hC, _, _, _⟩ => by
          obtain ⟨h1, _⟩ := evalExpr_sub_nat e (.var rL) (.var rLL) l L hL_le hC.1 hC.2.2.1
          have h2 := (evalExpr_sub_nat e _ (.var rBexp) (l - L) be (by omega) h1 hC.2.2.2.2.1).1
          simpa [Depth.uu, k, L, be, hnlt] using h2)
        (fun e ⟨hC, _, _, _⟩ => by
          obtain ⟨h1, c1⟩ := evalExpr_sub_nat e (.var rL) (.var rLL) l L hL_le hC.1 hC.2.2.1
          obtain ⟨_, c2⟩ := evalExpr_sub_nat e _ (.var rBexp) (l - L) be (by omega) h1 hC.2.2.2.2.1
          have hsub_sz : (l - L).size ≤ l.size := nat_size_mono (Nat.sub_le _ _)
          rw [c2, c1]; simp only [evalExpr, hC.1, hC.2.2.1, hC.2.2.2.2.1, bitLen_valOfNat]
          dsimp only [s]; omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hA, hLa, hP⟩ he' _
      exact ⟨⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
        by rw [he', envSet_ne _ (by omega)]; exact h2,
        by rw [he', envSet_ne _ (by omega)]; exact h3,
        by rw [he', envSet_ne _ (by omega)]; exact h4,
        by rw [he', envSet_ne _ (by omega)]; exact h5,
        by rw [he', envSet_ne _ (by omega)]; exact h6,
        by rw [he', envSet_ne _ (by omega)]; exact h7⟩,
        by rw [he', envSet_ne _ (by omega)]; exact hA,
        by rw [he', envSet_ne _ (by omega)]; exact hLa,
        by rw [he', envSet_ne _ (by omega)]; exact hP, by rw [he', envSet_self]⟩
    have hF2 : DetSpec (.assign rPow (.add (.var rPow) (.var rPow)))
        (fun e => Ctx e ∧ e rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
          e rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧ e rPow = valOfNat (2 ^ r) ∧
          e rU = valOfNat (Depth.uu l r))
        (fun _ e' => Ctx e' ∧ e' rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
          e' rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧ e' rPow = valOfNat (2 ^ (r + 1)) ∧
          e' rU = valOfNat (Depth.uu l r))
        (fun _ => 4 * s) := by
      refine detSpec_weaken (detSpec_assign_const rPow _ _ (fun _ => valOfNat (2 ^ (r + 1))) (4 * s)
        (fun e ⟨_, _, _, hP, _⟩ => by
          have h1 := (evalExpr_add_nat e (.var rPow) (.var rPow) (2 ^ r) (2 ^ r) hP hP).1
          rwa [← two_mul, ← pow_succ'] at h1)
        (fun e ⟨_, _, _, hP, _⟩ => by
          have hc := (evalExpr_add_nat e (.var rPow) (.var rPow) (2 ^ r) (2 ^ r) hP hP).2
          rw [hc]; simp only [evalExpr, hP, bitLen_valOfNat]; dsimp only [s]; omega))
        (fun _ h => h) ?_ (fun _ _ => le_rfl)
      intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hA, hLa, _, hU⟩ he' _
      exact ⟨⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
        by rw [he', envSet_ne _ (by omega)]; exact h2,
        by rw [he', envSet_ne _ (by omega)]; exact h3,
        by rw [he', envSet_ne _ (by omega)]; exact h4,
        by rw [he', envSet_ne _ (by omega)]; exact h5,
        by rw [he', envSet_ne _ (by omega)]; exact h6,
        by rw [he', envSet_ne _ (by omega)]; exact h7⟩,
        by rw [he', envSet_ne _ (by omega)]; exact hA,
        by rw [he', envSet_ne _ (by omega)]; exact hLa,
        by rw [he', envSet_self], by rw [he', envSet_ne _ (by omega)]; exact hU⟩
    have hFSeq := detSpec_seq_frame hF1 hF2
    obtain ⟨n, hd, hp, hfr, hcost⟩ := hFSeq env ⟨hPre.1.2.1, hPre.1.2.2⟩
    refine ⟨n, hd, hp, hfr, le_trans hcost (by dsimp only [s]; omega)⟩
  have hIte := detSpec_ite_const (fun e h => (hCond e h).2) hBT hBF
  have hStepF : DetSpec
      (.assign rF (.add (.const 8) (.div (.add (.mul (.const 9) (.var rU)) (.const 13)) (.const 14))))
      (fun e => Ctx e ∧ e rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
        e rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧
        e rPow = valOfNat (2 ^ (r + 1)) ∧ e rU = valOfNat (Depth.uu l r))
      (fun _ e' => Ctx e' ∧ e' rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
        e' rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧
        e' rPow = valOfNat (2 ^ (r + 1)) ∧ e' rU = valOfNat (Depth.uu l r) ∧
        e' rF = valOfNat (Depth.ff (Depth.uu l r)))
      (fun _ => 25 * s) := by
    refine detSpec_weaken (detSpec_assign_const rF _ _
      (fun _ => valOfNat (Depth.ff (Depth.uu l r))) (25 * s)
      (fun e ⟨_, _, _, _, hU⟩ => by
        have h9 : (evalExpr e (.const 9)).1 = valOfNat 9 := rfl
        have h13 : (evalExpr e (.const 13)).1 = valOfNat 13 := rfl
        have h14 : (evalExpr e (.const 14)).1 = valOfNat 14 := rfl
        have h8 : (evalExpr e (.const 8)).1 = valOfNat 8 := rfl
        obtain ⟨h1, _⟩ := evalExpr_mul_nat e (.const 9) (.var rU) 9 _ h9 hU
        obtain ⟨h2, _⟩ := evalExpr_add_nat e _ (.const 13) _ 13 h1 h13
        obtain ⟨h3, _⟩ := evalExpr_div_nat e _ (.const 14) _ 14 h2 h14
        exact (evalExpr_add_nat e (.const 8) _ 8 _ h8 h3).1)
      (fun e ⟨_, _, _, _, hU⟩ => by
        have h9 : (evalExpr e (.const 9)).1 = valOfNat 9 := rfl
        have h13 : (evalExpr e (.const 13)).1 = valOfNat 13 := rfl
        have h14 : (evalExpr e (.const 14)).1 = valOfNat 14 := rfl
        have h8 : (evalExpr e (.const 8)).1 = valOfNat 8 := rfl
        obtain ⟨h1, c1⟩ := evalExpr_mul_nat e (.const 9) (.var rU) 9 _ h9 hU
        obtain ⟨h2, c2⟩ := evalExpr_add_nat e _ (.const 13) _ 13 h1 h13
        obtain ⟨h3, c3⟩ := evalExpr_div_nat e _ (.const 14) _ 14 h2 h14
        obtain ⟨_, c4⟩ := evalExpr_add_nat e (.const 8) _ 8 _ h8 h3
        have hm_sz : (9 * Depth.uu l r).size ≤ l.size + 4 := by
          have := nat_size_mul_le 9 (Depth.uu l r); omega
        have ha_sz : (9 * Depth.uu l r + 13).size ≤ l.size + 5 := by
          have := nat_size_add_le (9 * Depth.uu l r) 13; omega
        have hd_sz : ((9 * Depth.uu l r + 13) / 14).size ≤ l.size + 5 :=
          le_trans (nat_size_mono (Nat.div_le_self _ _)) ha_sz
        rw [c4, c3, c2, c1]
        simp only [evalExpr, hU, bitLen_valOfNat]
        have h9a : (9 : ℤ).natAbs = 9 := rfl
        have h13a : (13 : ℤ).natAbs = 13 := rfl
        have h14a : (14 : ℤ).natAbs = 14 := rfl
        have h8a : (8 : ℤ).natAbs = 8 := rfl
        rw [h9a, h13a, h14a, h8a, hsz9, hsz13, hsz14, hsz8]
        dsimp only [s]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hA, hLa, hP, hU⟩ he' _
    exact ⟨⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6,
      by rw [he', envSet_ne _ (by omega)]; exact h7⟩,
      by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_ne _ (by omega)]; exact hLa,
      by rw [he', envSet_ne _ (by omega)]; exact hP,
      by rw [he', envSet_ne _ (by omega)]; exact hU, by rw [he', envSet_self]⟩
  have hStepLam : DetSpec
      (.assign rLamExp (.add (.var rLamExp) (.sub (.sub (.add (.var rF) (.var rF)) (.var rU)) (.const 4))))
      (fun e => Ctx e ∧ e rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
        e rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧
        e rPow = valOfNat (2 ^ (r + 1)) ∧ e rU = valOfNat (Depth.uu l r) ∧
        e rF = valOfNat (Depth.ff (Depth.uu l r)))
      (fun _ e' => Ctx e' ∧ e' rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
        e' rLamExp = valOfNat (lamSqDenExp (Depth.uu l) (r + 1)) ∧
        e' rPow = valOfNat (2 ^ (r + 1)) ∧ e' rU = valOfNat (Depth.uu l r) ∧
        e' rF = valOfNat (Depth.ff (Depth.uu l r)))
      (fun _ => 20 * s) := by
    refine detSpec_weaken (detSpec_assign_const rLamExp _ _
      (fun _ => valOfNat (lamSqDenExp (Depth.uu l) (r + 1))) (20 * s)
      (fun e ⟨_, _, hLa, _, hU, hF⟩ => by
        have h4c : (evalExpr e (.const 4)).1 = valOfNat 4 := rfl
        obtain ⟨h1, _⟩ := evalExpr_add_nat e (.var rF) (.var rF) _ _ hF hF
        rw [← two_mul] at h1
        obtain ⟨h2, _⟩ := evalExpr_sub_nat e _ (.var rU) _ _ (by omega) h1 hU
        obtain ⟨h3, _⟩ := evalExpr_sub_nat e _ (.const 4) _ 4 (by omega) h2 h4c
        exact (evalExpr_add_nat e (.var rLamExp) _ _ _ hLa h3).1)
      (fun e ⟨_, _, hLa, _, hU, hF⟩ => by
        have h4c : (evalExpr e (.const 4)).1 = valOfNat 4 := rfl
        obtain ⟨h1, c1⟩ := evalExpr_add_nat e (.var rF) (.var rF) _ _ hF hF
        have h1' : (evalExpr e (.add (.var rF) (.var rF))).1 =
            valOfNat (2 * Depth.ff (Depth.uu l r)) := by rw [two_mul]; exact h1
        obtain ⟨h2, c2⟩ := evalExpr_sub_nat e _ (.var rU) _ _ (by omega) h1' hU
        obtain ⟨h3, c3⟩ := evalExpr_sub_nat e _ (.const 4) _ 4 (by omega) h2 h4c
        obtain ⟨_, c4⟩ := evalExpr_add_nat e (.var rLamExp) _ _ _ hLa h3
        have h2f_sz : (2 * Depth.ff (Depth.uu l r)).size ≤ l.size + 1 :=
          le_trans (nat_size_two_mul_le _) (by omega)
        have h2fu_sz : (2 * Depth.ff (Depth.uu l r) - Depth.uu l r).size ≤ l.size + 1 :=
          le_trans (nat_size_mono (Nat.sub_le _ _)) h2f_sz
        have h2fu4_sz : (2 * Depth.ff (Depth.uu l r) - Depth.uu l r - 4).size ≤ l.size + 1 :=
          le_trans (nat_size_mono (Nat.sub_le _ _)) h2fu_sz
        rw [c4, c3, c2, c1]
        simp only [evalExpr, hLa, hF, hU, bitLen_valOfNat]
        have h4a : (4 : ℤ).natAbs = 4 := rfl
        rw [h4a, hsz4]
        dsimp only [s]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hA, _, hP, hU, hF⟩ he' _
    exact ⟨⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6,
      by rw [he', envSet_ne _ (by omega)]; exact h7⟩,
      by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_self],
      by rw [he', envSet_ne _ (by omega)]; exact hP,
      by rw [he', envSet_ne _ (by omega)]; exact hU,
      by rw [he', envSet_ne _ (by omega)]; exact hF⟩
  have hStepA : DetSpec
      (.assign rAExp (.add (.var rAExp) (.sub (.sub (.add (.var rF) (.var rF)) (.var rU)) (.const 12))))
      (fun e => Ctx e ∧ e rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
        e rLamExp = valOfNat (lamSqDenExp (Depth.uu l) (r + 1)) ∧
        e rPow = valOfNat (2 ^ (r + 1)) ∧ e rU = valOfNat (Depth.uu l r) ∧
        e rF = valOfNat (Depth.ff (Depth.uu l r)))
      (fun _ e' => LoopInv (r + 1) e')
      (fun _ => 20 * s) := by
    refine detSpec_weaken (detSpec_assign_const rAExp _ _
      (fun _ => valOfNat (aSqDenExp (Depth.uu l) (r + 1))) (20 * s)
      (fun e ⟨_, hA, _, _, hU, hF⟩ => by
        have h12c : (evalExpr e (.const 12)).1 = valOfNat 12 := rfl
        obtain ⟨h1, _⟩ := evalExpr_add_nat e (.var rF) (.var rF) _ _ hF hF
        rw [← two_mul] at h1
        obtain ⟨h2, _⟩ := evalExpr_sub_nat e _ (.var rU) _ _ (by omega) h1 hU
        obtain ⟨h3, _⟩ := evalExpr_sub_nat e _ (.const 12) _ 12 (by omega) h2 h12c
        exact (evalExpr_add_nat e (.var rAExp) _ _ _ hA h3).1)
      (fun e ⟨_, hA, _, _, hU, hF⟩ => by
        have h12c : (evalExpr e (.const 12)).1 = valOfNat 12 := rfl
        obtain ⟨h1, c1⟩ := evalExpr_add_nat e (.var rF) (.var rF) _ _ hF hF
        have h1' : (evalExpr e (.add (.var rF) (.var rF))).1 =
            valOfNat (2 * Depth.ff (Depth.uu l r)) := by rw [two_mul]; exact h1
        obtain ⟨h2, c2⟩ := evalExpr_sub_nat e _ (.var rU) _ _ (by omega) h1' hU
        obtain ⟨h3, c3⟩ := evalExpr_sub_nat e _ (.const 12) _ 12 (by omega) h2 h12c
        obtain ⟨_, c4⟩ := evalExpr_add_nat e (.var rAExp) _ _ _ hA h3
        have h2f_sz : (2 * Depth.ff (Depth.uu l r)).size ≤ l.size + 1 :=
          le_trans (nat_size_two_mul_le _) (by omega)
        have h2fu_sz : (2 * Depth.ff (Depth.uu l r) - Depth.uu l r).size ≤ l.size + 1 :=
          le_trans (nat_size_mono (Nat.sub_le _ _)) h2f_sz
        have h2fu12_sz : (2 * Depth.ff (Depth.uu l r) - Depth.uu l r - 12).size ≤ l.size + 1 :=
          le_trans (nat_size_mono (Nat.sub_le _ _)) h2fu_sz
        rw [c4, c3, c2, c1]
        simp only [evalExpr, hA, hF, hU, bitLen_valOfNat]
        have h12a : (12 : ℤ).natAbs = 12 := rfl
        rw [h12a, hsz12]
        dsimp only [s]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, _, hLa, hP, _, _⟩ he' _
    exact ⟨hr, ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6,
      by rw [he', envSet_ne _ (by omega)]; exact h7⟩,
      by rw [he', envSet_self],
      by rw [he', envSet_ne _ (by omega)]; exact hLa,
      by rw [he', envSet_ne _ (by omega)]; exact hP⟩
  have hBAll := detSpec_seq_frame hIte (detSpec_seq_frame hStepF
    (detSpec_seq_frame hStepLam hStepA))
  refine detSpec_weaken hBAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  have hs10 : 10 ≤ s := by dsimp only [s]; omega
  have hmax : max (40 * s ^ 2) (14 * s) = 40 * s ^ 2 := max_eq_left (by nlinarith only [hs10])
  rw [hmax]
  nlinarith only [hs10]

theorem progChildEnvExps_spec (lReg hReg dst base l h : ℕ)
    (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l + 1) (hhReg : OutBlock hReg base 18) :
    DetSpec (progChildEnvExps lReg hReg dst base)
      (fun env => env lReg = valOfNat l ∧ env hReg = valOfNat h)
      (fun _ env' => env' dst = valOfTriple
        (valOfNat (aSqDenExp (Depth.uu l) (Depth.kk l + 1 - h)))
        (valOfNat (lamSqDenExp (Depth.uu l) (Depth.kk l + 1 - h)))
        (valOfNat (Depth.kk l + 1 - h)))
      (fun _ => costChildEnvExps l) := by
  unfold progChildEnvExps
  set rL := base
  set rH := base + 1
  set rLL := base + 2
  set rKk := base + 3
  set rBexp := base + 4
  set rQ := base + 5
  set rJ := base + 6
  set rR := base + 7
  set rU := base + 8
  set rF := base + 9
  set rAExp := base + 10
  set rLamExp := base + 11
  set rTmp := base + 12
  set rTmp2 := base + 13
  set rPow := base + 14
  set sub := base + 15
  set s := l.size + 10
  set k := Depth.kk l
  set L := Depth.LL l
  set be := Depth.bexp l
  set Q := 2 ^ k - 1
  set j := k + 1 - h
  have hh_ne : hReg ≠ rL := outBlock_ne_inBlock hhReg ⟨by omega, by omega⟩
  have hL_le : L ≤ l := by have := Depth.LL_le l; omega
  have hbe_L : be + L ≤ l := Depth.bexp_lt hl
  have hbe_le : be ≤ l := by omega
  have hk_ge5 : 5 ≤ k := Depth.five_le_kk hl
  have h2k_le : 2 ^ k ≤ l + 1 := Depth.two_pow_kk_le l
  have h2k_ge : 32 ≤ 2 ^ k := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge5
  have hQ_pos : 1 ≤ Q := by dsimp only [Q]; omega
  have hQ_le : Q ≤ l := by dsimp only [Q]; omega
  have hk_sz : k ≤ l.size := kk_le_size l
  have hk_le : k ≤ l := le_trans hk_sz (nat_size_le_self l)
  have hj_le : j ≤ k + 1 := Nat.sub_le _ _
  have hj_sz : j.size ≤ s := by
    have : j ≤ l + 1 := by omega
    have h1 := nat_size_mono this
    have h2 := nat_size_succ_le l
    dsimp only [s]; omega
  have hl1_sz : (l + 1).size ≤ l.size + 1 := nat_size_succ_le l
  have hl2_sz : ((l + 1) ^ 2).size ≤ 2 * l.size + 3 := by
    have := nat_size_pow_le (l + 1) 2; omega
  have hl4_sz : ((l + 1) ^ 4).size ≤ 4 * l.size + 5 := by
    have := nat_size_pow_le (l + 1) 4; omega
  have hl5_sz : ((l + 1) ^ 5).size ≤ 5 * l.size + 6 := by
    have := nat_size_pow_le (l + 1) 5; omega
  have hL_sz : L.size ≤ l.size := nat_size_mono hL_le
  have hbe_sz : be.size ≤ l.size := nat_size_mono hbe_le
  have hQ_sz : Q.size ≤ l.size := nat_size_mono hQ_le
  have hk_s : k.size ≤ l.size := le_trans (nat_size_le_self k) hk_sz
  have hh_sz : h.size ≤ l.size + 1 := by
    have hle : h ≤ l + 1 := by dsimp only [k] at hh hk_le; omega
    exact le_trans (nat_size_mono hle) hl1_sz
  have h1L36_le : 1 + L / 36 ≤ l := by omega
  have h1L36_sz : (1 + L / 36).size ≤ l.size := nat_size_mono h1L36_le
  have hsz1 : (1 : ℕ).size = 1 := by decide
  have hsz20 : (20 : ℕ).size = 5 := by decide
  have hsz36 : (36 : ℕ).size = 6 := by decide
  have hsz49 : (49 : ℕ).size = 6 := by decide
  have hsz100 : (100 : ℕ).size = 7 := by decide
  set Ctx : (ℕ → Val) → Prop := fun e =>
    e rL = valOfNat l ∧ e rH = valOfNat h ∧ e rLL = valOfNat L ∧
    e rKk = valOfNat k ∧ e rBexp = valOfNat be ∧ e rQ = valOfNat Q ∧ e rJ = valOfNat j
  set LoopInv : ℕ → (ℕ → Val) → Prop := fun r e =>
    r ≤ j ∧ Ctx e ∧
    e rAExp = valOfNat (aSqDenExp (Depth.uu l) r) ∧
    e rLamExp = valOfNat (lamSqDenExp (Depth.uu l) r) ∧
    e rPow = valOfNat (2 ^ r)
  set B_iter : ℕ := 180 * s ^ 2
  set bodyR : DetProg :=
    .ite (eLt (.var rR) (.var rKk))
      (.assign rTmp (.div (.mul (.var rLL) (.sub (.var rPow) (.const 1))) (.var rQ)) ;;
       .assign rPow (.add (.var rPow) (.var rPow)) ;;
       .assign rTmp2 (.div (.mul (.var rLL) (.sub (.var rPow) (.const 1))) (.var rQ)) ;;
       .assign rU (.sub (.var rTmp2) (.var rTmp)))
      (.assign rU (.sub (.sub (.var rL) (.var rLL)) (.var rBexp)) ;;
       .assign rPow (.add (.var rPow) (.var rPow))) ;;
    .assign rF (.add (.const 8) (.div (.add (.mul (.const 9) (.var rU)) (.const 13)) (.const 14))) ;;
    .assign rLamExp (.add (.var rLamExp) (.sub (.sub (.add (.var rF) (.var rF)) (.var rU)) (.const 4))) ;;
    .assign rAExp (.add (.var rAExp) (.sub (.sub (.add (.var rF) (.var rF)) (.var rU)) (.const 12)))
  have hForR := detSpec_for rR rJ j bodyR LoopInv B_iter (by omega)
    (by simp [bodyR, Stmt.mods]; omega)
    (by simp [bodyR, Stmt.mods]; omega)
    (fun r e v ⟨hr, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hA, hLa, hP⟩ =>
      ⟨hr, ⟨by rw [envSet_ne _ (by omega)]; exact h1,
        by rw [envSet_ne _ (by omega)]; exact h2,
        by rw [envSet_ne _ (by omega)]; exact h3,
        by rw [envSet_ne _ (by omega)]; exact h4,
        by rw [envSet_ne _ (by omega)]; exact h5,
        by rw [envSet_ne _ (by omega)]; exact h6,
        by rw [envSet_ne _ (by omega)]; exact h7⟩,
        by rw [envSet_ne _ (by omega)]; exact hA,
        by rw [envSet_ne _ (by omega)]; exact hLa,
        by rw [envSet_ne _ (by omega)]; exact hP⟩)
    (fun r hr => progChildEnvExps_bodyR_spec base l h r hl hr)
  -- Setup steps 1..15 before progFor
  have hP1 : DetSpec (.assign rL (.var lReg))
      (fun e => e lReg = valOfNat l ∧ e hReg = valOfNat h)
      (fun _ e' => e' rL = valOfNat l ∧ e' hReg = valOfNat h) (fun _ => s) := by
    refine detSpec_weaken (detSpec_assign_const rL (.var lReg) _ (fun _ => valOfNat l) s
      (fun e h => by simp [evalExpr, h.1])
      (fun e h => by simp [evalExpr, h.1, bitLen_valOfNat]; dsimp only [s]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨_, h2⟩ he' _
    exact ⟨by rw [he', envSet_self], by rw [he', envSet_ne _ hh_ne]; exact h2⟩
  have hP2 : DetSpec (.assign rH (.var hReg))
      (fun e => e rL = valOfNat l ∧ e hReg = valOfNat h)
      (fun _ e' => e' rL = valOfNat l ∧ e' rH = valOfNat h) (fun _ => s) := by
    refine detSpec_weaken (detSpec_assign_const rH (.var hReg) _ (fun _ => valOfNat h) s
      (fun e h => by simp [evalExpr, h.2])
      (fun e h => by simp [evalExpr, h.2, bitLen_valOfNat]; dsimp only [s]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1, by rw [he', envSet_self]⟩
  have hP3 : DetSpec (.assign rLL (.div (.mul (.const 49) (.var rL)) (.const 100)))
      (fun e => e rL = valOfNat l ∧ e rH = valOfNat h)
      (fun _ e' => e' rL = valOfNat l ∧ e' rH = valOfNat h ∧ e' rLL = valOfNat L)
      (fun _ => 25 * s) := by
    refine detSpec_weaken (detSpec_assign_const rLL _ _ (fun _ => valOfNat L) (25 * s)
      (fun e ⟨h1, _⟩ => by
        have h49 : (evalExpr e (.const 49)).1 = valOfNat 49 := rfl
        have h100 : (evalExpr e (.const 100)).1 = valOfNat 100 := rfl
        obtain ⟨hm, _⟩ := evalExpr_mul_nat e (.const 49) (.var rL) 49 l h49 h1
        exact (evalExpr_div_nat e _ (.const 100) _ 100 hm h100).1)
      (fun e ⟨h1, _⟩ => by
        have h49 : (evalExpr e (.const 49)).1 = valOfNat 49 := rfl
        have h100 : (evalExpr e (.const 100)).1 = valOfNat 100 := rfl
        obtain ⟨hm, c1⟩ := evalExpr_mul_nat e (.const 49) (.var rL) 49 l h49 h1
        obtain ⟨_, c2⟩ := evalExpr_div_nat e _ (.const 100) _ 100 hm h100
        have hm_sz : (49 * l).size ≤ l.size + 6 := by have := nat_size_mul_le 49 l; omega
        rw [c2, c1]; simp only [evalExpr, h1, bitLen_valOfNat]
        have h49a : (49 : ℤ).natAbs = 49 := rfl
        have h100a : (100 : ℤ).natAbs = 100 := rfl
        rw [h49a, h100a, hsz49, hsz100]
        dsimp only [s]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2, by rw [he', envSet_self]⟩
  have hP4 : DetSpec (.assign rTmp (.add (.const 1) (.div (.var rLL) (.const 36))))
      (fun e => e rL = valOfNat l ∧ e rH = valOfNat h ∧ e rLL = valOfNat L)
      (fun _ e' => e' rL = valOfNat l ∧ e' rH = valOfNat h ∧ e' rLL = valOfNat L ∧
        e' rTmp = valOfNat (1 + L / 36))
      (fun _ => 20 * s) := by
    refine detSpec_weaken (detSpec_assign_const rTmp _ _ (fun _ => valOfNat (1 + L / 36)) (20 * s)
      (fun e ⟨_, _, h3⟩ => by
        have h36 : (evalExpr e (.const 36)).1 = valOfNat 36 := rfl
        have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
        obtain ⟨hd, _⟩ := evalExpr_div_nat e (.var rLL) (.const 36) L 36 h3 h36
        exact (evalExpr_add_nat e (.const 1) _ 1 _ h1c hd).1)
      (fun e ⟨_, _, h3⟩ => by
        have h36 : (evalExpr e (.const 36)).1 = valOfNat 36 := rfl
        have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
        obtain ⟨hd, c1⟩ := evalExpr_div_nat e (.var rLL) (.const 36) L 36 h3 h36
        obtain ⟨_, c2⟩ := evalExpr_add_nat e (.const 1) _ 1 _ h1c hd
        have hd_sz : (L / 36).size ≤ l.size := le_trans (nat_size_mono (Nat.div_le_self _ _)) hL_sz
        rw [c2, c1]; simp only [evalExpr, h3, bitLen_valOfNat]
        have h36a : (36 : ℤ).natAbs = 36 := rfl
        have h1a : (1 : ℤ).natAbs = 1 := rfl
        rw [h36a, h1a, hsz36, hsz1]
        dsimp only [s]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3, by rw [he', envSet_self]⟩
  have hP5 : DetSpec (progLog2 rTmp rKk sub)
      (fun e => e rL = valOfNat l ∧ e rH = valOfNat h ∧ e rLL = valOfNat L ∧
        e rTmp = valOfNat (1 + L / 36))
      (fun _ e' => e' rL = valOfNat l ∧ e' rH = valOfNat h ∧ e' rLL = valOfNat L ∧
        e' rKk = valOfNat k)
      (fun _ => costLog2 (1 + L / 36)) := by
    refine detSpec_weaken (progLog2_spec rTmp rKk sub (1 + L / 36))
      (fun _ h => h.2.2.2) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, _⟩ hp hfr
    have hm := progLog2_mods rTmp rKk sub
    exact ⟨by rw [hfr rL (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h1,
      by rw [hfr rH (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h2,
      by rw [hfr rLL (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3, hp⟩
  have hP6 : DetSpec (.assign rTmp (.add (.var rL) (.const 1)))
      (fun e => e rL = valOfNat l ∧ e rH = valOfNat h ∧ e rLL = valOfNat L ∧ e rKk = valOfNat k)
      (fun _ e' => e' rL = valOfNat l ∧ e' rH = valOfNat h ∧ e' rLL = valOfNat L ∧
        e' rKk = valOfNat k ∧ e' rTmp = valOfNat (l + 1))
      (fun _ => 3 * s) := by
    refine detSpec_weaken (detSpec_assign_const rTmp _ _ (fun _ => valOfNat (l + 1)) (3 * s)
      (fun e ⟨h1, _, _, _⟩ => (evalExpr_add_nat e (.var rL) (.const 1) l 1 h1 rfl).1)
      (fun e ⟨h1, _, _, _⟩ => by
        have hc := (evalExpr_add_nat e (.var rL) (.const 1) l 1 h1 rfl).2
        rw [hc]; simp only [evalExpr, h1, bitLen_valOfNat, Int.natAbs_one, hsz1]; dsimp only [s]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4, by rw [he', envSet_self]⟩
  have hs10 : 10 ≤ s := by dsimp only [s]; omega
  have hP7 : DetSpec (.assign rTmp2 (.mul (.var rTmp) (.var rTmp)))
      (fun e => e rL = valOfNat l ∧ e rH = valOfNat h ∧ e rLL = valOfNat L ∧
        e rKk = valOfNat k ∧ e rTmp = valOfNat (l + 1))
      (fun _ e' => e' rL = valOfNat l ∧ e' rH = valOfNat h ∧ e' rLL = valOfNat L ∧
        e' rKk = valOfNat k ∧ e' rTmp = valOfNat (l + 1) ∧ e' rTmp2 = valOfNat ((l + 1) ^ 2))
      (fun _ => 3 * s ^ 2) := by
    refine detSpec_weaken (detSpec_assign_const rTmp2 _ _ (fun _ => valOfNat ((l + 1) ^ 2)) (3 * s ^ 2)
      (fun e ⟨_, _, _, _, hT⟩ => by
        have h1 := (evalExpr_mul_nat e (.var rTmp) (.var rTmp) (l + 1) (l + 1) hT hT).1
        rwa [← sq] at h1)
      (fun e ⟨_, _, _, _, hT⟩ => by
        have hc := (evalExpr_mul_nat e (.var rTmp) (.var rTmp) (l + 1) (l + 1) hT hT).2
        rw [hc]; simp only [evalExpr, hT, bitLen_valOfNat]
        have h1s : (l + 1).size + 2 ≤ s := by dsimp only [s]; omega
        have hm := Nat.mul_le_mul h1s h1s
        nlinarith only [hs10, h1s, hm]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self]⟩
  have hP8 : DetSpec (.assign rTmp2 (.mul (.var rTmp2) (.var rTmp2)))
      (fun e => e rL = valOfNat l ∧ e rH = valOfNat h ∧ e rLL = valOfNat L ∧
        e rKk = valOfNat k ∧ e rTmp = valOfNat (l + 1) ∧ e rTmp2 = valOfNat ((l + 1) ^ 2))
      (fun _ e' => e' rL = valOfNat l ∧ e' rH = valOfNat h ∧ e' rLL = valOfNat L ∧
        e' rKk = valOfNat k ∧ e' rTmp = valOfNat (l + 1) ∧ e' rTmp2 = valOfNat ((l + 1) ^ 4))
      (fun _ => 10 * s ^ 2) := by
    refine detSpec_weaken (detSpec_assign_const rTmp2 _ _ (fun _ => valOfNat ((l + 1) ^ 4)) (10 * s ^ 2)
      (fun e ⟨_, _, _, _, _, hT2⟩ => by
        have h1 := (evalExpr_mul_nat e (.var rTmp2) (.var rTmp2) _ _ hT2 hT2).1
        rw [show (l + 1) ^ 2 * (l + 1) ^ 2 = (l + 1) ^ 4 by ring] at h1; exact h1)
      (fun e ⟨_, _, _, _, _, hT2⟩ => by
        have hc := (evalExpr_mul_nat e (.var rTmp2) (.var rTmp2) _ _ hT2 hT2).2
        rw [hc]; simp only [evalExpr, hT2, bitLen_valOfNat]
        have h2s : ((l + 1) ^ 2).size + 2 ≤ 2 * s := by dsimp only [s]; omega
        have hm := Nat.mul_le_mul h2s h2s
        nlinarith only [hs10, h2s, hm]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5, _⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self]⟩
  have hP9 : DetSpec (.assign rTmp (.mul (.var rTmp2) (.var rTmp)))
      (fun e => e rL = valOfNat l ∧ e rH = valOfNat h ∧ e rLL = valOfNat L ∧
        e rKk = valOfNat k ∧ e rTmp = valOfNat (l + 1) ∧ e rTmp2 = valOfNat ((l + 1) ^ 4))
      (fun _ e' => e' rL = valOfNat l ∧ e' rH = valOfNat h ∧ e' rLL = valOfNat L ∧
        e' rKk = valOfNat k ∧ e' rTmp = valOfNat ((l + 1) ^ 5))
      (fun _ => 10 * s ^ 2) := by
    refine detSpec_weaken (detSpec_assign_const rTmp _ _ (fun _ => valOfNat ((l + 1) ^ 5)) (10 * s ^ 2)
      (fun e ⟨_, _, _, _, hT, hT2⟩ => by
        have h1 := (evalExpr_mul_nat e (.var rTmp2) (.var rTmp) _ _ hT2 hT).1
        rw [show (l + 1) ^ 4 * (l + 1) = (l + 1) ^ 5 by ring] at h1; exact h1)
      (fun e ⟨_, _, _, _, hT, hT2⟩ => by
        have hc := (evalExpr_mul_nat e (.var rTmp2) (.var rTmp) _ _ hT2 hT).2
        rw [hc]; simp only [evalExpr, hT, hT2, bitLen_valOfNat]
        have h4s : ((l + 1) ^ 4).size + 2 ≤ 4 * s := by dsimp only [s]; omega
        have h1s : (l + 1).size + 2 ≤ s := by dsimp only [s]; omega
        have hm := Nat.mul_le_mul h4s h1s
        nlinarith only [hs10, h4s, h1s, hm]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, _, _⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4, by rw [he', envSet_self]⟩
  have hP10 : DetSpec (progClog2 rTmp rBexp sub)
      (fun e => e rL = valOfNat l ∧ e rH = valOfNat h ∧ e rLL = valOfNat L ∧
        e rKk = valOfNat k ∧ e rTmp = valOfNat ((l + 1) ^ 5))
      (fun _ e' => e' rL = valOfNat l ∧ e' rH = valOfNat h ∧ e' rLL = valOfNat L ∧
        e' rKk = valOfNat k ∧ e' rBexp = valOfNat be)
      (fun _ => costClog2 ((l + 1) ^ 5)) := by
    refine detSpec_weaken (progClog2_spec rTmp rBexp sub ((l + 1) ^ 5))
      (fun _ h => h.2.2.2.2) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, _⟩ hp hfr
    have hm := progClog2_mods rTmp rBexp sub
    exact ⟨by rw [hfr rL (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h1,
      by rw [hfr rH (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h2,
      by rw [hfr rLL (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3,
      by rw [hfr rKk (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h4, hp⟩
  have hP11 : DetSpec (.assign rQ (.sub (.shiftL (.const 1) (.var rKk)) (.const 1)))
      (fun e => e rL = valOfNat l ∧ e rH = valOfNat h ∧ e rLL = valOfNat L ∧
        e rKk = valOfNat k ∧ e rBexp = valOfNat be)
      (fun _ e' => e' rL = valOfNat l ∧ e' rH = valOfNat h ∧ e' rLL = valOfNat L ∧
        e' rKk = valOfNat k ∧ e' rBexp = valOfNat be ∧ e' rQ = valOfNat Q)
      (fun _ => 5 * s) := by
    refine detSpec_weaken (detSpec_assign_const rQ _ _ (fun _ => valOfNat Q) (5 * s)
      (fun e ⟨_, _, _, hK, _⟩ => by
        have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
        obtain ⟨h1, _⟩ := evalExpr_shiftL_nat e (.const 1) (.var rKk) 1 k h1c hK
        rw [one_mul] at h1
        exact (evalExpr_sub_nat e _ (.const 1) (2 ^ k) 1 (by omega) h1 h1c).1)
      (fun e ⟨_, _, _, hK, _⟩ => by
        have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
        obtain ⟨h1, c1⟩ := evalExpr_shiftL_nat e (.const 1) (.var rKk) 1 k h1c hK
        have h1' : (evalExpr e (.shiftL (.const 1) (.var rKk))).1 = valOfNat (2 ^ k) := by
          simpa using h1
        obtain ⟨_, c2⟩ := evalExpr_sub_nat e _ (.const 1) (2 ^ k) 1 (by omega) h1' h1c
        have h2k_sz : (2 ^ k).size = k + 1 := nat_size_two_pow k
        rw [c2, c1]; simp only [evalExpr, hK, bitLen_valOfNat, Int.natAbs_one, hsz1, h2k_sz]
        dsimp only [s]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self]⟩
  have hP12 : DetSpec (.assign rJ (.sub (.add (.var rKk) (.const 1)) (.var rH)))
      (fun e => e rL = valOfNat l ∧ e rH = valOfNat h ∧ e rLL = valOfNat L ∧
        e rKk = valOfNat k ∧ e rBexp = valOfNat be ∧ e rQ = valOfNat Q)
      (fun _ e' => Ctx e') (fun _ => 5 * s) := by
    refine detSpec_weaken (detSpec_assign_const rJ _ _ (fun _ => valOfNat j) (5 * s)
      (fun e ⟨_, hH, _, hK, _, _⟩ => by
        obtain ⟨h1, _⟩ := evalExpr_add_nat e (.var rKk) (.const 1) k 1 hK rfl
        exact (evalExpr_sub_nat e _ (.var rH) (k + 1) h hh h1 hH).1)
      (fun e ⟨_, hH, _, hK, _, _⟩ => by
        obtain ⟨h1, c1⟩ := evalExpr_add_nat e (.var rKk) (.const 1) k 1 hK rfl
        obtain ⟨_, c2⟩ := evalExpr_sub_nat e _ (.var rH) (k + 1) h hh h1 hH
        have hk1_sz : (k + 1).size ≤ l.size + 1 := le_trans (nat_size_succ_le k) (by omega)
        rw [c2, c1]; simp only [evalExpr, hK, hH, bitLen_valOfNat, Int.natAbs_one, hsz1]
        dsimp only [s]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5, h6⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6, by rw [he', envSet_self]⟩
  have hP13 : DetSpec (.assign rAExp (.const 20))
      Ctx (fun _ e' => Ctx e' ∧ e' rAExp = valOfNat 20) (fun _ => 7) := by
    refine detSpec_weaken (detSpec_assign_const rAExp (.const 20) _ (fun _ => valOfNat 20) 7
      (fun _ _ => rfl) (fun _ _ => by
        have h20a : (20 : ℤ).natAbs = 20 := rfl
        simp [evalExpr, h20a, hsz20]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5, h6, h7⟩ he' _
    exact ⟨⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6,
      by rw [he', envSet_ne _ (by omega)]; exact h7⟩, by rw [he', envSet_self]⟩
  have hP14 : DetSpec (.assign rLamExp (.const 20))
      (fun e => Ctx e ∧ e rAExp = valOfNat 20)
      (fun _ e' => Ctx e' ∧ e' rAExp = valOfNat 20 ∧ e' rLamExp = valOfNat 20) (fun _ => 7) := by
    refine detSpec_weaken (detSpec_assign_const rLamExp (.const 20) _ (fun _ => valOfNat 20) 7
      (fun _ _ => rfl) (fun _ _ => by
        have h20a : (20 : ℤ).natAbs = 20 := rfl
        simp [evalExpr, h20a, hsz20]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hA⟩ he' _
    exact ⟨⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6,
      by rw [he', envSet_ne _ (by omega)]; exact h7⟩,
      by rw [he', envSet_ne _ (by omega)]; exact hA, by rw [he', envSet_self]⟩
  have hP15 : DetSpec (.assign rPow (.const 1))
      (fun e => Ctx e ∧ e rAExp = valOfNat 20 ∧ e rLamExp = valOfNat 20)
      (fun _ e' => LoopInv 0 e' ∧ e' rJ = valOfNat j) (fun _ => 3) := by
    refine detSpec_weaken (detSpec_assign_const rPow (.const 1) _ (fun _ => valOfNat 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, hsz1]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hA, hLa⟩ he' _
    exact ⟨⟨Nat.zero_le j, ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6,
      by rw [he', envSet_ne _ (by omega)]; exact h7⟩,
      by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_ne _ (by omega)]; exact hLa,
      by rw [he', envSet_self]; rfl⟩,
      by rw [he', envSet_ne _ (by omega)]; exact h7⟩
  have hFin : DetSpec (.assign dst (eTriple (.var rAExp) (.var rLamExp) (.var rJ)))
      (fun e => LoopInv j e ∧ e rR = valOfNat j ∧ e rJ = valOfNat j)
      (fun _ e' => e' dst = valOfTriple
        (valOfNat (aSqDenExp (Depth.uu l) j))
        (valOfNat (lamSqDenExp (Depth.uu l) j))
        (valOfNat j))
      (fun _ => 12 * s) := by
    have hLam_le : lamSqDenExp (Depth.uu l) j ≤ 20 * l + 40 := lamSqDenExp_le hl hj_le
    have hA_le : aSqDenExp (Depth.uu l) j ≤ 20 * l + 40 :=
      le_trans (aSqDenExp_le_lamSqDenExp _ _) hLam_le
    have h20l_sz : (20 * l + 40).size ≤ l.size + 6 := by
      have h1 : 20 * l + 40 ≤ 32 * l := by omega
      have h2 := nat_size_mono h1
      have h3 := nat_size_mul_le 32 l
      have h32 : (32 : ℕ).size = 6 := by decide
      omega
    have hLam_sz : (lamSqDenExp (Depth.uu l) j).size ≤ l.size + 6 :=
      le_trans (nat_size_mono hLam_le) h20l_sz
    have hA_sz : (aSqDenExp (Depth.uu l) j).size ≤ l.size + 6 :=
      le_trans (nat_size_mono hA_le) h20l_sz
    refine detSpec_weaken (detSpec_assign_const dst _ _
      (fun _ => valOfTriple (valOfNat (aSqDenExp (Depth.uu l) j))
        (valOfNat (lamSqDenExp (Depth.uu l) j)) (valOfNat j)) (12 * s)
      (fun e ⟨⟨_, _, hA, hLa, _⟩, _, hJ⟩ =>
        (evalExpr_eTriple e (.var rAExp) (.var rLamExp) (.var rJ) _ _ _ hA hLa hJ).1)
      (fun e ⟨⟨_, _, hA, hLa, _⟩, _, hJ⟩ => by
        have hc := (evalExpr_eTriple e (.var rAExp) (.var rLamExp) (.var rJ) _ _ _ hA hLa hJ).2
        rw [hc]; simp only [evalExpr, hA, hLa, hJ, bitLen_valOfNat]; dsimp only [s]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have hAll :=
    detSpec_seq_frame hP1 (detSpec_seq_frame hP2 (detSpec_seq_frame hP3
    (detSpec_seq_frame hP4 (detSpec_seq_frame hP5 (detSpec_seq_frame hP6
    (detSpec_seq_frame hP7 (detSpec_seq_frame hP8 (detSpec_seq_frame hP9
    (detSpec_seq_frame hP10 (detSpec_seq_frame hP11 (detSpec_seq_frame hP12
    (detSpec_seq_frame hP13 (detSpec_seq_frame hP14 (detSpec_seq_frame hP15
    (detSpec_seq_frame hForR hFin)))))))))))))))
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costChildEnvExps
  have hs2_3 : s ^ 2 ≤ s ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hs_2 : s ≤ s ^ 2 := Nat.le_self_pow (by decide) s
  have hLog : costLog2 (1 + L / 36) ≤ 25 * s ^ 2 := by
    unfold costLog2 costBitLen
    have h1 : (1 + L / 36).size + 4 ≤ s := by dsimp only [s]; omega
    have h2 := Nat.pow_le_pow_left h1 2
    nlinarith only [h2, hs10]
  have hClog : costClog2 ((l + 1) ^ 5) ≤ 400 * s ^ 2 := by
    unfold costClog2 costBitLen
    have h1 : ((l + 1) ^ 5).size + 4 ≤ 5 * s := by dsimp only [s]; omega
    have h2 : (((l + 1) ^ 5).size + 4) ^ 2 ≤ (5 * s) ^ 2 := Nat.pow_le_pow_left h1 2
    nlinarith only [h2, hs10]
  have hStep : (5 * j.size + 17) + (1 + B_iter + (2 * j.size + 10)) ≤ 200 * s ^ 2 := by
    dsimp only [B_iter]; nlinarith only [hj_sz, hs10]
  have hj_le_s : j ≤ s := by dsimp only [s]; omega
  have hjStep : j * ((5 * j.size + 17) + (1 + B_iter + (2 * j.size + 10))) ≤ 200 * s ^ 3 := by
    calc j * ((5 * j.size + 17) + (1 + B_iter + (2 * j.size + 10)))
        ≤ s * (200 * s ^ 2) := Nat.mul_le_mul hj_le_s hStep
      _ = 200 * s ^ 3 := by ring
  have hs_3 : s ≤ s ^ 3 := le_trans hs_2 hs2_3
  have h1_3 : 1 ≤ s ^ 3 := le_trans (by omega) hs_3
  change _ ≤ 1600 * s ^ 3
  linarith only [hLog, hClog, hjStep, hs2_3, hs_3, h1_3, hj_sz]

/-- Exact `BitWhile.DetProg` deciding BOTH absolute child envelopes for a dyadic child target `T`:
`‖T.toMat‖ ≤ Round.aS l h` AND `Round.tau m T.toMat ≤ Round.tauS l h` (where `m = len(T)`, equal
to `(Round.shp l).dim h` for a child target at height `h`).
Outputs `1` iff both envelopes hold, else `0`.
Uses 54 scratch registers `[base, base + 54)`. -/
def progChildEnvTest (lReg hReg tReg dst base : ℕ) : DetProg :=
  let rL := base
  let rH := base + 1
  let rT := base + 2
  let rM := base + 3
  let rExps := base + 4
  let rAExp := base + 5
  let rLamExp := base + 6
  let rJ2 := base + 7
  let rF := base + 8
  let rS := base + 9
  let rE := base + 10
  let rBase := base + 11
  let rP1 := base + 12
  let rP2 := base + 13
  let rTauOk := base + 14
  let rOpOk := base + 15
  let rOne := base + 16
  let sub := base + 17
  .assign rL (.var lReg) ;;
  .assign rH (.var hReg) ;;
  .assign rT (.var tReg) ;;
  .assign rM (.len (.var rT)) ;;
  progChildEnvExps rL rH rExps sub ;;
  .assign rAExp (.get (.var rExps) (.const 0)) ;;
  .assign rLamExp (.get (.var rExps) (.const 1)) ;;
  .assign rJ2 (.add (.get (.var rExps) (.const 2)) (.get (.var rExps) (.const 2))) ;;
  progMatFnormSqD rT rF sub ;;
  .assign rS (.get (.var rF) (.const 0)) ;;
  .assign rE (.get (.var rF) (.const 2)) ;;
  .assign rBase (.add (.var rL) (.const 1)) ;;
  progNatPow rBase rJ2 rP1 sub ;;
  .assign rBase (.add (.var rL) (.const 2)) ;;
  progNatPow rBase rJ2 rP2 sub ;;
  .assign rTauOk (.le (.shiftL (.mul (.var rS) (.var rP1)) (.var rLamExp))
                      (.shiftL (.mul (.var rM) (.var rP2)) (.var rE))) ;;
  .assign rOne (.const 1) ;;
  .assign rBase (.shiftL (.var rOne) (.var rAExp)) ;;
  progOpNormSqTest rT rOne rBase rOpOk sub ;;
  .assign dst (.mul (.var rTauOk) (.var rOpOk))

lemma progChildEnvTest_mods (lReg hReg tReg dst base : ℕ) :
    ∀ r ∈ (progChildEnvTest lReg hReg tReg dst base).mods, r = dst ∨ InBlock r base 54 := by
  intro r hr
  simp only [progChildEnvTest, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | h1 | rfl | rfl | rfl | h2 | rfl | rfl |
      rfl | h3 | rfl | h4 | rfl | rfl | rfl | h5 | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progChildEnvExps_mods _ _ _ _ r h1 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progMatFnormSqD_mods _ _ _ r h2 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progNatPow_mods _ _ _ _ r h3 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progNatPow_mods _ _ _ _ r h4 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progOpNormSqTest_mods _ _ _ _ _ r h5 with rfl | ⟨ha, hb⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Explicit polynomial bit-cost upper bound for `progChildEnvTest`. -/
def costChildEnvTest (m b l : ℕ) : ℕ :=
  let K := 2 * m.size + 4 * b + 2 * (l.size + 3) ^ 2 + 20 * l + 60
  costChildEnvExps l + costMatFnormSqD m b + costOpNormSqTest m b 1 (20 * l + 41) +
    2000 * (l.size + 3) ^ 5 + 30 * K ^ 2 + 20 * (m + 1) ^ 2 * (3 * b + 8) + 200

private lemma progChildEnvTest_tail_spec (dst base l h m : ℕ)
    (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l + 1) (hm : 0 < m) (T : DyadicMat m) :
    let rL := base
    let rT := base + 2
    let rM := base + 3
    let rAExp := base + 5
    let rLamExp := base + 6
    let rJ2 := base + 7
    let rS := base + 9
    let rE := base + 10
    let rBase := base + 11
    let rP1 := base + 12
    let rP2 := base + 13
    let rTauOk := base + 14
    let rOpOk := base + 15
    let rOne := base + 16
    let sub := base + 17
    let j := Depth.kk l + 1 - h
    let aExp := aSqDenExp (Depth.uu l) j
    let lamExp := lamSqDenExp (Depth.uu l) j
    let F := matFnormSqD T
    let K := 2 * m.size + 4 * T.maxBitLen + 2 * (l.size + 3) ^ 2 + 20 * l + 60
    DetSpec
      (.assign rBase (.add (.var rL) (.const 1)) ;;
       progNatPow rBase rJ2 rP1 sub ;;
       .assign rBase (.add (.var rL) (.const 2)) ;;
       progNatPow rBase rJ2 rP2 sub ;;
       .assign rTauOk (.le (.shiftL (.mul (.var rS) (.var rP1)) (.var rLamExp))
                           (.shiftL (.mul (.var rM) (.var rP2)) (.var rE))) ;;
       .assign rOne (.const 1) ;;
       .assign rBase (.shiftL (.var rOne) (.var rAExp)) ;;
       progOpNormSqTest rT rOne rBase rOpOk sub ;;
       .assign dst (.mul (.var rTauOk) (.var rOpOk)))
      (fun e => e rL = valOfNat l ∧ e rT = valOfDyadicMat T ∧ e rM = valOfNat m ∧
        e rAExp = valOfNat aExp ∧ e rLamExp = valOfNat lamExp ∧ e rJ2 = valOfNat (2 * j) ∧
        e rS = valOfInt F.re ∧ e rE = valOfNat F.e)
      (fun _ env' => IsBoolFlag (env' dst)
        (‖T.toMat‖ ≤ Round.aS l h ∧ Round.tau m T.toMat ≤ Round.tauS l h))
      (fun _ => costOpNormSqTest m T.maxBitLen 1 (20 * l + 41) +
        2000 * (l.size + 3) ^ 5 + 24 * K ^ 2 + 60) := by
  intro rL rT rM rAExp rLamExp rJ2 rS rE rBase rP1 rP2 rTauOk rOpOk rOne sub j aExp lamExp F K
  set b := T.maxBitLen
  set P1 : ℕ := (l + 1) ^ (2 * j)
  set P2 : ℕ := (l + 2) ^ (2 * j)
  have hk_sz : Depth.kk l ≤ l.size := kk_le_size l
  have hj_le : j ≤ Depth.kk l + 1 := Nat.sub_le _ _
  have hj_sz : j ≤ l.size + 1 := by omega
  have h2j_le : 2 * j ≤ 2 * (l.size + 1) := by omega
  have h2j_sz : (2 * j).size ≤ l.size + 2 := by
    have h1 := nat_size_mono h2j_le
    have h2 := nat_size_two_mul_le (l.size + 1)
    have h3 : (l.size + 1).size ≤ l.size + 1 := nat_size_le_self _
    omega
  have hl1_sz : (l + 1).size ≤ l.size + 1 := nat_size_succ_le l
  have hl2_sz : (l + 2).size ≤ l.size + 2 := le_trans (nat_size_succ_le (l + 1)) (by omega)
  have hP1_sz : P1.size ≤ 2 * (l.size + 3) ^ 2 := by
    have h1 := nat_size_pow_le (l + 1) (2 * j)
    have h2 : 2 * j * (l + 1).size ≤ 2 * (l.size + 1) * (l.size + 1) :=
      Nat.mul_le_mul h2j_le hl1_sz
    dsimp only [P1]; nlinarith only [h1, h2]
  have hP2_sz : P2.size ≤ 2 * (l.size + 3) ^ 2 := by
    have h1 := nat_size_pow_le (l + 2) (2 * j)
    have h2 : 2 * j * (l + 2).size ≤ 2 * (l.size + 1) * (l.size + 2) :=
      Nat.mul_le_mul h2j_le hl2_sz
    dsimp only [P2]; nlinarith only [h1, h2]
  have hLam_le : lamExp ≤ 20 * l + 40 := lamSqDenExp_le hl hj_le
  have hA_le : aExp ≤ 20 * l + 40 := le_trans (aSqDenExp_le_lamSqDenExp _ _) hLam_le
  have hLam_sz : lamExp.size ≤ 20 * l + 40 := le_trans (nat_size_le_self _) hLam_le
  have hA_sz : aExp.size ≤ 20 * l + 40 := le_trans (nat_size_le_self _) hA_le
  have hFcb : F.coordBitLen ≤ 2 * m.size + 4 * b + 2 := matFnormSqD_coordBitLen_le T
  have hS_sz : F.re.natAbs.size ≤ 2 * m.size + 4 * b + 2 := by
    have := dyadicC_re_size_le F; omega
  have hE_le : F.e ≤ 2 * b := by
    dsimp only [F]; rw [matFnormSqD_e]; have := matMaxExp_le_maxBitLen T; dsimp only [b]; omega
  have hE_sz : F.e.size ≤ 2 * b := le_trans (nat_size_le_self _) hE_le
  have hls : l.size ≤ l := nat_size_le_self l
  set Core8 : (ℕ → Val) → Prop := fun e =>
    e rL = valOfNat l ∧ e rT = valOfDyadicMat T ∧ e rM = valOfNat m ∧
    e rAExp = valOfNat aExp ∧ e rLamExp = valOfNat lamExp ∧ e rJ2 = valOfNat (2 * j) ∧
    e rS = valOfInt F.re ∧ e rE = valOfNat F.e
  have h12 : DetSpec (.assign rBase (.add (.var rL) (.const 1)))
      Core8 (fun _ e' => Core8 e' ∧ e' rBase = valOfNat (l + 1)) (fun _ => 3 * K) := by
    refine detSpec_weaken (detSpec_assign_const rBase _ _ (fun _ => valOfNat (l + 1)) (3 * K)
      (fun e h => (evalExpr_add_nat e (.var rL) (.const 1) l 1 h.1 rfl).1)
      (fun e h => by
        have hc := (evalExpr_add_nat e (.var rL) (.const 1) l 1 h.1 rfl).2
        rw [hc]; simp only [evalExpr, h.1, bitLen_valOfNat, Int.natAbs_one, nat_size_one]
        dsimp only [K]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ he' _
    exact ⟨⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6,
      by rw [he', envSet_ne _ (by omega)]; exact h7,
      by rw [he', envSet_ne _ (by omega)]; exact h8⟩, by rw [he', envSet_self]⟩
  have h13 : DetSpec (progNatPow rBase rJ2 rP1 sub)
      (fun e => Core8 e ∧ e rBase = valOfNat (l + 1))
      (fun _ e' => Core8 e' ∧ e' rP1 = valOfNat P1)
      (fun _ => costNatPow (l + 1) (2 * j)) := by
    refine detSpec_weaken (progNatPow_spec rBase rJ2 rP1 sub (l + 1) (2 * j) (Or.inl (by omega)))
      (fun _ h => ⟨h.2, h.1.2.2.2.2.2.1⟩) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, _⟩ hp hfr
    have hm := progNatPow_mods rBase rJ2 rP1 sub
    exact ⟨⟨by rw [hfr rL (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h1,
      by rw [hfr rT (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h2,
      by rw [hfr rM (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3,
      by rw [hfr rAExp (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h4,
      by rw [hfr rLamExp (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h5,
      by rw [hfr rJ2 (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h6,
      by rw [hfr rS (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h7,
      by rw [hfr rE (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h8⟩, hp⟩
  have h14 : DetSpec (.assign rBase (.add (.var rL) (.const 2)))
      (fun e => Core8 e ∧ e rP1 = valOfNat P1)
      (fun _ e' => Core8 e' ∧ e' rP1 = valOfNat P1 ∧ e' rBase = valOfNat (l + 2))
      (fun _ => 3 * K) := by
    refine detSpec_weaken (detSpec_assign_const rBase _ _ (fun _ => valOfNat (l + 2)) (3 * K)
      (fun e h => (evalExpr_add_nat e (.var rL) (.const 2) l 2 h.1.1 rfl).1)
      (fun e h => by
        have hc := (evalExpr_add_nat e (.var rL) (.const 2) l 2 h.1.1 rfl).2
        have h2a : (2 : ℤ).natAbs = 2 := rfl
        rw [hc]; simp only [evalExpr, h.1.1, bitLen_valOfNat, h2a, nat_size_two]
        dsimp only [K]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hP1⟩ he' _
    exact ⟨⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6,
      by rw [he', envSet_ne _ (by omega)]; exact h7,
      by rw [he', envSet_ne _ (by omega)]; exact h8⟩,
      by rw [he', envSet_ne _ (by omega)]; exact hP1, by rw [he', envSet_self]⟩
  have h15 : DetSpec (progNatPow rBase rJ2 rP2 sub)
      (fun e => Core8 e ∧ e rP1 = valOfNat P1 ∧ e rBase = valOfNat (l + 2))
      (fun _ e' => Core8 e' ∧ e' rP1 = valOfNat P1 ∧ e' rP2 = valOfNat P2)
      (fun _ => costNatPow (l + 2) (2 * j)) := by
    refine detSpec_weaken (progNatPow_spec rBase rJ2 rP2 sub (l + 2) (2 * j) (Or.inl (by omega)))
      (fun _ h => ⟨h.2.2, h.1.2.2.2.2.2.1⟩) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hP1, _⟩ hp hfr
    have hm := progNatPow_mods rBase rJ2 rP2 sub
    exact ⟨⟨by rw [hfr rL (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h1,
      by rw [hfr rT (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h2,
      by rw [hfr rM (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3,
      by rw [hfr rAExp (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h4,
      by rw [hfr rLamExp (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h5,
      by rw [hfr rJ2 (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h6,
      by rw [hfr rS (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h7,
      by rw [hfr rE (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h8⟩,
      by rw [hfr rP1 (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hP1, hp⟩
  set tauLHS : ℤ := F.re * (P1 : ℤ) * (2 : ℤ) ^ lamExp
  set tauRHS : ℤ := (m : ℤ) * (P2 : ℤ) * (2 : ℤ) ^ F.e
  have h16 : DetSpec (.assign rTauOk (.le (.shiftL (.mul (.var rS) (.var rP1)) (.var rLamExp))
                                          (.shiftL (.mul (.var rM) (.var rP2)) (.var rE))))
      (fun e => Core8 e ∧ e rP1 = valOfNat P1 ∧ e rP2 = valOfNat P2)
      (fun _ e' => e' rT = valOfDyadicMat T ∧ e' rAExp = valOfNat aExp ∧
        IsBoolFlag (e' rTauOk) (Round.tau m T.toMat ≤ Round.tauS l h))
      (fun _ => 20 * K ^ 2) := by
    refine detSpec_weaken (detSpec_assign_const rTauOk _ _
      (fun _ => if tauLHS ≤ tauRHS then .int 1 else .int 0) (20 * K ^ 2)
      (fun e ⟨hC, hP1, hP2⟩ => by
        have hP1' : e rP1 = valOfInt (P1 : ℤ) := hP1
        have hM' : e rM = valOfInt (m : ℤ) := hC.2.2.1
        have hP2' : e rP2 = valOfInt (P2 : ℤ) := hP2
        obtain ⟨hm1, _⟩ := evalExpr_mul_int e (.var rS) (.var rP1) F.re (P1 : ℤ) hC.2.2.2.2.2.2.1 hP1'
        obtain ⟨hs1, _⟩ := evalExpr_shiftL_int e _ (.var rLamExp) _ lamExp hm1 hC.2.2.2.2.1
        obtain ⟨hm2, _⟩ := evalExpr_mul_int e (.var rM) (.var rP2) (m : ℤ) (P2 : ℤ) hM' hP2'
        obtain ⟨hs2, _⟩ := evalExpr_shiftL_int e _ (.var rE) _ F.e hm2 hC.2.2.2.2.2.2.2
        exact (evalExpr_le_int e _ _ tauLHS tauRHS hs1 hs2).1)
      (fun e ⟨hC, hP1, hP2⟩ => by
        have hP1' : e rP1 = valOfInt (P1 : ℤ) := hP1
        have hM' : e rM = valOfInt (m : ℤ) := hC.2.2.1
        have hP2' : e rP2 = valOfInt (P2 : ℤ) := hP2
        obtain ⟨hm1, cm1⟩ := evalExpr_mul_int e (.var rS) (.var rP1) F.re (P1 : ℤ) hC.2.2.2.2.2.2.1 hP1'
        obtain ⟨hs1, cs1⟩ := evalExpr_shiftL_int e _ (.var rLamExp) _ lamExp hm1 hC.2.2.2.2.1
        obtain ⟨hm2, cm2⟩ := evalExpr_mul_int e (.var rM) (.var rP2) (m : ℤ) (P2 : ℤ) hM' hP2'
        obtain ⟨hs2, cs2⟩ := evalExpr_shiftL_int e _ (.var rE) _ F.e hm2 hC.2.2.2.2.2.2.2
        obtain ⟨_, cle⟩ := evalExpr_le_int e _ _ tauLHS tauRHS hs1 hs2
        have hSP1 : (F.re * (P1 : ℤ)).natAbs.size ≤ K := by
          have := int_natAbs_mul_size_le F.re (P1 : ℤ)
          have hp : ((P1 : ℤ)).natAbs.size = P1.size := rfl
          dsimp only [K, b] at *; omega
        have hMP2 : ((m : ℤ) * (P2 : ℤ)).natAbs.size ≤ K := by
          have := int_natAbs_mul_size_le (m : ℤ) (P2 : ℤ)
          have hm0 : ((m : ℤ)).natAbs.size = m.size := rfl
          have hp : ((P2 : ℤ)).natAbs.size = P2.size := rfl
          dsimp only [K, b] at *; omega
        have hLHS_sz : tauLHS.natAbs.size ≤ 2 * K := by
          have h1 := int_natAbs_mul_two_pow_size_le (F.re * (P1 : ℤ)) lamExp
          have h2 : lamExp ≤ K := by dsimp only [K]; omega
          dsimp only [tauLHS]; omega
        have hRHS_sz : tauRHS.natAbs.size ≤ 2 * K := by
          have h1 := int_natAbs_mul_two_pow_size_le ((m : ℤ) * (P2 : ℤ)) F.e
          have h2 : F.e ≤ K := by dsimp only [K, b] at *; omega
          dsimp only [tauRHS]; omega
        rw [cle, cs1, cs2, cm1, cm2]
        simp only [evalExpr, hC.2.2.2.2.2.2.1, hP1', hC.2.2.2.2.1, hM', hP2', hC.2.2.2.2.2.2.2,
          bitLen_valOfInt, bitLen_valOfNat, Int.natAbs_natCast]
        have hFK : F.re.natAbs.size + 2 ≤ K := by dsimp only [K, b] at *; omega
        have hP1K : P1.size + 2 ≤ K := by dsimp only [K]; omega
        have hmK : m.size + 2 ≤ K := by dsimp only [K]; omega
        have hP2K : P2.size + 2 ≤ K := by dsimp only [K]; omega
        have hLamK : lamExp ≤ K := by dsimp only [K]; omega
        have hLamSzK : lamExp.size ≤ K := by dsimp only [K]; omega
        have hEK : F.e ≤ K := by dsimp only [K, b] at *; omega
        have hESzK : F.e.size ≤ K := by dsimp only [K, b] at *; omega
        have hmul1 : (F.re.natAbs.size + 2) * (P1.size + 2) ≤ K * K := Nat.mul_le_mul hFK hP1K
        have hmul2 : (m.size + 2) * (P2.size + 2) ≤ K * K := Nat.mul_le_mul hmK hP2K
        have hK60 : 60 ≤ K := by dsimp only [K]; omega
        nlinarith only [hK60, hFK, hP1K, hmK, hP2K, hLamK, hLamSzK, hEK, hESzK, hSP1, hMP2, hLHS_sz, hRHS_sz, hmul1, hmul2]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨hC, _, _⟩ he' _
    refine ⟨by rw [he', envSet_ne _ (by omega)]; exact hC.2.1,
      by rw [he', envSet_ne _ (by omega)]; exact hC.2.2.2.1, ?_⟩
    rw [he', envSet_self]
    have hFl : IsBoolFlag (if tauLHS ≤ tauRHS then .int 1 else .int 0) (tauLHS ≤ tauRHS) := by
      by_cases hle : tauLHS ≤ tauRHS
      · simp [IsBoolFlag, hle]
      · simp [IsBoolFlag, hle]
    exact hFl.iff (childTau_iff hm T).symm
  have h17 : DetSpec (.assign rOne (.const 1))
      (fun e => e rT = valOfDyadicMat T ∧ e rAExp = valOfNat aExp ∧
        IsBoolFlag (e rTauOk) (Round.tau m T.toMat ≤ Round.tauS l h))
      (fun _ e' => e' rT = valOfDyadicMat T ∧ e' rAExp = valOfNat aExp ∧
        IsBoolFlag (e' rTauOk) (Round.tau m T.toMat ≤ Round.tauS l h) ∧ e' rOne = valOfNat 1)
      (fun _ => 3) := by
    refine detSpec_weaken (detSpec_assign_const rOne (.const 1) _ (fun _ => valOfNat 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨hT, hA, hTau⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hT,
      by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_ne _ (by omega)]; exact hTau, by rw [he', envSet_self]⟩
  have h18 : DetSpec (.assign rBase (.shiftL (.var rOne) (.var rAExp)))
      (fun e => e rT = valOfDyadicMat T ∧ e rAExp = valOfNat aExp ∧
        IsBoolFlag (e rTauOk) (Round.tau m T.toMat ≤ Round.tauS l h) ∧ e rOne = valOfNat 1)
      (fun _ e' => e' rT = valOfDyadicMat T ∧
        IsBoolFlag (e' rTauOk) (Round.tau m T.toMat ≤ Round.tauS l h) ∧
        e' rOne = valOfInt 1 ∧ e' rBase = valOfInt ((2 ^ aExp : ℕ) : ℤ))
      (fun _ => 2 * K) := by
    refine detSpec_weaken (detSpec_assign_const rBase _ _ (fun _ => valOfNat (2 ^ aExp)) (2 * K)
      (fun e ⟨_, hA, _, hO⟩ => by
        have h1 := (evalExpr_shiftL_nat e (.var rOne) (.var rAExp) 1 aExp hO hA).1
        rwa [one_mul] at h1)
      (fun e ⟨_, hA, _, hO⟩ => by
        have hc := (evalExpr_shiftL_nat e (.var rOne) (.var rAExp) 1 aExp hO hA).2
        rw [hc]; simp only [evalExpr, hO, hA, bitLen_valOfNat, nat_size_one]; dsimp only [K]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨hT, _, hTau, hO⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hT,
      by rw [he', envSet_ne _ (by omega)]; exact hTau,
      by rw [he', envSet_ne _ (by omega)]; exact hO, by rw [he', envSet_self]; rfl⟩
  have h19 : DetSpec (progOpNormSqTest rT rOne rBase rOpOk sub)
      (fun e => e rT = valOfDyadicMat T ∧
        IsBoolFlag (e rTauOk) (Round.tau m T.toMat ≤ Round.tauS l h) ∧
        e rOne = valOfInt 1 ∧ e rBase = valOfInt ((2 ^ aExp : ℕ) : ℤ))
      (fun _ e' => IsBoolFlag (e' rTauOk) (Round.tau m T.toMat ≤ Round.tauS l h) ∧
        IsBoolFlag (e' rOpOk) (‖T.toMat‖ ≤ Round.aS l h))
      (fun _ => costOpNormSqTest m b (1 : ℤ).natAbs.size (((2 ^ aExp : ℕ) : ℤ)).natAbs.size) := by
    have h2pos : (0 : ℤ) < ((2 ^ aExp : ℕ) : ℤ) := by positivity
    refine detSpec_weaken (progOpNormSqTest_spec rT rOne rBase rOpOk sub m T 1 ((2 ^ aExp : ℕ) : ℤ)
      (by decide) h2pos (Or.inl (by omega)) (Or.inl (by omega)))
      (fun _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨_, hTau, _, _⟩ hp hfr
    have hm := progOpNormSqTest_mods rT rOne rBase rOpOk sub
    exact ⟨by rw [hfr rTauOk (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact hTau,
      hp.iff (childOpNorm_iff T).symm⟩
  have h20 : DetSpec (.assign dst (.mul (.var rTauOk) (.var rOpOk)))
      (fun e => IsBoolFlag (e rTauOk) (Round.tau m T.toMat ≤ Round.tauS l h) ∧
        IsBoolFlag (e rOpOk) (‖T.toMat‖ ≤ Round.aS l h))
      (fun _ e' => IsBoolFlag (e' dst)
        (‖T.toMat‖ ≤ Round.aS l h ∧ Round.tau m T.toMat ≤ Round.tauS l h))
      (fun _ => 20) := by
    refine detSpec_weaken (detSpec_assign dst (.mul (.var rTauOk) (.var rOpOk)) _)
      (fun _ h => h) ?_ ?_
    · intro e e' ⟨hTau, hOp⟩ he' _
      rw [he', envSet_self]
      rcases hTau.1 with hT1 | hT0 <;> rcases hOp.1 with hO1 | hO0
      · simp only [evalExpr, hT1, hO1, mul_one]
        exact ⟨Or.inl rfl, ⟨fun _ => ⟨hOp.2.mp hO1, hTau.2.mp hT1⟩, fun _ => rfl⟩⟩
      · simp only [evalExpr, hT1, hO0, mul_zero]
        exact ⟨Or.inr rfl, ⟨fun h => absurd h (by decide),
          fun ⟨h1, _⟩ => absurd (hOp.2.mpr h1) (by rw [hO0]; decide)⟩⟩
      · simp only [evalExpr, hT0, hO1, zero_mul]
        exact ⟨Or.inr rfl, ⟨fun h => absurd h (by decide),
          fun ⟨_, h2⟩ => absurd (hTau.2.mpr h2) (by rw [hT0]; decide)⟩⟩
      · simp only [evalExpr, hT0, hO0, mul_zero]
        exact ⟨Or.inr rfl, ⟨fun h => absurd h (by decide),
          fun ⟨h1, _⟩ => absurd (hOp.2.mpr h1) (by rw [hO0]; decide)⟩⟩
    · intro e ⟨hTau, hOp⟩
      rcases hTau.1 with hT | hT <;> rcases hOp.1 with hO | hO <;>
        simp only [evalExpr, hT, hO, Val.bitLen_int, Int.natAbs_one, Int.natAbs_zero,
          nat_size_one, Nat.size_zero] <;> omega
  have hTail :=
    detSpec_seq_frame h12 (detSpec_seq_frame h13 (detSpec_seq_frame h14 (detSpec_seq_frame h15
    (detSpec_seq_frame h16 (detSpec_seq_frame h17 (detSpec_seq_frame h18
    (detSpec_seq_frame h19 h20)))))))
  refine detSpec_weaken hTail (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  have hK60 : 60 ≤ K := by dsimp only [K]; omega
  have hPow1 : costNatPow (l + 1) (2 * j) ≤ 1000 * (l.size + 3) ^ 5 := by
    unfold costNatPow
    set L3 := l.size + 3
    have hL3 : 3 ≤ L3 := by dsimp only [L3]; omega
    have h1 : (2 * j).size + 1 ≤ L3 := by dsimp only [L3]; omega
    have h2 : P1.size + (l + 1).size + (2 * j).size + 4 ≤ 4 * L3 ^ 2 := by
      have hP1' : P1.size ≤ 2 * L3 ^ 2 := hP1_sz
      have h12' : (l + 1).size + (2 * j).size + 4 ≤ 2 * L3 + 1 := by dsimp only [L3]; omega
      nlinarith only [hL3, hP1', h12']
    calc 30 * ((2 * j).size + 1) * (P1.size + (l + 1).size + (2 * j).size + 4) ^ 2
        ≤ 30 * L3 * (4 * L3 ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 30 h1) (Nat.pow_le_pow_left h2 2)
      _ = 480 * L3 ^ 5 := by ring
      _ ≤ 1000 * L3 ^ 5 := Nat.mul_le_mul_right _ (by decide)
  have hPow2 : costNatPow (l + 2) (2 * j) ≤ 1000 * (l.size + 3) ^ 5 := by
    unfold costNatPow
    set L3 := l.size + 3
    have hL3 : 3 ≤ L3 := by dsimp only [L3]; omega
    have h1 : (2 * j).size + 1 ≤ L3 := by dsimp only [L3]; omega
    have h2 : P2.size + (l + 2).size + (2 * j).size + 4 ≤ 4 * L3 ^ 2 := by
      have hP2' : P2.size ≤ 2 * L3 ^ 2 := hP2_sz
      have h12' : (l + 2).size + (2 * j).size + 4 ≤ 2 * L3 + 2 := by dsimp only [L3]; omega
      nlinarith only [hL3, hP2', h12']
    calc 30 * ((2 * j).size + 1) * (P2.size + (l + 2).size + (2 * j).size + 4) ^ 2
        ≤ 30 * L3 * (4 * L3 ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 30 h1) (Nat.pow_le_pow_left h2 2)
      _ = 480 * L3 ^ 5 := by ring
      _ ≤ 1000 * L3 ^ 5 := Nat.mul_le_mul_right _ (by decide)
  have hOp : costOpNormSqTest m b (1 : ℤ).natAbs.size (((2 ^ aExp : ℕ) : ℤ)).natAbs.size ≤
      costOpNormSqTest m T.maxBitLen 1 (20 * l + 41) := by
    have h1sz : (1 : ℤ).natAbs.size = 1 := by decide
    have h2sz : (((2 ^ aExp : ℕ) : ℤ)).natAbs.size = aExp + 1 := by
      rw [Int.natAbs_natCast]; exact nat_size_two_pow aExp
    dsimp only [b]
    exact costOpNormSqTest_mono (m := m) le_rfl (by omega) (by omega)
  have h8K : 8 * K ≤ 4 * K ^ 2 := by nlinarith only [hK60]
  linarith only [hPow1, hPow2, hOp, h8K]

theorem progChildEnvTest_spec (lReg hReg tReg dst base l h m : ℕ)
    (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l + 1) (hm : 0 < m) (T : DyadicMat m)
    (hhReg : OutBlock hReg base 54) (htReg : OutBlock tReg base 54) :
    DetSpec (progChildEnvTest lReg hReg tReg dst base)
      (fun env => env lReg = valOfNat l ∧ env hReg = valOfNat h ∧ env tReg = valOfDyadicMat T)
      (fun _ env' => IsBoolFlag (env' dst)
        (‖T.toMat‖ ≤ Round.aS l h ∧ Round.tau m T.toMat ≤ Round.tauS l h))
      (fun _ => costChildEnvTest m T.maxBitLen l) := by
  unfold progChildEnvTest
  set rL := base
  set rH := base + 1
  set rT := base + 2
  set rM := base + 3
  set rExps := base + 4
  set rAExp := base + 5
  set rLamExp := base + 6
  set rJ2 := base + 7
  set rF := base + 8
  set rS := base + 9
  set rE := base + 10
  set sub := base + 17
  set b := T.maxBitLen
  set j := Depth.kk l + 1 - h
  set aExp := aSqDenExp (Depth.uu l) j
  set lamExp := lamSqDenExp (Depth.uu l) j
  set F := matFnormSqD T
  set K := 2 * m.size + 4 * b + 2 * (l.size + 3) ^ 2 + 20 * l + 60
  set M_dy := 1 + 2 * m + m * m * (3 * b + 8)
  have hLenT : (valOfDyadicMat T).bitLen ≤ M_dy := bitLen_valOfDyadicMat_bound_aux T le_rfl
  have hh_ne_rL : hReg ≠ rL := outBlock_ne_inBlock hhReg ⟨by omega, by omega⟩
  have ht_ne_rL : tReg ≠ rL := outBlock_ne_inBlock htReg ⟨by omega, by omega⟩
  have ht_ne_rH : tReg ≠ rH := outBlock_ne_inBlock htReg ⟨by omega, by omega⟩
  have hk_sz : Depth.kk l ≤ l.size := kk_le_size l
  have hj_le : j ≤ Depth.kk l + 1 := Nat.sub_le _ _
  have hj_sz : j ≤ l.size + 1 := by omega
  have hl1_sz : (l + 1).size ≤ l.size + 1 := nat_size_succ_le l
  have hLam_le : lamExp ≤ 20 * l + 40 := lamSqDenExp_le hl hj_le
  have hA_le : aExp ≤ 20 * l + 40 := le_trans (aSqDenExp_le_lamSqDenExp _ _) hLam_le
  have hLam_sz : lamExp.size ≤ 20 * l + 40 := le_trans (nat_size_le_self _) hLam_le
  have hA_sz : aExp.size ≤ 20 * l + 40 := le_trans (nat_size_le_self _) hA_le
  have hFcb : F.coordBitLen ≤ 2 * m.size + 4 * b + 2 := matFnormSqD_coordBitLen_le T
  have hF_bl : (valOfDyadicC F).bitLen ≤ 3 * (2 * m.size + 4 * b + 2) + 7 :=
    le_trans (bitLen_valOfDyadicC_le F) (by omega)
  have hls : l.size ≤ l := nat_size_le_self l
  have hhs : h.size ≤ l.size + 1 := by
    have : h ≤ l + 1 := by omega
    exact le_trans (nat_size_mono this) hl1_sz
  have hExps_bl : (valOfTriple (valOfNat aExp) (valOfNat lamExp) (valOfNat j)).bitLen ≤ 3 * K := by
    rw [bitLen_valOfTriple, bitLen_valOfNat, bitLen_valOfNat, bitLen_valOfNat]
    have hjs : j.size ≤ l.size + 1 := le_trans (nat_size_le_self j) hj_sz
    dsimp only [K]; omega
  have hK60_top : 60 ≤ K := by dsimp only [K]; omega
  have hF_K : (valOfDyadicC F).bitLen ≤ 3 * K := by dsimp only [K]; omega
  -- Step 1..4: copy inputs and read m
  have h1 : DetSpec (.assign rL (.var lReg))
      (fun e => e lReg = valOfNat l ∧ e hReg = valOfNat h ∧ e tReg = valOfDyadicMat T)
      (fun _ e' => e' rL = valOfNat l ∧ e' hReg = valOfNat h ∧ e' tReg = valOfDyadicMat T)
      (fun _ => K) := by
    refine detSpec_weaken (detSpec_assign_const rL (.var lReg) _ (fun _ => valOfNat l) K
      (fun e h => by simp [evalExpr, h.1])
      (fun e h => by simp [evalExpr, h.1, bitLen_valOfNat]; dsimp only [K]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨_, h2, h3⟩ he' _
    exact ⟨by rw [he', envSet_self], by rw [he', envSet_ne _ hh_ne_rL]; exact h2,
      by rw [he', envSet_ne _ ht_ne_rL]; exact h3⟩
  have h2 : DetSpec (.assign rH (.var hReg))
      (fun e => e rL = valOfNat l ∧ e hReg = valOfNat h ∧ e tReg = valOfDyadicMat T)
      (fun _ e' => e' rL = valOfNat l ∧ e' rH = valOfNat h ∧ e' tReg = valOfDyadicMat T)
      (fun _ => K) := by
    refine detSpec_weaken (detSpec_assign_const rH (.var hReg) _ (fun _ => valOfNat h) K
      (fun e h => by simp [evalExpr, h.2.1])
      (fun e h => by simp [evalExpr, h.2.1, bitLen_valOfNat]; dsimp only [K]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _, h3⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1, by rw [he', envSet_self],
      by rw [he', envSet_ne _ ht_ne_rH]; exact h3⟩
  have h3 : DetSpec (.assign rT (.var tReg))
      (fun e => e rL = valOfNat l ∧ e rH = valOfNat h ∧ e tReg = valOfDyadicMat T)
      (fun _ e' => e' rL = valOfNat l ∧ e' rH = valOfNat h ∧ e' rT = valOfDyadicMat T)
      (fun _ => M_dy) := by
    refine detSpec_weaken (detSpec_assign_const rT (.var tReg) _ (fun _ => valOfDyadicMat T) M_dy
      (fun e h => by simp [evalExpr, h.2.2])
      (fun e h => by simp [evalExpr, h.2.2]; exact hLenT))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, _⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2, by rw [he', envSet_self]⟩
  have h4 : DetSpec (.assign rM (.len (.var rT)))
      (fun e => e rL = valOfNat l ∧ e rH = valOfNat h ∧ e rT = valOfDyadicMat T)
      (fun _ e' => e' rL = valOfNat l ∧ e' rH = valOfNat h ∧ e' rT = valOfDyadicMat T ∧
        e' rM = valOfNat m)
      (fun _ => 2 * M_dy) := by
    refine detSpec_weaken (detSpec_assign_const rM (.len (.var rT)) _ (fun _ => valOfNat m) (2 * M_dy)
      (fun e h => (evalExpr_len_valOfDyadicMat T e (.var rT) h.2.2).1)
      (fun e h => by
        have hc := (evalExpr_len_valOfDyadicMat T e (.var rT) h.2.2).2
        rw [hc]
        change (e rT).bitLen + (valOfDyadicMat T).bitLen ≤ 2 * M_dy
        rw [h.2.2]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3, by rw [he', envSet_self]⟩
  -- Step 5: compute exponents
  have h5 : DetSpec (progChildEnvExps rL rH rExps sub)
      (fun e => e rL = valOfNat l ∧ e rH = valOfNat h ∧ e rT = valOfDyadicMat T ∧ e rM = valOfNat m)
      (fun _ e' => e' rL = valOfNat l ∧ e' rT = valOfDyadicMat T ∧ e' rM = valOfNat m ∧
        e' rExps = valOfTriple (valOfNat aExp) (valOfNat lamExp) (valOfNat j))
      (fun _ => costChildEnvExps l) := by
    refine detSpec_weaken (progChildEnvExps_spec rL rH rExps sub l h hl hh (Or.inl (by omega)))
      (fun _ h => ⟨h.1, h.2.1⟩) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _, h3, h4⟩ hp hfr
    have hm := progChildEnvExps_mods rL rH rExps sub
    exact ⟨by rw [hfr rL (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h1,
      by rw [hfr rT (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3,
      by rw [hfr rM (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h4, hp⟩
  -- Step 6..8: unpack aExp, lamExp, 2*j
  have h6 : DetSpec (.assign rAExp (.get (.var rExps) (.const 0)))
      (fun e => e rL = valOfNat l ∧ e rT = valOfDyadicMat T ∧ e rM = valOfNat m ∧
        e rExps = valOfTriple (valOfNat aExp) (valOfNat lamExp) (valOfNat j))
      (fun _ e' => e' rL = valOfNat l ∧ e' rT = valOfDyadicMat T ∧ e' rM = valOfNat m ∧
        e' rExps = valOfTriple (valOfNat aExp) (valOfNat lamExp) (valOfNat j) ∧
        e' rAExp = valOfNat aExp)
      (fun _ => 7 * K) := by
    refine detSpec_weaken (detSpec_assign_const rAExp _ _ (fun _ => valOfNat aExp) (7 * K)
      (fun e h => (evalExpr_get_valOfTriple_0 e (.var rExps) _ _ _ h.2.2.2).1)
      (fun e h => by
        have hc := (evalExpr_get_valOfTriple_0 e (.var rExps) _ _ _ h.2.2.2).2
        rw [hc]; simp only [evalExpr, h.2.2.2]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4, by rw [he', envSet_self]⟩
  have h7 : DetSpec (.assign rLamExp (.get (.var rExps) (.const 1)))
      (fun e => e rL = valOfNat l ∧ e rT = valOfDyadicMat T ∧ e rM = valOfNat m ∧
        e rExps = valOfTriple (valOfNat aExp) (valOfNat lamExp) (valOfNat j) ∧
        e rAExp = valOfNat aExp)
      (fun _ e' => e' rL = valOfNat l ∧ e' rT = valOfDyadicMat T ∧ e' rM = valOfNat m ∧
        e' rExps = valOfTriple (valOfNat aExp) (valOfNat lamExp) (valOfNat j) ∧
        e' rAExp = valOfNat aExp ∧ e' rLamExp = valOfNat lamExp)
      (fun _ => 7 * K) := by
    refine detSpec_weaken (detSpec_assign_const rLamExp _ _ (fun _ => valOfNat lamExp) (7 * K)
      (fun e h => (evalExpr_get_valOfTriple_1 e (.var rExps) _ _ _ h.2.2.2.1).1)
      (fun e h => by
        have hc := (evalExpr_get_valOfTriple_1 e (.var rExps) _ _ _ h.2.2.2.1).2
        rw [hc]; simp only [evalExpr, h.2.2.2.1]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self]⟩
  have h8 : DetSpec (.assign rJ2 (.add (.get (.var rExps) (.const 2)) (.get (.var rExps) (.const 2))))
      (fun e => e rL = valOfNat l ∧ e rT = valOfDyadicMat T ∧ e rM = valOfNat m ∧
        e rExps = valOfTriple (valOfNat aExp) (valOfNat lamExp) (valOfNat j) ∧
        e rAExp = valOfNat aExp ∧ e rLamExp = valOfNat lamExp)
      (fun _ e' => e' rL = valOfNat l ∧ e' rT = valOfDyadicMat T ∧ e' rM = valOfNat m ∧
        e' rAExp = valOfNat aExp ∧ e' rLamExp = valOfNat lamExp ∧ e' rJ2 = valOfNat (2 * j))
      (fun _ => 16 * K) := by
    refine detSpec_weaken (detSpec_assign_const rJ2 _ _ (fun _ => valOfNat (2 * j)) (16 * K)
      (fun e h => by
        obtain ⟨hg, _⟩ := evalExpr_get_valOfTriple_2 e (.var rExps) _ _ _ h.2.2.2.1
        have ha := (evalExpr_add_nat e _ _ j j hg hg).1
        rwa [← two_mul] at ha)
      (fun e h => by
        obtain ⟨hg, cg⟩ := evalExpr_get_valOfTriple_2 e (.var rExps) _ _ _ h.2.2.2.1
        obtain ⟨_, ca⟩ := evalExpr_add_nat e _ _ j j hg hg
        have hjs : j.size ≤ l.size + 1 := le_trans (nat_size_le_self j) hj_sz
        have hjs_K : j.size ≤ K := by dsimp only [K]; omega
        rw [ca, cg]; simp only [evalExpr, h.2.2.2.1, bitLen_valOfNat]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, _, h5, h6⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6, by rw [he', envSet_self]⟩
  -- Step 9..11: matFnormSqD T, extract S and E
  have h9 : DetSpec (progMatFnormSqD rT rF sub)
      (fun e => e rL = valOfNat l ∧ e rT = valOfDyadicMat T ∧ e rM = valOfNat m ∧
        e rAExp = valOfNat aExp ∧ e rLamExp = valOfNat lamExp ∧ e rJ2 = valOfNat (2 * j))
      (fun _ e' => e' rL = valOfNat l ∧ e' rT = valOfDyadicMat T ∧ e' rM = valOfNat m ∧
        e' rAExp = valOfNat aExp ∧ e' rLamExp = valOfNat lamExp ∧ e' rJ2 = valOfNat (2 * j) ∧
        e' rF = valOfDyadicC F)
      (fun _ => costMatFnormSqD m b) := by
    refine detSpec_weaken (progMatFnormSqD_spec rT rF sub m T)
      (fun _ h => h.2.1) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5, h6⟩ hp hfr
    have hm := progMatFnormSqD_mods rT rF sub
    exact ⟨by rw [hfr rL (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h1,
      by rw [hfr rT (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h2,
      by rw [hfr rM (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h3,
      by rw [hfr rAExp (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h4,
      by rw [hfr rLamExp (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h5,
      by rw [hfr rJ2 (not_mem_of_mods_inBlock hm (by omega) (Or.inl (by omega)))]; exact h6, hp⟩
  have h10 : DetSpec (.assign rS (.get (.var rF) (.const 0)))
      (fun e => e rL = valOfNat l ∧ e rT = valOfDyadicMat T ∧ e rM = valOfNat m ∧
        e rAExp = valOfNat aExp ∧ e rLamExp = valOfNat lamExp ∧ e rJ2 = valOfNat (2 * j) ∧
        e rF = valOfDyadicC F)
      (fun _ e' => e' rL = valOfNat l ∧ e' rT = valOfDyadicMat T ∧ e' rM = valOfNat m ∧
        e' rAExp = valOfNat aExp ∧ e' rLamExp = valOfNat lamExp ∧ e' rJ2 = valOfNat (2 * j) ∧
        e' rF = valOfDyadicC F ∧ e' rS = valOfInt F.re)
      (fun _ => 7 * K) := by
    refine detSpec_weaken (detSpec_assign_const rS _ _ (fun _ => valOfInt F.re) (7 * K)
      (fun e h => (evalExpr_get_valOfDyadicC_0 e (.var rF) F h.2.2.2.2.2.2).1)
      (fun e h => by
        have hc := (evalExpr_get_valOfDyadicC_0 e (.var rF) F h.2.2.2.2.2.2).2
        rw [hc]; simp only [evalExpr, h.2.2.2.2.2.2]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5, h6, h7⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6,
      by rw [he', envSet_ne _ (by omega)]; exact h7, by rw [he', envSet_self]⟩
  have h11 : DetSpec (.assign rE (.get (.var rF) (.const 2)))
      (fun e => e rL = valOfNat l ∧ e rT = valOfDyadicMat T ∧ e rM = valOfNat m ∧
        e rAExp = valOfNat aExp ∧ e rLamExp = valOfNat lamExp ∧ e rJ2 = valOfNat (2 * j) ∧
        e rF = valOfDyadicC F ∧ e rS = valOfInt F.re)
      (fun _ e' => e' rL = valOfNat l ∧ e' rT = valOfDyadicMat T ∧ e' rM = valOfNat m ∧
        e' rAExp = valOfNat aExp ∧ e' rLamExp = valOfNat lamExp ∧ e' rJ2 = valOfNat (2 * j) ∧
        e' rS = valOfInt F.re ∧ e' rE = valOfNat F.e)
      (fun _ => 7 * K) := by
    refine detSpec_weaken (detSpec_assign_const rE _ _ (fun _ => valOfNat F.e) (7 * K)
      (fun e h => (evalExpr_get_valOfDyadicC_2 e (.var rF) F h.2.2.2.2.2.2.1).1)
      (fun e h => by
        have hc := (evalExpr_get_valOfDyadicC_2 e (.var rF) F h.2.2.2.2.2.2.1).2
        rw [hc]; simp only [evalExpr, h.2.2.2.2.2.2.1]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5, h6, _, h8⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6,
      by rw [he', envSet_ne _ (by omega)]; exact h8, by rw [he', envSet_self]⟩
  have hTail := progChildEnvTest_tail_spec dst base l h m hl hh hm T
  have hAll :=
    detSpec_seq_frame h1 (detSpec_seq_frame h2 (detSpec_seq_frame h3 (detSpec_seq_frame h4
    (detSpec_seq_frame h5 (detSpec_seq_frame h6 (detSpec_seq_frame h7 (detSpec_seq_frame h8
    (detSpec_seq_frame h9 (detSpec_seq_frame h10 (detSpec_seq_frame h11 hTail))))))))))
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costChildEnvTest
  dsimp only
  have hMdy3 : 3 * M_dy ≤ 20 * (m + 1) ^ 2 * (3 * T.maxBitLen + 8) := by
    dsimp only [M_dy, b]; nlinarith only []
  have h46K : 46 * K ≤ 6 * K ^ 2 := by nlinarith only [hK60_top]
  dsimp only [b, K] at h46K ⊢
  linarith only [hMdy3, h46K]

/-- Specialization of `progChildEnvTest_spec` to a dyadic child target at height `h` of `Round.shp l`. -/
theorem progChildEnvTest_shp_spec (lReg hReg tReg dst base l h : ℕ)
    (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l + 1) (T : DyadicMat ((Round.shp l).dim h))
    (hhReg : OutBlock hReg base 54) (htReg : OutBlock tReg base 54) :
    DetSpec (progChildEnvTest lReg hReg tReg dst base)
      (fun env => env lReg = valOfNat l ∧ env hReg = valOfNat h ∧ env tReg = valOfDyadicMat T)
      (fun _ env' => IsBoolFlag (env' dst)
        (‖T.toMat‖ ≤ Round.aS l h ∧ Round.tau ((Round.shp l).dim h) T.toMat ≤ Round.tauS l h))
      (fun _ => costChildEnvTest ((Round.shp l).dim h) T.maxBitLen l) :=
  progChildEnvTest_spec lReg hReg tReg dst base l h ((Round.shp l).dim h) hl hh
    (Graded.Sec5.dim_pos (Round.shp l) h) T hhReg htReg

end Graded.CompileV3
