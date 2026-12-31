import GradedSynthesis.Closures.BitMachine.Language.BitLib
import GradedSynthesis.Closures.BitMachine.Compiler.BlockAndSine

/-!
# Certified `BitWhile` dyadic complex arithmetic, dyadic matrices, and `2 sin(π / 6434)`

Provides composable, register-framed `BitWhile.DetProg` subroutines with proved `DetSpec`
correctness, exact semantic preservation, explicit numerator/exponent bit-length bounds, and
explicit polynomial bit-cost bounds:

* Scalar `DyadicC` operations: `addD`, `subD`, `mulD`, `conjD`, `alignD`, `scalePow2D`,
  `normSqD`, and their certified programs `progAddD`, `progSubD`, `progMulD`, `progConjD`,
  `progAlignD`, `progScalePow2D`, `progNormSqD`.
* Square `DyadicMat N` operations: `matAddD`, `matSubD`, `matTransposeD`, `matConjTransD`,
  `matMaxExp`, `matAlignToD`, `matAlignD`, `matMulD`, `matFnormSqD`, and their certified
  programs `progMatAddD`, `progMatSubD`, `progMatTransposeD`, `progMatConjTransD`,
  `progMatAlignToD`, `progMatAlignD`, `progMatMulD`, `progMatFnormSqD`.
* Deterministic zero-GCD common-denominator evaluation of `CompilerMath.twoSinNum p` and
  `CompilerMath.twoSinExp p` in `O((p + 2)^6)` bit operations (`progApproxTwoSin`).
-/

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Graded.BitWhile

/-! ### Section 1: Additional `evalExpr` compositional lemmas -/

lemma evalExpr_div_int (env : ℕ → Val) (e₁ e₂ : Expr) (z₁ z₂ : ℤ)
    (h₁ : (evalExpr env e₁).1 = valOfInt z₁) (h₂ : (evalExpr env e₂).1 = valOfInt z₂) :
    (evalExpr env (.div e₁ e₂)).1 = valOfInt (z₁ / z₂) ∧
    (evalExpr env (.div e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfInt z₁).bitLen * (valOfInt z₂).bitLen := by
  simp [evalExpr, h₁, h₂, valOfInt]

lemma evalExpr_shiftL_int (env : ℕ → Val) (e₁ e₂ : Expr) (z : ℤ) (k : ℕ)
    (h₁ : (evalExpr env e₁).1 = valOfInt z) (h₂ : (evalExpr env e₂).1 = valOfNat k) :
    (evalExpr env (.shiftL e₁ e₂)).1 = valOfInt (z * (2 : ℤ) ^ k) ∧
    (evalExpr env (.shiftL e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfInt z).bitLen + k + 1 := by
  simp [evalExpr, h₁, h₂, valOfInt, valOfNat]

lemma evalExpr_le_int (env : ℕ → Val) (e₁ e₂ : Expr) (z₁ z₂ : ℤ)
    (h₁ : (evalExpr env e₁).1 = valOfInt z₁) (h₂ : (evalExpr env e₂).1 = valOfInt z₂) :
    (evalExpr env (.le e₁ e₂)).1 = (if z₁ ≤ z₂ then .int 1 else .int 0) ∧
    (evalExpr env (.le e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfInt z₁).bitLen + (valOfInt z₂).bitLen := by
  simp [evalExpr, h₁, h₂, valOfInt]

lemma evalExpr_le_nat (env : ℕ → Val) (e₁ e₂ : Expr) (a b : ℕ)
    (h₁ : (evalExpr env e₁).1 = valOfNat a) (h₂ : (evalExpr env e₂).1 = valOfNat b) :
    (evalExpr env (.le e₁ e₂)).1 = (if a ≤ b then .int 1 else .int 0) ∧
    (evalExpr env (.le e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfNat a).bitLen + (valOfNat b).bitLen := by
  simp [evalExpr, h₁, h₂, valOfNat]

lemma evalExpr_sub_nat (env : ℕ → Val) (e₁ e₂ : Expr) (a b : ℕ) (hba : b ≤ a)
    (h₁ : (evalExpr env e₁).1 = valOfNat a) (h₂ : (evalExpr env e₂).1 = valOfNat b) :
    (evalExpr env (.sub e₁ e₂)).1 = valOfNat (a - b) ∧
    (evalExpr env (.sub e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfNat a).bitLen + (valOfNat b).bitLen := by
  have hcast : ((a : ℤ) - (b : ℤ)) = ((a - b : ℕ) : ℤ) := (Int.ofNat_sub hba).symm
  simp [evalExpr, h₁, h₂, valOfNat, hcast]

lemma evalExpr_add_nat (env : ℕ → Val) (e₁ e₂ : Expr) (a b : ℕ)
    (h₁ : (evalExpr env e₁).1 = valOfNat a) (h₂ : (evalExpr env e₂).1 = valOfNat b) :
    (evalExpr env (.add e₁ e₂)).1 = valOfNat (a + b) ∧
    (evalExpr env (.add e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfNat a).bitLen + (valOfNat b).bitLen := by
  simp [evalExpr, h₁, h₂, valOfNat]

lemma evalExpr_eTriple (env : ℕ → Val) (e₁ e₂ e₃ : Expr) (v₁ v₂ v₃ : Val)
    (h₁ : (evalExpr env e₁).1 = v₁) (h₂ : (evalExpr env e₂).1 = v₂)
    (h₃ : (evalExpr env e₃).1 = v₃) :
    (evalExpr env (eTriple e₁ e₂ e₃)).1 = valOfTriple v₁ v₂ v₃ ∧
    (evalExpr env (eTriple e₁ e₂ e₃)).2 =
      (evalExpr env e₁).2 + (evalExpr env e₂).2 + (evalExpr env e₃).2 +
      3 * v₁.bitLen + 2 * v₂.bitLen + v₃.bitLen + 7 := by
  unfold eTriple valOfTriple
  have h0 : (evalExpr env .emptyArr).1 = .arr [] := rfl
  obtain ⟨hv1, hc1⟩ := evalExpr_push_arr env .emptyArr e₁ [] h0
  rw [h₁] at hv1 hc1
  obtain ⟨hv2, hc2⟩ := evalExpr_push_arr env (.push .emptyArr e₁) e₂ [v₁] hv1
  rw [h₂] at hv2 hc2
  obtain ⟨hv3, hc3⟩ := evalExpr_push_arr env (.push (.push .emptyArr e₁) e₂) e₃ [v₁, v₂] hv2
  rw [h₃] at hv3 hc3
  refine ⟨hv3, ?_⟩
  rw [hc3, hc2, hc1]
  simp only [evalExpr, Val.bitLen_arr, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons]
  omega

lemma evalExpr_get_valOfDyadicC_0 (env : ℕ → Val) (e : Expr) (x : DyadicC)
    (hx : (evalExpr env e).1 = valOfDyadicC x) :
    (evalExpr env (.get e (.const 0))).1 = valOfInt x.re ∧
    (evalExpr env (.get e (.const 0))).2 = (evalExpr env e).2 + (valOfDyadicC x).bitLen + 4 := by
  unfold valOfDyadicC valOfTriple at hx ⊢
  have h0 : (evalExpr env (.const 0)).1 = valOfNat 0 := rfl
  obtain ⟨hv, hc⟩ := evalExpr_get_arr env e (.const 0) [valOfInt x.re, valOfInt x.im, valOfNat x.e] 0 hx h0
  refine ⟨hv, ?_⟩
  rw [hc]
  simp only [evalExpr, bitLen_valOfNat, Nat.size_zero, Int.natAbs_zero, zero_add]
  omega

lemma evalExpr_get_valOfDyadicC_1 (env : ℕ → Val) (e : Expr) (x : DyadicC)
    (hx : (evalExpr env e).1 = valOfDyadicC x) :
    (evalExpr env (.get e (.const 1))).1 = valOfInt x.im ∧
    (evalExpr env (.get e (.const 1))).2 = (evalExpr env e).2 + (valOfDyadicC x).bitLen + 6 := by
  unfold valOfDyadicC valOfTriple at hx ⊢
  have h1 : (evalExpr env (.const 1)).1 = valOfNat 1 := rfl
  obtain ⟨hv, hc⟩ := evalExpr_get_arr env e (.const 1) [valOfInt x.re, valOfInt x.im, valOfNat x.e] 1 hx h1
  refine ⟨hv, ?_⟩
  rw [hc]
  have h1s : (1 : ℕ).size = 1 := nat_size_one
  have h1a : (1 : ℤ).natAbs = 1 := rfl
  simp only [evalExpr, bitLen_valOfNat, h1a, h1s]
  omega

lemma evalExpr_get_valOfDyadicC_2 (env : ℕ → Val) (e : Expr) (x : DyadicC)
    (hx : (evalExpr env e).1 = valOfDyadicC x) :
    (evalExpr env (.get e (.const 2))).1 = valOfNat x.e ∧
    (evalExpr env (.get e (.const 2))).2 = (evalExpr env e).2 + (valOfDyadicC x).bitLen + 8 := by
  unfold valOfDyadicC valOfTriple at hx ⊢
  have h2 : (evalExpr env (.const 2)).1 = valOfNat 2 := rfl
  obtain ⟨hv, hc⟩ := evalExpr_get_arr env e (.const 2) [valOfInt x.re, valOfInt x.im, valOfNat x.e] 2 hx h2
  refine ⟨hv, ?_⟩
  rw [hc]
  have h2s : (2 : ℕ).size = 2 := nat_size_two
  have h2a : (2 : ℤ).natAbs = 2 := rfl
  simp only [evalExpr, bitLen_valOfNat, h2a, h2s]
  omega

lemma evalExpr_get_valOfDyadicMat {N : ℕ} (M : DyadicMat N)
    (env : ℕ → Val) (a i : Expr) {k : ℕ} (hk : k < N)
    (ha : (evalExpr env a).1 = valOfDyadicMat M) (hi : (evalExpr env i).1 = valOfNat k) :
    (evalExpr env (.get a i)).1 = valOfFinVec valOfDyadicC (M ⟨k, hk⟩) ∧
    (evalExpr env (.get a i)).2 = (evalExpr env a).2 + (evalExpr env i).2 +
      (valOfDyadicMat M).bitLen + (valOfNat k).bitLen :=
  evalExpr_get_valOfFinVec (fun r : Fin N => valOfFinVec valOfDyadicC (M r)) id env a i hk ha hi

lemma evalExpr_len_valOfDyadicMat {N : ℕ} (M : DyadicMat N)
    (env : ℕ → Val) (a : Expr) (ha : (evalExpr env a).1 = valOfDyadicMat M) :
    (evalExpr env (.len a)).1 = valOfNat N ∧
    (evalExpr env (.len a)).2 = (evalExpr env a).2 + (valOfDyadicMat M).bitLen :=
  evalExpr_len_valOfFinVec (fun r : Fin N => valOfFinVec valOfDyadicC (M r)) id env a ha

lemma int_natAbs_mul_two_pow_size_le (z : ℤ) (k : ℕ) :
    (z * (2 : ℤ) ^ k).natAbs.size ≤ z.natAbs.size + k := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  change (z.natAbs * 2 ^ k).size ≤ z.natAbs.size + k
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right (nat_lt_two_pow_size z.natAbs) (by positivity)

lemma dyadicC_re_size_le (x : DyadicC) : x.re.natAbs.size + 1 ≤ x.coordBitLen :=
  le_max_left _ _

lemma dyadicC_im_size_le (x : DyadicC) : x.im.natAbs.size + 1 ≤ x.coordBitLen :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma dyadicC_e_le (x : DyadicC) : x.e + 1 ≤ x.coordBitLen :=
  le_trans (le_max_right _ _) (le_max_right _ _)

lemma dyadicC_e_size_le (x : DyadicC) : x.e.size + 1 ≤ x.coordBitLen :=
  le_trans (Nat.add_le_add_right (nat_size_le_self x.e) 1) (dyadicC_e_le x)

/-! ### Section 3: Pure complex dyadic operations and semantic / size theorems -/

/-- Exact complex dyadic addition aligning to `max x.e y.e`. -/
def addD (x y : DyadicC) : DyadicC :=
  if x.e ≤ y.e then
    let s := y.e - x.e
    ⟨x.re * (2 : ℤ) ^ s + y.re, x.im * (2 : ℤ) ^ s + y.im, y.e⟩
  else
    let s := x.e - y.e
    ⟨x.re + y.re * (2 : ℤ) ^ s, x.im + y.im * (2 : ℤ) ^ s, x.e⟩

/-- Exact complex dyadic subtraction aligning to `max x.e y.e`. -/
def subD (x y : DyadicC) : DyadicC :=
  if x.e ≤ y.e then
    let s := y.e - x.e
    ⟨x.re * (2 : ℤ) ^ s - y.re, x.im * (2 : ℤ) ^ s - y.im, y.e⟩
  else
    let s := x.e - y.e
    ⟨x.re - y.re * (2 : ℤ) ^ s, x.im - y.im * (2 : ℤ) ^ s, x.e⟩

/-- Exact complex dyadic multiplication `(x.re + i x.im)(y.re + i y.im) / 2^(x.e + y.e)`. -/
def mulD (x y : DyadicC) : DyadicC :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re, x.e + y.e⟩

/-- Exact complex dyadic conjugation. -/
def conjD (x : DyadicC) : DyadicC :=
  ⟨x.re, -x.im, x.e⟩

/-- Align a complex dyadic number to target exponent `E` (no-op when `E < x.e`). -/
def alignD (x : DyadicC) (E : ℕ) : DyadicC :=
  if x.e ≤ E then
    let s := E - x.e
    ⟨x.re * (2 : ℤ) ^ s, x.im * (2 : ℤ) ^ s, E⟩
  else x

/-- Exact scaling of a complex dyadic number by `2 ^ k` for `k : ℤ`. -/
def scalePow2D (x : DyadicC) (k : ℤ) : DyadicC :=
  if 0 ≤ k then
    ⟨x.re * (2 : ℤ) ^ k.toNat, x.im * (2 : ℤ) ^ k.toNat, x.e⟩
  else
    ⟨x.re, x.im, x.e + (-k).toNat⟩

/-- Exact squared modulus `‖x‖²` as a nonnegative real `DyadicC`. -/
def normSqD (x : DyadicC) : DyadicC :=
  ⟨x.re * x.re + x.im * x.im, 0, 2 * x.e⟩

private lemma two_pow_ne_zero_C (n : ℕ) : (2 : ℂ) ^ n ≠ 0 :=
  pow_ne_zero n (by norm_num)

lemma addD_toComplex (x y : DyadicC) : (addD x y).toComplex = x.toComplex + y.toComplex := by
  unfold addD DyadicC.toComplex
  split_ifs with h
  · have hp : (2 : ℂ) ^ y.e = (2 : ℂ) ^ x.e * (2 : ℂ) ^ (y.e - x.e) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    have h1 : (2 : ℂ) ^ x.e ≠ 0 := two_pow_ne_zero_C _
    have h2 : (2 : ℂ) ^ (y.e - x.e) ≠ 0 := two_pow_ne_zero_C _
    rw [hp]; push_cast; field_simp [h1, h2]; ring
  · have h' : y.e ≤ x.e := by omega
    have hp : (2 : ℂ) ^ x.e = (2 : ℂ) ^ y.e * (2 : ℂ) ^ (x.e - y.e) := by
      rw [← pow_add, Nat.add_sub_of_le h']
    have h1 : (2 : ℂ) ^ y.e ≠ 0 := two_pow_ne_zero_C _
    have h2 : (2 : ℂ) ^ (x.e - y.e) ≠ 0 := two_pow_ne_zero_C _
    rw [hp]; push_cast; field_simp [h1, h2]; ring

lemma addD_e (x y : DyadicC) : (addD x y).e = max x.e y.e := by
  unfold addD; split_ifs with h <;> dsimp only <;> omega

lemma addD_coordBitLen_le (x y : DyadicC) :
    (addD x y).coordBitLen ≤ x.coordBitLen + y.coordBitLen := by
  unfold addD DyadicC.coordBitLen
  have hxr := dyadicC_re_size_le x; have hxi := dyadicC_im_size_le x; have hxe := dyadicC_e_le x
  have hyr := dyadicC_re_size_le y; have hyi := dyadicC_im_size_le y; have hye := dyadicC_e_le y
  split_ifs with h
  · have hr := int_natAbs_add_size_le (x.re * (2 : ℤ) ^ (y.e - x.e)) y.re
    have hr' := int_natAbs_mul_two_pow_size_le x.re (y.e - x.e)
    have hi := int_natAbs_add_size_le (x.im * (2 : ℤ) ^ (y.e - x.e)) y.im
    have hi' := int_natAbs_mul_two_pow_size_le x.im (y.e - x.e)
    simp only [max_le_iff]; omega
  · have hr := int_natAbs_add_size_le x.re (y.re * (2 : ℤ) ^ (x.e - y.e))
    have hr' := int_natAbs_mul_two_pow_size_le y.re (x.e - y.e)
    have hi := int_natAbs_add_size_le x.im (y.im * (2 : ℤ) ^ (x.e - y.e))
    have hi' := int_natAbs_mul_two_pow_size_le y.im (x.e - y.e)
    simp only [max_le_iff]; omega

lemma subD_toComplex (x y : DyadicC) : (subD x y).toComplex = x.toComplex - y.toComplex := by
  unfold subD DyadicC.toComplex
  split_ifs with h
  · have hp : (2 : ℂ) ^ y.e = (2 : ℂ) ^ x.e * (2 : ℂ) ^ (y.e - x.e) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    have h1 : (2 : ℂ) ^ x.e ≠ 0 := two_pow_ne_zero_C _
    have h2 : (2 : ℂ) ^ (y.e - x.e) ≠ 0 := two_pow_ne_zero_C _
    rw [hp]; push_cast; field_simp [h1, h2]; ring
  · have h' : y.e ≤ x.e := by omega
    have hp : (2 : ℂ) ^ x.e = (2 : ℂ) ^ y.e * (2 : ℂ) ^ (x.e - y.e) := by
      rw [← pow_add, Nat.add_sub_of_le h']
    have h1 : (2 : ℂ) ^ y.e ≠ 0 := two_pow_ne_zero_C _
    have h2 : (2 : ℂ) ^ (x.e - y.e) ≠ 0 := two_pow_ne_zero_C _
    rw [hp]; push_cast; field_simp [h1, h2]; ring

lemma subD_e (x y : DyadicC) : (subD x y).e = max x.e y.e := by
  unfold subD; split_ifs with h <;> dsimp only <;> omega

lemma subD_coordBitLen_le (x y : DyadicC) :
    (subD x y).coordBitLen ≤ x.coordBitLen + y.coordBitLen := by
  unfold subD DyadicC.coordBitLen
  have hxr := dyadicC_re_size_le x; have hxi := dyadicC_im_size_le x; have hxe := dyadicC_e_le x
  have hyr := dyadicC_re_size_le y; have hyi := dyadicC_im_size_le y; have hye := dyadicC_e_le y
  split_ifs with h
  · have hr := int_natAbs_sub_size_le (x.re * (2 : ℤ) ^ (y.e - x.e)) y.re
    have hr' := int_natAbs_mul_two_pow_size_le x.re (y.e - x.e)
    have hi := int_natAbs_sub_size_le (x.im * (2 : ℤ) ^ (y.e - x.e)) y.im
    have hi' := int_natAbs_mul_two_pow_size_le x.im (y.e - x.e)
    simp only [max_le_iff]; omega
  · have hr := int_natAbs_sub_size_le x.re (y.re * (2 : ℤ) ^ (x.e - y.e))
    have hr' := int_natAbs_mul_two_pow_size_le y.re (x.e - y.e)
    have hi := int_natAbs_sub_size_le x.im (y.im * (2 : ℤ) ^ (x.e - y.e))
    have hi' := int_natAbs_mul_two_pow_size_le y.im (x.e - y.e)
    simp only [max_le_iff]; omega

lemma mulD_toComplex (x y : DyadicC) : (mulD x y).toComplex = x.toComplex * y.toComplex := by
  unfold mulD DyadicC.toComplex
  rw [pow_add]
  have h1 : (2 : ℂ) ^ x.e ≠ 0 := two_pow_ne_zero_C _
  have h2 : (2 : ℂ) ^ y.e ≠ 0 := two_pow_ne_zero_C _
  push_cast
  field_simp [h1, h2]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma mulD_e (x y : DyadicC) : (mulD x y).e = x.e + y.e := rfl

lemma mulD_coordBitLen_le (x y : DyadicC) :
    (mulD x y).coordBitLen ≤ x.coordBitLen + y.coordBitLen := by
  unfold mulD DyadicC.coordBitLen
  have hxr := dyadicC_re_size_le x; have hxi := dyadicC_im_size_le x; have hxe := dyadicC_e_le x
  have hyr := dyadicC_re_size_le y; have hyi := dyadicC_im_size_le y; have hye := dyadicC_e_le y
  have h1 := int_natAbs_sub_size_le (x.re * y.re) (x.im * y.im)
  have h2 := int_natAbs_mul_size_le x.re y.re
  have h3 := int_natAbs_mul_size_le x.im y.im
  have h4 := int_natAbs_add_size_le (x.re * y.im) (x.im * y.re)
  have h5 := int_natAbs_mul_size_le x.re y.im
  have h6 := int_natAbs_mul_size_le x.im y.re
  simp only [max_le_iff]; omega

lemma conjD_toComplex (x : DyadicC) : (conjD x).toComplex = starRingEnd ℂ x.toComplex := by
  unfold conjD DyadicC.toComplex
  simp only [map_div₀, map_add, map_mul, map_pow, map_intCast, map_ofNat, Complex.conj_I, Int.cast_neg]
  ring

lemma conjD_e (x : DyadicC) : (conjD x).e = x.e := rfl

lemma conjD_coordBitLen (x : DyadicC) : (conjD x).coordBitLen = x.coordBitLen := by
  simp [conjD, DyadicC.coordBitLen]

lemma alignD_toComplex (x : DyadicC) (E : ℕ) : (alignD x E).toComplex = x.toComplex := by
  unfold alignD
  split_ifs with h
  · unfold DyadicC.toComplex
    have hp : (2 : ℂ) ^ E = (2 : ℂ) ^ x.e * (2 : ℂ) ^ (E - x.e) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    have h1 : (2 : ℂ) ^ x.e ≠ 0 := two_pow_ne_zero_C _
    have h2 : (2 : ℂ) ^ (E - x.e) ≠ 0 := two_pow_ne_zero_C _
    rw [hp]; push_cast; field_simp [h1, h2]
  · rfl

lemma alignD_e (x : DyadicC) {E : ℕ} (h : x.e ≤ E) : (alignD x E).e = E := by
  simp [alignD, h]

lemma alignD_re_size_le (x : DyadicC) (E : ℕ) :
    (alignD x E).re.natAbs.size ≤ x.re.natAbs.size + E := by
  unfold alignD
  split_ifs with h
  · dsimp only; have := int_natAbs_mul_two_pow_size_le x.re (E - x.e); omega
  · omega

lemma alignD_im_size_le (x : DyadicC) (E : ℕ) :
    (alignD x E).im.natAbs.size ≤ x.im.natAbs.size + E := by
  unfold alignD
  split_ifs with h
  · dsimp only; have := int_natAbs_mul_two_pow_size_le x.im (E - x.e); omega
  · omega

lemma alignD_coordBitLen_le (x : DyadicC) (E : ℕ) :
    (alignD x E).coordBitLen ≤ x.coordBitLen + E := by
  unfold alignD DyadicC.coordBitLen
  have hxr := dyadicC_re_size_le x; have hxi := dyadicC_im_size_le x; have hxe := dyadicC_e_le x
  split_ifs with h
  · have hr := int_natAbs_mul_two_pow_size_le x.re (E - x.e)
    have hi := int_natAbs_mul_two_pow_size_le x.im (E - x.e)
    simp only [max_le_iff]; omega
  · simp only [max_le_iff]; omega

lemma scalePow2D_toComplex (x : DyadicC) (k : ℤ) :
    (scalePow2D x k).toComplex = x.toComplex * (2 : ℂ) ^ k := by
  unfold scalePow2D DyadicC.toComplex
  split_ifs with h
  · have hk : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg h).symm
    conv_rhs => rw [hk, zpow_natCast]
    have h1 : (2 : ℂ) ^ x.e ≠ 0 := two_pow_ne_zero_C _
    push_cast; field_simp [h1]
  · have hneg : 0 ≤ -k := by omega
    have hk : k = -((-k).toNat : ℤ) := by
      have := Int.toNat_of_nonneg hneg; omega
    conv_rhs => rw [hk, _root_.zpow_neg, zpow_natCast]
    rw [pow_add]
    have h1 : (2 : ℂ) ^ x.e ≠ 0 := two_pow_ne_zero_C _
    have h2 : (2 : ℂ) ^ (-k).toNat ≠ 0 := two_pow_ne_zero_C _
    field_simp [h1, h2]

lemma scalePow2D_e_le (x : DyadicC) (k : ℤ) : (scalePow2D x k).e ≤ x.e + k.natAbs := by
  unfold scalePow2D
  split_ifs with h
  · dsimp only; omega
  · dsimp only; have : (-k).toNat = k.natAbs := by omega
    omega

lemma scalePow2D_coordBitLen_le (x : DyadicC) (k : ℤ) :
    (scalePow2D x k).coordBitLen ≤ x.coordBitLen + k.natAbs := by
  unfold scalePow2D DyadicC.coordBitLen
  have hxr := dyadicC_re_size_le x; have hxi := dyadicC_im_size_le x; have hxe := dyadicC_e_le x
  split_ifs with h
  · have hr := int_natAbs_mul_two_pow_size_le x.re k.toNat
    have hi := int_natAbs_mul_two_pow_size_le x.im k.toNat
    have hkt : k.toNat = k.natAbs := by omega
    simp only [max_le_iff]; omega
  · have hkt : (-k).toNat = k.natAbs := by omega
    simp only [max_le_iff]; omega

lemma normSqD_re_nonneg (x : DyadicC) : 0 ≤ (normSqD x).re :=
  add_nonneg (mul_self_nonneg x.re) (mul_self_nonneg x.im)

lemma normSqD_im (x : DyadicC) : (normSqD x).im = 0 := rfl

lemma normSqD_e (x : DyadicC) : (normSqD x).e = 2 * x.e := rfl

lemma normSqD_re_div (x : DyadicC) :
    ((normSqD x).re : ℝ) / (2 : ℝ) ^ (normSqD x).e = ‖x.toComplex‖ ^ 2 := by
  unfold normSqD DyadicC.toComplex
  rw [norm_div, div_pow, norm_pow]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2, ← pow_mul, mul_comm x.e 2]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [pow_two]

lemma normSqD_toComplex (x : DyadicC) :
    (normSqD x).toComplex = ((‖x.toComplex‖ ^ 2 : ℝ) : ℂ) := by
  rw [← normSqD_re_div]
  unfold DyadicC.toComplex
  simp [normSqD_im]

lemma normSqD_coordBitLen_le (x : DyadicC) :
    (normSqD x).coordBitLen ≤ 2 * x.coordBitLen := by
  unfold normSqD DyadicC.coordBitLen
  have hxr := dyadicC_re_size_le x; have hxi := dyadicC_im_size_le x; have hxe := dyadicC_e_le x
  have h1 := int_natAbs_add_size_le (x.re * x.re) (x.im * x.im)
  have h2 := int_natAbs_mul_size_le x.re x.re
  have h3 := int_natAbs_mul_size_le x.im x.im
  simp only [Int.natAbs_zero, Nat.size_zero, max_le_iff]; omega

/-! ### Section 4: Certified scalar `DyadicC` `BitWhile` subroutines -/

/-- Complex dyadic addition (`isSub = false`) or subtraction (`isSub = true`).
Uses 12 scratch registers `[base, base + 12)`. -/
def progBinOpD (isSub : Bool) (xReg yReg dst base : ℕ) : DetProg :=
  let rX := base
  let rY := base + 1
  let rXr := base + 2
  let rXi := base + 3
  let rXe := base + 4
  let rYr := base + 5
  let rYi := base + 6
  let rYe := base + 7
  let rS := base + 8
  let rRe := base + 9
  let rIm := base + 10
  let rE := base + 11
  .assign rX (.var xReg) ;;
  .assign rY (.var yReg) ;;
  .assign rXr (.get (.var rX) (.const 0)) ;;
  .assign rXi (.get (.var rX) (.const 1)) ;;
  .assign rXe (.get (.var rX) (.const 2)) ;;
  .assign rYr (.get (.var rY) (.const 0)) ;;
  .assign rYi (.get (.var rY) (.const 1)) ;;
  .assign rYe (.get (.var rY) (.const 2)) ;;
  .ite (.le (.var rXe) (.var rYe))
    (.assign rS (.sub (.var rYe) (.var rXe)) ;;
     .assign rRe (if isSub then .sub (.shiftL (.var rXr) (.var rS)) (.var rYr)
                  else .add (.shiftL (.var rXr) (.var rS)) (.var rYr)) ;;
     .assign rIm (if isSub then .sub (.shiftL (.var rXi) (.var rS)) (.var rYi)
                  else .add (.shiftL (.var rXi) (.var rS)) (.var rYi)) ;;
     .assign rE (.var rYe))
    (.assign rS (.sub (.var rXe) (.var rYe)) ;;
     .assign rRe (if isSub then .sub (.var rXr) (.shiftL (.var rYr) (.var rS))
                  else .add (.var rXr) (.shiftL (.var rYr) (.var rS))) ;;
     .assign rIm (if isSub then .sub (.var rXi) (.shiftL (.var rYi) (.var rS))
                  else .add (.var rXi) (.shiftL (.var rYi) (.var rS))) ;;
     .assign rE (.var rXe)) ;;
  .assign dst (eTriple (.var rRe) (.var rIm) (.var rE))

/-- Complex dyadic addition `addD x y`. Uses `[base, base + 12)`. -/
def progAddD (xReg yReg dst base : ℕ) : DetProg :=
  progBinOpD false xReg yReg dst base

/-- Complex dyadic subtraction `subD x y`. Uses `[base, base + 12)`. -/
def progSubD (xReg yReg dst base : ℕ) : DetProg :=
  progBinOpD true xReg yReg dst base

lemma progBinOpD_mods (isSub : Bool) (xReg yReg dst base : ℕ) :
    ∀ r ∈ (progBinOpD isSub xReg yReg dst base).mods, r = dst ∨ InBlock r base 12 := by
  intro r hr
  simp only [progBinOpD, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

lemma progAddD_mods (xReg yReg dst base : ℕ) :
    ∀ r ∈ (progAddD xReg yReg dst base).mods, r = dst ∨ InBlock r base 12 :=
  progBinOpD_mods false xReg yReg dst base

lemma progSubD_mods (xReg yReg dst base : ℕ) :
    ∀ r ∈ (progSubD xReg yReg dst base).mods, r = dst ∨ InBlock r base 12 :=
  progBinOpD_mods true xReg yReg dst base

/-- Linear bit-cost bound for `progAddD` / `progSubD`. -/
def costAddD (b : ℕ) : ℕ := 140 * (b + 4)

theorem progBinOpD_spec (isSub : Bool) (xReg yReg dst base : ℕ) (x y : DyadicC)
    (hyReg : OutBlock yReg base 12) :
    DetSpec (progBinOpD isSub xReg yReg dst base)
      (fun env => env xReg = valOfDyadicC x ∧ env yReg = valOfDyadicC y)
      (fun _ env' => env' dst = valOfDyadicC (if isSub then subD x y else addD x y))
      (fun _ => costAddD (max x.coordBitLen y.coordBitLen)) := by
  unfold progBinOpD
  set rX := base
  set rY := base + 1
  set rXr := base + 2
  set rXi := base + 3
  set rXe := base + 4
  set rYr := base + 5
  set rYi := base + 6
  set rYe := base + 7
  set rS := base + 8
  set rRe := base + 9
  set rIm := base + 10
  set rE := base + 11
  set b := max x.coordBitLen y.coordBitLen
  set z : DyadicC := if isSub then subD x y else addD x y
  have hy_ne : yReg ≠ rX := outBlock_ne_inBlock hyReg ⟨by omega, by omega⟩
  have hbx : x.coordBitLen ≤ b := le_max_left _ _
  have hby : y.coordBitLen ≤ b := le_max_right _ _
  have hxr : x.re.natAbs.size + 1 ≤ b := le_trans (dyadicC_re_size_le x) hbx
  have hxi : x.im.natAbs.size + 1 ≤ b := le_trans (dyadicC_im_size_le x) hbx
  have hxe : x.e + 1 ≤ b := le_trans (dyadicC_e_le x) hbx
  have hxes : x.e.size + 1 ≤ b := le_trans (dyadicC_e_size_le x) hbx
  have hyr : y.re.natAbs.size + 1 ≤ b := le_trans (dyadicC_re_size_le y) hby
  have hyi : y.im.natAbs.size + 1 ≤ b := le_trans (dyadicC_im_size_le y) hby
  have hye : y.e + 1 ≤ b := le_trans (dyadicC_e_le y) hby
  have hyes : y.e.size + 1 ≤ b := le_trans (dyadicC_e_size_le y) hby
  have hLx : (valOfDyadicC x).bitLen ≤ 3 * b + 7 := by
    have := bitLen_valOfDyadicC_le x; omega
  have hLy : (valOfDyadicC y).bitLen ≤ 3 * b + 7 := by
    have := bitLen_valOfDyadicC_le y; omega
  have hzb : z.coordBitLen ≤ 2 * b := by
    cases isSub
    · simp only [z, Bool.false_eq_true, ↓reduceIte]
      have := addD_coordBitLen_le x y; omega
    · simp only [z, ↓reduceIte]
      have := subD_coordBitLen_le x y; omega
  have hzr : z.re.natAbs.size + 1 ≤ 2 * b := le_trans (dyadicC_re_size_le z) hzb
  have hzi : z.im.natAbs.size + 1 ≤ 2 * b := le_trans (dyadicC_im_size_le z) hzb
  have hzes : z.e.size + 1 ≤ 2 * b := le_trans (dyadicC_e_size_le z) hzb
  set Unpacked : (ℕ → Val) → Prop := fun e =>
    e rXr = valOfInt x.re ∧ e rXi = valOfInt x.im ∧ e rXe = valOfNat x.e ∧
    e rYr = valOfInt y.re ∧ e rYi = valOfInt y.im ∧ e rYe = valOfNat y.e
  have h1 : DetSpec (.assign rX (.var xReg))
      (fun e => e xReg = valOfDyadicC x ∧ e yReg = valOfDyadicC y)
      (fun e e' => e' = envSet e rX (valOfDyadicC x)) (fun _ => 3 * b + 7) :=
    detSpec_assign_const rX _ _ (fun _ => valOfDyadicC x) (3 * b + 7)
      (fun e h => by simp [evalExpr, h.1]) (fun e h => by simp [evalExpr, h.1]; exact hLx)
  have h2 : DetSpec (.assign rY (.var yReg))
      (fun e => e rX = valOfDyadicC x ∧ e yReg = valOfDyadicC y)
      (fun e e' => e' = envSet e rY (valOfDyadicC y)) (fun _ => 3 * b + 7) :=
    detSpec_assign_const rY _ _ (fun _ => valOfDyadicC y) (3 * b + 7)
      (fun e h => by simp [evalExpr, h.2]) (fun e h => by simp [evalExpr, h.2]; exact hLy)
  have h3 : DetSpec (.assign rXr (.get (.var rX) (.const 0)))
      (fun e => e rX = valOfDyadicC x ∧ e rY = valOfDyadicC y)
      (fun e e' => e' = envSet e rXr (valOfInt x.re)) (fun _ => 6 * b + 18) :=
    detSpec_assign_const rXr _ _ (fun _ => valOfInt x.re) (6 * b + 18)
      (fun e h => (evalExpr_get_valOfDyadicC_0 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_0 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  have h4 : DetSpec (.assign rXi (.get (.var rX) (.const 1)))
      (fun e => e rX = valOfDyadicC x ∧ e rY = valOfDyadicC y ∧ e rXr = valOfInt x.re)
      (fun e e' => e' = envSet e rXi (valOfInt x.im)) (fun _ => 6 * b + 20) :=
    detSpec_assign_const rXi _ _ (fun _ => valOfInt x.im) (6 * b + 20)
      (fun e h => (evalExpr_get_valOfDyadicC_1 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_1 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  have h5 : DetSpec (.assign rXe (.get (.var rX) (.const 2)))
      (fun e => e rX = valOfDyadicC x ∧ e rY = valOfDyadicC y ∧
        e rXr = valOfInt x.re ∧ e rXi = valOfInt x.im)
      (fun e e' => e' = envSet e rXe (valOfNat x.e)) (fun _ => 6 * b + 22) :=
    detSpec_assign_const rXe _ _ (fun _ => valOfNat x.e) (6 * b + 22)
      (fun e h => (evalExpr_get_valOfDyadicC_2 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_2 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  have h6 : DetSpec (.assign rYr (.get (.var rY) (.const 0)))
      (fun e => e rY = valOfDyadicC y ∧ e rXr = valOfInt x.re ∧
        e rXi = valOfInt x.im ∧ e rXe = valOfNat x.e)
      (fun e e' => e' = envSet e rYr (valOfInt y.re)) (fun _ => 6 * b + 18) :=
    detSpec_assign_const rYr _ _ (fun _ => valOfInt y.re) (6 * b + 18)
      (fun e h => (evalExpr_get_valOfDyadicC_0 e (.var rY) y h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_0 e (.var rY) y h.1).2]; simp only [evalExpr, h.1]; omega)
  have h7 : DetSpec (.assign rYi (.get (.var rY) (.const 1)))
      (fun e => e rY = valOfDyadicC y ∧ e rXr = valOfInt x.re ∧
        e rXi = valOfInt x.im ∧ e rXe = valOfNat x.e ∧ e rYr = valOfInt y.re)
      (fun e e' => e' = envSet e rYi (valOfInt y.im)) (fun _ => 6 * b + 20) :=
    detSpec_assign_const rYi _ _ (fun _ => valOfInt y.im) (6 * b + 20)
      (fun e h => (evalExpr_get_valOfDyadicC_1 e (.var rY) y h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_1 e (.var rY) y h.1).2]; simp only [evalExpr, h.1]; omega)
  have h8 : DetSpec (.assign rYe (.get (.var rY) (.const 2)))
      (fun e => e rY = valOfDyadicC y ∧ e rXr = valOfInt x.re ∧
        e rXi = valOfInt x.im ∧ e rXe = valOfNat x.e ∧ e rYr = valOfInt y.re ∧
        e rYi = valOfInt y.im)
      (fun _ e' => Unpacked e') (fun _ => 6 * b + 22) := by
    refine detSpec_weaken (detSpec_assign_const rYe _ _ (fun _ => valOfNat y.e) (6 * b + 22)
      (fun e h => (evalExpr_get_valOfDyadicC_2 e (.var rY) y h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_2 e (.var rY) y h.1).2]; simp only [evalExpr, h.1]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨_, hxr', hxi', hxe', hyr', hyi'⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hxr',
      by rw [he', envSet_ne _ (by omega)]; exact hxi',
      by rw [he', envSet_ne _ (by omega)]; exact hxe',
      by rw [he', envSet_ne _ (by omega)]; exact hyr',
      by rw [he', envSet_ne _ (by omega)]; exact hyi',
      by rw [he', envSet_self]⟩
  have hIte : DetSpec
      (.ite (.le (.var rXe) (.var rYe))
        (.assign rS (.sub (.var rYe) (.var rXe)) ;;
         .assign rRe (if isSub then .sub (.shiftL (.var rXr) (.var rS)) (.var rYr)
                      else .add (.shiftL (.var rXr) (.var rS)) (.var rYr)) ;;
         .assign rIm (if isSub then .sub (.shiftL (.var rXi) (.var rS)) (.var rYi)
                      else .add (.shiftL (.var rXi) (.var rS)) (.var rYi)) ;;
         .assign rE (.var rYe))
        (.assign rS (.sub (.var rXe) (.var rYe)) ;;
         .assign rRe (if isSub then .sub (.var rXr) (.shiftL (.var rYr) (.var rS))
                      else .add (.var rXr) (.shiftL (.var rYr) (.var rS))) ;;
         .assign rIm (if isSub then .sub (.var rXi) (.shiftL (.var rYi) (.var rS))
                      else .add (.var rXi) (.shiftL (.var rYi) (.var rS))) ;;
         .assign rE (.var rXe)))
      Unpacked
      (fun _ e' => e' rRe = valOfInt z.re ∧ e' rIm = valOfInt z.im ∧ e' rE = valOfNat z.e)
      (fun _ => (4 * b + 8) + max (1 + (4 * b + 8) + (1 + (8 * b + 16) + (1 + (8 * b + 16) + (b + 2))))
                                  (1 + (4 * b + 8) + (1 + (8 * b + 16) + (1 + (8 * b + 16) + (b + 2))))) := by
    refine detSpec_ite_const (Bg := 4 * b + 8) ?_ ?_ ?_
    · intro e ⟨_, _, hXe, _, _, hYe⟩
      rw [(evalExpr_le_nat e (.var rXe) (.var rYe) x.e y.e hXe hYe).2]
      simp only [evalExpr, hXe, hYe, bitLen_valOfNat]; omega
    · intro env ⟨hU, hcond⟩
      have hxy : x.e ≤ y.e := by
        have hv := (evalExpr_le_nat env (.var rXe) (.var rYe) x.e y.e hU.2.2.1 hU.2.2.2.2.2).1
        rw [hv] at hcond
        split_ifs at hcond with h
        · exact h
        · simp at hcond
      set s := y.e - x.e
      have hss : s.size ≤ b := le_trans (nat_size_le_self s) (by omega)
      have hzre : z.re = if isSub then x.re * (2 : ℤ) ^ s - y.re else x.re * (2 : ℤ) ^ s + y.re := by
        cases isSub <;> simp [z, addD, subD, hxy, s]
      have hzim : z.im = if isSub then x.im * (2 : ℤ) ^ s - y.im else x.im * (2 : ℤ) ^ s + y.im := by
        cases isSub <;> simp [z, addD, subD, hxy, s]
      have hze : z.e = y.e := by cases isSub <;> simp [z, addD, subD, hxy]
      have hT1 : DetSpec (.assign rS (.sub (.var rYe) (.var rXe)))
          Unpacked (fun e e' => e' = envSet e rS (valOfNat s)) (fun _ => 4 * b + 8) :=
        detSpec_assign_const rS _ _ (fun _ => valOfNat s) (4 * b + 8)
          (fun e h => (evalExpr_sub_nat e (.var rYe) (.var rXe) y.e x.e hxy h.2.2.2.2.2 h.2.2.1).1)
          (fun e h => by
            rw [(evalExpr_sub_nat e (.var rYe) (.var rXe) y.e x.e hxy h.2.2.2.2.2 h.2.2.1).2]
            simp only [evalExpr, h.2.2.2.2.2, h.2.2.1, bitLen_valOfNat]; omega)
      have hT2 : DetSpec (.assign rRe (if isSub then .sub (.shiftL (.var rXr) (.var rS)) (.var rYr)
            else .add (.shiftL (.var rXr) (.var rS)) (.var rYr)))
          (fun e => Unpacked e ∧ e rS = valOfNat s)
          (fun e e' => e' = envSet e rRe (valOfInt z.re)) (fun _ => 8 * b + 16) :=
        detSpec_assign_const rRe _ _ (fun _ => valOfInt z.re) (8 * b + 16)
          (fun e ⟨h, hS⟩ => by
            obtain ⟨hsh, _⟩ := evalExpr_shiftL_int e (.var rXr) (.var rS) x.re s h.1 hS
            cases isSub
            · simp only [Bool.false_eq_true, ↓reduceIte] at hzre ⊢
              rw [hzre]; exact (evalExpr_add_int e _ (.var rYr) _ y.re hsh h.2.2.2.1).1
            · simp only [↓reduceIte] at hzre ⊢
              rw [hzre]; exact (evalExpr_sub_int e _ (.var rYr) _ y.re hsh h.2.2.2.1).1)
          (fun e ⟨h, hS⟩ => by
            obtain ⟨hsh, csh⟩ := evalExpr_shiftL_int e (.var rXr) (.var rS) x.re s h.1 hS
            have hs_bl := int_natAbs_mul_two_pow_size_le x.re s
            cases isSub
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [(evalExpr_add_int e _ (.var rYr) _ y.re hsh h.2.2.2.1).2, csh]
              simp only [evalExpr, h.1, hS, h.2.2.2.1, bitLen_valOfInt, bitLen_valOfNat]; omega
            · simp only [↓reduceIte]
              rw [(evalExpr_sub_int e _ (.var rYr) _ y.re hsh h.2.2.2.1).2, csh]
              simp only [evalExpr, h.1, hS, h.2.2.2.1, bitLen_valOfInt, bitLen_valOfNat]; omega)
      have hT3 : DetSpec (.assign rIm (if isSub then .sub (.shiftL (.var rXi) (.var rS)) (.var rYi)
            else .add (.shiftL (.var rXi) (.var rS)) (.var rYi)))
          (fun e => Unpacked e ∧ e rS = valOfNat s ∧ e rRe = valOfInt z.re)
          (fun e e' => e' = envSet e rIm (valOfInt z.im)) (fun _ => 8 * b + 16) :=
        detSpec_assign_const rIm _ _ (fun _ => valOfInt z.im) (8 * b + 16)
          (fun e ⟨h, hS, _⟩ => by
            obtain ⟨hsh, _⟩ := evalExpr_shiftL_int e (.var rXi) (.var rS) x.im s h.2.1 hS
            cases isSub
            · simp only [Bool.false_eq_true, ↓reduceIte] at hzim ⊢
              rw [hzim]; exact (evalExpr_add_int e _ (.var rYi) _ y.im hsh h.2.2.2.2.1).1
            · simp only [↓reduceIte] at hzim ⊢
              rw [hzim]; exact (evalExpr_sub_int e _ (.var rYi) _ y.im hsh h.2.2.2.2.1).1)
          (fun e ⟨h, hS, _⟩ => by
            obtain ⟨hsh, csh⟩ := evalExpr_shiftL_int e (.var rXi) (.var rS) x.im s h.2.1 hS
            have hs_bl := int_natAbs_mul_two_pow_size_le x.im s
            cases isSub
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [(evalExpr_add_int e _ (.var rYi) _ y.im hsh h.2.2.2.2.1).2, csh]
              simp only [evalExpr, h.2.1, hS, h.2.2.2.2.1, bitLen_valOfInt, bitLen_valOfNat]; omega
            · simp only [↓reduceIte]
              rw [(evalExpr_sub_int e _ (.var rYi) _ y.im hsh h.2.2.2.2.1).2, csh]
              simp only [evalExpr, h.2.1, hS, h.2.2.2.2.1, bitLen_valOfInt, bitLen_valOfNat]; omega)
      have hT4 : DetSpec (.assign rE (.var rYe))
          (fun e => Unpacked e ∧ e rRe = valOfInt z.re ∧ e rIm = valOfInt z.im)
          (fun _ e' => e' rRe = valOfInt z.re ∧ e' rIm = valOfInt z.im ∧ e' rE = valOfNat z.e)
          (fun _ => b + 2) := by
        refine detSpec_weaken (detSpec_assign_const rE _ _ (fun _ => valOfNat z.e) (b + 2)
          (fun e ⟨h, _, _⟩ => by simp [evalExpr, h.2.2.2.2.2, hze])
          (fun e ⟨h, _, _⟩ => by simp [evalExpr, h.2.2.2.2.2, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨_, hre, him⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hre,
          by rw [he', envSet_ne _ (by omega)]; exact him, by rw [he', envSet_self]⟩
      have h34 := detSpec_seq_const hT3 hT4
        (fun e e₁ ⟨h, _, hre⟩ he₁ _ => ⟨⟨by rw [he₁, envSet_ne _ (by omega)]; exact h.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.2.2⟩,
          by rw [he₁, envSet_ne _ (by omega)]; exact hre, by rw [he₁, envSet_self]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h234 := detSpec_seq_const hT2 h34
        (fun e e₁ ⟨h, hS⟩ he₁ _ => ⟨⟨by rw [he₁, envSet_ne _ (by omega)]; exact h.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.2.2⟩,
          by rw [he₁, envSet_ne _ (by omega)]; exact hS, by rw [he₁, envSet_self]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h1234 := detSpec_seq_const hT1 h234
        (fun e e₁ h he₁ _ => ⟨⟨by rw [he₁, envSet_ne _ (by omega)]; exact h.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.2.2⟩,
          by rw [he₁, envSet_self]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact h1234 env hU
    · intro env ⟨hU, hcond⟩
      have hnot : ¬ x.e ≤ y.e := by
        have hv := (evalExpr_le_nat env (.var rXe) (.var rYe) x.e y.e hU.2.2.1 hU.2.2.2.2.2).1
        rw [hv] at hcond
        split_ifs at hcond with h
        · simp at hcond
        · exact h
      have hyx : y.e ≤ x.e := by omega
      set s := x.e - y.e
      have hss : s.size ≤ b := le_trans (nat_size_le_self s) (by omega)
      have hzre : z.re = if isSub then x.re - y.re * (2 : ℤ) ^ s else x.re + y.re * (2 : ℤ) ^ s := by
        cases isSub <;> simp [z, addD, subD, hnot, s]
      have hzim : z.im = if isSub then x.im - y.im * (2 : ℤ) ^ s else x.im + y.im * (2 : ℤ) ^ s := by
        cases isSub <;> simp [z, addD, subD, hnot, s]
      have hze : z.e = x.e := by cases isSub <;> simp [z, addD, subD, hnot]
      have hF1 : DetSpec (.assign rS (.sub (.var rXe) (.var rYe)))
          Unpacked (fun e e' => e' = envSet e rS (valOfNat s)) (fun _ => 4 * b + 8) :=
        detSpec_assign_const rS _ _ (fun _ => valOfNat s) (4 * b + 8)
          (fun e h => (evalExpr_sub_nat e (.var rXe) (.var rYe) x.e y.e hyx h.2.2.1 h.2.2.2.2.2).1)
          (fun e h => by
            rw [(evalExpr_sub_nat e (.var rXe) (.var rYe) x.e y.e hyx h.2.2.1 h.2.2.2.2.2).2]
            simp only [evalExpr, h.2.2.1, h.2.2.2.2.2, bitLen_valOfNat]; omega)
      have hF2 : DetSpec (.assign rRe (if isSub then .sub (.var rXr) (.shiftL (.var rYr) (.var rS))
            else .add (.var rXr) (.shiftL (.var rYr) (.var rS))))
          (fun e => Unpacked e ∧ e rS = valOfNat s)
          (fun e e' => e' = envSet e rRe (valOfInt z.re)) (fun _ => 8 * b + 16) :=
        detSpec_assign_const rRe _ _ (fun _ => valOfInt z.re) (8 * b + 16)
          (fun e ⟨h, hS⟩ => by
            obtain ⟨hsh, _⟩ := evalExpr_shiftL_int e (.var rYr) (.var rS) y.re s h.2.2.2.1 hS
            cases isSub
            · simp only [Bool.false_eq_true, ↓reduceIte] at hzre ⊢
              rw [hzre]; exact (evalExpr_add_int e (.var rXr) _ x.re _ h.1 hsh).1
            · simp only [↓reduceIte] at hzre ⊢
              rw [hzre]; exact (evalExpr_sub_int e (.var rXr) _ x.re _ h.1 hsh).1)
          (fun e ⟨h, hS⟩ => by
            obtain ⟨hsh, csh⟩ := evalExpr_shiftL_int e (.var rYr) (.var rS) y.re s h.2.2.2.1 hS
            have hs_bl := int_natAbs_mul_two_pow_size_le y.re s
            cases isSub
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [(evalExpr_add_int e (.var rXr) _ x.re _ h.1 hsh).2, csh]
              simp only [evalExpr, h.1, h.2.2.2.1, hS, bitLen_valOfInt, bitLen_valOfNat]; omega
            · simp only [↓reduceIte]
              rw [(evalExpr_sub_int e (.var rXr) _ x.re _ h.1 hsh).2, csh]
              simp only [evalExpr, h.1, h.2.2.2.1, hS, bitLen_valOfInt, bitLen_valOfNat]; omega)
      have hF3 : DetSpec (.assign rIm (if isSub then .sub (.var rXi) (.shiftL (.var rYi) (.var rS))
            else .add (.var rXi) (.shiftL (.var rYi) (.var rS))))
          (fun e => Unpacked e ∧ e rS = valOfNat s ∧ e rRe = valOfInt z.re)
          (fun e e' => e' = envSet e rIm (valOfInt z.im)) (fun _ => 8 * b + 16) :=
        detSpec_assign_const rIm _ _ (fun _ => valOfInt z.im) (8 * b + 16)
          (fun e ⟨h, hS, _⟩ => by
            obtain ⟨hsh, _⟩ := evalExpr_shiftL_int e (.var rYi) (.var rS) y.im s h.2.2.2.2.1 hS
            cases isSub
            · simp only [Bool.false_eq_true, ↓reduceIte] at hzim ⊢
              rw [hzim]; exact (evalExpr_add_int e (.var rXi) _ x.im _ h.2.1 hsh).1
            · simp only [↓reduceIte] at hzim ⊢
              rw [hzim]; exact (evalExpr_sub_int e (.var rXi) _ x.im _ h.2.1 hsh).1)
          (fun e ⟨h, hS, _⟩ => by
            obtain ⟨hsh, csh⟩ := evalExpr_shiftL_int e (.var rYi) (.var rS) y.im s h.2.2.2.2.1 hS
            have hs_bl := int_natAbs_mul_two_pow_size_le y.im s
            cases isSub
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [(evalExpr_add_int e (.var rXi) _ x.im _ h.2.1 hsh).2, csh]
              simp only [evalExpr, h.2.1, h.2.2.2.2.1, hS, bitLen_valOfInt, bitLen_valOfNat]; omega
            · simp only [↓reduceIte]
              rw [(evalExpr_sub_int e (.var rXi) _ x.im _ h.2.1 hsh).2, csh]
              simp only [evalExpr, h.2.1, h.2.2.2.2.1, hS, bitLen_valOfInt, bitLen_valOfNat]; omega)
      have hF4 : DetSpec (.assign rE (.var rXe))
          (fun e => Unpacked e ∧ e rRe = valOfInt z.re ∧ e rIm = valOfInt z.im)
          (fun _ e' => e' rRe = valOfInt z.re ∧ e' rIm = valOfInt z.im ∧ e' rE = valOfNat z.e)
          (fun _ => b + 2) := by
        refine detSpec_weaken (detSpec_assign_const rE _ _ (fun _ => valOfNat z.e) (b + 2)
          (fun e ⟨h, _, _⟩ => by simp [evalExpr, h.2.2.1, hze])
          (fun e ⟨h, _, _⟩ => by simp [evalExpr, h.2.2.1, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨_, hre, him⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hre,
          by rw [he', envSet_ne _ (by omega)]; exact him, by rw [he', envSet_self]⟩
      have h34 := detSpec_seq_const hF3 hF4
        (fun e e₁ ⟨h, _, hre⟩ he₁ _ => ⟨⟨by rw [he₁, envSet_ne _ (by omega)]; exact h.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.2.2⟩,
          by rw [he₁, envSet_ne _ (by omega)]; exact hre, by rw [he₁, envSet_self]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h234 := detSpec_seq_const hF2 h34
        (fun e e₁ ⟨h, hS⟩ he₁ _ => ⟨⟨by rw [he₁, envSet_ne _ (by omega)]; exact h.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.2.2⟩,
          by rw [he₁, envSet_ne _ (by omega)]; exact hS, by rw [he₁, envSet_self]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have h1234 := detSpec_seq_const hF1 h234
        (fun e e₁ h he₁ _ => ⟨⟨by rw [he₁, envSet_ne _ (by omega)]; exact h.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.2.1,
          by rw [he₁, envSet_ne _ (by omega)]; exact h.2.2.2.2.2⟩,
          by rw [he₁, envSet_self]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact h1234 env hU
  have hFin : DetSpec (.assign dst (eTriple (.var rRe) (.var rIm) (.var rE)))
      (fun e => e rRe = valOfInt z.re ∧ e rIm = valOfInt z.im ∧ e rE = valOfNat z.e)
      (fun _ e' => e' dst = valOfDyadicC z) (fun _ => 20 * b + 30) := by
    refine detSpec_weaken (detSpec_assign_const dst _ _ (fun _ => valOfDyadicC z) (20 * b + 30)
      (fun e ⟨hre, him, he⟩ => (evalExpr_eTriple e (.var rRe) (.var rIm) (.var rE) _ _ _ hre him he).1)
      (fun e ⟨hre, him, he⟩ => by
        rw [(evalExpr_eTriple e (.var rRe) (.var rIm) (.var rE) _ _ _ hre him he).2]
        simp only [evalExpr, hre, him, he, bitLen_valOfInt, bitLen_valOfNat]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have h9F := detSpec_seq_const hIte hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h8F := detSpec_seq_const h8 h9F (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h7F := detSpec_seq_const h7 h8F
    (fun e e₁ ⟨hY, h1', h2', h3', h4'⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hY,
       by rw [he₁, envSet_ne _ (by omega)]; exact h1',
       by rw [he₁, envSet_ne _ (by omega)]; exact h2',
       by rw [he₁, envSet_ne _ (by omega)]; exact h3',
       by rw [he₁, envSet_ne _ (by omega)]; exact h4', by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h6F := detSpec_seq_const h6 h7F
    (fun e e₁ ⟨hY, h1', h2', h3'⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hY,
       by rw [he₁, envSet_ne _ (by omega)]; exact h1',
       by rw [he₁, envSet_ne _ (by omega)]; exact h2',
       by rw [he₁, envSet_ne _ (by omega)]; exact h3', by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h5F := detSpec_seq_const h5 h6F
    (fun e e₁ ⟨_, hY, h1', h2'⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hY,
       by rw [he₁, envSet_ne _ (by omega)]; exact h1',
       by rw [he₁, envSet_ne _ (by omega)]; exact h2', by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h4F := detSpec_seq_const h4 h5F
    (fun e e₁ ⟨hX, hY, h1'⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX,
       by rw [he₁, envSet_ne _ (by omega)]; exact hY,
       by rw [he₁, envSet_ne _ (by omega)]; exact h1', by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h3F := detSpec_seq_const h3 h4F
    (fun e e₁ ⟨hX, hY⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX,
       by rw [he₁, envSet_ne _ (by omega)]; exact hY, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have h2F := detSpec_seq_const h2 h3F
    (fun e e₁ ⟨hX, _⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const h1 h2F
    (fun e e₁ ⟨_, hY⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_self], by rw [he₁, envSet_ne _ hy_ne]; exact hY⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costAddD
  simp only [max_self]
  omega

theorem progAddD_spec (xReg yReg dst base : ℕ) (x y : DyadicC) (hyReg : OutBlock yReg base 12) :
    DetSpec (progAddD xReg yReg dst base)
      (fun env => env xReg = valOfDyadicC x ∧ env yReg = valOfDyadicC y)
      (fun _ env' => env' dst = valOfDyadicC (addD x y))
      (fun _ => costAddD (max x.coordBitLen y.coordBitLen)) :=
  progBinOpD_spec false xReg yReg dst base x y hyReg

theorem progSubD_spec (xReg yReg dst base : ℕ) (x y : DyadicC) (hyReg : OutBlock yReg base 12) :
    DetSpec (progSubD xReg yReg dst base)
      (fun env => env xReg = valOfDyadicC x ∧ env yReg = valOfDyadicC y)
      (fun _ env' => env' dst = valOfDyadicC (subD x y))
      (fun _ => costAddD (max x.coordBitLen y.coordBitLen)) :=
  progBinOpD_spec true xReg yReg dst base x y hyReg

/-- Complex dyadic multiplication `mulD x y`. Uses 11 scratch registers `[base, base + 11)`. -/
def progMulD (xReg yReg dst base : ℕ) : DetProg :=
  let rX := base
  let rY := base + 1
  let rXr := base + 2
  let rXi := base + 3
  let rXe := base + 4
  let rYr := base + 5
  let rYi := base + 6
  let rYe := base + 7
  let rRe := base + 8
  let rIm := base + 9
  let rE := base + 10
  .assign rX (.var xReg) ;;
  .assign rY (.var yReg) ;;
  .assign rXr (.get (.var rX) (.const 0)) ;;
  .assign rXi (.get (.var rX) (.const 1)) ;;
  .assign rXe (.get (.var rX) (.const 2)) ;;
  .assign rYr (.get (.var rY) (.const 0)) ;;
  .assign rYi (.get (.var rY) (.const 1)) ;;
  .assign rYe (.get (.var rY) (.const 2)) ;;
  .assign rRe (.sub (.mul (.var rXr) (.var rYr)) (.mul (.var rXi) (.var rYi))) ;;
  .assign rIm (.add (.mul (.var rXr) (.var rYi)) (.mul (.var rXi) (.var rYr))) ;;
  .assign rE (.add (.var rXe) (.var rYe)) ;;
  .assign dst (eTriple (.var rRe) (.var rIm) (.var rE))

lemma progMulD_mods (xReg yReg dst base : ℕ) :
    ∀ r ∈ (progMulD xReg yReg dst base).mods, r = dst ∨ InBlock r base 11 := by
  intro r hr
  simp only [progMulD, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Quadratic bit-cost bound for `progMulD`. -/
def costMulD (b : ℕ) : ℕ := 60 * (b + 4) ^ 2

theorem progMulD_spec (xReg yReg dst base : ℕ) (x y : DyadicC)
    (hyReg : OutBlock yReg base 11) :
    DetSpec (progMulD xReg yReg dst base)
      (fun env => env xReg = valOfDyadicC x ∧ env yReg = valOfDyadicC y)
      (fun _ env' => env' dst = valOfDyadicC (mulD x y))
      (fun _ => costMulD (max x.coordBitLen y.coordBitLen)) := by
  unfold progMulD
  set rX := base
  set rY := base + 1
  set rXr := base + 2
  set rXi := base + 3
  set rXe := base + 4
  set rYr := base + 5
  set rYi := base + 6
  set rYe := base + 7
  set rRe := base + 8
  set rIm := base + 9
  set rE := base + 10
  set b := max x.coordBitLen y.coordBitLen
  set z := mulD x y
  have hy_ne : yReg ≠ rX := outBlock_ne_inBlock hyReg ⟨by omega, by omega⟩
  have hbx : x.coordBitLen ≤ b := le_max_left _ _
  have hby : y.coordBitLen ≤ b := le_max_right _ _
  have hxr : x.re.natAbs.size + 1 ≤ b := le_trans (dyadicC_re_size_le x) hbx
  have hxi : x.im.natAbs.size + 1 ≤ b := le_trans (dyadicC_im_size_le x) hbx
  have hxes : x.e.size + 1 ≤ b := le_trans (dyadicC_e_size_le x) hbx
  have hyr : y.re.natAbs.size + 1 ≤ b := le_trans (dyadicC_re_size_le y) hby
  have hyi : y.im.natAbs.size + 1 ≤ b := le_trans (dyadicC_im_size_le y) hby
  have hyes : y.e.size + 1 ≤ b := le_trans (dyadicC_e_size_le y) hby
  have hLx : (valOfDyadicC x).bitLen ≤ 3 * b + 7 := by have := bitLen_valOfDyadicC_le x; omega
  have hLy : (valOfDyadicC y).bitLen ≤ 3 * b + 7 := by have := bitLen_valOfDyadicC_le y; omega
  have hzb : z.coordBitLen ≤ 2 * b := by
    have h := mulD_coordBitLen_le x y; dsimp only [z]; omega
  have hzr : z.re.natAbs.size + 1 ≤ 2 * b := le_trans (dyadicC_re_size_le z) hzb
  have hzi : z.im.natAbs.size + 1 ≤ 2 * b := le_trans (dyadicC_im_size_le z) hzb
  have hzes : z.e.size + 1 ≤ 2 * b := le_trans (dyadicC_e_size_le z) hzb
  have hProd : ∀ a₁ a₂ : ℕ, a₁ + 1 ≤ b → a₂ + 1 ≤ b → (a₁ + 2) * (a₂ + 2) ≤ (b + 4) ^ 2 := by
    intro a₁ a₂ ha₁ ha₂; rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hB4 : 4 * (b + 4) ≤ (b + 4) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have h1 : DetSpec (.assign rX (.var xReg))
      (fun e => e xReg = valOfDyadicC x ∧ e yReg = valOfDyadicC y)
      (fun e e' => e' = envSet e rX (valOfDyadicC x)) (fun _ => 3 * b + 7) :=
    detSpec_assign_const rX _ _ (fun _ => valOfDyadicC x) (3 * b + 7)
      (fun e h => by simp [evalExpr, h.1]) (fun e h => by simp [evalExpr, h.1]; exact hLx)
  have h2 : DetSpec (.assign rY (.var yReg))
      (fun e => e rX = valOfDyadicC x ∧ e yReg = valOfDyadicC y)
      (fun e e' => e' = envSet e rY (valOfDyadicC y)) (fun _ => 3 * b + 7) :=
    detSpec_assign_const rY _ _ (fun _ => valOfDyadicC y) (3 * b + 7)
      (fun e h => by simp [evalExpr, h.2]) (fun e h => by simp [evalExpr, h.2]; exact hLy)
  have h3 : DetSpec (.assign rXr (.get (.var rX) (.const 0)))
      (fun e => e rX = valOfDyadicC x ∧ e rY = valOfDyadicC y)
      (fun e e' => e' = envSet e rXr (valOfInt x.re)) (fun _ => 6 * b + 18) :=
    detSpec_assign_const rXr _ _ (fun _ => valOfInt x.re) (6 * b + 18)
      (fun e h => (evalExpr_get_valOfDyadicC_0 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_0 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  have h4 : DetSpec (.assign rXi (.get (.var rX) (.const 1)))
      (fun e => e rX = valOfDyadicC x ∧ e rY = valOfDyadicC y ∧ e rXr = valOfInt x.re)
      (fun e e' => e' = envSet e rXi (valOfInt x.im)) (fun _ => 6 * b + 20) :=
    detSpec_assign_const rXi _ _ (fun _ => valOfInt x.im) (6 * b + 20)
      (fun e h => (evalExpr_get_valOfDyadicC_1 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_1 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  have h5 : DetSpec (.assign rXe (.get (.var rX) (.const 2)))
      (fun e => e rX = valOfDyadicC x ∧ e rY = valOfDyadicC y ∧
        e rXr = valOfInt x.re ∧ e rXi = valOfInt x.im)
      (fun e e' => e' = envSet e rXe (valOfNat x.e)) (fun _ => 6 * b + 22) :=
    detSpec_assign_const rXe _ _ (fun _ => valOfNat x.e) (6 * b + 22)
      (fun e h => (evalExpr_get_valOfDyadicC_2 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_2 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  have h6 : DetSpec (.assign rYr (.get (.var rY) (.const 0)))
      (fun e => e rY = valOfDyadicC y ∧ e rXr = valOfInt x.re ∧
        e rXi = valOfInt x.im ∧ e rXe = valOfNat x.e)
      (fun e e' => e' = envSet e rYr (valOfInt y.re)) (fun _ => 6 * b + 18) :=
    detSpec_assign_const rYr _ _ (fun _ => valOfInt y.re) (6 * b + 18)
      (fun e h => (evalExpr_get_valOfDyadicC_0 e (.var rY) y h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_0 e (.var rY) y h.1).2]; simp only [evalExpr, h.1]; omega)
  have h7 : DetSpec (.assign rYi (.get (.var rY) (.const 1)))
      (fun e => e rY = valOfDyadicC y ∧ e rXr = valOfInt x.re ∧
        e rXi = valOfInt x.im ∧ e rXe = valOfNat x.e ∧ e rYr = valOfInt y.re)
      (fun e e' => e' = envSet e rYi (valOfInt y.im)) (fun _ => 6 * b + 20) :=
    detSpec_assign_const rYi _ _ (fun _ => valOfInt y.im) (6 * b + 20)
      (fun e h => (evalExpr_get_valOfDyadicC_1 e (.var rY) y h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_1 e (.var rY) y h.1).2]; simp only [evalExpr, h.1]; omega)
  have h8 : DetSpec (.assign rYe (.get (.var rY) (.const 2)))
      (fun e => e rY = valOfDyadicC y ∧ e rXr = valOfInt x.re ∧
        e rXi = valOfInt x.im ∧ e rXe = valOfNat x.e ∧ e rYr = valOfInt y.re ∧
        e rYi = valOfInt y.im)
      (fun e e' => e' = envSet e rYe (valOfNat y.e)) (fun _ => 6 * b + 22) :=
    detSpec_assign_const rYe _ _ (fun _ => valOfNat y.e) (6 * b + 22)
      (fun e h => (evalExpr_get_valOfDyadicC_2 e (.var rY) y h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_2 e (.var rY) y h.1).2]; simp only [evalExpr, h.1]; omega)
  have h9 : DetSpec (.assign rRe (.sub (.mul (.var rXr) (.var rYr)) (.mul (.var rXi) (.var rYi))))
      (fun e => e rXr = valOfInt x.re ∧ e rXi = valOfInt x.im ∧ e rXe = valOfNat x.e ∧
        e rYr = valOfInt y.re ∧ e rYi = valOfInt y.im ∧ e rYe = valOfNat y.e)
      (fun e e' => e' = envSet e rRe (valOfInt z.re)) (fun _ => 6 * (b + 4) ^ 2) :=
    detSpec_assign_const rRe _ _ (fun _ => valOfInt z.re) (6 * (b + 4) ^ 2)
      (fun e ⟨h1', h2', _, h4', h5', _⟩ => by
        obtain ⟨hm1, _⟩ := evalExpr_mul_int e (.var rXr) (.var rYr) x.re y.re h1' h4'
        obtain ⟨hm2, _⟩ := evalExpr_mul_int e (.var rXi) (.var rYi) x.im y.im h2' h5'
        exact (evalExpr_sub_int e _ _ _ _ hm1 hm2).1)
      (fun e ⟨h1', h2', _, h4', h5', _⟩ => by
        obtain ⟨hm1, cm1⟩ := evalExpr_mul_int e (.var rXr) (.var rYr) x.re y.re h1' h4'
        obtain ⟨hm2, cm2⟩ := evalExpr_mul_int e (.var rXi) (.var rYi) x.im y.im h2' h5'
        rw [(evalExpr_sub_int e _ _ _ _ hm1 hm2).2, cm1, cm2]
        simp only [evalExpr, h1', h2', h4', h5', bitLen_valOfInt]
        have hp1 := hProd _ _ hxr hyr; have hp2 := hProd _ _ hxi hyi
        have hs1 := int_natAbs_mul_size_le x.re y.re; have hs2 := int_natAbs_mul_size_le x.im y.im
        omega)
  have h10 : DetSpec (.assign rIm (.add (.mul (.var rXr) (.var rYi)) (.mul (.var rXi) (.var rYr))))
      (fun e => e rXr = valOfInt x.re ∧ e rXi = valOfInt x.im ∧ e rXe = valOfNat x.e ∧
        e rYr = valOfInt y.re ∧ e rYi = valOfInt y.im ∧ e rYe = valOfNat y.e ∧
        e rRe = valOfInt z.re)
      (fun e e' => e' = envSet e rIm (valOfInt z.im)) (fun _ => 6 * (b + 4) ^ 2) :=
    detSpec_assign_const rIm _ _ (fun _ => valOfInt z.im) (6 * (b + 4) ^ 2)
      (fun e ⟨h1', h2', _, h4', h5', _, _⟩ => by
        obtain ⟨hm1, _⟩ := evalExpr_mul_int e (.var rXr) (.var rYi) x.re y.im h1' h5'
        obtain ⟨hm2, _⟩ := evalExpr_mul_int e (.var rXi) (.var rYr) x.im y.re h2' h4'
        exact (evalExpr_add_int e _ _ _ _ hm1 hm2).1)
      (fun e ⟨h1', h2', _, h4', h5', _, _⟩ => by
        obtain ⟨hm1, cm1⟩ := evalExpr_mul_int e (.var rXr) (.var rYi) x.re y.im h1' h5'
        obtain ⟨hm2, cm2⟩ := evalExpr_mul_int e (.var rXi) (.var rYr) x.im y.re h2' h4'
        rw [(evalExpr_add_int e _ _ _ _ hm1 hm2).2, cm1, cm2]
        simp only [evalExpr, h1', h2', h4', h5', bitLen_valOfInt]
        have hp1 := hProd _ _ hxr hyi; have hp2 := hProd _ _ hxi hyr
        have hs1 := int_natAbs_mul_size_le x.re y.im; have hs2 := int_natAbs_mul_size_le x.im y.re
        omega)
  have h11 : DetSpec (.assign rE (.add (.var rXe) (.var rYe)))
      (fun e => e rXe = valOfNat x.e ∧ e rYe = valOfNat y.e ∧
        e rRe = valOfInt z.re ∧ e rIm = valOfInt z.im)
      (fun e e' => e' = envSet e rE (valOfNat z.e)) (fun _ => 4 * b + 8) :=
    detSpec_assign_const rE _ _ (fun _ => valOfNat z.e) (4 * b + 8)
      (fun e ⟨hxe', hye', _, _⟩ => (evalExpr_add_nat e (.var rXe) (.var rYe) x.e y.e hxe' hye').1)
      (fun e ⟨hxe', hye', _, _⟩ => by
        rw [(evalExpr_add_nat e (.var rXe) (.var rYe) x.e y.e hxe' hye').2]
        simp only [evalExpr, hxe', hye', bitLen_valOfNat]; omega)
  have h12 : DetSpec (.assign dst (eTriple (.var rRe) (.var rIm) (.var rE)))
      (fun e => e rRe = valOfInt z.re ∧ e rIm = valOfInt z.im ∧ e rE = valOfNat z.e)
      (fun _ e' => e' dst = valOfDyadicC z) (fun _ => 20 * b + 30) := by
    refine detSpec_weaken (detSpec_assign_const dst _ _ (fun _ => valOfDyadicC z) (20 * b + 30)
      (fun e ⟨hre, him, he⟩ => (evalExpr_eTriple e (.var rRe) (.var rIm) (.var rE) _ _ _ hre him he).1)
      (fun e ⟨hre, him, he⟩ => by
        rw [(evalExpr_eTriple e (.var rRe) (.var rIm) (.var rE) _ _ _ hre him he).2]
        simp only [evalExpr, hre, him, he, bitLen_valOfInt, bitLen_valOfNat]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have s11 := detSpec_seq_const h11 h12
    (fun e e₁ ⟨_, _, hre, him⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hre,
       by rw [he₁, envSet_ne _ (by omega)]; exact him, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s10 := detSpec_seq_const h10 s11
    (fun e e₁ ⟨_, _, hxe', _, _, hye', hre⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hxe',
       by rw [he₁, envSet_ne _ (by omega)]; exact hye',
       by rw [he₁, envSet_ne _ (by omega)]; exact hre, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s9 := detSpec_seq_const h9 s10
    (fun e e₁ ⟨a1, a2, a3, a4, a5, a6⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact a1,
       by rw [he₁, envSet_ne _ (by omega)]; exact a2,
       by rw [he₁, envSet_ne _ (by omega)]; exact a3,
       by rw [he₁, envSet_ne _ (by omega)]; exact a4,
       by rw [he₁, envSet_ne _ (by omega)]; exact a5,
       by rw [he₁, envSet_ne _ (by omega)]; exact a6, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s8 := detSpec_seq_const h8 s9
    (fun e e₁ ⟨_, a1, a2, a3, a4, a5⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact a1,
       by rw [he₁, envSet_ne _ (by omega)]; exact a2,
       by rw [he₁, envSet_ne _ (by omega)]; exact a3,
       by rw [he₁, envSet_ne _ (by omega)]; exact a4,
       by rw [he₁, envSet_ne _ (by omega)]; exact a5, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s7 := detSpec_seq_const h7 s8
    (fun e e₁ ⟨hY, a1, a2, a3, a4⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hY,
       by rw [he₁, envSet_ne _ (by omega)]; exact a1,
       by rw [he₁, envSet_ne _ (by omega)]; exact a2,
       by rw [he₁, envSet_ne _ (by omega)]; exact a3,
       by rw [he₁, envSet_ne _ (by omega)]; exact a4, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s6 := detSpec_seq_const h6 s7
    (fun e e₁ ⟨hY, a1, a2, a3⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hY,
       by rw [he₁, envSet_ne _ (by omega)]; exact a1,
       by rw [he₁, envSet_ne _ (by omega)]; exact a2,
       by rw [he₁, envSet_ne _ (by omega)]; exact a3, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s5 := detSpec_seq_const h5 s6
    (fun e e₁ ⟨_, hY, a1, a2⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hY,
       by rw [he₁, envSet_ne _ (by omega)]; exact a1,
       by rw [he₁, envSet_ne _ (by omega)]; exact a2, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s4 := detSpec_seq_const h4 s5
    (fun e e₁ ⟨hX, hY, a1⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX,
       by rw [he₁, envSet_ne _ (by omega)]; exact hY,
       by rw [he₁, envSet_ne _ (by omega)]; exact a1, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const h3 s4
    (fun e e₁ ⟨hX, hY⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX,
       by rw [he₁, envSet_ne _ (by omega)]; exact hY, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const h2 s3
    (fun e e₁ ⟨hX, _⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const h1 s2
    (fun e e₁ ⟨_, hY⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_self], by rw [he₁, envSet_ne _ hy_ne]; exact hY⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costMulD
  omega

/-- Complex dyadic conjugation `conjD x`. Uses 4 scratch registers `[base, base + 4)`. -/
def progConjD (xReg dst base : ℕ) : DetProg :=
  let rX := base
  let rXr := base + 1
  let rXi := base + 2
  let rXe := base + 3
  .assign rX (.var xReg) ;;
  .assign rXr (.get (.var rX) (.const 0)) ;;
  .assign rXi (eNeg (.get (.var rX) (.const 1))) ;;
  .assign rXe (.get (.var rX) (.const 2)) ;;
  .assign dst (eTriple (.var rXr) (.var rXi) (.var rXe))

lemma progConjD_mods (xReg dst base : ℕ) :
    ∀ r ∈ (progConjD xReg dst base).mods, r = dst ∨ InBlock r base 4 := by
  intro r hr
  simp only [progConjD, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Linear bit-cost bound for `progConjD`. -/
def costConjD (b : ℕ) : ℕ := 50 * (b + 4)

theorem progConjD_spec (xReg dst base : ℕ) (x : DyadicC) :
    DetSpec (progConjD xReg dst base)
      (fun env => env xReg = valOfDyadicC x)
      (fun _ env' => env' dst = valOfDyadicC (conjD x))
      (fun _ => costConjD x.coordBitLen) := by
  unfold progConjD
  set rX := base
  set rXr := base + 1
  set rXi := base + 2
  set rXe := base + 3
  set b := x.coordBitLen
  have hxr : x.re.natAbs.size + 1 ≤ b := dyadicC_re_size_le x
  have hxi : x.im.natAbs.size + 1 ≤ b := dyadicC_im_size_le x
  have hxes : x.e.size + 1 ≤ b := dyadicC_e_size_le x
  have hLx : (valOfDyadicC x).bitLen ≤ 3 * b + 7 := bitLen_valOfDyadicC_le x
  have h1 : DetSpec (.assign rX (.var xReg))
      (fun e => e xReg = valOfDyadicC x) (fun e e' => e' = envSet e rX (valOfDyadicC x))
      (fun _ => 3 * b + 7) :=
    detSpec_assign_const rX _ _ (fun _ => valOfDyadicC x) (3 * b + 7)
      (fun e h => by simp [evalExpr, h]) (fun e h => by simp [evalExpr, h]; exact hLx)
  have h2 : DetSpec (.assign rXr (.get (.var rX) (.const 0)))
      (fun e => e rX = valOfDyadicC x) (fun e e' => e' = envSet e rXr (valOfInt x.re))
      (fun _ => 6 * b + 18) :=
    detSpec_assign_const rXr _ _ (fun _ => valOfInt x.re) (6 * b + 18)
      (fun e h => (evalExpr_get_valOfDyadicC_0 e (.var rX) x h).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_0 e (.var rX) x h).2]; simp only [evalExpr, h]; omega)
  have h3 : DetSpec (.assign rXi (eNeg (.get (.var rX) (.const 1))))
      (fun e => e rX = valOfDyadicC x ∧ e rXr = valOfInt x.re)
      (fun e e' => e' = envSet e rXi (valOfInt (-x.im))) (fun _ => 7 * b + 26) :=
    detSpec_assign_const rXi _ _ (fun _ => valOfInt (-x.im)) (7 * b + 26)
      (fun e h => by
        obtain ⟨h1', _⟩ := evalExpr_get_valOfDyadicC_1 e (.var rX) x h.1
        exact (evalExpr_neg_int e _ x.im h1').1)
      (fun e h => by
        obtain ⟨h1', c1⟩ := evalExpr_get_valOfDyadicC_1 e (.var rX) x h.1
        rw [(evalExpr_neg_int e _ x.im h1').2, c1]
        simp only [evalExpr, h.1, bitLen_valOfInt]; omega)
  have h4 : DetSpec (.assign rXe (.get (.var rX) (.const 2)))
      (fun e => e rX = valOfDyadicC x ∧ e rXr = valOfInt x.re ∧ e rXi = valOfInt (-x.im))
      (fun e e' => e' = envSet e rXe (valOfNat x.e)) (fun _ => 6 * b + 22) :=
    detSpec_assign_const rXe _ _ (fun _ => valOfNat x.e) (6 * b + 22)
      (fun e h => (evalExpr_get_valOfDyadicC_2 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_2 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  have h5 : DetSpec (.assign dst (eTriple (.var rXr) (.var rXi) (.var rXe)))
      (fun e => e rXr = valOfInt x.re ∧ e rXi = valOfInt (-x.im) ∧ e rXe = valOfNat x.e)
      (fun _ e' => e' dst = valOfDyadicC (conjD x)) (fun _ => 10 * b + 24) := by
    refine detSpec_weaken (detSpec_assign_const dst _ _ (fun _ => valOfDyadicC (conjD x)) (10 * b + 24)
      (fun e ⟨hre, him, he⟩ => (evalExpr_eTriple e (.var rXr) (.var rXi) (.var rXe) _ _ _ hre him he).1)
      (fun e ⟨hre, him, he⟩ => by
        rw [(evalExpr_eTriple e (.var rXr) (.var rXi) (.var rXe) _ _ _ hre him he).2]
        simp only [evalExpr, hre, him, he, bitLen_valOfInt, bitLen_valOfNat, Int.natAbs_neg]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have s4 := detSpec_seq_const h4 h5
    (fun e e₁ ⟨_, a1, a2⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact a1,
       by rw [he₁, envSet_ne _ (by omega)]; exact a2, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const h3 s4
    (fun e e₁ ⟨hX, a1⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX,
       by rw [he₁, envSet_ne _ (by omega)]; exact a1, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const h2 s3
    (fun e e₁ hX he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const h1 s2
    (fun _ _ _ he₁ _ => by rw [he₁, envSet_self]) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costConjD
  omega

/-- Align a complex dyadic number `x` to target exponent `E` (`alignD x E`).
Uses 7 scratch registers `[base, base + 7)`. -/
def progAlignD (xReg eReg dst base : ℕ) : DetProg :=
  let rX := base
  let rE := base + 1
  let rXr := base + 2
  let rXi := base + 3
  let rXe := base + 4
  let rS := base + 5
  let rOut := base + 6
  .assign rX (.var xReg) ;;
  .assign rE (.var eReg) ;;
  .assign rXr (.get (.var rX) (.const 0)) ;;
  .assign rXi (.get (.var rX) (.const 1)) ;;
  .assign rXe (.get (.var rX) (.const 2)) ;;
  .ite (.le (.var rXe) (.var rE))
    (.assign rS (.sub (.var rE) (.var rXe)) ;;
     .assign rXr (.shiftL (.var rXr) (.var rS)) ;;
     .assign rXi (.shiftL (.var rXi) (.var rS)) ;;
     .assign rOut (eTriple (.var rXr) (.var rXi) (.var rE)))
    (.assign rOut (.var rX)) ;;
  .assign dst (.var rOut)

lemma progAlignD_mods (xReg eReg dst base : ℕ) :
    ∀ r ∈ (progAlignD xReg eReg dst base).mods, r = dst ∨ InBlock r base 7 := by
  intro r hr
  simp only [progAlignD, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | ((rfl | rfl | rfl | rfl) | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Linear bit-cost bound for `progAlignD`. -/
def costAlignD (b E : ℕ) : ℕ := 80 * (b + E + 4)

theorem progAlignD_spec (xReg eReg dst base : ℕ) (x : DyadicC) (E : ℕ)
    (heReg : OutBlock eReg base 7) :
    DetSpec (progAlignD xReg eReg dst base)
      (fun env => env xReg = valOfDyadicC x ∧ env eReg = valOfNat E)
      (fun _ env' => env' dst = valOfDyadicC (alignD x E))
      (fun _ => costAlignD x.coordBitLen E) := by
  unfold progAlignD
  set rX := base
  set rE := base + 1
  set rXr := base + 2
  set rXi := base + 3
  set rXe := base + 4
  set rS := base + 5
  set rOut := base + 6
  set b := x.coordBitLen
  set z := alignD x E
  have he_ne : eReg ≠ rX := outBlock_ne_inBlock heReg ⟨by omega, by omega⟩
  have hxr : x.re.natAbs.size + 1 ≤ b := dyadicC_re_size_le x
  have hxi : x.im.natAbs.size + 1 ≤ b := dyadicC_im_size_le x
  have hxe : x.e + 1 ≤ b := dyadicC_e_le x
  have hxes : x.e.size + 1 ≤ b := dyadicC_e_size_le x
  have hEs : E.size ≤ E := nat_size_le_self E
  have hLx : (valOfDyadicC x).bitLen ≤ 3 * b + 7 := bitLen_valOfDyadicC_le x
  have hLz : (valOfDyadicC z).bitLen ≤ 3 * (b + E) + 7 := by
    have h1 := bitLen_valOfDyadicC_le z; have h2 := alignD_coordBitLen_le x E; dsimp only [z] at h1 ⊢; omega
  have h1 : DetSpec (.assign rX (.var xReg))
      (fun e => e xReg = valOfDyadicC x ∧ e eReg = valOfNat E)
      (fun e e' => e' = envSet e rX (valOfDyadicC x)) (fun _ => 3 * b + 7) :=
    detSpec_assign_const rX _ _ (fun _ => valOfDyadicC x) (3 * b + 7)
      (fun e h => by simp [evalExpr, h.1]) (fun e h => by simp [evalExpr, h.1]; exact hLx)
  have h2 : DetSpec (.assign rE (.var eReg))
      (fun e => e rX = valOfDyadicC x ∧ e eReg = valOfNat E)
      (fun e e' => e' = envSet e rE (valOfNat E)) (fun _ => E + 2) :=
    detSpec_assign_const rE _ _ (fun _ => valOfNat E) (E + 2)
      (fun e h => by simp [evalExpr, h.2])
      (fun e h => by simp [evalExpr, h.2, bitLen_valOfNat]; omega)
  have h3 : DetSpec (.assign rXr (.get (.var rX) (.const 0)))
      (fun e => e rX = valOfDyadicC x ∧ e rE = valOfNat E)
      (fun e e' => e' = envSet e rXr (valOfInt x.re)) (fun _ => 6 * b + 18) :=
    detSpec_assign_const rXr _ _ (fun _ => valOfInt x.re) (6 * b + 18)
      (fun e h => (evalExpr_get_valOfDyadicC_0 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_0 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  have h4 : DetSpec (.assign rXi (.get (.var rX) (.const 1)))
      (fun e => e rX = valOfDyadicC x ∧ e rE = valOfNat E ∧ e rXr = valOfInt x.re)
      (fun e e' => e' = envSet e rXi (valOfInt x.im)) (fun _ => 6 * b + 20) :=
    detSpec_assign_const rXi _ _ (fun _ => valOfInt x.im) (6 * b + 20)
      (fun e h => (evalExpr_get_valOfDyadicC_1 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_1 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  have h5 : DetSpec (.assign rXe (.get (.var rX) (.const 2)))
      (fun e => e rX = valOfDyadicC x ∧ e rE = valOfNat E ∧
        e rXr = valOfInt x.re ∧ e rXi = valOfInt x.im)
      (fun e e' => e' = envSet e rXe (valOfNat x.e)) (fun _ => 6 * b + 22) :=
    detSpec_assign_const rXe _ _ (fun _ => valOfNat x.e) (6 * b + 22)
      (fun e h => (evalExpr_get_valOfDyadicC_2 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_2 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  set PreIte : (ℕ → Val) → Prop := fun e =>
    e rX = valOfDyadicC x ∧ e rE = valOfNat E ∧ e rXr = valOfInt x.re ∧
    e rXi = valOfInt x.im ∧ e rXe = valOfNat x.e
  have hIte : DetSpec
      (.ite (.le (.var rXe) (.var rE))
        (.assign rS (.sub (.var rE) (.var rXe)) ;;
         .assign rXr (.shiftL (.var rXr) (.var rS)) ;;
         .assign rXi (.shiftL (.var rXi) (.var rS)) ;;
         .assign rOut (eTriple (.var rXr) (.var rXi) (.var rE)))
        (.assign rOut (.var rX)))
      PreIte (fun _ e' => e' rOut = valOfDyadicC z)
      (fun _ => (2 * b + 2 * E + 8) +
        max (1 + (2 * b + 2 * E + 8) + (1 + (2 * b + 2 * E + 8) +
          (1 + (2 * b + 2 * E + 8) + (10 * b + 10 * E + 26)))) (3 * b + 7)) := by
    refine detSpec_ite_const (Bg := 2 * b + 2 * E + 8) ?_ ?_ ?_
    · intro e ⟨_, hE, _, _, hXe⟩
      rw [(evalExpr_le_nat e (.var rXe) (.var rE) x.e E hXe hE).2]
      simp only [evalExpr, hXe, hE, bitLen_valOfNat]; omega
    · intro env ⟨hP, hcond⟩
      have hle : x.e ≤ E := by
        have hv := (evalExpr_le_nat env (.var rXe) (.var rE) x.e E hP.2.2.2.2 hP.2.1).1
        rw [hv] at hcond; split_ifs at hcond with h
        · exact h
        · simp at hcond
      set s := E - x.e
      have hss : s.size ≤ E := le_trans (nat_size_le_self s) (by omega)
      have hz_eq : z = ⟨x.re * (2 : ℤ) ^ s, x.im * (2 : ℤ) ^ s, E⟩ := by
        simp [z, alignD, hle, s]
      have hT1 : DetSpec (.assign rS (.sub (.var rE) (.var rXe)))
          PreIte (fun e e' => e' = envSet e rS (valOfNat s)) (fun _ => 2 * b + 2 * E + 8) :=
        detSpec_assign_const rS _ _ (fun _ => valOfNat s) (2 * b + 2 * E + 8)
          (fun e h => (evalExpr_sub_nat e (.var rE) (.var rXe) E x.e hle h.2.1 h.2.2.2.2).1)
          (fun e h => by
            rw [(evalExpr_sub_nat e (.var rE) (.var rXe) E x.e hle h.2.1 h.2.2.2.2).2]
            simp only [evalExpr, h.2.1, h.2.2.2.2, bitLen_valOfNat]; omega)
      have hT2 : DetSpec (.assign rXr (.shiftL (.var rXr) (.var rS)))
          (fun e => e rE = valOfNat E ∧ e rXr = valOfInt x.re ∧
            e rXi = valOfInt x.im ∧ e rS = valOfNat s)
          (fun e e' => e' = envSet e rXr (valOfInt (x.re * (2 : ℤ) ^ s)))
          (fun _ => 2 * b + 2 * E + 8) :=
        detSpec_assign_const rXr _ _ (fun _ => valOfInt (x.re * (2 : ℤ) ^ s)) (2 * b + 2 * E + 8)
          (fun e h => (evalExpr_shiftL_int e (.var rXr) (.var rS) x.re s h.2.1 h.2.2.2).1)
          (fun e h => by
            rw [(evalExpr_shiftL_int e (.var rXr) (.var rS) x.re s h.2.1 h.2.2.2).2]
            simp only [evalExpr, h.2.1, h.2.2.2, bitLen_valOfInt, bitLen_valOfNat]; omega)
      have hT3 : DetSpec (.assign rXi (.shiftL (.var rXi) (.var rS)))
          (fun e => e rE = valOfNat E ∧ e rXr = valOfInt (x.re * (2 : ℤ) ^ s) ∧
            e rXi = valOfInt x.im ∧ e rS = valOfNat s)
          (fun e e' => e' = envSet e rXi (valOfInt (x.im * (2 : ℤ) ^ s)))
          (fun _ => 2 * b + 2 * E + 8) :=
        detSpec_assign_const rXi _ _ (fun _ => valOfInt (x.im * (2 : ℤ) ^ s)) (2 * b + 2 * E + 8)
          (fun e h => (evalExpr_shiftL_int e (.var rXi) (.var rS) x.im s h.2.2.1 h.2.2.2).1)
          (fun e h => by
            rw [(evalExpr_shiftL_int e (.var rXi) (.var rS) x.im s h.2.2.1 h.2.2.2).2]
            simp only [evalExpr, h.2.2.1, h.2.2.2, bitLen_valOfInt, bitLen_valOfNat]; omega)
      have hT4 : DetSpec (.assign rOut (eTriple (.var rXr) (.var rXi) (.var rE)))
          (fun e => e rE = valOfNat E ∧ e rXr = valOfInt (x.re * (2 : ℤ) ^ s) ∧
            e rXi = valOfInt (x.im * (2 : ℤ) ^ s))
          (fun _ e' => e' rOut = valOfDyadicC z) (fun _ => 10 * b + 10 * E + 26) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => valOfDyadicC z)
          (10 * b + 10 * E + 26)
          (fun e ⟨hE, hre, him⟩ => by
            rw [hz_eq]
            exact (evalExpr_eTriple e (.var rXr) (.var rXi) (.var rE) _ _ _ hre him hE).1)
          (fun e ⟨hE, hre, him⟩ => by
            rw [(evalExpr_eTriple e (.var rXr) (.var rXi) (.var rE) _ _ _ hre him hE).2]
            have hr' := int_natAbs_mul_two_pow_size_le x.re s
            have hi' := int_natAbs_mul_two_pow_size_le x.im s
            simp only [evalExpr, hE, hre, him, bitLen_valOfInt, bitLen_valOfNat]; omega))
          (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
      have s3 := detSpec_seq_const hT3 hT4
        (fun e e₁ ⟨hE, hre, _, _⟩ he₁ _ =>
          ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hE,
           by rw [he₁, envSet_ne _ (by omega)]; exact hre, by rw [he₁, envSet_self]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s2 := detSpec_seq_const hT2 s3
        (fun e e₁ ⟨hE, _, him, hS⟩ he₁ _ =>
          ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hE,
           by rw [he₁, envSet_self],
           by rw [he₁, envSet_ne _ (by omega)]; exact him,
           by rw [he₁, envSet_ne _ (by omega)]; exact hS⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s1 := detSpec_seq_const hT1 s2
        (fun e e₁ ⟨_, hE, hre, him, _⟩ he₁ _ =>
          ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hE,
           by rw [he₁, envSet_ne _ (by omega)]; exact hre,
           by rw [he₁, envSet_ne _ (by omega)]; exact him, by rw [he₁, envSet_self]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact s1 env hP
    · intro env ⟨hP, hcond⟩
      have hnot : ¬ x.e ≤ E := by
        have hv := (evalExpr_le_nat env (.var rXe) (.var rE) x.e E hP.2.2.2.2 hP.2.1).1
        rw [hv] at hcond; split_ifs at hcond with h
        · simp at hcond
        · exact h
      have hz_eq : z = x := by simp [z, alignD, hnot]
      have hF : DetSpec (.assign rOut (.var rX)) PreIte (fun _ e' => e' rOut = valOfDyadicC z)
          (fun _ => 3 * b + 7) :=
        detSpec_weaken (detSpec_assign_const rOut (.var rX) _ (fun _ => valOfDyadicC z) (3 * b + 7)
          (fun e h => by simp [evalExpr, h.1, hz_eq])
          (fun e h => by simp [evalExpr, h.1]; exact hLx))
          (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
      exact hF env hP
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun e => e rOut = valOfDyadicC z) (fun _ e' => e' dst = valOfDyadicC z)
      (fun _ => 3 * (b + E) + 7) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfDyadicC z)
      (3 * (b + E) + 7)
      (fun e h => by simp [evalExpr, h]) (fun e h => by simp [evalExpr, h]; exact hLz))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have s6 := detSpec_seq_const hIte hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s5 := detSpec_seq_const h5 s6
    (fun e e₁ ⟨hX, hE, hre, him⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX,
       by rw [he₁, envSet_ne _ (by omega)]; exact hE,
       by rw [he₁, envSet_ne _ (by omega)]; exact hre,
       by rw [he₁, envSet_ne _ (by omega)]; exact him, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s4 := detSpec_seq_const h4 s5
    (fun e e₁ ⟨hX, hE, hre⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX,
       by rw [he₁, envSet_ne _ (by omega)]; exact hE,
       by rw [he₁, envSet_ne _ (by omega)]; exact hre, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const h3 s4
    (fun e e₁ ⟨hX, hE⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX,
       by rw [he₁, envSet_ne _ (by omega)]; exact hE, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const h2 s3
    (fun e e₁ ⟨hX, _⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const h1 s2
    (fun e e₁ ⟨_, hE⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_self], by rw [he₁, envSet_ne _ he_ne]; exact hE⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costAlignD
  have hmax : max (1 + (2 * b + 2 * E + 8) + (1 + (2 * b + 2 * E + 8) +
      (1 + (2 * b + 2 * E + 8) + (10 * b + 10 * E + 26)))) (3 * b + 7) =
      1 + (2 * b + 2 * E + 8) + (1 + (2 * b + 2 * E + 8) +
        (1 + (2 * b + 2 * E + 8) + (10 * b + 10 * E + 26))) := max_eq_left (by omega)
  rw [hmax]
  omega

/-- Scale a complex dyadic number `x` by `2 ^ k` (`k : ℤ`, `scalePow2D x k`).
Uses 6 scratch registers `[base, base + 6)`. -/
def progScalePow2D (xReg kReg dst base : ℕ) : DetProg :=
  let rX := base
  let rK := base + 1
  let rXr := base + 2
  let rXi := base + 3
  let rXe := base + 4
  let rOut := base + 5
  .assign rX (.var xReg) ;;
  .assign rK (.var kReg) ;;
  .assign rXr (.get (.var rX) (.const 0)) ;;
  .assign rXi (.get (.var rX) (.const 1)) ;;
  .assign rXe (.get (.var rX) (.const 2)) ;;
  .ite (.le (.const 0) (.var rK))
    (.assign rXr (.shiftL (.var rXr) (.var rK)) ;;
     .assign rXi (.shiftL (.var rXi) (.var rK)) ;;
     .assign rOut (eTriple (.var rXr) (.var rXi) (.var rXe)))
    (.assign rXe (.sub (.var rXe) (.var rK)) ;;
     .assign rOut (eTriple (.var rXr) (.var rXi) (.var rXe))) ;;
  .assign dst (.var rOut)

lemma progScalePow2D_mods (xReg kReg dst base : ℕ) :
    ∀ r ∈ (progScalePow2D xReg kReg dst base).mods, r = dst ∨ InBlock r base 6 := by
  intro r hr
  simp only [progScalePow2D, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | ((rfl | rfl | rfl) | (rfl | rfl)) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Linear bit-cost bound for `progScalePow2D`. -/
def costScalePow2D (b k : ℕ) : ℕ := 80 * (b + k + 4)

theorem progScalePow2D_spec (xReg kReg dst base : ℕ) (x : DyadicC) (k : ℤ)
    (hkReg : OutBlock kReg base 6) :
    DetSpec (progScalePow2D xReg kReg dst base)
      (fun env => env xReg = valOfDyadicC x ∧ env kReg = valOfInt k)
      (fun _ env' => env' dst = valOfDyadicC (scalePow2D x k))
      (fun _ => costScalePow2D x.coordBitLen k.natAbs) := by
  unfold progScalePow2D
  set rX := base
  set rK := base + 1
  set rXr := base + 2
  set rXi := base + 3
  set rXe := base + 4
  set rOut := base + 5
  set b := x.coordBitLen
  set ka := k.natAbs
  set z := scalePow2D x k
  have hk_ne : kReg ≠ rX := outBlock_ne_inBlock hkReg ⟨by omega, by omega⟩
  have hxr : x.re.natAbs.size + 1 ≤ b := dyadicC_re_size_le x
  have hxi : x.im.natAbs.size + 1 ≤ b := dyadicC_im_size_le x
  have hxe : x.e + 1 ≤ b := dyadicC_e_le x
  have hxes : x.e.size + 1 ≤ b := dyadicC_e_size_le x
  have hks : k.natAbs.size ≤ ka := nat_size_le_self k.natAbs
  have hLx : (valOfDyadicC x).bitLen ≤ 3 * b + 7 := bitLen_valOfDyadicC_le x
  have hLz : (valOfDyadicC z).bitLen ≤ 3 * (b + ka) + 7 := by
    have h1 := bitLen_valOfDyadicC_le z; have h2 := scalePow2D_coordBitLen_le x k
    dsimp only [z, ka] at h1 ⊢; omega
  have h1 : DetSpec (.assign rX (.var xReg))
      (fun e => e xReg = valOfDyadicC x ∧ e kReg = valOfInt k)
      (fun e e' => e' = envSet e rX (valOfDyadicC x)) (fun _ => 3 * b + 7) :=
    detSpec_assign_const rX _ _ (fun _ => valOfDyadicC x) (3 * b + 7)
      (fun e h => by simp [evalExpr, h.1]) (fun e h => by simp [evalExpr, h.1]; exact hLx)
  have h2 : DetSpec (.assign rK (.var kReg))
      (fun e => e rX = valOfDyadicC x ∧ e kReg = valOfInt k)
      (fun e e' => e' = envSet e rK (valOfInt k)) (fun _ => ka + 2) :=
    detSpec_assign_const rK _ _ (fun _ => valOfInt k) (ka + 2)
      (fun e h => by simp [evalExpr, h.2])
      (fun e h => by simp [evalExpr, h.2, bitLen_valOfInt]; omega)
  have h3 : DetSpec (.assign rXr (.get (.var rX) (.const 0)))
      (fun e => e rX = valOfDyadicC x ∧ e rK = valOfInt k)
      (fun e e' => e' = envSet e rXr (valOfInt x.re)) (fun _ => 6 * b + 18) :=
    detSpec_assign_const rXr _ _ (fun _ => valOfInt x.re) (6 * b + 18)
      (fun e h => (evalExpr_get_valOfDyadicC_0 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_0 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  have h4 : DetSpec (.assign rXi (.get (.var rX) (.const 1)))
      (fun e => e rX = valOfDyadicC x ∧ e rK = valOfInt k ∧ e rXr = valOfInt x.re)
      (fun e e' => e' = envSet e rXi (valOfInt x.im)) (fun _ => 6 * b + 20) :=
    detSpec_assign_const rXi _ _ (fun _ => valOfInt x.im) (6 * b + 20)
      (fun e h => (evalExpr_get_valOfDyadicC_1 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_1 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  have h5 : DetSpec (.assign rXe (.get (.var rX) (.const 2)))
      (fun e => e rX = valOfDyadicC x ∧ e rK = valOfInt k ∧
        e rXr = valOfInt x.re ∧ e rXi = valOfInt x.im)
      (fun e e' => e' = envSet e rXe (valOfNat x.e)) (fun _ => 6 * b + 22) :=
    detSpec_assign_const rXe _ _ (fun _ => valOfNat x.e) (6 * b + 22)
      (fun e h => (evalExpr_get_valOfDyadicC_2 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_2 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  set PreIte : (ℕ → Val) → Prop := fun e =>
    e rK = valOfInt k ∧ e rXr = valOfInt x.re ∧ e rXi = valOfInt x.im ∧ e rXe = valOfNat x.e
  have hIte : DetSpec
      (.ite (.le (.const 0) (.var rK))
        (.assign rXr (.shiftL (.var rXr) (.var rK)) ;;
         .assign rXi (.shiftL (.var rXi) (.var rK)) ;;
         .assign rOut (eTriple (.var rXr) (.var rXi) (.var rXe)))
        (.assign rXe (.sub (.var rXe) (.var rK)) ;;
         .assign rOut (eTriple (.var rXr) (.var rXi) (.var rXe))))
      PreIte (fun _ e' => e' rOut = valOfDyadicC z)
      (fun _ => (2 * ka + 8) +
        max (1 + (2 * b + 2 * ka + 8) + (1 + (2 * b + 2 * ka + 8) + (10 * b + 10 * ka + 26)))
            (1 + (2 * b + 2 * ka + 8) + (10 * b + 10 * ka + 26))) := by
    refine detSpec_ite_const (Bg := 2 * ka + 8) ?_ ?_ ?_
    · intro e ⟨hK, _, _, _⟩
      have h0 : (evalExpr e (.const 0)).1 = valOfInt 0 := rfl
      rw [(evalExpr_le_int e (.const 0) (.var rK) 0 k h0 hK).2]
      simp only [evalExpr, hK, bitLen_valOfInt, Int.natAbs_zero, Nat.size_zero]; omega
    · intro env ⟨hP, hcond⟩
      have hk0 : 0 ≤ k := by
        have h0 : (evalExpr env (.const 0)).1 = valOfInt 0 := rfl
        have hv := (evalExpr_le_int env (.const 0) (.var rK) 0 k h0 hP.1).1
        rw [hv] at hcond; split_ifs at hcond with h
        · exact h
        · simp at hcond
      have hkn : valOfInt k = valOfNat k.toNat := by
        simp [valOfInt, valOfNat, Int.toNat_of_nonneg hk0]
      have hkt : k.toNat = ka := by omega
      have hz_eq : z = ⟨x.re * (2 : ℤ) ^ k.toNat, x.im * (2 : ℤ) ^ k.toNat, x.e⟩ := by
        simp [z, scalePow2D, hk0]
      have hT1 : DetSpec (.assign rXr (.shiftL (.var rXr) (.var rK)))
          PreIte (fun e e' => e' = envSet e rXr (valOfInt (x.re * (2 : ℤ) ^ k.toNat)))
          (fun _ => 2 * b + 2 * ka + 8) :=
        detSpec_assign_const rXr _ _ _ (2 * b + 2 * ka + 8)
          (fun e h => (evalExpr_shiftL_int e (.var rXr) (.var rK) x.re k.toNat h.2.1 (h.1.trans hkn)).1)
          (fun e h => by
            rw [(evalExpr_shiftL_int e (.var rXr) (.var rK) x.re k.toNat h.2.1 (h.1.trans hkn)).2]
            simp only [evalExpr, h.2.1, h.1, bitLen_valOfInt]; omega)
      have hT2 : DetSpec (.assign rXi (.shiftL (.var rXi) (.var rK)))
          (fun e => e rK = valOfInt k ∧ e rXr = valOfInt (x.re * (2 : ℤ) ^ k.toNat) ∧
            e rXi = valOfInt x.im ∧ e rXe = valOfNat x.e)
          (fun e e' => e' = envSet e rXi (valOfInt (x.im * (2 : ℤ) ^ k.toNat)))
          (fun _ => 2 * b + 2 * ka + 8) :=
        detSpec_assign_const rXi _ _ _ (2 * b + 2 * ka + 8)
          (fun e h => (evalExpr_shiftL_int e (.var rXi) (.var rK) x.im k.toNat h.2.2.1 (h.1.trans hkn)).1)
          (fun e h => by
            rw [(evalExpr_shiftL_int e (.var rXi) (.var rK) x.im k.toNat h.2.2.1 (h.1.trans hkn)).2]
            simp only [evalExpr, h.2.2.1, h.1, bitLen_valOfInt]; omega)
      have hT3 : DetSpec (.assign rOut (eTriple (.var rXr) (.var rXi) (.var rXe)))
          (fun e => e rXr = valOfInt (x.re * (2 : ℤ) ^ k.toNat) ∧
            e rXi = valOfInt (x.im * (2 : ℤ) ^ k.toNat) ∧ e rXe = valOfNat x.e)
          (fun _ e' => e' rOut = valOfDyadicC z) (fun _ => 10 * b + 10 * ka + 26) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => valOfDyadicC z)
          (10 * b + 10 * ka + 26)
          (fun e ⟨hre, him, hxe'⟩ => by
            rw [hz_eq]
            exact (evalExpr_eTriple e (.var rXr) (.var rXi) (.var rXe) _ _ _ hre him hxe').1)
          (fun e ⟨hre, him, hxe'⟩ => by
            rw [(evalExpr_eTriple e (.var rXr) (.var rXi) (.var rXe) _ _ _ hre him hxe').2]
            have hr' := int_natAbs_mul_two_pow_size_le x.re k.toNat
            have hi' := int_natAbs_mul_two_pow_size_le x.im k.toNat
            simp only [evalExpr, hre, him, hxe', bitLen_valOfInt, bitLen_valOfNat]; omega))
          (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
      have s2 := detSpec_seq_const hT2 hT3
        (fun e e₁ ⟨_, hre, _, hxe'⟩ he₁ _ =>
          ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hre,
           by rw [he₁, envSet_self], by rw [he₁, envSet_ne _ (by omega)]; exact hxe'⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s1 := detSpec_seq_const hT1 s2
        (fun e e₁ ⟨hK, _, him, hxe'⟩ he₁ _ =>
          ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hK,
           by rw [he₁, envSet_self],
           by rw [he₁, envSet_ne _ (by omega)]; exact him,
           by rw [he₁, envSet_ne _ (by omega)]; exact hxe'⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact s1 env hP
    · intro env ⟨hP, hcond⟩
      have hnot : ¬ 0 ≤ k := by
        have h0 : (evalExpr env (.const 0)).1 = valOfInt 0 := rfl
        have hv := (evalExpr_le_int env (.const 0) (.var rK) 0 k h0 hP.1).1
        rw [hv] at hcond; split_ifs at hcond with h
        · simp at hcond
        · exact h
      have hsub_eq : (x.e : ℤ) - k = ((x.e + (-k).toNat : ℕ) : ℤ) := by omega
      have hkt : (-k).toNat = ka := by omega
      have hz_eq : z = ⟨x.re, x.im, x.e + (-k).toNat⟩ := by simp [z, scalePow2D, hnot]
      have hF1 : DetSpec (.assign rXe (.sub (.var rXe) (.var rK)))
          PreIte (fun e e' => e' = envSet e rXe (valOfNat (x.e + (-k).toNat)))
          (fun _ => 2 * b + 2 * ka + 8) :=
        detSpec_assign_const rXe _ _ _ (2 * b + 2 * ka + 8)
          (fun e h => by
            have := (evalExpr_sub_int e (.var rXe) (.var rK) (x.e : ℤ) k h.2.2.2 h.1).1
            rw [this, hsub_eq]; rfl)
          (fun e h => by
            rw [(evalExpr_sub_int e (.var rXe) (.var rK) (x.e : ℤ) k h.2.2.2 h.1).2]
            simp only [evalExpr, h.2.2.2, h.1, bitLen_valOfInt, bitLen_valOfNat, Int.natAbs_natCast]; omega)
      have hF2 : DetSpec (.assign rOut (eTriple (.var rXr) (.var rXi) (.var rXe)))
          (fun e => e rXr = valOfInt x.re ∧ e rXi = valOfInt x.im ∧
            e rXe = valOfNat (x.e + (-k).toNat))
          (fun _ e' => e' rOut = valOfDyadicC z) (fun _ => 10 * b + 10 * ka + 26) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => valOfDyadicC z)
          (10 * b + 10 * ka + 26)
          (fun e ⟨hre, him, hxe'⟩ => by
            rw [hz_eq]
            exact (evalExpr_eTriple e (.var rXr) (.var rXi) (.var rXe) _ _ _ hre him hxe').1)
          (fun e ⟨hre, him, hxe'⟩ => by
            rw [(evalExpr_eTriple e (.var rXr) (.var rXi) (.var rXe) _ _ _ hre him hxe').2]
            have hes' : (x.e + (-k).toNat).size ≤ x.e + (-k).toNat := nat_size_le_self _
            simp only [evalExpr, hre, him, hxe', bitLen_valOfInt, bitLen_valOfNat]; omega))
          (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
      have s1 := detSpec_seq_const hF1 hF2
        (fun e e₁ ⟨_, hre, him, _⟩ he₁ _ =>
          ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hre,
           by rw [he₁, envSet_ne _ (by omega)]; exact him, by rw [he₁, envSet_self]⟩)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact s1 env hP
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun e => e rOut = valOfDyadicC z) (fun _ e' => e' dst = valOfDyadicC z)
      (fun _ => 3 * (b + ka) + 7) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfDyadicC z)
      (3 * (b + ka) + 7)
      (fun e h => by simp [evalExpr, h]) (fun e h => by simp [evalExpr, h]; exact hLz))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have s6 := detSpec_seq_const hIte hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s5 := detSpec_seq_const h5 s6
    (fun e e₁ ⟨_, hK, hre, him⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hK,
       by rw [he₁, envSet_ne _ (by omega)]; exact hre,
       by rw [he₁, envSet_ne _ (by omega)]; exact him, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s4 := detSpec_seq_const h4 s5
    (fun e e₁ ⟨hX, hK, hre⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX,
       by rw [he₁, envSet_ne _ (by omega)]; exact hK,
       by rw [he₁, envSet_ne _ (by omega)]; exact hre, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const h3 s4
    (fun e e₁ ⟨hX, hK⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX,
       by rw [he₁, envSet_ne _ (by omega)]; exact hK, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const h2 s3
    (fun e e₁ ⟨hX, _⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const h1 s2
    (fun e e₁ ⟨_, hK⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_self], by rw [he₁, envSet_ne _ hk_ne]; exact hK⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costScalePow2D
  have hmax : max (1 + (2 * b + 2 * ka + 8) + (1 + (2 * b + 2 * ka + 8) + (10 * b + 10 * ka + 26)))
      (1 + (2 * b + 2 * ka + 8) + (10 * b + 10 * ka + 26)) =
      1 + (2 * b + 2 * ka + 8) + (1 + (2 * b + 2 * ka + 8) + (10 * b + 10 * ka + 26)) :=
    max_eq_left (by omega)
  rw [hmax]
  omega

/-- Squared modulus `normSqD x = ⟨x.re² + x.im², 0, 2 * x.e⟩`. Uses 6 scratch registers. -/
def progNormSqD (xReg dst base : ℕ) : DetProg :=
  let rX := base
  let rXr := base + 1
  let rXi := base + 2
  let rXe := base + 3
  let rRe := base + 4
  let rE := base + 5
  .assign rX (.var xReg) ;;
  .assign rXr (.get (.var rX) (.const 0)) ;;
  .assign rXi (.get (.var rX) (.const 1)) ;;
  .assign rXe (.get (.var rX) (.const 2)) ;;
  .assign rRe (.add (.mul (.var rXr) (.var rXr)) (.mul (.var rXi) (.var rXi))) ;;
  .assign rE (.add (.var rXe) (.var rXe)) ;;
  .assign dst (eTriple (.var rRe) (.const 0) (.var rE))

lemma progNormSqD_mods (xReg dst base : ℕ) :
    ∀ r ∈ (progNormSqD xReg dst base).mods, r = dst ∨ InBlock r base 6 := by
  intro r hr
  simp only [progNormSqD, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Quadratic bit-cost bound for `progNormSqD`. -/
def costNormSqD (b : ℕ) : ℕ := 50 * (b + 4) ^ 2

theorem progNormSqD_spec (xReg dst base : ℕ) (x : DyadicC) :
    DetSpec (progNormSqD xReg dst base)
      (fun env => env xReg = valOfDyadicC x)
      (fun _ env' => env' dst = valOfDyadicC (normSqD x))
      (fun _ => costNormSqD x.coordBitLen) := by
  unfold progNormSqD
  set rX := base
  set rXr := base + 1
  set rXi := base + 2
  set rXe := base + 3
  set rRe := base + 4
  set rE := base + 5
  set b := x.coordBitLen
  set z := normSqD x
  have hxr : x.re.natAbs.size + 1 ≤ b := dyadicC_re_size_le x
  have hxi : x.im.natAbs.size + 1 ≤ b := dyadicC_im_size_le x
  have hxes : x.e.size + 1 ≤ b := dyadicC_e_size_le x
  have hLx : (valOfDyadicC x).bitLen ≤ 3 * b + 7 := bitLen_valOfDyadicC_le x
  have hzb : z.coordBitLen ≤ 2 * b := normSqD_coordBitLen_le x
  have hzr : z.re.natAbs.size + 1 ≤ 2 * b := le_trans (dyadicC_re_size_le z) hzb
  have hzes : z.e.size + 1 ≤ 2 * b := le_trans (dyadicC_e_size_le z) hzb
  have hProd : ∀ a : ℕ, a + 1 ≤ b → (a + 2) * (a + 2) ≤ (b + 4) ^ 2 := by
    intro a ha; rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hB4 : 4 * (b + 4) ≤ (b + 4) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have h1 : DetSpec (.assign rX (.var xReg))
      (fun e => e xReg = valOfDyadicC x) (fun e e' => e' = envSet e rX (valOfDyadicC x))
      (fun _ => 3 * b + 7) :=
    detSpec_assign_const rX _ _ (fun _ => valOfDyadicC x) (3 * b + 7)
      (fun e h => by simp [evalExpr, h]) (fun e h => by simp [evalExpr, h]; exact hLx)
  have h2 : DetSpec (.assign rXr (.get (.var rX) (.const 0)))
      (fun e => e rX = valOfDyadicC x) (fun e e' => e' = envSet e rXr (valOfInt x.re))
      (fun _ => 6 * b + 18) :=
    detSpec_assign_const rXr _ _ (fun _ => valOfInt x.re) (6 * b + 18)
      (fun e h => (evalExpr_get_valOfDyadicC_0 e (.var rX) x h).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_0 e (.var rX) x h).2]; simp only [evalExpr, h]; omega)
  have h3 : DetSpec (.assign rXi (.get (.var rX) (.const 1)))
      (fun e => e rX = valOfDyadicC x ∧ e rXr = valOfInt x.re)
      (fun e e' => e' = envSet e rXi (valOfInt x.im)) (fun _ => 6 * b + 20) :=
    detSpec_assign_const rXi _ _ (fun _ => valOfInt x.im) (6 * b + 20)
      (fun e h => (evalExpr_get_valOfDyadicC_1 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_1 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  have h4 : DetSpec (.assign rXe (.get (.var rX) (.const 2)))
      (fun e => e rX = valOfDyadicC x ∧ e rXr = valOfInt x.re ∧ e rXi = valOfInt x.im)
      (fun e e' => e' = envSet e rXe (valOfNat x.e)) (fun _ => 6 * b + 22) :=
    detSpec_assign_const rXe _ _ (fun _ => valOfNat x.e) (6 * b + 22)
      (fun e h => (evalExpr_get_valOfDyadicC_2 e (.var rX) x h.1).1)
      (fun e h => by
        rw [(evalExpr_get_valOfDyadicC_2 e (.var rX) x h.1).2]; simp only [evalExpr, h.1]; omega)
  have h5 : DetSpec (.assign rRe (.add (.mul (.var rXr) (.var rXr)) (.mul (.var rXi) (.var rXi))))
      (fun e => e rXr = valOfInt x.re ∧ e rXi = valOfInt x.im ∧ e rXe = valOfNat x.e)
      (fun e e' => e' = envSet e rRe (valOfInt z.re)) (fun _ => 6 * (b + 4) ^ 2) :=
    detSpec_assign_const rRe _ _ (fun _ => valOfInt z.re) (6 * (b + 4) ^ 2)
      (fun e ⟨hre, him, _⟩ => by
        obtain ⟨hm1, _⟩ := evalExpr_mul_int e (.var rXr) (.var rXr) x.re x.re hre hre
        obtain ⟨hm2, _⟩ := evalExpr_mul_int e (.var rXi) (.var rXi) x.im x.im him him
        exact (evalExpr_add_int e _ _ _ _ hm1 hm2).1)
      (fun e ⟨hre, him, _⟩ => by
        obtain ⟨hm1, cm1⟩ := evalExpr_mul_int e (.var rXr) (.var rXr) x.re x.re hre hre
        obtain ⟨hm2, cm2⟩ := evalExpr_mul_int e (.var rXi) (.var rXi) x.im x.im him him
        rw [(evalExpr_add_int e _ _ _ _ hm1 hm2).2, cm1, cm2]
        simp only [evalExpr, hre, him, bitLen_valOfInt]
        have hp1 := hProd _ hxr; have hp2 := hProd _ hxi
        have hs1 := int_natAbs_mul_size_le x.re x.re; have hs2 := int_natAbs_mul_size_le x.im x.im
        omega)
  have h6 : DetSpec (.assign rE (.add (.var rXe) (.var rXe)))
      (fun e => e rXe = valOfNat x.e ∧ e rRe = valOfInt z.re)
      (fun e e' => e' = envSet e rE (valOfNat z.e)) (fun _ => 4 * b + 8) :=
    detSpec_assign_const rE _ _ (fun _ => valOfNat z.e) (4 * b + 8)
      (fun e ⟨hxe', _⟩ => by
        have := (evalExpr_add_nat e (.var rXe) (.var rXe) x.e x.e hxe' hxe').1
        rw [this]; congr 1; dsimp only [z, normSqD]; omega)
      (fun e ⟨hxe', _⟩ => by
        rw [(evalExpr_add_nat e (.var rXe) (.var rXe) x.e x.e hxe' hxe').2]
        simp only [evalExpr, hxe', bitLen_valOfNat]; omega)
  have h7 : DetSpec (.assign dst (eTriple (.var rRe) (.const 0) (.var rE)))
      (fun e => e rRe = valOfInt z.re ∧ e rE = valOfNat z.e)
      (fun _ e' => e' dst = valOfDyadicC z) (fun _ => 14 * b + 28) := by
    refine detSpec_weaken (detSpec_assign_const dst _ _ (fun _ => valOfDyadicC z) (14 * b + 28)
      (fun e ⟨hre, he⟩ => (evalExpr_eTriple e (.var rRe) (.const 0) (.var rE) _ _ _ hre rfl he).1)
      (fun e ⟨hre, he⟩ => by
        rw [(evalExpr_eTriple e (.var rRe) (.const 0) (.var rE) _ _ _ hre rfl he).2]
        simp only [evalExpr, hre, he, bitLen_valOfInt, bitLen_valOfNat, Val.bitLen_int,
          Int.natAbs_zero, Nat.size_zero]
        omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have s6 := detSpec_seq_const h6 h7
    (fun e e₁ ⟨_, hre⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hre, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s5 := detSpec_seq_const h5 s6
    (fun e e₁ ⟨_, _, hxe'⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hxe', by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s4 := detSpec_seq_const h4 s5
    (fun e e₁ ⟨_, a1, a2⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact a1,
       by rw [he₁, envSet_ne _ (by omega)]; exact a2, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const h3 s4
    (fun e e₁ ⟨hX, a1⟩ he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX,
       by rw [he₁, envSet_ne _ (by omega)]; exact a1, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const h2 s3
    (fun e e₁ hX he₁ _ =>
      ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hX, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const h1 s2
    (fun _ _ _ he₁ _ => by rw [he₁, envSet_self]) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costNormSqD
  omega

/-! ### Section 5: Pure `DyadicMat` operations and semantic / size theorems -/

/-- Entrywise dyadic matrix addition. -/
def matAddD {N : ℕ} (A B : DyadicMat N) : DyadicMat N :=
  fun i j => addD (A i j) (B i j)

/-- Entrywise dyadic matrix subtraction. -/
def matSubD {N : ℕ} (A B : DyadicMat N) : DyadicMat N :=
  fun i j => subD (A i j) (B i j)

/-- Transpose of a square dyadic matrix. -/
def matTransposeD {N : ℕ} (A : DyadicMat N) : DyadicMat N :=
  fun i j => A j i

/-- Conjugate transpose of a square dyadic matrix. -/
def matConjTransD {N : ℕ} (A : DyadicMat N) : DyadicMat N :=
  fun i j => conjD (A j i)

/-- Maximum dyadic exponent across all entries of `A`. -/
def matMaxExp {N : ℕ} (A : DyadicMat N) : ℕ :=
  Finset.univ.sup fun p : Fin N × Fin N => (A p.1 p.2).e

/-- Align every entry of `A` to target exponent `E`. -/
def matAlignToD {N : ℕ} (A : DyadicMat N) (E : ℕ) : DyadicMat N :=
  fun i j => alignD (A i j) E

/-- Align every entry of `A` to its common maximum exponent `matMaxExp A`. -/
def matAlignD {N : ℕ} (A : DyadicMat N) : DyadicMat N :=
  matAlignToD A (matMaxExp A)

/-- Exact dyadic matrix multiplication `A * B` computed at common aligned exponent
`matMaxExp A + matMaxExp B`. -/
def matMulD {N : ℕ} (A B : DyadicMat N) : DyadicMat N :=
  let A' := matAlignD A
  let B' := matAlignD B
  let E := matMaxExp A + matMaxExp B
  fun i j =>
    ⟨∑ k : Fin N, ((A' i k).re * (B' k j).re - (A' i k).im * (B' k j).im),
     ∑ k : Fin N, ((A' i k).re * (B' k j).im + (A' i k).im * (B' k j).re),
     E⟩

/-- Exact dyadic squared Frobenius norm `∑_{i,j} ‖A_{i,j}‖²` computed at common aligned
exponent `2 * matMaxExp A`. -/
def matFnormSqD {N : ℕ} (A : DyadicMat N) : DyadicC :=
  let A' := matAlignD A
  ⟨∑ i : Fin N, ∑ j : Fin N, ((A' i j).re * (A' i j).re + (A' i j).im * (A' i j).im),
   0, 2 * matMaxExp A⟩

lemma matAddD_toMat {N : ℕ} (A B : DyadicMat N) : (matAddD A B).toMat = A.toMat + B.toMat := by
  ext i j; simp [DyadicMat.toMat, matAddD, addD_toComplex]

lemma matAddD_maxBitLen_le {N : ℕ} (A B : DyadicMat N) :
    (matAddD A B).maxBitLen ≤ A.maxBitLen + B.maxBitLen := by
  change (Finset.univ.sup fun p : Fin N × Fin N => (matAddD A B p.1 p.2).coordBitLen) ≤ _
  apply Finset.sup_le
  rintro ⟨i, j⟩ _
  have h1 := addD_coordBitLen_le (A i j) (B i j)
  have h2 := A.coordBitLen_le_maxBitLen i j
  have h3 := B.coordBitLen_le_maxBitLen i j
  dsimp only [matAddD]; omega

lemma matSubD_toMat {N : ℕ} (A B : DyadicMat N) : (matSubD A B).toMat = A.toMat - B.toMat := by
  ext i j; simp [DyadicMat.toMat, matSubD, subD_toComplex]

lemma matSubD_maxBitLen_le {N : ℕ} (A B : DyadicMat N) :
    (matSubD A B).maxBitLen ≤ A.maxBitLen + B.maxBitLen := by
  change (Finset.univ.sup fun p : Fin N × Fin N => (matSubD A B p.1 p.2).coordBitLen) ≤ _
  apply Finset.sup_le
  rintro ⟨i, j⟩ _
  have h1 := subD_coordBitLen_le (A i j) (B i j)
  have h2 := A.coordBitLen_le_maxBitLen i j
  have h3 := B.coordBitLen_le_maxBitLen i j
  dsimp only [matSubD]; omega

lemma matTransposeD_toMat {N : ℕ} (A : DyadicMat N) : (matTransposeD A).toMat = A.toMat.transpose := by
  ext i j; rfl

lemma matTransposeD_maxBitLen_le {N : ℕ} (A : DyadicMat N) :
    (matTransposeD A).maxBitLen ≤ A.maxBitLen := by
  unfold DyadicMat.maxBitLen
  apply Finset.sup_le
  rintro ⟨i, j⟩ _
  exact A.coordBitLen_le_maxBitLen j i

lemma matConjTransD_toMat {N : ℕ} (A : DyadicMat N) :
    (matConjTransD A).toMat = A.toMat.conjTranspose := by
  ext i j; simp [DyadicMat.toMat, matConjTransD, conjD_toComplex]

lemma matConjTransD_maxBitLen_le {N : ℕ} (A : DyadicMat N) :
    (matConjTransD A).maxBitLen ≤ A.maxBitLen := by
  unfold DyadicMat.maxBitLen
  apply Finset.sup_le
  rintro ⟨i, j⟩ _
  simp only [matConjTransD, conjD_coordBitLen]
  exact A.coordBitLen_le_maxBitLen j i

lemma entry_e_le_matMaxExp {N : ℕ} (A : DyadicMat N) (i j : Fin N) :
    (A i j).e ≤ matMaxExp A :=
  Finset.le_sup (f := fun p : Fin N × Fin N => (A p.1 p.2).e) (Finset.mem_univ (i, j))

lemma matMaxExp_le_maxBitLen {N : ℕ} (A : DyadicMat N) :
    matMaxExp A ≤ A.maxBitLen := by
  unfold matMaxExp
  apply Finset.sup_le
  rintro ⟨i, j⟩ _
  dsimp only
  have h1 := dyadicC_e_le (A i j)
  have h2 := A.coordBitLen_le_maxBitLen i j
  omega

lemma matAlignToD_toMat {N : ℕ} (A : DyadicMat N) (E : ℕ) :
    (matAlignToD A E).toMat = A.toMat := by
  ext i j; simp [DyadicMat.toMat, matAlignToD, alignD_toComplex]

lemma matAlignToD_e {N : ℕ} (A : DyadicMat N) {E : ℕ} (hE : matMaxExp A ≤ E) (i j : Fin N) :
    (matAlignToD A E i j).e = E :=
  alignD_e (A i j) (le_trans (entry_e_le_matMaxExp A i j) hE)

lemma matAlignToD_maxBitLen_le {N : ℕ} (A : DyadicMat N) (E : ℕ) :
    (matAlignToD A E).maxBitLen ≤ A.maxBitLen + E := by
  change (Finset.univ.sup fun p : Fin N × Fin N => (matAlignToD A E p.1 p.2).coordBitLen) ≤ _
  apply Finset.sup_le
  rintro ⟨i, j⟩ _
  have h1 := alignD_coordBitLen_le (A i j) E
  have h2 := A.coordBitLen_le_maxBitLen i j
  dsimp only [matAlignToD]; omega

lemma matAlignD_toMat {N : ℕ} (A : DyadicMat N) : (matAlignD A).toMat = A.toMat :=
  matAlignToD_toMat A (matMaxExp A)

lemma matAlignD_e {N : ℕ} (A : DyadicMat N) (i j : Fin N) :
    (matAlignD A i j).e = matMaxExp A :=
  matAlignToD_e A le_rfl i j

lemma matAlignD_maxBitLen_le {N : ℕ} (A : DyadicMat N) :
    (matAlignD A).maxBitLen ≤ 2 * A.maxBitLen := by
  have h1 := matAlignToD_maxBitLen_le A (matMaxExp A)
  have h2 := matMaxExp_le_maxBitLen A
  dsimp only [matAlignD]; omega

lemma matMulD_toMat {N : ℕ} (A B : DyadicMat N) :
    (matMulD A B).toMat = A.toMat * B.toMat := by
  ext i j
  simp only [DyadicMat.toMat, Matrix.of_apply, Matrix.mul_apply]
  change (((∑ k : Fin N, ((matAlignD A i k).re * (matAlignD B k j).re -
      (matAlignD A i k).im * (matAlignD B k j).im) : ℤ) : ℂ) +
    ((∑ k : Fin N, ((matAlignD A i k).re * (matAlignD B k j).im +
      (matAlignD A i k).im * (matAlignD B k j).re) : ℤ) : ℂ) * Complex.I) /
    (2 : ℂ) ^ (matMaxExp A + matMaxExp B) =
    ∑ k : Fin N, (A i k).toComplex * (B k j).toComplex
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  have hA : (matAlignD A i k).toComplex = (A i k).toComplex := alignD_toComplex _ _
  have hB : (matAlignD B k j).toComplex = (B k j).toComplex := alignD_toComplex _ _
  rw [← hA, ← hB]
  unfold DyadicC.toComplex
  rw [matAlignD_e A i k, matAlignD_e B k j, pow_add]
  have h1 : (2 : ℂ) ^ matMaxExp A ≠ 0 := two_pow_ne_zero_C _
  have h2 : (2 : ℂ) ^ matMaxExp B ≠ 0 := two_pow_ne_zero_C _
  field_simp [h1, h2]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma sum_fin_natAbs_size_le {k : ℕ} (f : Fin k → ℤ) {w : ℕ}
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
    calc ∑ t : Fin k, (f t).natAbs ≤ ∑ _t : Fin k, (2 ^ w - 1) := Finset.sum_le_sum fun t _ => hle t
      _ = k * (2 ^ w - 1) := by simp
  have h3 : k * (2 ^ w - 1) < 2 ^ (k.size + w) := by
    rw [pow_add]
    have hk : k < 2 ^ k.size := nat_lt_two_pow_size k
    have hw : 2 ^ w - 1 < 2 ^ w := by have : 1 ≤ 2 ^ w := Nat.one_le_two_pow; omega
    calc k * (2 ^ w - 1) ≤ k * 2 ^ w := Nat.mul_le_mul_left k (Nat.sub_le _ _)
      _ < 2 ^ k.size * 2 ^ w := Nat.mul_lt_mul_of_pos_right hk (by positivity)
  omega

lemma matMulD_e {N : ℕ} (A B : DyadicMat N) (i j : Fin N) :
    (matMulD A B i j).e = matMaxExp A + matMaxExp B := rfl

lemma matMulD_maxBitLen_le {N : ℕ} (A B : DyadicMat N) :
    (matMulD A B).maxBitLen ≤ N.size + 2 * A.maxBitLen + 2 * B.maxBitLen + 2 := by
  change (Finset.univ.sup fun p : Fin N × Fin N => (matMulD A B p.1 p.2).coordBitLen) ≤ _
  apply Finset.sup_le
  rintro ⟨i, j⟩ _
  set bA := 2 * A.maxBitLen
  set bB := 2 * B.maxBitLen
  have hAb : ∀ k : Fin N, (matAlignD A i k).coordBitLen ≤ bA := fun k =>
    le_trans ((matAlignD A).coordBitLen_le_maxBitLen i k) (matAlignD_maxBitLen_le A)
  have hBb : ∀ k : Fin N, (matAlignD B k j).coordBitLen ≤ bB := fun k =>
    le_trans ((matAlignD B).coordBitLen_le_maxBitLen k j) (matAlignD_maxBitLen_le B)
  have hRe : (matMulD A B i j).re.natAbs.size ≤ N.size + (bA + bB + 1) := by
    dsimp only [matMulD]
    exact sum_fin_natAbs_size_le _ (fun k => by
      have ha1 := le_trans (dyadicC_re_size_le (matAlignD A i k)) (hAb k)
      have ha2 := le_trans (dyadicC_im_size_le (matAlignD A i k)) (hAb k)
      have hb1 := le_trans (dyadicC_re_size_le (matAlignD B k j)) (hBb k)
      have hb2 := le_trans (dyadicC_im_size_le (matAlignD B k j)) (hBb k)
      have hs := int_natAbs_sub_size_le ((matAlignD A i k).re * (matAlignD B k j).re)
        ((matAlignD A i k).im * (matAlignD B k j).im)
      have hm1 := int_natAbs_mul_size_le (matAlignD A i k).re (matAlignD B k j).re
      have hm2 := int_natAbs_mul_size_le (matAlignD A i k).im (matAlignD B k j).im
      omega)
  have hIm : (matMulD A B i j).im.natAbs.size ≤ N.size + (bA + bB + 1) := by
    dsimp only [matMulD]
    exact sum_fin_natAbs_size_le _ (fun k => by
      have ha1 := le_trans (dyadicC_re_size_le (matAlignD A i k)) (hAb k)
      have ha2 := le_trans (dyadicC_im_size_le (matAlignD A i k)) (hAb k)
      have hb1 := le_trans (dyadicC_re_size_le (matAlignD B k j)) (hBb k)
      have hb2 := le_trans (dyadicC_im_size_le (matAlignD B k j)) (hBb k)
      have hs := int_natAbs_add_size_le ((matAlignD A i k).re * (matAlignD B k j).im)
        ((matAlignD A i k).im * (matAlignD B k j).re)
      have hm1 := int_natAbs_mul_size_le (matAlignD A i k).re (matAlignD B k j).im
      have hm2 := int_natAbs_mul_size_le (matAlignD A i k).im (matAlignD B k j).re
      omega)
  have hE1 := matMaxExp_le_maxBitLen A
  have hE2 := matMaxExp_le_maxBitLen B
  unfold DyadicC.coordBitLen
  simp only [matMulD_e, max_le_iff]
  omega

lemma matFnormSqD_im {N : ℕ} (A : DyadicMat N) : (matFnormSqD A).im = 0 := rfl

lemma matFnormSqD_e {N : ℕ} (A : DyadicMat N) : (matFnormSqD A).e = 2 * matMaxExp A := rfl

lemma matFnormSqD_re_div {N : ℕ} (A : DyadicMat N) :
    ((matFnormSqD A).re : ℝ) / (2 : ℝ) ^ (matFnormSqD A).e =
      ∑ i : Fin N, ∑ j : Fin N, ‖(A i j).toComplex‖ ^ 2 := by
  unfold matFnormSqD
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hA : (matAlignD A i j).toComplex = (A i j).toComplex := alignD_toComplex _ _
  have hns := normSqD_re_div (matAlignD A i j)
  rw [hA, normSqD_e, matAlignD_e A i j] at hns
  simpa [normSqD] using hns

lemma matFnormSqD_toComplex {N : ℕ} (A : DyadicMat N) :
    (matFnormSqD A).toComplex = ((∑ i : Fin N, ∑ j : Fin N, ‖(A i j).toComplex‖ ^ 2 : ℝ) : ℂ) := by
  rw [← matFnormSqD_re_div]
  unfold DyadicC.toComplex
  simp [matFnormSqD_im]

lemma matFnormSqD_coordBitLen_le {N : ℕ} (A : DyadicMat N) :
    (matFnormSqD A).coordBitLen ≤ 2 * N.size + 4 * A.maxBitLen + 2 := by
  set bA := 2 * A.maxBitLen
  have hAb : ∀ i j : Fin N, (matAlignD A i j).coordBitLen ≤ bA := fun i j =>
    le_trans ((matAlignD A).coordBitLen_le_maxBitLen i j) (matAlignD_maxBitLen_le A)
  have hRe : (matFnormSqD A).re.natAbs.size ≤ 2 * N.size + 2 * bA + 1 := by
    dsimp only [matFnormSqD]
    have h1 := sum_fin_natAbs_size_le
      (fun i : Fin N => ∑ j : Fin N, ((matAlignD A i j).re * (matAlignD A i j).re +
        (matAlignD A i j).im * (matAlignD A i j).im)) (w := N.size + (2 * bA + 1)) (fun i =>
      sum_fin_natAbs_size_le _ (fun j => by
        have ha1 := le_trans (dyadicC_re_size_le (matAlignD A i j)) (hAb i j)
        have ha2 := le_trans (dyadicC_im_size_le (matAlignD A i j)) (hAb i j)
        have hs := int_natAbs_add_size_le ((matAlignD A i j).re * (matAlignD A i j).re)
          ((matAlignD A i j).im * (matAlignD A i j).im)
        have hm1 := int_natAbs_mul_size_le (matAlignD A i j).re (matAlignD A i j).re
        have hm2 := int_natAbs_mul_size_le (matAlignD A i j).im (matAlignD A i j).im
        omega))
    omega
  have hE := matMaxExp_le_maxBitLen A
  unfold DyadicC.coordBitLen
  simp only [matFnormSqD_im, matFnormSqD_e, Int.natAbs_zero, Nat.size_zero, max_le_iff]
  omega

/-! ### Section 6: Certified `DyadicMat` `BitWhile` subroutines -/

private lemma bitLen_valOfDyadicRow_le {N : ℕ} (row : Fin N → DyadicC) {b : ℕ}
    (hb : ∀ j : Fin N, (row j).coordBitLen ≤ b) :
    (valOfFinVec valOfDyadicC row).bitLen ≤ 1 + N * (3 * b + 8) := by
  have h := bitLen_valOfFinVec_le (enc := valOfDyadicC) (f := row) (B := 3 * b + 7)
    (fun j => le_trans (bitLen_valOfDyadicC_le (row j)) (by have := hb j; omega))
  simpa [show 1 + (3 * b + 7) = 3 * b + 8 by omega] using h

private lemma bitLen_valOfDyadicMat_bound {N : ℕ} (M : DyadicMat N) {b : ℕ}
    (hb : M.maxBitLen ≤ b) :
    (valOfDyadicMat M).bitLen ≤ 1 + 2 * N + N * N * (3 * b + 8) := by
  have h := bitLen_valOfDyadicMat_le M
  have h2 : N * N * (3 * M.maxBitLen + 8) ≤ N * N * (3 * b + 8) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Entrywise dyadic matrix addition (`isSub = false`) or subtraction (`isSub = true`).
Uses 24 scratch registers `[base, base + 24)`. -/
def progMatBinOpD (isSub : Bool) (aReg bReg dst base : ℕ) : DetProg :=
  let rA := base
  let rB := base + 1
  let rN := base + 2
  let rI := base + 3
  let rJ := base + 4
  let rRowA := base + 5
  let rRowB := base + 6
  let rEA := base + 7
  let rEB := base + 8
  let rEC := base + 9
  let rOutRow := base + 10
  let rOut := base + 11
  .assign rA (.var aReg) ;;
  .assign rB (.var bReg) ;;
  .assign rN (.len (.var rA)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rN (
    .assign rRowA (.get (.var rA) (.var rI)) ;;
    .assign rRowB (.get (.var rB) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rN (
      .assign rEA (.get (.var rRowA) (.var rJ)) ;;
      .assign rEB (.get (.var rRowB) (.var rJ)) ;;
      progBinOpD isSub rEA rEB rEC (base + 12) ;;
      .assign rOutRow (.push (.var rOutRow) (.var rEC))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  ) ;;
  .assign dst (.var rOut)

/-- Entrywise dyadic matrix addition `matAddD A B`. Uses `[base, base + 24)`. -/
def progMatAddD (aReg bReg dst base : ℕ) : DetProg :=
  progMatBinOpD false aReg bReg dst base

/-- Entrywise dyadic matrix subtraction `matSubD A B`. Uses `[base, base + 24)`. -/
def progMatSubD (aReg bReg dst base : ℕ) : DetProg :=
  progMatBinOpD true aReg bReg dst base

lemma progMatBinOpD_mods (isSub : Bool) (aReg bReg dst base : ℕ) :
    ∀ r ∈ (progMatBinOpD isSub aReg bReg dst base).mods, r = dst ∨ InBlock r base 24 := by
  intro r hr
  simp only [progMatBinOpD, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl |
      (rfl | rfl | rfl | rfl | (rfl | rfl | rfl | hOp | rfl) | rfl) | rfl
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
  · rcases progBinOpD_mods isSub (base + 7) (base + 8) (base + 9) (base + 12) r hOp with
        rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

lemma progMatAddD_mods (aReg bReg dst base : ℕ) :
    ∀ r ∈ (progMatAddD aReg bReg dst base).mods, r = dst ∨ InBlock r base 24 :=
  progMatBinOpD_mods false aReg bReg dst base

lemma progMatSubD_mods (aReg bReg dst base : ℕ) :
    ∀ r ∈ (progMatSubD aReg bReg dst base).mods, r = dst ∨ InBlock r base 24 :=
  progMatBinOpD_mods true aReg bReg dst base

/-- Polynomial bit-cost bound for `progMatAddD` / `progMatSubD`. -/
def costMatBinOpD (N b : ℕ) : ℕ :=
  600 * (N + 1) ^ 4 * (b + 4)

theorem progMatBinOpD_spec (isSub : Bool) (aReg bReg dst base N : ℕ)
    (A B : DyadicMat N) (hbReg : OutBlock bReg base 24) :
    DetSpec (progMatBinOpD isSub aReg bReg dst base)
      (fun env => env aReg = valOfDyadicMat A ∧ env bReg = valOfDyadicMat B)
      (fun _ env' => env' dst = valOfDyadicMat (if isSub then matSubD A B else matAddD A B))
      (fun _ => costMatBinOpD N (max A.maxBitLen B.maxBitLen)) := by
  unfold progMatBinOpD
  set rA := base
  set rB := base + 1
  set rN := base + 2
  set rI := base + 3
  set rJ := base + 4
  set rRowA := base + 5
  set rRowB := base + 6
  set rEA := base + 7
  set rEB := base + 8
  set rEC := base + 9
  set rOutRow := base + 10
  set rOut := base + 11
  set b := max A.maxBitLen B.maxBitLen
  set C : DyadicMat N := if isSub then matSubD A B else matAddD A B
  have hb_ne : bReg ≠ rA := outBlock_ne_inBlock hbReg ⟨by omega, by omega⟩
  have hAb : A.maxBitLen ≤ b := le_max_left _ _
  have hBb : B.maxBitLen ≤ b := le_max_right _ _
  have hCb : C.maxBitLen ≤ 2 * b := by
    cases isSub
    · simp only [C, Bool.false_eq_true, ↓reduceIte]; have := matAddD_maxBitLen_le A B; omega
    · simp only [C, ↓reduceIte]; have := matSubD_maxBitLen_le A B; omega
  set R_in := 1 + N * (3 * b + 8)
  set R_out := 1 + N * (6 * b + 8)
  set M_in := 1 + 2 * N + N * N * (3 * b + 8)
  set M_out := 1 + 2 * N + N * N * (6 * b + 8)
  have hLenA : (valOfDyadicMat A).bitLen ≤ M_in := bitLen_valOfDyadicMat_bound A hAb
  have hLenB : (valOfDyadicMat B).bitLen ≤ M_in := bitLen_valOfDyadicMat_bound B hBb
  have hLenC : (valOfDyadicMat C).bitLen ≤ M_out := by
    have h1 := bitLen_valOfDyadicMat_bound C hCb
    have h2 : 3 * (2 * b) + 8 = 6 * b + 8 := by omega
    rwa [h2] at h1
  have hRowA_bl : ∀ i : Fin N, (valOfFinVec valOfDyadicC (A i)).bitLen ≤ R_in :=
    fun i => bitLen_valOfDyadicRow_le (A i) (fun j => le_trans (A.coordBitLen_le_maxBitLen i j) hAb)
  have hRowB_bl : ∀ i : Fin N, (valOfFinVec valOfDyadicC (B i)).bitLen ≤ R_in :=
    fun i => bitLen_valOfDyadicRow_le (B i) (fun j => le_trans (B.coordBitLen_le_maxBitLen i j) hBb)
  have hRowC_bl : ∀ i : Fin N, (valOfFinVec valOfDyadicC (C i)).bitLen ≤ R_out :=
    fun i => by
      have := bitLen_valOfDyadicRow_le (C i) (fun j => le_trans (C.coordBitLen_le_maxBitLen i j) hCb)
      simpa [show 3 * (2 * b) + 8 = 6 * b + 8 by omega] using this
  have hNs : N.size ≤ N := nat_size_le_self N
  set B_in : ℕ := 1 + (2 * R_in + 2 * N + 6) + (1 + (2 * R_in + 2 * N + 6) +
    (1 + costAddD b + (2 * R_out + 12 * b + 16)))
  set B_forJ : ℕ := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) + (5 * N.size + 17))
  set B_outer : ℕ := 1 + (2 * M_in + 2 * N + 6) + (1 + (2 * M_in + 2 * N + 6) +
    (1 + 1 + (1 + B_forJ + (2 * M_out + 2 * R_out))))
  set rowF : Fin N → Val := fun i => valOfFinVec valOfDyadicC (C i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ N, env rA = valOfDyadicMat A ∧ env rB = valOfDyadicMat B ∧
      env rOut = partialRow rowF i hi
  set bodyJ : DetProg :=
    .assign rEA (.get (.var rRowA) (.var rJ)) ;;
    .assign rEB (.get (.var rRowB) (.var rJ)) ;;
    progBinOpD isSub rEA rEB rEC (base + 12) ;;
    .assign rOutRow (.push (.var rOutRow) (.var rEC))
  set bodyI : DetProg :=
    .assign rRowA (.get (.var rA) (.var rI)) ;;
    .assign rRowB (.get (.var rB) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rN bodyJ ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  have hOp_no : ∀ r, r < base + 12 → r ≠ rEC → r ∉ (progBinOpD isSub rEA rEB rEC (base + 12)).mods := by
    intro r hr hne hm
    rcases progBinOpD_mods isSub rEA rEB rEC (base + 12) r hm with h | ⟨h1, _⟩ <;> omega
  have hForI := detSpec_for rI rN N bodyI OuterInv B_outer (by omega)
    (by
      intro hm
      simp only [bodyI, bodyJ, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with h | h | h | (h | h | h | h | h) | h
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact hOp_no rI (by omega) (by omega) h
      · omega
      · omega)
    (by
      intro hm
      simp only [bodyI, bodyJ, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with h | h | h | (h | h | h | h | h) | h
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact hOp_no rN (by omega) (by omega) h
      · omega
      · omega)
    (fun i env v ⟨hi, h1, h2, h3⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3⟩)
    (fun i hi => by
      set iF : Fin N := ⟨i, hi⟩
      set colF : Fin N → Val := fun j => valOfDyadicC (C iF j)
      have his : i.size ≤ N := le_trans (nat_size_le_self i) (le_of_lt hi)
      have hG1 : DetSpec (.assign rRowA (.get (.var rA) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N)
          (fun _ e' => OuterInv i e' ∧ e' rI = valOfNat i ∧ e' rN = valOfNat N ∧
            e' rRowA = valOfFinVec valOfDyadicC (A iF))
          (fun _ => 2 * M_in + 2 * N + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRowA _ _
          (fun _ => valOfFinVec valOfDyadicC (A iF)) (2 * M_in + 2 * N + 6)
          (fun e ⟨⟨_, hA, _, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfDyadicMat A e (.var rA) (.var rI) hi hA hI).1)
          (fun e ⟨⟨_, hA, _, _⟩, hI, _⟩ => by
            rw [(evalExpr_get_valOfDyadicMat A e (.var rA) (.var rI) hi hA hI).2]
            simp only [evalExpr, hA, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hB, hO⟩, hI, hN⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hB,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_ne _ (by omega)]; exact hN, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.assign rRowB (.get (.var rB) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N ∧
            e rRowA = valOfFinVec valOfDyadicC (A iF))
          (fun _ e' => OuterInv i e' ∧ e' rN = valOfNat N ∧
            e' rRowA = valOfFinVec valOfDyadicC (A iF) ∧ e' rRowB = valOfFinVec valOfDyadicC (B iF))
          (fun _ => 2 * M_in + 2 * N + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRowB _ _
          (fun _ => valOfFinVec valOfDyadicC (B iF)) (2 * M_in + 2 * N + 6)
          (fun e ⟨⟨_, _, hB, _⟩, hI, _, _⟩ =>
            (evalExpr_get_valOfDyadicMat B e (.var rB) (.var rI) hi hB hI).1)
          (fun e ⟨⟨_, _, hB, _⟩, hI, _, _⟩ => by
            rw [(evalExpr_get_valOfDyadicMat B e (.var rB) (.var rI) hi hB hI).2]
            simp only [evalExpr, hB, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hB, hO⟩, _, hN, hRA⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hB,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN,
          by rw [he', envSet_ne _ (by omega)]; exact hRA, by rw [he', envSet_self]⟩
      have hG3 : DetSpec (.assign rOutRow .emptyArr)
          (fun e => OuterInv i e ∧ e rN = valOfNat N ∧
            e rRowA = valOfFinVec valOfDyadicC (A iF) ∧ e rRowB = valOfFinVec valOfDyadicC (B iF))
          (fun _ e' => (OuterInv i e' ∧ e' rRowA = valOfFinVec valOfDyadicC (A iF) ∧
            e' rRowB = valOfFinVec valOfDyadicC (B iF) ∧
            e' rOutRow = partialRow colF 0 (Nat.zero_le N)) ∧ e' rN = valOfNat N)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rOutRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hB, hO⟩, hN, hRA, hRB⟩ he' _
        exact ⟨⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hB,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hRA,
          by rw [he', envSet_ne _ (by omega)]; exact hRB,
          by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN⟩
      set InnerInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ N, OuterInv i e ∧ e rRowA = valOfFinVec valOfDyadicC (A iF) ∧
          e rRowB = valOfFinVec valOfDyadicC (B iF) ∧ e rOutRow = partialRow colF j hj
      have hForJ := detSpec_for rJ rN N bodyJ InnerInv B_in (by omega)
        (by
          intro hm
          simp only [bodyJ, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · omega
          · omega
          · exact hOp_no rJ (by omega) (by omega) h
          · omega)
        (by
          intro hm
          simp only [bodyJ, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · omega
          · omega
          · exact hOp_no rN (by omega) (by omega) h
          · omega)
        (fun j e v ⟨hj, ⟨hi', hA, hB, hO⟩, hRA, hRB, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact hA,
            by rw [envSet_ne _ (by omega)]; exact hB,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hRA,
            by rw [envSet_ne _ (by omega)]; exact hRB,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          set jF : Fin N := ⟨j, hj⟩
          have hjs : j.size ≤ N := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hOR_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ R_out := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj) (B := 6 * b + 7)
              (fun k => by
                have ha := bitLen_valOfDyadicC_le (C iF k)
                have hb := C.coordBitLen_le_maxBitLen iF k; dsimp only [colF]; omega)
            have h2 : j * (1 + (6 * b + 7)) ≤ N * (6 * b + 8) := by
              rw [show 1 + (6 * b + 7) = 6 * b + 8 by omega]
              exact Nat.mul_le_mul_right _ (le_of_lt hj)
            omega
          have hJ1 : DetSpec (.assign rEA (.get (.var rRowA) (.var rJ)))
              (fun e => InnerInv j e ∧ e rJ = valOfNat j ∧ e rN = valOfNat N)
              (fun _ e' => InnerInv j e' ∧ e' rJ = valOfNat j ∧ e' rEA = valOfDyadicC (A iF jF))
              (fun _ => 2 * R_in + 2 * N + 6) := by
            refine detSpec_weaken (detSpec_assign_const rEA _ _
              (fun _ => valOfDyadicC (A iF jF)) (2 * R_in + 2 * N + 6)
              (fun e ⟨⟨_, _, hRA, _, _⟩, hJ, _⟩ =>
                (evalExpr_get_valOfFinVec valOfDyadicC (A iF) e (.var rRowA) (.var rJ) hj hRA hJ).1)
              (fun e ⟨⟨_, _, hRA, _, _⟩, hJ, _⟩ => by
                rw [(evalExpr_get_valOfFinVec valOfDyadicC (A iF) e (.var rRowA) (.var rJ) hj hRA hJ).2]
                have := hRowA_bl iF; simp only [evalExpr, hRA, hJ, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨hj', ⟨hi', hA, hB, hO⟩, hRA, hRB, hOR⟩, hJ, _⟩ he' _
            exact ⟨⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hB,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hRA,
              by rw [he', envSet_ne _ (by omega)]; exact hRB,
              by rw [he', envSet_ne _ (by omega)]; exact hOR⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hJ, by rw [he', envSet_self]⟩
          have hJ2 : DetSpec (.assign rEB (.get (.var rRowB) (.var rJ)))
              (fun e => InnerInv j e ∧ e rJ = valOfNat j ∧ e rEA = valOfDyadicC (A iF jF))
              (fun _ e' => InnerInv j e' ∧ e' rEA = valOfDyadicC (A iF jF) ∧
                e' rEB = valOfDyadicC (B iF jF))
              (fun _ => 2 * R_in + 2 * N + 6) := by
            refine detSpec_weaken (detSpec_assign_const rEB _ _
              (fun _ => valOfDyadicC (B iF jF)) (2 * R_in + 2 * N + 6)
              (fun e ⟨⟨_, _, _, hRB, _⟩, hJ, _⟩ =>
                (evalExpr_get_valOfFinVec valOfDyadicC (B iF) e (.var rRowB) (.var rJ) hj hRB hJ).1)
              (fun e ⟨⟨_, _, _, hRB, _⟩, hJ, _⟩ => by
                rw [(evalExpr_get_valOfFinVec valOfDyadicC (B iF) e (.var rRowB) (.var rJ) hj hRB hJ).2]
                have := hRowB_bl iF; simp only [evalExpr, hRB, hJ, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨hj', ⟨hi', hA, hB, hO⟩, hRA, hRB, hOR⟩, _, hEA⟩ he' _
            exact ⟨⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hB,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hRA,
              by rw [he', envSet_ne _ (by omega)]; exact hRB,
              by rw [he', envSet_ne _ (by omega)]; exact hOR⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hEA, by rw [he', envSet_self]⟩
          have hJ3 : DetSpec (progBinOpD isSub rEA rEB rEC (base + 12))
              (fun e => InnerInv j e ∧ e rEA = valOfDyadicC (A iF jF) ∧
                e rEB = valOfDyadicC (B iF jF))
              (fun _ e' => InnerInv j e' ∧ e' rEC = valOfDyadicC (C iF jF))
              (fun _ => costAddD b) := by
            refine detSpec_weaken (B' := fun _ => costAddD b)
              (progBinOpD_spec isSub rEA rEB rEC (base + 12) (A iF jF) (B iF jF)
                (Or.inl (by omega)))
              (fun e h => ⟨h.2.1, h.2.2⟩) ?_ ?_
            · intro e e' ⟨⟨hj', ⟨hi', hA, hB, hO⟩, hRA, hRB, hOR⟩, _, _⟩ hp hfr
              refine ⟨⟨hj', ⟨hi',
                by rw [hfr rA (hOp_no rA (by omega) (by omega))]; exact hA,
                by rw [hfr rB (hOp_no rB (by omega) (by omega))]; exact hB,
                by rw [hfr rOut (hOp_no rOut (by omega) (by omega))]; exact hO⟩,
                by rw [hfr rRowA (hOp_no rRowA (by omega) (by omega))]; exact hRA,
                by rw [hfr rRowB (hOp_no rRowB (by omega) (by omega))]; exact hRB,
                by rw [hfr rOutRow (hOp_no rOutRow (by omega) (by omega))]; exact hOR⟩, ?_⟩
              cases isSub <;> simpa [C, matAddD, matSubD] using hp
            · intro _ _
              unfold costAddD
              have h1 := le_trans (A.coordBitLen_le_maxBitLen iF jF) hAb
              have h2 := le_trans (B.coordBitLen_le_maxBitLen iF jF) hBb
              omega
          have hJ4 : DetSpec (.assign rOutRow (.push (.var rOutRow) (.var rEC)))
              (fun e => InnerInv j e ∧ e rEC = valOfDyadicC (C iF jF))
              (fun _ e' => InnerInv (j + 1) e')
              (fun _ => 2 * R_out + 12 * b + 16) := by
            refine detSpec_weaken (detSpec_assign_const rOutRow _ _
              (fun _ => partialRow colF (j + 1) hj) (2 * R_out + 12 * b + 16)
              (fun e ⟨⟨_, _, _, _, hOR⟩, hEC⟩ =>
                (evalExpr_push_partialRow colF hj e (.var rOutRow) (.var rEC) hOR hEC).1)
              (fun e ⟨⟨_, _, _, _, hOR⟩, hEC⟩ => by
                have hc := (evalExpr_push_partialRow colF hj e (.var rOutRow) (.var rEC) hOR hEC).2
                have hcb : (colF ⟨j, hj⟩).bitLen ≤ 6 * b + 7 := by
                  have ha := bitLen_valOfDyadicC_le (C iF ⟨j, hj⟩)
                  have hb := C.coordBitLen_le_maxBitLen iF ⟨j, hj⟩; dsimp only [colF]; omega
                have hcb' : (valOfDyadicC (C iF jF)).bitLen ≤ 6 * b + 7 := hcb
                rw [hc]; simp only [evalExpr, hOR, hEC]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨_, ⟨hi', hA, hB, hO⟩, hRA, hRB, _⟩, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hB,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hRA,
              by rw [he', envSet_ne _ (by omega)]; exact hRB, by rw [he', envSet_self]⟩
          have s3 := detSpec_seq_const hJ3 hJ4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          have s2 := detSpec_seq_const hJ2 s3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          exact detSpec_seq_const hJ1 s2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
      have hPushOut : DetSpec (.assign rOut (.push (.var rOut) (.var rOutRow)))
          (fun e => InnerInv N e ∧ e rJ = valOfNat N ∧ e rN = valOfNat N)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * M_out + 2 * R_out) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => partialRow rowF (i + 1) hi)
          (2 * M_out + 2 * R_out)
          (fun e ⟨⟨_, ⟨_, _, _, hO⟩, _, _, hOR⟩, _, _⟩ =>
            (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO
              (hOR.trans (partialRow_valOfFinVec valOfDyadicC (C iF)))).1)
          (fun e ⟨⟨_, ⟨hi', _, _, hO⟩, _, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF ⟨i, hi⟩ :=
              hOR.trans (partialRow_valOfFinVec valOfDyadicC (C iF))
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO hOR').2
            have h1 := bitLen_partialRow_le rowF i hi' (B := R_out) hRowC_bl
            have h2 : i * (1 + R_out) ≤ N * (1 + R_out) := Nat.mul_le_mul_right _ hi'
            have h3 : 1 + N * (1 + R_out) = M_out := by dsimp only [R_out, M_out]; ring
            have h4 : (rowF ⟨i, hi⟩).bitLen ≤ R_out := hRowC_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hOR']; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, hA, hB, _⟩, _, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hB, by rw [he', envSet_self]⟩
      have s4 := detSpec_seq_const hForJ hPushOut (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s3 := detSpec_seq_const hG3 s4
        (fun _ _ _ ⟨h1, h2⟩ _ => ⟨⟨Nat.zero_le N, h1⟩, h2⟩) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s2 := detSpec_seq_const hG2 s3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const hG1 s2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun env => env aReg = valOfDyadicMat A ∧ env bReg = valOfDyadicMat B)
      (fun env env' => env' = envSet env rA (valOfDyadicMat A)) (fun _ => M_in) :=
    detSpec_assign_const rA _ _ (fun _ => valOfDyadicMat A) M_in
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1]; exact hLenA)
  have hI2 : DetSpec (.assign rB (.var bReg))
      (fun env => env rA = valOfDyadicMat A ∧ env bReg = valOfDyadicMat B)
      (fun env env' => env' = envSet env rB (valOfDyadicMat B)) (fun _ => M_in) :=
    detSpec_assign_const rB _ _ (fun _ => valOfDyadicMat B) M_in
      (fun env h => by simp [evalExpr, h.2]) (fun env h => by simp [evalExpr, h.2]; exact hLenB)
  have hI3 : DetSpec (.assign rN (.len (.var rA)))
      (fun env => env rA = valOfDyadicMat A ∧ env rB = valOfDyadicMat B)
      (fun env env' => env' = envSet env rN (valOfNat N)) (fun _ => 2 * M_in) :=
    detSpec_assign_const rN _ _ (fun _ => valOfNat N) (2 * M_in)
      (fun env h => (evalExpr_len_valOfDyadicMat A env (.var rA) h.1).1)
      (fun env h => by
        rw [(evalExpr_len_valOfDyadicMat A env (.var rA) h.1).2]; simp only [evalExpr, h.1]; omega)
  have hI4 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rA = valOfDyadicMat A ∧ env rB = valOfDyadicMat B ∧ env rN = valOfNat N)
      (fun _ env' => OuterInv 0 env' ∧ env' rN = valOfNat N) (fun _ => 1) := by
    refine detSpec_weaken (detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro env env' ⟨hA, hB, hN⟩ he' _
    exact ⟨⟨Nat.zero_le N, by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_ne _ (by omega)]; exact hB, by rw [he', envSet_self]; rfl⟩,
      by rw [he', envSet_ne _ (by omega)]; exact hN⟩
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => OuterInv N env ∧ env rI = valOfNat N ∧ env rN = valOfNat N)
      (fun _ env' => env' dst = valOfDyadicMat C) (fun _ => M_out) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfDyadicMat C) M_out
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        simp only [evalExpr, hO]
        exact partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfDyadicC (C i)) id)
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hEq : partialRow rowF N le_rfl = valOfDyadicMat C :=
          partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfDyadicC (C i)) id
        simp only [evalExpr, hO, hEq]; exact hLenC))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have s5 := detSpec_seq_const hForI hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s4 := detSpec_seq_const hI4 s5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const hI3 s4
    (fun env env₁ ⟨hA, hB⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA,
      by rw [he₁, envSet_ne _ (by omega)]; exact hB, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const hI2 s3
    (fun env env₁ ⟨hA, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 s2
    (fun env env₁ ⟨_, hB⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ hb_ne]; exact hB⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costMatBinOpD
  set N1 := N + 1
  set B4 := b + 4
  set X1 := N1 * B4
  set X2 := N1 ^ 2 * B4
  set X3 := N1 ^ 3 * B4
  set X4 := N1 ^ 4 * B4
  have hN1_ge : 1 ≤ N1 := by omega
  have hX12 : X1 ≤ X2 := Nat.mul_le_mul_right B4 (Nat.le_self_pow (by decide) N1)
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right B4 (Nat.pow_le_pow_right hN1_ge (by decide))
  have hX34 : X3 ≤ X4 := Nat.mul_le_mul_right B4 (Nat.pow_le_pow_right hN1_ge (by decide))
  have h4N_X1 : 4 * N1 ≤ X1 := by rw [mul_comm]; exact Nat.mul_le_mul_left N1 (by omega)
  have hB4_X1 : B4 ≤ X1 := Nat.le_mul_of_pos_left B4 (by omega)
  have hRin : R_in ≤ 3 * X1 := by dsimp only [R_in, X1, N1, B4]; nlinarith
  have hRout : R_out ≤ 6 * X1 := by dsimp only [R_out, X1, N1, B4]; nlinarith
  have hMin : M_in ≤ 3 * X2 := by dsimp only [M_in, X2, N1, B4]; nlinarith
  have hMout : M_out ≤ 6 * X2 := by dsimp only [M_out, X2, N1, B4]; nlinarith
  have hBin : B_in ≤ 200 * X1 := by
    have hEq : B_in = 1 + (2 * R_in + 2 * N + 6) + (1 + (2 * R_in + 2 * N + 6) +
      (1 + 140 * B4 + (2 * R_out + 12 * b + 16))) := by dsimp only [B_in, costAddD, B4]
    omega
  have hForJ : B_forJ ≤ 250 * X2 := by
    dsimp only [B_forJ]
    have h1 : (5 * N.size + 17) + (1 + B_in + (2 * N.size + 10)) ≤ 220 * X1 := by omega
    have h2 : N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) ≤ 220 * X2 := by
      calc N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10)))
          ≤ N1 * (220 * X1) := Nat.mul_le_mul (by omega) h1
        _ = 220 * X2 := by dsimp only [X1, X2]; ring
    omega
  have hOut : B_outer ≤ 300 * X2 := by dsimp only [B_outer]; omega
  have hStep : (5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10)) ≤ 320 * X2 := by omega
  have hNStep : N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10))) ≤ 320 * X3 := by
    calc N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10)))
        ≤ N1 * (320 * X2) := Nat.mul_le_mul (by omega) hStep
      _ = 320 * X3 := by dsimp only [X2, X3]; ring
  rw [show 600 * (N + 1) ^ 4 * (b + 4) = 600 * X4 by dsimp only [X4, N1, B4]; ring]
  omega

theorem progMatAddD_spec (aReg bReg dst base N : ℕ)
    (A B : DyadicMat N) (hbReg : OutBlock bReg base 24) :
    DetSpec (progMatAddD aReg bReg dst base)
      (fun env => env aReg = valOfDyadicMat A ∧ env bReg = valOfDyadicMat B)
      (fun _ env' => env' dst = valOfDyadicMat (matAddD A B))
      (fun _ => costMatBinOpD N (max A.maxBitLen B.maxBitLen)) :=
  progMatBinOpD_spec false aReg bReg dst base N A B hbReg

theorem progMatSubD_spec (aReg bReg dst base N : ℕ)
    (A B : DyadicMat N) (hbReg : OutBlock bReg base 24) :
    DetSpec (progMatSubD aReg bReg dst base)
      (fun env => env aReg = valOfDyadicMat A ∧ env bReg = valOfDyadicMat B)
      (fun _ env' => env' dst = valOfDyadicMat (matSubD A B))
      (fun _ => costMatBinOpD N (max A.maxBitLen B.maxBitLen)) :=
  progMatBinOpD_spec true aReg bReg dst base N A B hbReg

/-! ### `progMatTransposeD` and `progMatConjTransD` -/

/-- Dyadic matrix transpose (`doConj = false`) or conjugate transpose (`doConj = true`).
Uses 13 scratch registers `[base, base + 13)`. -/
def progMatTransOpD (doConj : Bool) (aReg dst base : ℕ) : DetProg :=
  let rA := base
  let rN := base + 1
  let rI := base + 2
  let rJ := base + 3
  let rRow := base + 4
  let rE := base + 5
  let rEC := base + 6
  let rOutRow := base + 7
  let rOut := base + 8
  .assign rA (.var aReg) ;;
  .assign rN (.len (.var rA)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rN (
    .assign rOutRow .emptyArr ;;
    progFor rJ rN (
      .assign rRow (.get (.var rA) (.var rJ)) ;;
      .assign rE (.get (.var rRow) (.var rI)) ;;
      (if doConj then progConjD rE rEC (base + 9) else .assign rEC (.var rE)) ;;
      .assign rOutRow (.push (.var rOutRow) (.var rEC))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  ) ;;
  .assign dst (.var rOut)

/-- Transpose `matTransposeD A` of a square dyadic matrix. Uses `[base, base + 13)`. -/
def progMatTransposeD (aReg dst base : ℕ) : DetProg :=
  progMatTransOpD false aReg dst base

/-- Conjugate transpose `matConjTransD A` of a square dyadic matrix. Uses `[base, base + 13)`. -/
def progMatConjTransD (aReg dst base : ℕ) : DetProg :=
  progMatTransOpD true aReg dst base

lemma progMatTransOpD_mods (doConj : Bool) (aReg dst base : ℕ) :
    ∀ r ∈ (progMatTransOpD doConj aReg dst base).mods, r = dst ∨ InBlock r base 13 := by
  intro r hr
  simp only [progMatTransOpD, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | (rfl | rfl | (rfl | rfl | rfl | hOp | rfl) | rfl) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · cases doConj
    · simp only [Bool.false_eq_true, ↓reduceIte, Stmt.mods, Finset.mem_singleton] at hOp
      subst hOp; exact Or.inr ⟨by omega, by omega⟩
    · simp only [↓reduceIte] at hOp
      rcases progConjD_mods (base + 5) (base + 6) (base + 9) r hOp with rfl | ⟨h1, h2⟩ <;>
        exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

lemma progMatTransposeD_mods (aReg dst base : ℕ) :
    ∀ r ∈ (progMatTransposeD aReg dst base).mods, r = dst ∨ InBlock r base 13 :=
  progMatTransOpD_mods false aReg dst base

lemma progMatConjTransD_mods (aReg dst base : ℕ) :
    ∀ r ∈ (progMatConjTransD aReg dst base).mods, r = dst ∨ InBlock r base 13 :=
  progMatTransOpD_mods true aReg dst base

/-- Polynomial bit-cost bound for `progMatTransposeD` / `progMatConjTransD`. -/
def costMatTransOpD (N b : ℕ) : ℕ :=
  200 * (N + 1) ^ 4 * (b + 4)

theorem progMatTransOpD_spec (doConj : Bool) (aReg dst base N : ℕ) (A : DyadicMat N) :
    DetSpec (progMatTransOpD doConj aReg dst base)
      (fun env => env aReg = valOfDyadicMat A)
      (fun _ env' => env' dst = valOfDyadicMat (if doConj then matConjTransD A else matTransposeD A))
      (fun _ => costMatTransOpD N A.maxBitLen) := by
  unfold progMatTransOpD
  set rA := base
  set rN := base + 1
  set rI := base + 2
  set rJ := base + 3
  set rRow := base + 4
  set rE := base + 5
  set rEC := base + 6
  set rOutRow := base + 7
  set rOut := base + 8
  set b := A.maxBitLen
  set C : DyadicMat N := if doConj then matConjTransD A else matTransposeD A
  have hCb : C.maxBitLen ≤ b := by
    cases doConj
    · simp only [C, Bool.false_eq_true, ↓reduceIte]; exact matTransposeD_maxBitLen_le A
    · simp only [C, ↓reduceIte]; exact matConjTransD_maxBitLen_le A
  set R := 1 + N * (3 * b + 8)
  set M_sz := 1 + 2 * N + N * N * (3 * b + 8)
  have hLenA : (valOfDyadicMat A).bitLen ≤ M_sz := bitLen_valOfDyadicMat_bound A le_rfl
  have hLenC : (valOfDyadicMat C).bitLen ≤ M_sz := bitLen_valOfDyadicMat_bound C hCb
  have hRowA_bl : ∀ i : Fin N, (valOfFinVec valOfDyadicC (A i)).bitLen ≤ R :=
    fun i => bitLen_valOfDyadicRow_le (A i) (fun j => A.coordBitLen_le_maxBitLen i j)
  have hRowC_bl : ∀ i : Fin N, (valOfFinVec valOfDyadicC (C i)).bitLen ≤ R :=
    fun i => bitLen_valOfDyadicRow_le (C i) (fun j => le_trans (C.coordBitLen_le_maxBitLen i j) hCb)
  have hNs : N.size ≤ N := nat_size_le_self N
  set B_in : ℕ := 1 + (2 * M_sz + 2 * N + 6) + (1 + (2 * R + 2 * N + 6) +
    (1 + costConjD b + (2 * R + 6 * b + 16)))
  set B_forJ : ℕ := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) + (5 * N.size + 17))
  set B_outer : ℕ := 1 + 1 + (1 + B_forJ + (2 * M_sz + 2 * R))
  set rowF : Fin N → Val := fun i => valOfFinVec valOfDyadicC (C i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ N, env rA = valOfDyadicMat A ∧ env rOut = partialRow rowF i hi
  set opStmt : DetProg := if doConj then progConjD rE rEC (base + 9) else .assign rEC (.var rE)
  have hOp_no : ∀ r, r < base + 9 → r ≠ rEC → r ∉ opStmt.mods := by
    intro r hr hne hm
    cases doConj
    · simp only [opStmt, Bool.false_eq_true, ↓reduceIte, Stmt.mods, Finset.mem_singleton] at hm; omega
    · simp only [opStmt, ↓reduceIte] at hm
      rcases progConjD_mods rE rEC (base + 9) r hm with h | ⟨h1, _⟩ <;> omega
  set bodyJ : DetProg :=
    .assign rRow (.get (.var rA) (.var rJ)) ;;
    .assign rE (.get (.var rRow) (.var rI)) ;;
    opStmt ;;
    .assign rOutRow (.push (.var rOutRow) (.var rEC))
  set bodyI : DetProg :=
    .assign rOutRow .emptyArr ;;
    progFor rJ rN bodyJ ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  have hForI := detSpec_for rI rN N bodyI OuterInv B_outer (by omega)
    (by
      intro hm
      simp only [bodyI, bodyJ, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with h | (h | h | h | h | h) | h
      · omega
      · omega
      · omega
      · omega
      · exact hOp_no rI (by omega) (by omega) h
      · omega
      · omega)
    (by
      intro hm
      simp only [bodyI, bodyJ, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with h | (h | h | h | h | h) | h
      · omega
      · omega
      · omega
      · omega
      · exact hOp_no rN (by omega) (by omega) h
      · omega
      · omega)
    (fun i env v ⟨hi, hA, hO⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact hA, by rw [envSet_ne _ (by omega)]; exact hO⟩)
    (fun i hi => by
      set iF : Fin N := ⟨i, hi⟩
      set colF : Fin N → Val := fun j => valOfDyadicC (C iF j)
      have his : i.size ≤ N := le_trans (nat_size_le_self i) (le_of_lt hi)
      have hG1 : DetSpec (.assign rOutRow .emptyArr)
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N)
          (fun _ e' => (OuterInv i e' ∧ e' rI = valOfNat i ∧
            e' rOutRow = partialRow colF 0 (Nat.zero_le N)) ∧ e' rN = valOfNat N)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rOutRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hO⟩, hI, hN⟩ he' _
        exact ⟨⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hI,
          by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN⟩
      set InnerInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ N, OuterInv i e ∧ e rI = valOfNat i ∧ e rOutRow = partialRow colF j hj
      have hForJ := detSpec_for rJ rN N bodyJ InnerInv B_in (by omega)
        (by
          intro hm
          simp only [bodyJ, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · omega
          · omega
          · exact hOp_no rJ (by omega) (by omega) h
          · omega)
        (by
          intro hm
          simp only [bodyJ, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · omega
          · omega
          · exact hOp_no rN (by omega) (by omega) h
          · omega)
        (fun j e v ⟨hj, ⟨hi', hA, hO⟩, hI, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact hA,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hI,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          set jF : Fin N := ⟨j, hj⟩
          have hjs : j.size ≤ N := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hOR_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ R := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj) (B := 3 * b + 7)
              (fun k => by
                have ha := bitLen_valOfDyadicC_le (C iF k)
                have hb := le_trans (C.coordBitLen_le_maxBitLen iF k) hCb; dsimp only [colF]; omega)
            have h2 : j * (1 + (3 * b + 7)) ≤ N * (3 * b + 8) := by
              rw [show 1 + (3 * b + 7) = 3 * b + 8 by omega]
              exact Nat.mul_le_mul_right _ (le_of_lt hj)
            omega
          have hJ1 : DetSpec (.assign rRow (.get (.var rA) (.var rJ)))
              (fun e => InnerInv j e ∧ e rJ = valOfNat j ∧ e rN = valOfNat N)
              (fun _ e' => InnerInv j e' ∧ e' rRow = valOfFinVec valOfDyadicC (A jF))
              (fun _ => 2 * M_sz + 2 * N + 6) := by
            refine detSpec_weaken (detSpec_assign_const rRow _ _
              (fun _ => valOfFinVec valOfDyadicC (A jF)) (2 * M_sz + 2 * N + 6)
              (fun e ⟨⟨_, ⟨_, hA, _⟩, _, _⟩, hJ, _⟩ =>
                (evalExpr_get_valOfDyadicMat A e (.var rA) (.var rJ) hj hA hJ).1)
              (fun e ⟨⟨_, ⟨_, hA, _⟩, _, _⟩, hJ, _⟩ => by
                rw [(evalExpr_get_valOfDyadicMat A e (.var rA) (.var rJ) hj hA hJ).2]
                simp only [evalExpr, hA, hJ, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨hj', ⟨hi', hA, hO⟩, hI, hOR⟩, _, _⟩ he' _
            exact ⟨⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI,
              by rw [he', envSet_ne _ (by omega)]; exact hOR⟩, by rw [he', envSet_self]⟩
          have hJ2 : DetSpec (.assign rE (.get (.var rRow) (.var rI)))
              (fun e => InnerInv j e ∧ e rRow = valOfFinVec valOfDyadicC (A jF))
              (fun _ e' => InnerInv j e' ∧ e' rE = valOfDyadicC (A jF iF))
              (fun _ => 2 * R + 2 * N + 6) := by
            refine detSpec_weaken (detSpec_assign_const rE _ _
              (fun _ => valOfDyadicC (A jF iF)) (2 * R + 2 * N + 6)
              (fun e ⟨⟨_, _, hI, _⟩, hRw⟩ =>
                (evalExpr_get_valOfFinVec valOfDyadicC (A jF) e (.var rRow) (.var rI) hi hRw hI).1)
              (fun e ⟨⟨_, _, hI, _⟩, hRw⟩ => by
                rw [(evalExpr_get_valOfFinVec valOfDyadicC (A jF) e (.var rRow) (.var rI) hi hRw hI).2]
                have := hRowA_bl jF; simp only [evalExpr, hRw, hI, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨hj', ⟨hi', hA, hO⟩, hI, hOR⟩, _⟩ he' _
            exact ⟨⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI,
              by rw [he', envSet_ne _ (by omega)]; exact hOR⟩, by rw [he', envSet_self]⟩
          have hJ3 : DetSpec opStmt
              (fun e => InnerInv j e ∧ e rE = valOfDyadicC (A jF iF))
              (fun _ e' => InnerInv j e' ∧ e' rEC = valOfDyadicC (C iF jF))
              (fun _ => costConjD b) := by
            cases doConj
            · simp only [opStmt, Bool.false_eq_true, ↓reduceIte]
              refine detSpec_weaken (detSpec_assign_const rEC (.var rE) _
                (fun _ => valOfDyadicC (C iF jF)) (costConjD b)
                (fun e ⟨_, hE⟩ => by simp [evalExpr, hE, C, matTransposeD])
                (fun e ⟨_, hE⟩ => by
                  unfold costConjD
                  have ha := bitLen_valOfDyadicC_le (A jF iF)
                  have hb := A.coordBitLen_le_maxBitLen jF iF
                  simp only [evalExpr, hE]; omega))
                (fun _ h => h) ?_ (fun _ _ => le_rfl)
              intro e e' ⟨⟨hj', ⟨hi', hA, hO⟩, hI, hOR⟩, _⟩ he' _
              exact ⟨⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
                by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
                by rw [he', envSet_ne _ (by omega)]; exact hI,
                by rw [he', envSet_ne _ (by omega)]; exact hOR⟩, by rw [he', envSet_self]⟩
            · simp only [opStmt, ↓reduceIte]
              refine detSpec_weaken (B' := fun _ => costConjD b)
                (progConjD_spec rE rEC (base + 9) (A jF iF))
                (fun e h => h.2) ?_ ?_
              · intro e e' ⟨⟨hj', ⟨hi', hA, hO⟩, hI, hOR⟩, _⟩ hp hfr
                have hno : ∀ r, r < base + 9 → r ≠ rEC → r ∉ (progConjD rE rEC (base + 9)).mods := by
                  intro r hr hne hm
                  rcases progConjD_mods rE rEC (base + 9) r hm with h | ⟨h1, _⟩ <;> omega
                exact ⟨⟨hj', ⟨hi',
                  by rw [hfr rA (hno rA (by omega) (by omega))]; exact hA,
                  by rw [hfr rOut (hno rOut (by omega) (by omega))]; exact hO⟩,
                  by rw [hfr rI (hno rI (by omega) (by omega))]; exact hI,
                  by rw [hfr rOutRow (hno rOutRow (by omega) (by omega))]; exact hOR⟩,
                  by simpa [C, matConjTransD] using hp⟩
              · intro _ _
                unfold costConjD; have := A.coordBitLen_le_maxBitLen jF iF; omega
          have hJ4 : DetSpec (.assign rOutRow (.push (.var rOutRow) (.var rEC)))
              (fun e => InnerInv j e ∧ e rEC = valOfDyadicC (C iF jF))
              (fun _ e' => InnerInv (j + 1) e')
              (fun _ => 2 * R + 6 * b + 16) := by
            refine detSpec_weaken (detSpec_assign_const rOutRow _ _
              (fun _ => partialRow colF (j + 1) hj) (2 * R + 6 * b + 16)
              (fun e ⟨⟨_, _, _, hOR⟩, hEC⟩ =>
                (evalExpr_push_partialRow colF hj e (.var rOutRow) (.var rEC) hOR hEC).1)
              (fun e ⟨⟨_, _, _, hOR⟩, hEC⟩ => by
                have hc := (evalExpr_push_partialRow colF hj e (.var rOutRow) (.var rEC) hOR hEC).2
                have hcb : (colF ⟨j, hj⟩).bitLen ≤ 3 * b + 7 := by
                  have ha := bitLen_valOfDyadicC_le (C iF ⟨j, hj⟩)
                  have hb := le_trans (C.coordBitLen_le_maxBitLen iF ⟨j, hj⟩) hCb; dsimp only [colF]; omega
                have hcb' : (valOfDyadicC (C iF jF)).bitLen ≤ 3 * b + 7 := hcb
                rw [hc]; simp only [evalExpr, hOR, hEC]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨_, ⟨hi', hA, hO⟩, hI, _⟩, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hI, by rw [he', envSet_self]⟩
          have s3 := detSpec_seq_const hJ3 hJ4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          have s2 := detSpec_seq_const hJ2 s3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          exact detSpec_seq_const hJ1 s2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
      have hPushOut : DetSpec (.assign rOut (.push (.var rOut) (.var rOutRow)))
          (fun e => InnerInv N e ∧ e rJ = valOfNat N ∧ e rN = valOfNat N)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * M_sz + 2 * R) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => partialRow rowF (i + 1) hi)
          (2 * M_sz + 2 * R)
          (fun e ⟨⟨_, ⟨_, _, hO⟩, _, hOR⟩, _, _⟩ =>
            (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO
              (hOR.trans (partialRow_valOfFinVec valOfDyadicC (C iF)))).1)
          (fun e ⟨⟨_, ⟨hi', _, hO⟩, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF ⟨i, hi⟩ :=
              hOR.trans (partialRow_valOfFinVec valOfDyadicC (C iF))
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO hOR').2
            have h1 := bitLen_partialRow_le rowF i hi' (B := R) hRowC_bl
            have h2 : i * (1 + R) ≤ N * (1 + R) := Nat.mul_le_mul_right _ hi'
            have h3 : 1 + N * (1 + R) = M_sz := by dsimp only [R, M_sz]; ring
            have h4 : (rowF ⟨i, hi⟩).bitLen ≤ R := hRowC_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hOR']; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, hA, _⟩, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hA, by rw [he', envSet_self]⟩
      have s2 := detSpec_seq_const hForJ hPushOut (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const hG1 s2
        (fun _ _ _ ⟨h1, h2⟩ _ => ⟨⟨Nat.zero_le N, h1⟩, h2⟩) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun env => env aReg = valOfDyadicMat A)
      (fun env env' => env' = envSet env rA (valOfDyadicMat A)) (fun _ => M_sz) :=
    detSpec_assign_const rA _ _ (fun _ => valOfDyadicMat A) M_sz
      (fun env h => by simp [evalExpr, h]) (fun env h => by simp [evalExpr, h]; exact hLenA)
  have hI2 : DetSpec (.assign rN (.len (.var rA)))
      (fun env => env rA = valOfDyadicMat A)
      (fun env env' => env' = envSet env rN (valOfNat N)) (fun _ => 2 * M_sz) :=
    detSpec_assign_const rN _ _ (fun _ => valOfNat N) (2 * M_sz)
      (fun env h => (evalExpr_len_valOfDyadicMat A env (.var rA) h).1)
      (fun env h => by
        rw [(evalExpr_len_valOfDyadicMat A env (.var rA) h).2]; simp only [evalExpr, h]; omega)
  have hI3 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rA = valOfDyadicMat A ∧ env rN = valOfNat N)
      (fun _ env' => OuterInv 0 env' ∧ env' rN = valOfNat N) (fun _ => 1) := by
    refine detSpec_weaken (detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro env env' ⟨hA, hN⟩ he' _
    exact ⟨⟨Nat.zero_le N, by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_self]; rfl⟩, by rw [he', envSet_ne _ (by omega)]; exact hN⟩
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => OuterInv N env ∧ env rI = valOfNat N ∧ env rN = valOfNat N)
      (fun _ env' => env' dst = valOfDyadicMat C) (fun _ => M_sz) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfDyadicMat C) M_sz
      (fun env ⟨⟨_, _, hO⟩, _, _⟩ => by
        simp only [evalExpr, hO]
        exact partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfDyadicC (C i)) id)
      (fun env ⟨⟨_, _, hO⟩, _, _⟩ => by
        have hEq : partialRow rowF N le_rfl = valOfDyadicMat C :=
          partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfDyadicC (C i)) id
        simp only [evalExpr, hO, hEq]; exact hLenC))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have s4 := detSpec_seq_const hForI hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const hI3 s4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const hI2 s3
    (fun env env₁ hA he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 s2
    (fun _ _ _ he₁ _ => by rw [he₁, envSet_self]) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costMatTransOpD
  set N1 := N + 1
  set B4 := b + 4
  set X1 := N1 * B4
  set X2 := N1 ^ 2 * B4
  set X3 := N1 ^ 3 * B4
  set X4 := N1 ^ 4 * B4
  have hN1_ge : 1 ≤ N1 := by omega
  have hX12 : X1 ≤ X2 := Nat.mul_le_mul_right B4 (Nat.le_self_pow (by decide) N1)
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right B4 (Nat.pow_le_pow_right hN1_ge (by decide))
  have hX34 : X3 ≤ X4 := Nat.mul_le_mul_right B4 (Nat.pow_le_pow_right hN1_ge (by decide))
  have h4N_X1 : 4 * N1 ≤ X1 := by rw [mul_comm]; exact Nat.mul_le_mul_left N1 (by omega)
  have hB4_X1 : B4 ≤ X1 := Nat.le_mul_of_pos_left B4 (by omega)
  have hR_le : R ≤ 3 * X1 := by dsimp only [R, X1, N1, B4]; nlinarith
  have hM_le : M_sz ≤ 3 * X2 := by dsimp only [M_sz, X2, N1, B4]; nlinarith
  have hBin : B_in ≤ 90 * X2 := by
    have hEq : B_in = 1 + (2 * M_sz + 2 * N + 6) + (1 + (2 * R + 2 * N + 6) +
      (1 + 50 * B4 + (2 * R + 6 * b + 16))) := by dsimp only [B_in, costConjD, B4]
    omega
  have hForJ : B_forJ ≤ 120 * X3 := by
    dsimp only [B_forJ]
    have h1 : (5 * N.size + 17) + (1 + B_in + (2 * N.size + 10)) ≤ 100 * X2 := by omega
    have h2 : N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) ≤ 100 * X3 := by
      calc N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10)))
          ≤ N1 * (100 * X2) := Nat.mul_le_mul (by omega) h1
        _ = 100 * X3 := by dsimp only [X2, X3]; ring
    omega
  have hOut : B_outer ≤ 140 * X3 := by dsimp only [B_outer]; omega
  have hStep : (5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10)) ≤ 150 * X3 := by omega
  have hNStep : N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10))) ≤ 150 * X4 := by
    calc N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10)))
        ≤ N1 * (150 * X3) := Nat.mul_le_mul (by omega) hStep
      _ = 150 * X4 := by dsimp only [X3, X4]; ring
  rw [show 200 * (N + 1) ^ 4 * (b + 4) = 200 * X4 by dsimp only [X4, N1, B4]; ring]
  omega

theorem progMatTransposeD_spec (aReg dst base N : ℕ) (A : DyadicMat N) :
    DetSpec (progMatTransposeD aReg dst base)
      (fun env => env aReg = valOfDyadicMat A)
      (fun _ env' => env' dst = valOfDyadicMat (matTransposeD A))
      (fun _ => costMatTransOpD N A.maxBitLen) :=
  progMatTransOpD_spec false aReg dst base N A

theorem progMatConjTransD_spec (aReg dst base N : ℕ) (A : DyadicMat N) :
    DetSpec (progMatConjTransD aReg dst base)
      (fun env => env aReg = valOfDyadicMat A)
      (fun _ env' => env' dst = valOfDyadicMat (matConjTransD A))
      (fun _ => costMatTransOpD N A.maxBitLen) :=
  progMatTransOpD_spec true aReg dst base N A

/-! ### `progMatMaxExpD`, `progMatAlignToD`, and `progMatAlignD` -/

/-- Compute `matMaxExp A` (maximum exponent across all entries of `A`).
Uses 7 scratch registers `[base, base + 7)`. -/
def progMatMaxExpD (aReg dst base : ℕ) : DetProg :=
  let rA := base
  let rN := base + 1
  let rI := base + 2
  let rJ := base + 3
  let rRow := base + 4
  let rE := base + 5
  let rMax := base + 6
  .assign rA (.var aReg) ;;
  .assign rN (.len (.var rA)) ;;
  .assign rMax (.const 0) ;;
  progFor rI rN (
    .assign rRow (.get (.var rA) (.var rI)) ;;
    progFor rJ rN (
      .assign rE (.get (.get (.var rRow) (.var rJ)) (.const 2)) ;;
      .ite (eLt (.var rMax) (.var rE)) (.assign rMax (.var rE)) .skip
    )
  ) ;;
  .assign dst (.var rMax)

lemma progMatMaxExpD_mods (aReg dst base : ℕ) :
    ∀ r ∈ (progMatMaxExpD aReg dst base).mods, r = dst ∨ InBlock r base 7 := by
  intro r hr
  simp only [progMatMaxExpD, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, or_false] at hr
  rcases hr with rfl | rfl | rfl | (rfl | rfl | (rfl | rfl | rfl)) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost bound for `progMatMaxExpD`. -/
def costMatMaxExpD (N b : ℕ) : ℕ :=
  80 * (N + 1) ^ 3 * (b + 4)

theorem progMatMaxExpD_spec (aReg dst base N : ℕ) (A : DyadicMat N) :
    DetSpec (progMatMaxExpD aReg dst base)
      (fun env => env aReg = valOfDyadicMat A)
      (fun _ env' => env' dst = valOfNat (matMaxExp A))
      (fun _ => costMatMaxExpD N A.maxBitLen) := by
  unfold progMatMaxExpD
  set rA := base
  set rN := base + 1
  set rI := base + 2
  set rJ := base + 3
  set rRow := base + 4
  set rE := base + 5
  set rMax := base + 6
  set b := A.maxBitLen
  set R := 1 + N * (3 * b + 8)
  set M_sz := 1 + 2 * N + N * N * (3 * b + 8)
  have hLenA : (valOfDyadicMat A).bitLen ≤ M_sz := bitLen_valOfDyadicMat_bound A le_rfl
  have hRowA_bl : ∀ i : Fin N, (valOfFinVec valOfDyadicC (A i)).bitLen ≤ R :=
    fun i => bitLen_valOfDyadicRow_le (A i) (fun j => A.coordBitLen_le_maxBitLen i j)
  have hNs : N.size ≤ N := nat_size_le_self N
  have hMaxE_le : matMaxExp A ≤ b := matMaxExp_le_maxBitLen A
  set rowMax : Fin N → ℕ := fun i => Finset.univ.sup fun j : Fin N => (A i j).e
  set prefMax : ∀ i, i ≤ N → ℕ := fun i hi =>
    Finset.univ.sup fun t : Fin i => rowMax ⟨t.val, lt_of_lt_of_le t.isLt hi⟩
  have hPrefMax_le : ∀ i (hi : i ≤ N), prefMax i hi ≤ b := fun i hi => by
    apply Finset.sup_le; intro t _
    apply Finset.sup_le; intro j _
    exact le_trans (entry_e_le_matMaxExp A _ j) hMaxE_le
  set B_in : ℕ := 1 + (2 * R + 2 * N + 6 * b + 30) + ((6 * b + 18) + max (b + 2) 1)
  set B_forJ : ℕ := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) + (5 * N.size + 17))
  set B_outer : ℕ := 1 + (2 * M_sz + 2 * N + 6) + B_forJ
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ N, env rA = valOfDyadicMat A ∧ env rMax = valOfNat (prefMax i hi)
  set bodyJ : DetProg :=
    .assign rE (.get (.get (.var rRow) (.var rJ)) (.const 2)) ;;
    .ite (eLt (.var rMax) (.var rE)) (.assign rMax (.var rE)) .skip
  set bodyI : DetProg :=
    .assign rRow (.get (.var rA) (.var rI)) ;;
    progFor rJ rN bodyJ
  have hForI := detSpec_for rI rN N bodyI OuterInv B_outer (by omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
    (fun i env v ⟨hi, hA, hM⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact hA, by rw [envSet_ne _ (by omega)]; exact hM⟩)
    (fun i hi => by
      set iF : Fin N := ⟨i, hi⟩
      have his : i.size ≤ N := le_trans (nat_size_le_self i) (le_of_lt hi)
      set jPref : ∀ j, j ≤ N → ℕ := fun j hj =>
        max (prefMax i (le_of_lt hi))
          (Finset.univ.sup fun t : Fin j => (A iF ⟨t.val, lt_of_lt_of_le t.isLt hj⟩).e)
      have hjPref_le : ∀ j (hj : j ≤ N), jPref j hj ≤ b := fun j hj => by
        dsimp only [jPref]
        have h1 := hPrefMax_le i (le_of_lt hi)
        have h2 : (Finset.univ.sup fun t : Fin j => (A iF ⟨t.val, lt_of_lt_of_le t.isLt hj⟩).e) ≤ b := by
          apply Finset.sup_le; intro t _
          exact le_trans (entry_e_le_matMaxExp A iF _) hMaxE_le
        omega
      have hG1 : DetSpec (.assign rRow (.get (.var rA) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N)
          (fun _ e' => (∃ hj : 0 ≤ N, e' rA = valOfDyadicMat A ∧
            e' rRow = valOfFinVec valOfDyadicC (A iF) ∧
            e' rMax = valOfNat (jPref 0 hj)) ∧ e' rN = valOfNat N)
          (fun _ => 2 * M_sz + 2 * N + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRow _ _
          (fun _ => valOfFinVec valOfDyadicC (A iF)) (2 * M_sz + 2 * N + 6)
          (fun e ⟨⟨_, hA, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfDyadicMat A e (.var rA) (.var rI) hi hA hI).1)
          (fun e ⟨⟨_, hA, _⟩, hI, _⟩ => by
            rw [(evalExpr_get_valOfDyadicMat A e (.var rA) (.var rI) hi hA hI).2]
            simp only [evalExpr, hA, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hM⟩, _, hN⟩ he' _
        refine ⟨⟨Nat.zero_le N, by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_self], ?_⟩, by rw [he', envSet_ne _ (by omega)]; exact hN⟩
        rw [he', envSet_ne _ (by omega)]
        simpa [jPref] using hM
      set InnerInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ N, e rA = valOfDyadicMat A ∧
          e rRow = valOfFinVec valOfDyadicC (A iF) ∧ e rMax = valOfNat (jPref j hj)
      have hForJ := detSpec_for rJ rN N bodyJ InnerInv B_in (by omega)
        (by simp [bodyJ, Stmt.mods]; omega) (by simp [bodyJ, Stmt.mods]; omega)
        (fun j e v ⟨hj, hA, hRw, hM⟩ => ⟨hj,
          by rw [envSet_ne _ (by omega)]; exact hA,
          by rw [envSet_ne _ (by omega)]; exact hRw,
          by rw [envSet_ne _ (by omega)]; exact hM⟩)
        (fun j hj => by
          set jF : Fin N := ⟨j, hj⟩
          have hjs : j.size ≤ N := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hcur_le : jPref j (le_of_lt hj) ≤ b := hjPref_le j (le_of_lt hj)
          have hcur_s : (jPref j (le_of_lt hj)).size ≤ b := le_trans (nat_size_le_self _) hcur_le
          have hcur1_s : (jPref j (le_of_lt hj) + 1).size ≤ b + 1 :=
            le_trans (nat_size_succ_le _) (by omega)
          have he_le : (A iF jF).e ≤ b := le_trans (entry_e_le_matMaxExp A iF jF) hMaxE_le
          have he_s : (A iF jF).e.size ≤ b := le_trans (nat_size_le_self _) he_le
          have hjStep : jPref (j + 1) hj = max (jPref j (le_of_lt hj)) (A iF jF).e := by
            dsimp only [jPref]
            rw [max_assoc]
            congr 1
            apply le_antisymm
            · apply Finset.sup_le; intro t _
              by_cases hlt : t.val < j
              · have h1 : (A iF ⟨t.val, lt_of_lt_of_le t.isLt hj⟩).e ≤
                    Finset.univ.sup (fun s : Fin j => (A iF ⟨s.val, lt_trans s.isLt hj⟩).e) := by
                  simpa only [Fin.val_mk] using
                    Finset.le_sup (f := fun s : Fin j => (A iF ⟨s.val, lt_trans s.isLt hj⟩).e)
                      (Finset.mem_univ (⟨t.val, hlt⟩ : Fin j))
                exact le_trans h1 (le_max_left _ _)
              · have heq : t.val = j := by omega
                have hfin : (⟨t.val, lt_of_lt_of_le t.isLt hj⟩ : Fin N) = jF := Fin.ext heq
                rw [hfin]; exact le_max_right _ _
            · apply max_le
              · apply Finset.sup_le; intro t _
                simpa only [Fin.val_mk] using
                  Finset.le_sup (f := fun s : Fin (j + 1) => (A iF ⟨s.val, lt_of_lt_of_le s.isLt hj⟩).e)
                    (Finset.mem_univ (⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ : Fin (j + 1)))
              · simpa only [Fin.val_mk] using
                  Finset.le_sup (f := fun s : Fin (j + 1) => (A iF ⟨s.val, lt_of_lt_of_le s.isLt hj⟩).e)
                    (Finset.mem_univ (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
          have hJ1 : DetSpec (.assign rE (.get (.get (.var rRow) (.var rJ)) (.const 2)))
              (fun e => InnerInv j e ∧ e rJ = valOfNat j ∧ e rN = valOfNat N)
              (fun _ e' => InnerInv j e' ∧ e' rE = valOfNat (A iF jF).e)
              (fun _ => 2 * R + 2 * N + 6 * b + 30) := by
            refine detSpec_weaken (detSpec_assign_const rE _ _
              (fun _ => valOfNat (A iF jF).e) (2 * R + 2 * N + 6 * b + 30)
              (fun e ⟨⟨_, _, hRw, _⟩, hJ, _⟩ => by
                obtain ⟨h1, _⟩ := evalExpr_get_valOfFinVec valOfDyadicC (A iF) e (.var rRow) (.var rJ) hj hRw hJ
                exact (evalExpr_get_valOfDyadicC_2 e _ (A iF jF) h1).1)
              (fun e ⟨⟨_, _, hRw, _⟩, hJ, _⟩ => by
                obtain ⟨h1, c1⟩ := evalExpr_get_valOfFinVec valOfDyadicC (A iF) e (.var rRow) (.var rJ) hj hRw hJ
                rw [(evalExpr_get_valOfDyadicC_2 e _ (A iF jF) h1).2, c1]
                have hR1 := hRowA_bl iF
                have hL1 := bitLen_valOfDyadicC_le (A iF jF)
                have hcb := A.coordBitLen_le_maxBitLen iF jF
                simp only [evalExpr, hRw, hJ, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨hj', hA, hRw, hM⟩, _, _⟩ he' _
            exact ⟨⟨hj', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hRw,
              by rw [he', envSet_ne _ (by omega)]; exact hM⟩, by rw [he', envSet_self]⟩
          have hGuardEval : ∀ e, InnerInv j e → e rE = valOfNat (A iF jF).e →
              (evalExpr e (eLt (.var rMax) (.var rE))).1 =
                (if jPref j (le_of_lt hj) < (A iF jF).e then .int 1 else .int 0) ∧
              (evalExpr e (eLt (.var rMax) (.var rE))).2 ≤ 6 * b + 18 := by
            intro e ⟨_, _, _, hM⟩ hE
            have hM' : e rMax = valOfNat (jPref j (le_of_lt hj)) := hM
            unfold eLt
            have h1s : (1 : ℕ).size = 1 := nat_size_one
            have h1a : (1 : ℤ).natAbs = 1 := rfl
            obtain ⟨ha, ca⟩ := evalExpr_add_nat e (.var rMax) (.const 1) (jPref j (le_of_lt hj)) 1 hM' rfl
            obtain ⟨hl, cl⟩ := evalExpr_le_nat e _ (.var rE) (jPref j (le_of_lt hj) + 1) (A iF jF).e ha hE
            refine ⟨by rw [hl]; split_ifs <;> first | rfl | omega, ?_⟩
            rw [cl, ca]; simp only [evalExpr, hM', hE, bitLen_valOfNat, h1a, h1s]; omega
          have hJ2 : DetSpec (.ite (eLt (.var rMax) (.var rE)) (.assign rMax (.var rE)) .skip)
              (fun e => InnerInv j e ∧ e rE = valOfNat (A iF jF).e)
              (fun _ e' => InnerInv (j + 1) e')
              (fun _ => (6 * b + 18) + max (b + 2) 1) := by
            refine detSpec_ite_const (Bg := 6 * b + 18)
              (fun e ⟨hI, hE⟩ => (hGuardEval e hI hE).2) ?_ ?_
            · refine detSpec_weaken (detSpec_assign_const rMax (.var rE) _
                (fun _ => valOfNat (A iF jF).e) (b + 2)
                (fun e ⟨⟨_, hE⟩, _⟩ => by simp [evalExpr, hE])
                (fun e ⟨⟨_, hE⟩, _⟩ => by simp [evalExpr, hE, bitLen_valOfNat]; omega))
                (fun _ h => h) ?_ (fun _ _ => le_rfl)
              intro e e' ⟨⟨⟨hj', hA, hRw, hM⟩, hE⟩, hct⟩ he' _
              have hlt : jPref j (le_of_lt hj) < (A iF jF).e := by
                rw [(hGuardEval e ⟨hj', hA, hRw, hM⟩ hE).1] at hct
                split_ifs at hct with h
                · exact h
                · simp at hct
              exact ⟨hj, by rw [he', envSet_ne _ (by omega)]; exact hA,
                by rw [he', envSet_ne _ (by omega)]; exact hRw,
                by rw [he', envSet_self, hjStep, max_eq_right (le_of_lt hlt)]⟩
            · refine detSpec_weaken (detSpec_skip _) (fun _ h => h) ?_ (fun _ _ => le_rfl)
              intro e e' ⟨⟨⟨hj', hA, hRw, hM⟩, hE⟩, hcf⟩ he' _
              have hge : (A iF jF).e ≤ jPref j (le_of_lt hj) := by
                rw [(hGuardEval e ⟨hj', hA, hRw, hM⟩ hE).1] at hcf
                split_ifs at hcf with h
                · simp at hcf
                · omega
              rw [he']
              exact ⟨hj, hA, hRw, by rw [hM, hjStep, max_eq_left hge]⟩
          exact detSpec_seq_const hJ1 hJ2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
      have hStepEq : jPref N le_rfl = prefMax (i + 1) hi := by
        dsimp only [jPref, prefMax, rowMax]
        apply le_antisymm
        · apply max_le
          · apply Finset.sup_le; intro t _
            exact Finset.le_sup (f := fun s : Fin (i + 1) => Finset.univ.sup fun j : Fin N =>
              (A ⟨s.val, lt_of_lt_of_le s.isLt hi⟩ j).e)
              (Finset.mem_univ ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
          · apply Finset.sup_le; intro j _
            exact le_trans (Finset.le_sup (f := fun j' : Fin N => (A iF j').e) (Finset.mem_univ j))
              (Finset.le_sup (f := fun s : Fin (i + 1) => Finset.univ.sup fun j' : Fin N =>
                (A ⟨s.val, lt_of_lt_of_le s.isLt hi⟩ j').e)
                (Finset.mem_univ ⟨i, Nat.lt_succ_self i⟩))
        · apply Finset.sup_le; intro s _
          by_cases hlt : s.val < i
          · exact le_trans (Finset.le_sup (f := fun t : Fin i => Finset.univ.sup fun j : Fin N =>
              (A ⟨t.val, lt_trans t.isLt hi⟩ j).e) (Finset.mem_univ ⟨s.val, hlt⟩)) (le_max_left _ _)
          · have heq : s.val = i := by omega
            have hfin : (⟨s.val, lt_of_lt_of_le s.isLt hi⟩ : Fin N) = iF := Fin.ext heq
            rw [hfin]
            apply Finset.sup_le; intro j _
            exact le_trans (Finset.le_sup (f := fun t : Fin N => (A iF ⟨t.val, t.isLt⟩).e)
              (Finset.mem_univ j)) (le_max_right _ _)
      exact detSpec_seq_const hG1 hForJ (fun _ _ _ hp _ => hp)
        (fun _ _ _ _ _ ⟨⟨_, hA, _, hM⟩, _, _⟩ _ _ => ⟨hi, hA, by rwa [hStepEq] at hM⟩))
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun env => env aReg = valOfDyadicMat A)
      (fun env env' => env' = envSet env rA (valOfDyadicMat A)) (fun _ => M_sz) :=
    detSpec_assign_const rA _ _ (fun _ => valOfDyadicMat A) M_sz
      (fun env h => by simp [evalExpr, h]) (fun env h => by simp [evalExpr, h]; exact hLenA)
  have hI2 : DetSpec (.assign rN (.len (.var rA)))
      (fun env => env rA = valOfDyadicMat A)
      (fun env env' => env' = envSet env rN (valOfNat N)) (fun _ => 2 * M_sz) :=
    detSpec_assign_const rN _ _ (fun _ => valOfNat N) (2 * M_sz)
      (fun env h => (evalExpr_len_valOfDyadicMat A env (.var rA) h).1)
      (fun env h => by
        rw [(evalExpr_len_valOfDyadicMat A env (.var rA) h).2]; simp only [evalExpr, h]; omega)
  have hI3 : DetSpec (.assign rMax (.const 0))
      (fun env => env rA = valOfDyadicMat A ∧ env rN = valOfNat N)
      (fun _ env' => OuterInv 0 env' ∧ env' rN = valOfNat N) (fun _ => 2) := by
    refine detSpec_weaken (detSpec_assign_const rMax (.const 0) _ (fun _ => valOfNat 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro env env' ⟨hA, hN⟩ he' _
    exact ⟨⟨Nat.zero_le N, by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_self]; simp [prefMax]⟩, by rw [he', envSet_ne _ (by omega)]; exact hN⟩
  have hFinEq : prefMax N le_rfl = matMaxExp A := by
    dsimp only [prefMax, rowMax, matMaxExp]
    apply le_antisymm
    · apply Finset.sup_le; intro i _; apply Finset.sup_le; intro j _
      exact Finset.le_sup (f := fun p : Fin N × Fin N => (A p.1 p.2).e) (Finset.mem_univ (i, j))
    · apply Finset.sup_le; rintro ⟨i, j⟩ _
      exact le_trans (Finset.le_sup (f := fun j' : Fin N => (A i j').e) (Finset.mem_univ j))
        (Finset.le_sup (f := fun i' : Fin N => Finset.univ.sup fun j' : Fin N => (A i' j').e)
          (Finset.mem_univ i))
  have hFin : DetSpec (.assign dst (.var rMax))
      (fun env => OuterInv N env ∧ env rI = valOfNat N ∧ env rN = valOfNat N)
      (fun _ env' => env' dst = valOfNat (matMaxExp A)) (fun _ => b + 2) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rMax) _ (fun _ => valOfNat (matMaxExp A))
      (b + 2)
      (fun env ⟨⟨_, _, hM⟩, _, _⟩ => by simp [evalExpr, hM, hFinEq])
      (fun env ⟨⟨_, _, hM⟩, _, _⟩ => by
        have := le_trans (nat_size_le_self _) hMaxE_le
        simp only [evalExpr, hM, hFinEq, bitLen_valOfNat]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have s4 := detSpec_seq_const hForI hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const hI3 s4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const hI2 s3
    (fun env env₁ hA he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 s2
    (fun _ _ _ he₁ _ => by rw [he₁, envSet_self]) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costMatMaxExpD
  set N1 := N + 1
  set B4 := b + 4
  set X1 := N1 * B4
  set X2 := N1 ^ 2 * B4
  set X3 := N1 ^ 3 * B4
  have hN1_ge : 1 ≤ N1 := by omega
  have hX12 : X1 ≤ X2 := Nat.mul_le_mul_right B4 (Nat.le_self_pow (by decide) N1)
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right B4 (Nat.pow_le_pow_right hN1_ge (by decide))
  have h4N_X1 : 4 * N1 ≤ X1 := by rw [mul_comm]; exact Nat.mul_le_mul_left N1 (by omega)
  have hB4_X1 : B4 ≤ X1 := Nat.le_mul_of_pos_left B4 (by omega)
  have hR_le : R ≤ 3 * X1 := by dsimp only [R, X1, N1, B4]; nlinarith
  have hM_le : M_sz ≤ 3 * X2 := by dsimp only [M_sz, X2, N1, B4]; nlinarith
  have hmax : max (b + 2) 1 = b + 2 := max_eq_left (by omega)
  have hBin : B_in ≤ 26 * X1 := by dsimp only [B_in]; rw [hmax]; omega
  have hForJ : B_forJ ≤ 38 * X2 := by
    dsimp only [B_forJ]
    have h1 : (5 * N.size + 17) + (1 + B_in + (2 * N.size + 10)) ≤ 32 * X1 := by omega
    have h2 : N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) ≤ 32 * X2 := by
      calc N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10)))
          ≤ N1 * (32 * X1) := Nat.mul_le_mul (by omega) h1
        _ = 32 * X2 := by dsimp only [X1, X2]; ring
    omega
  have hOut : B_outer ≤ 48 * X2 := by dsimp only [B_outer]; omega
  have hStep : (5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10)) ≤ 60 * X2 := by omega
  have hNStep : N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10))) ≤ 60 * X3 := by
    calc N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10)))
        ≤ N1 * (60 * X2) := Nat.mul_le_mul (by omega) hStep
      _ = 60 * X3 := by dsimp only [X2, X3]; ring
  rw [show 80 * (N + 1) ^ 3 * (b + 4) = 80 * X3 by dsimp only [X3, N1, B4]; ring]
  omega

/-- Align every entry of a square dyadic matrix `A` to target exponent `E` (`matAlignToD A E`).
Uses 17 scratch registers `[base, base + 17)`. -/
def progMatAlignToD (aReg eReg dst base : ℕ) : DetProg :=
  let rA := base
  let rE := base + 1
  let rN := base + 2
  let rI := base + 3
  let rJ := base + 4
  let rRow := base + 5
  let rX := base + 6
  let rY := base + 7
  let rOutRow := base + 8
  let rOut := base + 9
  .assign rA (.var aReg) ;;
  .assign rE (.var eReg) ;;
  .assign rN (.len (.var rA)) ;;
  .assign rOut .emptyArr ;;
  progFor rI rN (
    .assign rRow (.get (.var rA) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rN (
      .assign rX (.get (.var rRow) (.var rJ)) ;;
      progAlignD rX rE rY (base + 10) ;;
      .assign rOutRow (.push (.var rOutRow) (.var rY))
    ) ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  ) ;;
  .assign dst (.var rOut)

lemma progMatAlignToD_mods (aReg eReg dst base : ℕ) :
    ∀ r ∈ (progMatAlignToD aReg eReg dst base).mods, r = dst ∨ InBlock r base 17 := by
  intro r hr
  simp only [progMatAlignToD, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl |
      (rfl | rfl | rfl | (rfl | rfl | hAl | rfl) | rfl) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progAlignD_mods (base + 6) (base + 1) (base + 7) (base + 10) r hAl with
        rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Polynomial bit-cost bound for `progMatAlignToD`. -/
def costMatAlignToD (N b E : ℕ) : ℕ :=
  240 * (N + 1) ^ 3 * (b + E + 4)

theorem progMatAlignToD_spec (aReg eReg dst base N : ℕ) (A : DyadicMat N) (E : ℕ)
    (heReg : OutBlock eReg base 17) :
    DetSpec (progMatAlignToD aReg eReg dst base)
      (fun env => env aReg = valOfDyadicMat A ∧ env eReg = valOfNat E)
      (fun _ env' => env' dst = valOfDyadicMat (matAlignToD A E))
      (fun _ => costMatAlignToD N A.maxBitLen E) := by
  unfold progMatAlignToD
  set rA := base
  set rE := base + 1
  set rN := base + 2
  set rI := base + 3
  set rJ := base + 4
  set rRow := base + 5
  set rX := base + 6
  set rY := base + 7
  set rOutRow := base + 8
  set rOut := base + 9
  set b := A.maxBitLen
  set D := b + E
  set C := matAlignToD A E
  have he_ne : eReg ≠ rA := outBlock_ne_inBlock heReg ⟨by omega, by omega⟩
  have hCb : C.maxBitLen ≤ D := matAlignToD_maxBitLen_le A E
  set R_in := 1 + N * (3 * b + 8)
  set R_out := 1 + N * (3 * D + 8)
  set M_in := 1 + 2 * N + N * N * (3 * b + 8)
  set M_out := 1 + 2 * N + N * N * (3 * D + 8)
  have hLenA : (valOfDyadicMat A).bitLen ≤ M_in := bitLen_valOfDyadicMat_bound A le_rfl
  have hLenC : (valOfDyadicMat C).bitLen ≤ M_out := bitLen_valOfDyadicMat_bound C hCb
  have hRowA_bl : ∀ i : Fin N, (valOfFinVec valOfDyadicC (A i)).bitLen ≤ R_in :=
    fun i => bitLen_valOfDyadicRow_le (A i) (fun j => A.coordBitLen_le_maxBitLen i j)
  have hRowC_bl : ∀ i : Fin N, (valOfFinVec valOfDyadicC (C i)).bitLen ≤ R_out :=
    fun i => bitLen_valOfDyadicRow_le (C i) (fun j => le_trans (C.coordBitLen_le_maxBitLen i j) hCb)
  have hNs : N.size ≤ N := nat_size_le_self N
  have hEs : E.size ≤ E := nat_size_le_self E
  set B_in : ℕ := 1 + (2 * R_in + 2 * N + 6) + (1 + costAlignD b E + (2 * R_out + 6 * D + 16))
  set B_forJ : ℕ := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) + (5 * N.size + 17))
  set B_outer : ℕ := 1 + (2 * M_in + 2 * N + 6) + (1 + 1 + (1 + B_forJ + (2 * M_out + 2 * R_out)))
  set rowF : Fin N → Val := fun i => valOfFinVec valOfDyadicC (C i)
  set OuterInv : ℕ → (ℕ → Val) → Prop := fun i env =>
    ∃ hi : i ≤ N, env rA = valOfDyadicMat A ∧ env rE = valOfNat E ∧ env rOut = partialRow rowF i hi
  have hAl_no : ∀ r, r < base + 10 → r ≠ rY → r ∉ (progAlignD rX rE rY (base + 10)).mods := by
    intro r hr hne hm
    rcases progAlignD_mods rX rE rY (base + 10) r hm with h | ⟨h1, _⟩ <;> omega
  set bodyJ : DetProg :=
    .assign rX (.get (.var rRow) (.var rJ)) ;;
    progAlignD rX rE rY (base + 10) ;;
    .assign rOutRow (.push (.var rOutRow) (.var rY))
  set bodyI : DetProg :=
    .assign rRow (.get (.var rA) (.var rI)) ;;
    .assign rOutRow .emptyArr ;;
    progFor rJ rN bodyJ ;;
    .assign rOut (.push (.var rOut) (.var rOutRow))
  have hForI := detSpec_for rI rN N bodyI OuterInv B_outer (by omega)
    (by
      intro hm
      simp only [bodyI, bodyJ, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with h | h | (h | h | h | h) | h
      · omega
      · omega
      · omega
      · omega
      · exact hAl_no rI (by omega) (by omega) h
      · omega
      · omega)
    (by
      intro hm
      simp only [bodyI, bodyJ, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with h | h | (h | h | h | h) | h
      · omega
      · omega
      · omega
      · omega
      · exact hAl_no rN (by omega) (by omega) h
      · omega
      · omega)
    (fun i env v ⟨hi, hA, hE, hO⟩ => ⟨hi,
      by rw [envSet_ne _ (by omega)]; exact hA,
      by rw [envSet_ne _ (by omega)]; exact hE,
      by rw [envSet_ne _ (by omega)]; exact hO⟩)
    (fun i hi => by
      set iF : Fin N := ⟨i, hi⟩
      set colF : Fin N → Val := fun j => valOfDyadicC (C iF j)
      have his : i.size ≤ N := le_trans (nat_size_le_self i) (le_of_lt hi)
      have hG1 : DetSpec (.assign rRow (.get (.var rA) (.var rI)))
          (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N)
          (fun _ e' => OuterInv i e' ∧ e' rN = valOfNat N ∧
            e' rRow = valOfFinVec valOfDyadicC (A iF))
          (fun _ => 2 * M_in + 2 * N + 6) := by
        refine detSpec_weaken (detSpec_assign_const rRow _ _
          (fun _ => valOfFinVec valOfDyadicC (A iF)) (2 * M_in + 2 * N + 6)
          (fun e ⟨⟨_, hA, _, _⟩, hI, _⟩ =>
            (evalExpr_get_valOfDyadicMat A e (.var rA) (.var rI) hi hA hI).1)
          (fun e ⟨⟨_, hA, _, _⟩, hI, _⟩ => by
            rw [(evalExpr_get_valOfDyadicMat A e (.var rA) (.var rI) hi hA hI).2]
            simp only [evalExpr, hA, hI, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hE, hO⟩, _, hN⟩ he' _
        exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hE,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN, by rw [he', envSet_self]⟩
      have hG2 : DetSpec (.assign rOutRow .emptyArr)
          (fun e => OuterInv i e ∧ e rN = valOfNat N ∧ e rRow = valOfFinVec valOfDyadicC (A iF))
          (fun _ e' => (OuterInv i e' ∧ e' rRow = valOfFinVec valOfDyadicC (A iF) ∧
            e' rOutRow = partialRow colF 0 (Nat.zero_le N)) ∧ e' rN = valOfNat N)
          (fun _ => 1) := by
        refine detSpec_weaken (detSpec_assign_const rOutRow .emptyArr _ (fun _ => .arr []) 1
          (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hi', hA, hE, hO⟩, hN, hRw⟩ he' _
        exact ⟨⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hE,
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hRw,
          by rw [he', envSet_self]; rfl⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN⟩
      set InnerInv : ℕ → (ℕ → Val) → Prop := fun j e =>
        ∃ hj : j ≤ N, OuterInv i e ∧ e rRow = valOfFinVec valOfDyadicC (A iF) ∧
          e rOutRow = partialRow colF j hj
      have hForJ := detSpec_for rJ rN N bodyJ InnerInv B_in (by omega)
        (by
          intro hm
          simp only [bodyJ, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · omega
          · exact hAl_no rJ (by omega) (by omega) h
          · omega)
        (by
          intro hm
          simp only [bodyJ, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · omega
          · exact hAl_no rN (by omega) (by omega) h
          · omega)
        (fun j e v ⟨hj, ⟨hi', hA, hE, hO⟩, hRw, hOR⟩ =>
          ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact hA,
            by rw [envSet_ne _ (by omega)]; exact hE,
            by rw [envSet_ne _ (by omega)]; exact hO⟩,
            by rw [envSet_ne _ (by omega)]; exact hRw,
            by rw [envSet_ne _ (by omega)]; exact hOR⟩)
        (fun j hj => by
          set jF : Fin N := ⟨j, hj⟩
          have hjs : j.size ≤ N := le_trans (nat_size_le_self j) (le_of_lt hj)
          have hOR_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ R_out := by
            have h1 := bitLen_partialRow_le colF j (le_of_lt hj) (B := 3 * D + 7)
              (fun k => by
                have ha := bitLen_valOfDyadicC_le (C iF k)
                have hb := le_trans (C.coordBitLen_le_maxBitLen iF k) hCb; dsimp only [colF]; omega)
            have h2 : j * (1 + (3 * D + 7)) ≤ N * (3 * D + 8) := by
              rw [show 1 + (3 * D + 7) = 3 * D + 8 by omega]
              exact Nat.mul_le_mul_right _ (le_of_lt hj)
            omega
          have hJ1 : DetSpec (.assign rX (.get (.var rRow) (.var rJ)))
              (fun e => InnerInv j e ∧ e rJ = valOfNat j ∧ e rN = valOfNat N)
              (fun _ e' => InnerInv j e' ∧ e' rX = valOfDyadicC (A iF jF))
              (fun _ => 2 * R_in + 2 * N + 6) := by
            refine detSpec_weaken (detSpec_assign_const rX _ _
              (fun _ => valOfDyadicC (A iF jF)) (2 * R_in + 2 * N + 6)
              (fun e ⟨⟨_, _, hRw, _⟩, hJ, _⟩ =>
                (evalExpr_get_valOfFinVec valOfDyadicC (A iF) e (.var rRow) (.var rJ) hj hRw hJ).1)
              (fun e ⟨⟨_, _, hRw, _⟩, hJ, _⟩ => by
                rw [(evalExpr_get_valOfFinVec valOfDyadicC (A iF) e (.var rRow) (.var rJ) hj hRw hJ).2]
                have := hRowA_bl iF; simp only [evalExpr, hRw, hJ, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨hj', ⟨hi', hA, hE, hO⟩, hRw, hOR⟩, _, _⟩ he' _
            exact ⟨⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hE,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hRw,
              by rw [he', envSet_ne _ (by omega)]; exact hOR⟩, by rw [he', envSet_self]⟩
          have hJ2 : DetSpec (progAlignD rX rE rY (base + 10))
              (fun e => InnerInv j e ∧ e rX = valOfDyadicC (A iF jF))
              (fun _ e' => InnerInv j e' ∧ e' rY = valOfDyadicC (C iF jF))
              (fun _ => costAlignD b E) := by
            refine detSpec_weaken (B' := fun _ => costAlignD b E)
              (progAlignD_spec rX rE rY (base + 10) (A iF jF) E (Or.inl (by omega)))
              (fun e ⟨⟨_, ⟨_, _, hE, _⟩, _, _⟩, hX⟩ => ⟨hX, hE⟩) ?_ ?_
            · intro e e' ⟨⟨hj', ⟨hi', hA, hE, hO⟩, hRw, hOR⟩, _⟩ hp hfr
              exact ⟨⟨hj', ⟨hi',
                by rw [hfr rA (hAl_no rA (by omega) (by omega))]; exact hA,
                by rw [hfr rE (hAl_no rE (by omega) (by omega))]; exact hE,
                by rw [hfr rOut (hAl_no rOut (by omega) (by omega))]; exact hO⟩,
                by rw [hfr rRow (hAl_no rRow (by omega) (by omega))]; exact hRw,
                by rw [hfr rOutRow (hAl_no rOutRow (by omega) (by omega))]; exact hOR⟩, hp⟩
            · intro _ _
              unfold costAlignD; have := A.coordBitLen_le_maxBitLen iF jF; omega
          have hJ3 : DetSpec (.assign rOutRow (.push (.var rOutRow) (.var rY)))
              (fun e => InnerInv j e ∧ e rY = valOfDyadicC (C iF jF))
              (fun _ e' => InnerInv (j + 1) e')
              (fun _ => 2 * R_out + 6 * D + 16) := by
            refine detSpec_weaken (detSpec_assign_const rOutRow _ _
              (fun _ => partialRow colF (j + 1) hj) (2 * R_out + 6 * D + 16)
              (fun e ⟨⟨_, _, _, hOR⟩, hY⟩ =>
                (evalExpr_push_partialRow colF hj e (.var rOutRow) (.var rY) hOR hY).1)
              (fun e ⟨⟨_, _, _, hOR⟩, hY⟩ => by
                have hc := (evalExpr_push_partialRow colF hj e (.var rOutRow) (.var rY) hOR hY).2
                have hcb : (colF ⟨j, hj⟩).bitLen ≤ 3 * D + 7 := by
                  have ha := bitLen_valOfDyadicC_le (C iF ⟨j, hj⟩)
                  have hb := le_trans (C.coordBitLen_le_maxBitLen iF ⟨j, hj⟩) hCb; dsimp only [colF]; omega
                have hcb' : (valOfDyadicC (C iF jF)).bitLen ≤ 3 * D + 7 := hcb
                rw [hc]; simp only [evalExpr, hOR, hY]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨_, ⟨hi', hA, hE, hO⟩, hRw, _⟩, _⟩ he' _
            exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA,
              by rw [he', envSet_ne _ (by omega)]; exact hE,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hRw, by rw [he', envSet_self]⟩
          have s2 := detSpec_seq_const hJ2 hJ3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          exact detSpec_seq_const hJ1 s2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
      have hPushOut : DetSpec (.assign rOut (.push (.var rOut) (.var rOutRow)))
          (fun e => InnerInv N e ∧ e rJ = valOfNat N ∧ e rN = valOfNat N)
          (fun _ e' => OuterInv (i + 1) e')
          (fun _ => 2 * M_out + 2 * R_out) := by
        refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => partialRow rowF (i + 1) hi)
          (2 * M_out + 2 * R_out)
          (fun e ⟨⟨_, ⟨_, _, _, hO⟩, _, hOR⟩, _, _⟩ =>
            (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO
              (hOR.trans (partialRow_valOfFinVec valOfDyadicC (C iF)))).1)
          (fun e ⟨⟨_, ⟨hi', _, _, hO⟩, _, hOR⟩, _, _⟩ => by
            have hOR' : e rOutRow = rowF ⟨i, hi⟩ :=
              hOR.trans (partialRow_valOfFinVec valOfDyadicC (C iF))
            have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO hOR').2
            have h1 := bitLen_partialRow_le rowF i hi' (B := R_out) hRowC_bl
            have h2 : i * (1 + R_out) ≤ N * (1 + R_out) := Nat.mul_le_mul_right _ hi'
            have h3 : 1 + N * (1 + R_out) = M_out := by dsimp only [R_out, M_out]; ring
            have h4 : (rowF ⟨i, hi⟩).bitLen ≤ R_out := hRowC_bl ⟨i, hi⟩
            rw [hc]; simp only [evalExpr, hO, hOR']; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, ⟨_, hA, hE, _⟩, _, _⟩, _, _⟩ he' _
        exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hE, by rw [he', envSet_self]⟩
      have s3 := detSpec_seq_const hForJ hPushOut (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s2 := detSpec_seq_const hG2 s3
        (fun _ _ _ ⟨h1, h2⟩ _ => ⟨⟨Nat.zero_le N, h1⟩, h2⟩) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact detSpec_seq_const hG1 s2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun env => env aReg = valOfDyadicMat A ∧ env eReg = valOfNat E)
      (fun env env' => env' = envSet env rA (valOfDyadicMat A)) (fun _ => M_in) :=
    detSpec_assign_const rA _ _ (fun _ => valOfDyadicMat A) M_in
      (fun env h => by simp [evalExpr, h.1]) (fun env h => by simp [evalExpr, h.1]; exact hLenA)
  have hI2 : DetSpec (.assign rE (.var eReg))
      (fun env => env rA = valOfDyadicMat A ∧ env eReg = valOfNat E)
      (fun env env' => env' = envSet env rE (valOfNat E)) (fun _ => E + 2) :=
    detSpec_assign_const rE _ _ (fun _ => valOfNat E) (E + 2)
      (fun env h => by simp [evalExpr, h.2])
      (fun env h => by simp [evalExpr, h.2, bitLen_valOfNat]; omega)
  have hI3 : DetSpec (.assign rN (.len (.var rA)))
      (fun env => env rA = valOfDyadicMat A ∧ env rE = valOfNat E)
      (fun env env' => env' = envSet env rN (valOfNat N)) (fun _ => 2 * M_in) :=
    detSpec_assign_const rN _ _ (fun _ => valOfNat N) (2 * M_in)
      (fun env h => (evalExpr_len_valOfDyadicMat A env (.var rA) h.1).1)
      (fun env h => by
        rw [(evalExpr_len_valOfDyadicMat A env (.var rA) h.1).2]; simp only [evalExpr, h.1]; omega)
  have hI4 : DetSpec (.assign rOut .emptyArr)
      (fun env => env rA = valOfDyadicMat A ∧ env rE = valOfNat E ∧ env rN = valOfNat N)
      (fun _ env' => OuterInv 0 env' ∧ env' rN = valOfNat N) (fun _ => 1) := by
    refine detSpec_weaken (detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro env env' ⟨hA, hE, hN⟩ he' _
    exact ⟨⟨Nat.zero_le N, by rw [he', envSet_ne _ (by omega)]; exact hA,
      by rw [he', envSet_ne _ (by omega)]; exact hE, by rw [he', envSet_self]; rfl⟩,
      by rw [he', envSet_ne _ (by omega)]; exact hN⟩
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun env => OuterInv N env ∧ env rI = valOfNat N ∧ env rN = valOfNat N)
      (fun _ env' => env' dst = valOfDyadicMat C) (fun _ => M_out) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfDyadicMat C) M_out
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        simp only [evalExpr, hO]
        exact partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfDyadicC (C i)) id)
      (fun env ⟨⟨_, _, _, hO⟩, _, _⟩ => by
        have hEq : partialRow rowF N le_rfl = valOfDyadicMat C :=
          partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfDyadicC (C i)) id
        simp only [evalExpr, hO, hEq]; exact hLenC))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have s5 := detSpec_seq_const hForI hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s4 := detSpec_seq_const hI4 s5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const hI3 s4
    (fun env env₁ ⟨hA, hE⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA,
      by rw [he₁, envSet_ne _ (by omega)]; exact hE, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const hI2 s3
    (fun env env₁ ⟨hA, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA,
      by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 s2
    (fun env env₁ ⟨_, hE⟩ he₁ _ => ⟨by rw [he₁, envSet_self],
      by rw [he₁, envSet_ne _ he_ne]; exact hE⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costMatAlignToD
  set N1 := N + 1
  set D4 := D + 4
  set X1 := N1 * D4
  set X2 := N1 ^ 2 * D4
  set X3 := N1 ^ 3 * D4
  have hN1_ge : 1 ≤ N1 := by omega
  have hX12 : X1 ≤ X2 := Nat.mul_le_mul_right D4 (Nat.le_self_pow (by decide) N1)
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right D4 (Nat.pow_le_pow_right hN1_ge (by decide))
  have h4N_X1 : 4 * N1 ≤ X1 := by rw [mul_comm]; exact Nat.mul_le_mul_left N1 (by omega)
  have hD4_X1 : D4 ≤ X1 := Nat.le_mul_of_pos_left D4 (by omega)
  have hRin : R_in ≤ 3 * X1 := by dsimp only [R_in, X1, N1, D4, D]; nlinarith
  have hRout : R_out ≤ 3 * X1 := by dsimp only [R_out, X1, N1, D4, D]; nlinarith
  have hMin : M_in ≤ 3 * X2 := by
    have h1 : 1 + 2 * N + N * N ≤ N1 ^ 2 := by dsimp only [N1]; nlinarith
    have h2 : 1 + 2 * N ≤ (1 + 2 * N) * (3 * D4) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : N * N * (3 * b + 8) ≤ N * N * (3 * D4) := Nat.mul_le_mul_left _ (by dsimp only [D4, D]; omega)
    have h4 : (1 + 2 * N) * (3 * D4) + N * N * (3 * D4) = (1 + 2 * N + N * N) * (3 * D4) := by ring
    have h5 : (1 + 2 * N + N * N) * (3 * D4) ≤ N1 ^ 2 * (3 * D4) := Nat.mul_le_mul_right _ h1
    have h6 : N1 ^ 2 * (3 * D4) = 3 * X2 := by dsimp only [X2]; ring
    dsimp only [M_in]; omega
  have hMout : M_out ≤ 3 * X2 := by
    have h1 : 1 + 2 * N + N * N ≤ N1 ^ 2 := by dsimp only [N1]; nlinarith
    have h2 : 1 + 2 * N ≤ (1 + 2 * N) * (3 * D4) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : N * N * (3 * D + 8) ≤ N * N * (3 * D4) := Nat.mul_le_mul_left _ (by dsimp only [D4]; omega)
    have h4 : (1 + 2 * N) * (3 * D4) + N * N * (3 * D4) = (1 + 2 * N + N * N) * (3 * D4) := by ring
    have h5 : (1 + 2 * N + N * N) * (3 * D4) ≤ N1 ^ 2 * (3 * D4) := Nat.mul_le_mul_right _ h1
    have h6 : N1 ^ 2 * (3 * D4) = 3 * X2 := by dsimp only [X2]; ring
    dsimp only [M_out]; omega
  have hBin : B_in ≤ 110 * X1 := by
    have hEq : B_in = 1 + (2 * R_in + 2 * N + 6) + (1 + 80 * D4 + (2 * R_out + 6 * D + 16)) := by
      dsimp only [B_in, costAlignD, D4, D]
    omega
  have hForJ : B_forJ ≤ 140 * X2 := by
    dsimp only [B_forJ]
    have h1 : (5 * N.size + 17) + (1 + B_in + (2 * N.size + 10)) ≤ 125 * X1 := by omega
    have h2 : N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) ≤ 125 * X2 := by
      calc N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10)))
          ≤ N1 * (125 * X1) := Nat.mul_le_mul (by omega) h1
        _ = 125 * X2 := by dsimp only [X1, X2]; ring
    omega
  have hOut : B_outer ≤ 170 * X2 := by dsimp only [B_outer]; omega
  have hStep : (5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10)) ≤ 185 * X2 := by omega
  have hNStep : N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10))) ≤ 185 * X3 := by
    calc N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10)))
        ≤ N1 * (185 * X2) := Nat.mul_le_mul (by omega) hStep
      _ = 185 * X3 := by dsimp only [X2, X3]; ring
  rw [show 240 * (N + 1) ^ 3 * (b + E + 4) = 240 * X3 by dsimp only [X3, N1, D4, D]; ring]
  omega

/-- Align every entry of `A` to its common maximum exponent `matMaxExp A` (`matAlignD A`).
Uses 19 scratch registers `[base, base + 19)`. -/
def progMatAlignD (aReg dst base : ℕ) : DetProg :=
  let rA := base
  let rE := base + 1
  .assign rA (.var aReg) ;;
  progMatMaxExpD rA rE (base + 2) ;;
  progMatAlignToD rA rE dst (base + 2)

lemma progMatAlignD_mods (aReg dst base : ℕ) :
    ∀ r ∈ (progMatAlignD aReg dst base).mods, r = dst ∨ InBlock r base 19 := by
  intro r hr
  simp only [progMatAlignD, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
  rcases hr with rfl | h1 | h2
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progMatMaxExpD_mods base (base + 1) (base + 2) r h1 with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
  · rcases progMatAlignToD_mods base (base + 1) dst (base + 2) r h2 with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost bound for `progMatAlignD`. -/
def costMatAlignD (N b : ℕ) : ℕ :=
  650 * (N + 1) ^ 3 * (b + 4)

theorem progMatAlignD_spec (aReg dst base N : ℕ) (A : DyadicMat N) :
    DetSpec (progMatAlignD aReg dst base)
      (fun env => env aReg = valOfDyadicMat A)
      (fun _ env' => env' dst = valOfDyadicMat (matAlignD A))
      (fun _ => costMatAlignD N A.maxBitLen) := by
  unfold progMatAlignD
  set rA := base
  set rE := base + 1
  set b := A.maxBitLen
  set M_sz := 1 + 2 * N + N * N * (3 * b + 8)
  have hLenA : (valOfDyadicMat A).bitLen ≤ M_sz := bitLen_valOfDyadicMat_bound A le_rfl
  have h1 : DetSpec (.assign rA (.var aReg))
      (fun e => e aReg = valOfDyadicMat A) (fun e e' => e' = envSet e rA (valOfDyadicMat A))
      (fun _ => M_sz) :=
    detSpec_assign_const rA _ _ (fun _ => valOfDyadicMat A) M_sz
      (fun e h => by simp [evalExpr, h]) (fun e h => by simp [evalExpr, h]; exact hLenA)
  have h2 : DetSpec (progMatMaxExpD rA rE (base + 2))
      (fun e => e rA = valOfDyadicMat A)
      (fun _ e' => e' rA = valOfDyadicMat A ∧ e' rE = valOfNat (matMaxExp A))
      (fun _ => costMatMaxExpD N b) := by
    refine detSpec_weaken (progMatMaxExpD_spec rA rE (base + 2) N A)
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' hA hp hfr
    have hno : rA ∉ (progMatMaxExpD rA rE (base + 2)).mods := by
      intro hm; rcases progMatMaxExpD_mods rA rE (base + 2) rA hm with h | ⟨h1, _⟩ <;> omega
    exact ⟨by rw [hfr rA hno]; exact hA, hp⟩
  have h3 : DetSpec (progMatAlignToD rA rE dst (base + 2))
      (fun e => e rA = valOfDyadicMat A ∧ e rE = valOfNat (matMaxExp A))
      (fun _ e' => e' dst = valOfDyadicMat (matAlignD A))
      (fun _ => costMatAlignToD N b (matMaxExp A)) :=
    progMatAlignToD_spec rA rE dst (base + 2) N A (matMaxExp A) (Or.inl (by omega))
  have s2 := detSpec_seq_const h2 h3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const h1 s2
    (fun _ _ _ he₁ _ => by rw [he₁, envSet_self]) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costMatAlignD costMatMaxExpD costMatAlignToD
  have hE : matMaxExp A ≤ b := matMaxExp_le_maxBitLen A
  set N1 := N + 1
  set B4 := b + 4
  set X2 := N1 ^ 2 * B4
  set X3 := N1 ^ 3 * B4
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right B4 (Nat.pow_le_pow_right (by omega) (by decide))
  have hM_le : M_sz ≤ 3 * X2 := by dsimp only [M_sz, X2, N1, B4]; nlinarith
  have hAl : 240 * N1 ^ 3 * (b + matMaxExp A + 4) ≤ 480 * X3 := by
    have : b + matMaxExp A + 4 ≤ 2 * B4 := by dsimp only [B4]; omega
    calc 240 * N1 ^ 3 * (b + matMaxExp A + 4)
        ≤ 240 * N1 ^ 3 * (2 * B4) := Nat.mul_le_mul_left _ this
      _ = 480 * X3 := by dsimp only [X3]; ring
  have hMax : 80 * N1 ^ 3 * B4 = 80 * X3 := by dsimp only [X3]; ring
  have hX3_ge : 4 ≤ X3 := by
    have : 1 ≤ N1 ^ 3 := Nat.one_le_pow 3 N1 (by omega)
    dsimp only [X3, B4]; nlinarith
  rw [show 650 * (N + 1) ^ 3 * (b + 4) = 650 * X3 by dsimp only [X3, N1, B4]; ring]
  omega

/-! ### `progMatMulD` and `progMatFnormSqD` -/

/-- Exact square dyadic matrix multiplication `matMulD A B` via common-exponent alignment and
transpose of `B`. Uses 37 scratch registers `[base, base + 37)`. -/
def progMatMulD (aReg bReg dst base : ℕ) : DetProg :=
  let rA := base
  let rB := base + 1
  let rA' := base + 2
  let rB' := base + 3
  let rBT := base + 4
  let rN := base + 5
  let rEOut := base + 6
  let rI := base + 7
  let rJ := base + 8
  let rK := base + 9
  let rRowA := base + 10
  let rRowB := base + 11
  let rX := base + 12
  let rY := base + 13
  let rAccR := base + 14
  let rAccI := base + 15
  let rOutRow := base + 16
  let rOut := base + 17
  .assign rA (.var aReg) ;;
  .assign rB (.var bReg) ;;
  progMatAlignD rA rA' (base + 18) ;;
  progMatAlignD rB rB' (base + 18) ;;
  progMatTransposeD rB' rBT (base + 18) ;;
  .assign rN (.len (.var rA')) ;;
  .assign rOut .emptyArr ;;
  .ite (.var rN)
    (.assign rEOut (.add (.get (.get (.get (.var rA') (.const 0)) (.const 0)) (.const 2))
                         (.get (.get (.get (.var rBT) (.const 0)) (.const 0)) (.const 2))) ;;
     progFor rI rN (
       .assign rRowA (.get (.var rA') (.var rI)) ;;
       .assign rOutRow .emptyArr ;;
       progFor rJ rN (
         .assign rRowB (.get (.var rBT) (.var rJ)) ;;
         .assign rAccR (.const 0) ;;
         .assign rAccI (.const 0) ;;
         progFor rK rN (
           .assign rX (.get (.var rRowA) (.var rK)) ;;
           .assign rY (.get (.var rRowB) (.var rK)) ;;
           .assign rAccR (.add (.var rAccR)
             (.sub (.mul (.get (.var rX) (.const 0)) (.get (.var rY) (.const 0)))
                   (.mul (.get (.var rX) (.const 1)) (.get (.var rY) (.const 1))))) ;;
           .assign rAccI (.add (.var rAccI)
             (.add (.mul (.get (.var rX) (.const 0)) (.get (.var rY) (.const 1)))
                   (.mul (.get (.var rX) (.const 1)) (.get (.var rY) (.const 0)))))
         ) ;;
         .assign rOutRow (.push (.var rOutRow) (eTriple (.var rAccR) (.var rAccI) (.var rEOut)))
       ) ;;
       .assign rOut (.push (.var rOut) (.var rOutRow))
     ))
    .skip ;;
  .assign dst (.var rOut)

lemma progMatMulD_mods (aReg bReg dst base : ℕ) :
    ∀ r ∈ (progMatMulD aReg bReg dst base).mods, r = dst ∨ InBlock r base 37 := by
  intro r hr
  simp only [progMatMulD, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, or_false] at hr
  rcases hr with rfl | rfl | h1 | h2 | h3 | rfl | rfl |
      (rfl | (rfl | rfl | rfl | (rfl | rfl | rfl | rfl | (rfl | rfl | rfl | rfl | rfl) | rfl) | rfl)) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progMatAlignD_mods base (base + 2) (base + 18) r h1 with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
  · rcases progMatAlignD_mods (base + 1) (base + 3) (base + 18) r h2 with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
  · rcases progMatTransposeD_mods (base + 3) (base + 4) (base + 18) r h3 with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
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
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl rfl

/-- Polynomial bit-cost bound for `progMatMulD`. -/
def costMatMulD (N b : ℕ) : ℕ :=
  2400 * (N + 1) ^ 4 * (b + N.size + 6) + 200 * (N + 1) ^ 3 * (b + N.size + 6) ^ 2

private lemma progMatMulD_ite_cost_le (N b : ℕ) :
    let D := b + N.size + 6
    let R_al := 1 + N * (6 * b + 8)
    let M_al := 1 + 2 * N + N * N * (6 * b + 8)
    let R_out := 1 + N * (3 * (4 * b + N.size + 2) + 8)
    let M_out := 1 + 2 * N + N * N * (3 * (4 * b + N.size + 2) + 8)
    let B_k := 1 + (2 * R_al + 2 * N + 6) + (1 + (2 * R_al + 2 * N + 6) +
      (1 + 20 * D ^ 2 + 20 * D ^ 2))
    let B_forK := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_k + (2 * N.size + 10))) + (5 * N.size + 17))
    let B_j := 1 + (2 * M_al + 2 * N + 6) + (1 + 2 + (1 + 2 +
      (1 + B_forK + (2 * R_out + 50 * D))))
    let B_forJ := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_j + (2 * N.size + 10))) + (5 * N.size + 17))
    let B_i := 1 + (2 * M_al + 2 * N + 6) + (1 + 1 + (1 + B_forJ + (2 * M_out + 2 * R_out)))
    let B_eOut := 4 * M_al + 4 * R_al + 32 * b + 120
    let B_forI := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_i + (2 * N.size + 10))) + (5 * N.size + 17))
    (N + 2) + max (1 + B_eOut + B_forI) 1 ≤
      420 * (N + 1) ^ 4 * D + 50 * (N + 1) ^ 3 * D ^ 2 := by
  intro D R_al M_al R_out M_out B_k B_forK B_j B_forJ B_i B_eOut B_forI
  have hNs : N.size ≤ N := nat_size_le_self N
  set N1 := N + 1
  set X1 := N1 * D
  set X2 := N1 ^ 2 * D
  set X3 := N1 ^ 3 * D
  set X4 := N1 ^ 4 * D
  set Y0 := D ^ 2
  set Y1 := N1 * D ^ 2
  set Y2 := N1 ^ 2 * D ^ 2
  set Y3 := N1 ^ 3 * D ^ 2
  have hD6 : 6 ≤ D := by omega
  have hN1_ge : 1 ≤ N1 := by omega
  have hX12 : X1 ≤ X2 := Nat.mul_le_mul_right D (Nat.le_self_pow (by decide) N1)
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right D (Nat.pow_le_pow_right hN1_ge (by decide))
  have hX34 : X3 ≤ X4 := Nat.mul_le_mul_right D (Nat.pow_le_pow_right hN1_ge (by decide))
  have h6N_X1 : 6 * N1 ≤ X1 := by rw [mul_comm]; exact Nat.mul_le_mul_left N1 hD6
  have hD_X1 : D ≤ X1 := Nat.le_mul_of_pos_left D (by omega)
  have hRal : R_al ≤ 6 * X1 := by
    have h1 : N * (6 * b + 8) ≤ N * (6 * D) := Nat.mul_le_mul_left N (by dsimp only [D]; omega)
    have h2 : 1 ≤ 6 * D := by dsimp only [D]; omega
    have h3 : 6 * D + N * (6 * D) = 6 * X1 := by dsimp only [X1, N1]; ring
    dsimp only [R_al]; omega
  have hRout : R_out ≤ 12 * X1 := by
    have h1 : N * (3 * (4 * b + N.size + 2) + 8) ≤ N * (12 * D) :=
      Nat.mul_le_mul_left N (by dsimp only [D]; omega)
    have h2 : 1 ≤ 12 * D := by dsimp only [D]; omega
    have h3 : 12 * D + N * (12 * D) = 12 * X1 := by dsimp only [X1, N1]; ring
    dsimp only [R_out]; omega
  have hN1_sq : 1 + 2 * N + N * N = N1 ^ 2 := by dsimp only [N1]; ring
  have hMal : M_al ≤ 6 * X2 := by
    have h2 : 1 + 2 * N ≤ (1 + 2 * N) * (6 * D) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : N * N * (6 * b + 8) ≤ N * N * (6 * D) := Nat.mul_le_mul_left _ (by dsimp only [D]; omega)
    have h4 : (1 + 2 * N) * (6 * D) + N * N * (6 * D) = (1 + 2 * N + N * N) * (6 * D) := by ring
    have h5 : (1 + 2 * N + N * N) * (6 * D) = 6 * X2 := by rw [hN1_sq]; dsimp only [X2]; ring
    dsimp only [M_al]; omega
  have hMout : M_out ≤ 12 * X2 := by
    have h2 : 1 + 2 * N ≤ (1 + 2 * N) * (12 * D) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : N * N * (3 * (4 * b + N.size + 2) + 8) ≤ N * N * (12 * D) :=
      Nat.mul_le_mul_left _ (by dsimp only [D]; omega)
    have h4 : (1 + 2 * N) * (12 * D) + N * N * (12 * D) = (1 + 2 * N + N * N) * (12 * D) := by ring
    have h5 : (1 + 2 * N + N * N) * (12 * D) = 12 * X2 := by rw [hN1_sq]; dsimp only [X2]; ring
    dsimp only [M_out]; omega
  have hBk : B_k ≤ 30 * X1 + 40 * Y0 := by
    have hEq : B_k = 1 + (2 * R_al + 2 * N + 6) + (1 + (2 * R_al + 2 * N + 6) +
      (1 + 20 * Y0 + 20 * Y0)) := rfl
    omega
  have hForK : B_forK ≤ 45 * X2 + 40 * Y1 := by
    dsimp only [B_forK]
    have h1 : (5 * N.size + 17) + (1 + B_k + (2 * N.size + 10)) ≤ 38 * X1 + 40 * Y0 := by omega
    have h2 : N * ((5 * N.size + 17) + (1 + B_k + (2 * N.size + 10))) ≤ 38 * X2 + 40 * Y1 := by
      calc N * ((5 * N.size + 17) + (1 + B_k + (2 * N.size + 10)))
          ≤ N1 * (38 * X1 + 40 * Y0) := Nat.mul_le_mul (by omega) h1
        _ = 38 * X2 + 40 * Y1 := by dsimp only [X1, X2, Y0, Y1]; ring
    omega
  have hBj : B_j ≤ 140 * X2 + 40 * Y1 := by dsimp only [B_j]; omega
  have hForJ : B_forJ ≤ 160 * X3 + 40 * Y2 := by
    dsimp only [B_forJ]
    have h1 : (5 * N.size + 17) + (1 + B_j + (2 * N.size + 10)) ≤ 150 * X2 + 40 * Y1 := by omega
    have h2 : N * ((5 * N.size + 17) + (1 + B_j + (2 * N.size + 10))) ≤ 150 * X3 + 40 * Y2 := by
      calc N * ((5 * N.size + 17) + (1 + B_j + (2 * N.size + 10)))
          ≤ N1 * (150 * X2 + 40 * Y1) := Nat.mul_le_mul (by omega) h1
        _ = 150 * X3 + 40 * Y2 := by dsimp only [X2, X3, Y1, Y2]; ring
    omega
  have hBi : B_i ≤ 230 * X3 + 40 * Y2 := by dsimp only [B_i]; omega
  have hForI_bd : B_forI ≤ 260 * X4 + 40 * Y3 := by
    dsimp only [B_forI]
    have h1 : (5 * N.size + 17) + (1 + B_i + (2 * N.size + 10)) ≤ 245 * X3 + 40 * Y2 := by omega
    have h2 : N * ((5 * N.size + 17) + (1 + B_i + (2 * N.size + 10))) ≤ 245 * X4 + 40 * Y3 := by
      calc N * ((5 * N.size + 17) + (1 + B_i + (2 * N.size + 10)))
          ≤ N1 * (245 * X3 + 40 * Y2) := Nat.mul_le_mul (by omega) h1
        _ = 245 * X4 + 40 * Y3 := by dsimp only [X3, X4, Y2, Y3]; ring
    omega
  have hBeOut : B_eOut ≤ 120 * X2 := by dsimp only [B_eOut]; omega
  have hmax : max (1 + B_eOut + B_forI) 1 = 1 + B_eOut + B_forI := max_eq_left (by omega)
  rw [hmax, show 420 * (N + 1) ^ 4 * D + 50 * (N + 1) ^ 3 * D ^ 2 =
      420 * X4 + 50 * Y3 by dsimp only [X4, Y3, N1]; ring]
  omega

private lemma progMatMulD_ite_spec (base N : ℕ) (A B : DyadicMat N) :
    let rA' := base + 2
    let rBT := base + 4
    let rN := base + 5
    let rEOut := base + 6
    let rI := base + 7
    let rJ := base + 8
    let rK := base + 9
    let rRowA := base + 10
    let rRowB := base + 11
    let rX := base + 12
    let rY := base + 13
    let rAccR := base + 14
    let rAccI := base + 15
    let rOutRow := base + 16
    let rOut := base + 17
    let b := max A.maxBitLen B.maxBitLen
    let D := b + N.size + 6
    DetSpec
      (.ite (.var rN)
        (.assign rEOut (.add (.get (.get (.get (.var rA') (.const 0)) (.const 0)) (.const 2))
                             (.get (.get (.get (.var rBT) (.const 0)) (.const 0)) (.const 2))) ;;
         progFor rI rN (
           .assign rRowA (.get (.var rA') (.var rI)) ;;
           .assign rOutRow .emptyArr ;;
           progFor rJ rN (
             .assign rRowB (.get (.var rBT) (.var rJ)) ;;
             .assign rAccR (.const 0) ;;
             .assign rAccI (.const 0) ;;
             progFor rK rN (
               .assign rX (.get (.var rRowA) (.var rK)) ;;
               .assign rY (.get (.var rRowB) (.var rK)) ;;
               .assign rAccR (.add (.var rAccR)
                 (.sub (.mul (.get (.var rX) (.const 0)) (.get (.var rY) (.const 0)))
                       (.mul (.get (.var rX) (.const 1)) (.get (.var rY) (.const 1))))) ;;
               .assign rAccI (.add (.var rAccI)
                 (.add (.mul (.get (.var rX) (.const 0)) (.get (.var rY) (.const 1)))
                       (.mul (.get (.var rX) (.const 1)) (.get (.var rY) (.const 0)))))
             ) ;;
             .assign rOutRow (.push (.var rOutRow) (eTriple (.var rAccR) (.var rAccI) (.var rEOut)))
           ) ;;
           .assign rOut (.push (.var rOut) (.var rOutRow))
         ))
        .skip)
      (fun e => e rA' = valOfDyadicMat (matAlignD A) ∧
        e rBT = valOfDyadicMat (matTransposeD (matAlignD B)) ∧
        e rN = valOfNat N ∧ e rOut = .arr [])
      (fun _ e' => e' rOut = valOfDyadicMat (matMulD A B))
      (fun _ => 420 * (N + 1) ^ 4 * D + 50 * (N + 1) ^ 3 * D ^ 2) := by
  intro rA' rBT rN rEOut rI rJ rK rRowA rRowB rX rY rAccR rAccI rOutRow rOut b D
  set A' := matAlignD A
  set B' := matAlignD B
  set BT := matTransposeD B'
  set C := matMulD A B
  set EOut := matMaxExp A + matMaxExp B
  have hAb : A.maxBitLen ≤ b := le_max_left _ _
  have hBb : B.maxBitLen ≤ b := le_max_right _ _
  have hA'b : A'.maxBitLen ≤ 2 * b := le_trans (matAlignD_maxBitLen_le A) (by omega)
  have hB'b : B'.maxBitLen ≤ 2 * b := le_trans (matAlignD_maxBitLen_le B) (by omega)
  have hBTb : BT.maxBitLen ≤ 2 * b := le_trans (matTransposeD_maxBitLen_le B') hB'b
  have hEOut_le : EOut ≤ 2 * b := by
    have h1 := matMaxExp_le_maxBitLen A; have h2 := matMaxExp_le_maxBitLen B; omega
  have hEOut_s : EOut.size ≤ 2 * b := le_trans (nat_size_le_self _) hEOut_le
  have hCb : C.maxBitLen ≤ 4 * b + N.size + 2 := by
    have := matMulD_maxBitLen_le A B; dsimp only [C]; omega
  set R_al := 1 + N * (6 * b + 8)
  set M_al := 1 + 2 * N + N * N * (6 * b + 8)
  set R_out := 1 + N * (3 * (4 * b + N.size + 2) + 8)
  set M_out := 1 + 2 * N + N * N * (3 * (4 * b + N.size + 2) + 8)
  have hLenA' : (valOfDyadicMat A').bitLen ≤ M_al := by
    have := bitLen_valOfDyadicMat_bound A' hA'b
    simpa [show 3 * (2 * b) + 8 = 6 * b + 8 by omega] using this
  have hLenBT : (valOfDyadicMat BT).bitLen ≤ M_al := by
    have := bitLen_valOfDyadicMat_bound BT hBTb
    simpa [show 3 * (2 * b) + 8 = 6 * b + 8 by omega] using this
  have hRowA'_bl : ∀ i : Fin N, (valOfFinVec valOfDyadicC (A' i)).bitLen ≤ R_al := fun i => by
    have := bitLen_valOfDyadicRow_le (A' i) (fun j => le_trans (A'.coordBitLen_le_maxBitLen i j) hA'b)
    simpa [show 3 * (2 * b) + 8 = 6 * b + 8 by omega] using this
  have hRowBT_bl : ∀ j : Fin N, (valOfFinVec valOfDyadicC (BT j)).bitLen ≤ R_al := fun j => by
    have := bitLen_valOfDyadicRow_le (BT j) (fun k => le_trans (BT.coordBitLen_le_maxBitLen j k) hBTb)
    simpa [show 3 * (2 * b) + 8 = 6 * b + 8 by omega] using this
  have hRowC_bl : ∀ i : Fin N, (valOfFinVec valOfDyadicC (C i)).bitLen ≤ R_out :=
    fun i => bitLen_valOfDyadicRow_le (C i) (fun j => le_trans (C.coordBitLen_le_maxBitLen i j) hCb)
  have hNs : N.size ≤ N := nat_size_le_self N
  set B_k : ℕ := 1 + (2 * R_al + 2 * N + 6) + (1 + (2 * R_al + 2 * N + 6) +
    (1 + 20 * D ^ 2 + 20 * D ^ 2))
  set B_forK : ℕ := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_k + (2 * N.size + 10))) + (5 * N.size + 17))
  set B_j : ℕ := 1 + (2 * M_al + 2 * N + 6) + (1 + 2 + (1 + 2 +
    (1 + B_forK + (2 * R_out + 50 * D))))
  set B_forJ : ℕ := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_j + (2 * N.size + 10))) + (5 * N.size + 17))
  set B_i : ℕ := 1 + (2 * M_al + 2 * N + 6) + (1 + 1 + (1 + B_forJ + (2 * M_out + 2 * R_out)))
  set B_eOut : ℕ := 4 * M_al + 4 * R_al + 32 * b + 120
  set B_forI : ℕ := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_i + (2 * N.size + 10))) + (5 * N.size + 17))
  set PreIte : (ℕ → Val) → Prop := fun e =>
    e rA' = valOfDyadicMat A' ∧ e rBT = valOfDyadicMat BT ∧
    e rN = valOfNat N ∧ e rOut = .arr []
  have hIte : DetSpec
      (.ite (.var rN)
        (.assign rEOut (.add (.get (.get (.get (.var rA') (.const 0)) (.const 0)) (.const 2))
                             (.get (.get (.get (.var rBT) (.const 0)) (.const 0)) (.const 2))) ;;
         progFor rI rN (
           .assign rRowA (.get (.var rA') (.var rI)) ;;
           .assign rOutRow .emptyArr ;;
           progFor rJ rN (
             .assign rRowB (.get (.var rBT) (.var rJ)) ;;
             .assign rAccR (.const 0) ;;
             .assign rAccI (.const 0) ;;
             progFor rK rN (
               .assign rX (.get (.var rRowA) (.var rK)) ;;
               .assign rY (.get (.var rRowB) (.var rK)) ;;
               .assign rAccR (.add (.var rAccR)
                 (.sub (.mul (.get (.var rX) (.const 0)) (.get (.var rY) (.const 0)))
                       (.mul (.get (.var rX) (.const 1)) (.get (.var rY) (.const 1))))) ;;
               .assign rAccI (.add (.var rAccI)
                 (.add (.mul (.get (.var rX) (.const 0)) (.get (.var rY) (.const 1)))
                       (.mul (.get (.var rX) (.const 1)) (.get (.var rY) (.const 0)))))
             ) ;;
             .assign rOutRow (.push (.var rOutRow) (eTriple (.var rAccR) (.var rAccI) (.var rEOut)))
           ) ;;
           .assign rOut (.push (.var rOut) (.var rOutRow))
         ))
        .skip)
      PreIte (fun _ e' => e' rOut = valOfDyadicMat C)
      (fun _ => (N + 2) + max (1 + B_eOut + B_forI) 1) := by
    refine detSpec_ite_const (Bg := N + 2)
      (fun e ⟨_, _, hN, _⟩ => by simp only [evalExpr, hN, bitLen_valOfNat]; omega) ?_ ?_
    · intro env ⟨hP, hcond⟩
      have hNpos : 0 < N := by
        simp only [evalExpr, hP.2.2.1, valOfNat, Val.toBool_int] at hcond
        have : (N : ℤ) ≠ 0 := of_decide_eq_true hcond
        omega
      set z0 : Fin N := ⟨0, hNpos⟩
      have hEOut_step : DetSpec
          (.assign rEOut (.add (.get (.get (.get (.var rA') (.const 0)) (.const 0)) (.const 2))
                               (.get (.get (.get (.var rBT) (.const 0)) (.const 0)) (.const 2))))
          PreIte
          (fun _ e' => (∃ hi : 0 ≤ N, e' rA' = valOfDyadicMat A' ∧ e' rBT = valOfDyadicMat BT ∧
            e' rEOut = valOfNat EOut ∧
            e' rOut = partialRow (fun i : Fin N => valOfFinVec valOfDyadicC (C i)) 0 hi) ∧
            e' rN = valOfNat N)
          (fun _ => B_eOut) := by
        refine detSpec_weaken (detSpec_assign_const rEOut _ _ (fun _ => valOfNat EOut) B_eOut
          (fun e ⟨hA', hBT, _, _⟩ => by
            have h0 : (evalExpr e (.const 0)).1 = valOfNat 0 := rfl
            obtain ⟨ha1, _⟩ := evalExpr_get_valOfDyadicMat A' e (.var rA') (.const 0) hNpos hA' h0
            obtain ⟨ha2, _⟩ := evalExpr_get_valOfFinVec valOfDyadicC (A' z0) e _ (.const 0) hNpos ha1 h0
            obtain ⟨ha3, _⟩ := evalExpr_get_valOfDyadicC_2 e _ (A' z0 z0) ha2
            obtain ⟨hb1, _⟩ := evalExpr_get_valOfDyadicMat BT e (.var rBT) (.const 0) hNpos hBT h0
            obtain ⟨hb2, _⟩ := evalExpr_get_valOfFinVec valOfDyadicC (BT z0) e _ (.const 0) hNpos hb1 h0
            obtain ⟨hb3, _⟩ := evalExpr_get_valOfDyadicC_2 e _ (BT z0 z0) hb2
            have heA : (A' z0 z0).e = matMaxExp A := matAlignD_e A z0 z0
            have heB : (BT z0 z0).e = matMaxExp B := matAlignD_e B z0 z0
            rw [heA] at ha3; rw [heB] at hb3
            exact (evalExpr_add_nat e _ _ (matMaxExp A) (matMaxExp B) ha3 hb3).1)
          (fun e ⟨hA', hBT, _, _⟩ => by
            have h0 : (evalExpr e (.const 0)).1 = valOfNat 0 := rfl
            obtain ⟨ha1, ca1⟩ := evalExpr_get_valOfDyadicMat A' e (.var rA') (.const 0) hNpos hA' h0
            obtain ⟨ha2, ca2⟩ := evalExpr_get_valOfFinVec valOfDyadicC (A' z0) e _ (.const 0) hNpos ha1 h0
            obtain ⟨ha3, ca3⟩ := evalExpr_get_valOfDyadicC_2 e _ (A' z0 z0) ha2
            obtain ⟨hb1, cb1⟩ := evalExpr_get_valOfDyadicMat BT e (.var rBT) (.const 0) hNpos hBT h0
            obtain ⟨hb2, cb2⟩ := evalExpr_get_valOfFinVec valOfDyadicC (BT z0) e _ (.const 0) hNpos hb1 h0
            obtain ⟨hb3, cb3⟩ := evalExpr_get_valOfDyadicC_2 e _ (BT z0 z0) hb2
            rw [(evalExpr_add_nat e _ _ (A' z0 z0).e (BT z0 z0).e ha3 hb3).2, ca3, ca2, ca1, cb3, cb2, cb1]
            have hRA0 := hRowA'_bl z0; have hRB0 := hRowBT_bl z0
            have hLA0 := bitLen_valOfDyadicC_le (A' z0 z0)
            have hLB0 := bitLen_valOfDyadicC_le (BT z0 z0)
            have hca := le_trans (A'.coordBitLen_le_maxBitLen z0 z0) hA'b
            have hcb := le_trans (BT.coordBitLen_le_maxBitLen z0 z0) hBTb
            have hea := le_trans (dyadicC_e_size_le (A' z0 z0)) hca
            have heb := le_trans (dyadicC_e_size_le (BT z0 z0)) hcb
            simp only [evalExpr, hA', hBT, bitLen_valOfNat, Int.natAbs_zero, Nat.size_zero]
            dsimp only [B_eOut]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hA', hBT, hN, hO⟩ he' _
        exact ⟨⟨Nat.zero_le N, by rw [he', envSet_ne _ (by omega)]; exact hA',
          by rw [he', envSet_ne _ (by omega)]; exact hBT, by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN⟩
      set rowF : Fin N → Val := fun i => valOfFinVec valOfDyadicC (C i)
      set OuterInv : ℕ → (ℕ → Val) → Prop := fun i e =>
        ∃ hi : i ≤ N, e rA' = valOfDyadicMat A' ∧ e rBT = valOfDyadicMat BT ∧
          e rEOut = valOfNat EOut ∧ e rOut = partialRow rowF i hi
      set bodyK : DetProg :=
        .assign rX (.get (.var rRowA) (.var rK)) ;;
        .assign rY (.get (.var rRowB) (.var rK)) ;;
        .assign rAccR (.add (.var rAccR)
          (.sub (.mul (.get (.var rX) (.const 0)) (.get (.var rY) (.const 0)))
                (.mul (.get (.var rX) (.const 1)) (.get (.var rY) (.const 1))))) ;;
        .assign rAccI (.add (.var rAccI)
          (.add (.mul (.get (.var rX) (.const 0)) (.get (.var rY) (.const 1)))
                (.mul (.get (.var rX) (.const 1)) (.get (.var rY) (.const 0)))))
      set bodyJ : DetProg :=
        .assign rRowB (.get (.var rBT) (.var rJ)) ;;
        .assign rAccR (.const 0) ;;
        .assign rAccI (.const 0) ;;
        progFor rK rN bodyK ;;
        .assign rOutRow (.push (.var rOutRow) (eTriple (.var rAccR) (.var rAccI) (.var rEOut)))
      set bodyI : DetProg :=
        .assign rRowA (.get (.var rA') (.var rI)) ;;
        .assign rOutRow .emptyArr ;;
        progFor rJ rN bodyJ ;;
        .assign rOut (.push (.var rOut) (.var rOutRow))
      have hForI := detSpec_for rI rN N bodyI OuterInv B_i (by omega)
        (by simp [bodyI, bodyJ, bodyK, progFor_mods, Stmt.mods]; omega)
        (by simp [bodyI, bodyJ, bodyK, progFor_mods, Stmt.mods]; omega)
        (fun i e v ⟨hi, h1, h2, h3, h4⟩ => ⟨hi,
          by rw [envSet_ne _ (by omega)]; exact h1,
          by rw [envSet_ne _ (by omega)]; exact h2,
          by rw [envSet_ne _ (by omega)]; exact h3,
          by rw [envSet_ne _ (by omega)]; exact h4⟩)
        (fun i hi => by
          set iF : Fin N := ⟨i, hi⟩
          set colF : Fin N → Val := fun j => valOfDyadicC (C iF j)
          have his : i.size ≤ N := le_trans (nat_size_le_self i) (le_of_lt hi)
          have hG1 : DetSpec (.assign rRowA (.get (.var rA') (.var rI)))
              (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N)
              (fun _ e' => OuterInv i e' ∧ e' rN = valOfNat N ∧
                e' rRowA = valOfFinVec valOfDyadicC (A' iF))
              (fun _ => 2 * M_al + 2 * N + 6) := by
            refine detSpec_weaken (detSpec_assign_const rRowA _ _
              (fun _ => valOfFinVec valOfDyadicC (A' iF)) (2 * M_al + 2 * N + 6)
              (fun e ⟨⟨_, hA', _, _, _⟩, hI, _⟩ =>
                (evalExpr_get_valOfDyadicMat A' e (.var rA') (.var rI) hi hA' hI).1)
              (fun e ⟨⟨_, hA', _, _, _⟩, hI, _⟩ => by
                rw [(evalExpr_get_valOfDyadicMat A' e (.var rA') (.var rI) hi hA' hI).2]
                simp only [evalExpr, hA', hI, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨hi', hA', hBT, hEO, hO⟩, _, hN⟩ he' _
            exact ⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA',
              by rw [he', envSet_ne _ (by omega)]; exact hBT,
              by rw [he', envSet_ne _ (by omega)]; exact hEO,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hN, by rw [he', envSet_self]⟩
          have hG2 : DetSpec (.assign rOutRow .emptyArr)
              (fun e => OuterInv i e ∧ e rN = valOfNat N ∧
                e rRowA = valOfFinVec valOfDyadicC (A' iF))
              (fun _ e' => (OuterInv i e' ∧ e' rRowA = valOfFinVec valOfDyadicC (A' iF) ∧
                e' rOutRow = partialRow colF 0 (Nat.zero_le N)) ∧ e' rN = valOfNat N)
              (fun _ => 1) := by
            refine detSpec_weaken (detSpec_assign_const rOutRow .emptyArr _ (fun _ => .arr []) 1
              (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨hi', hA', hBT, hEO, hO⟩, hN, hRA⟩ he' _
            exact ⟨⟨⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA',
              by rw [he', envSet_ne _ (by omega)]; exact hBT,
              by rw [he', envSet_ne _ (by omega)]; exact hEO,
              by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hRA,
              by rw [he', envSet_self]; rfl⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hN⟩
          set MidInv : ℕ → (ℕ → Val) → Prop := fun j e =>
            ∃ hj : j ≤ N, OuterInv i e ∧ e rRowA = valOfFinVec valOfDyadicC (A' iF) ∧
              e rOutRow = partialRow colF j hj
          have hForJ := detSpec_for rJ rN N bodyJ MidInv B_j (by omega)
            (by simp [bodyJ, bodyK, progFor_mods, Stmt.mods]; omega)
            (by simp [bodyJ, bodyK, progFor_mods, Stmt.mods]; omega)
            (fun j e v ⟨hj, ⟨hi', hA', hBT, hEO, hO⟩, hRA, hOR⟩ =>
              ⟨hj, ⟨hi', by rw [envSet_ne _ (by omega)]; exact hA',
                by rw [envSet_ne _ (by omega)]; exact hBT,
                by rw [envSet_ne _ (by omega)]; exact hEO,
                by rw [envSet_ne _ (by omega)]; exact hO⟩,
                by rw [envSet_ne _ (by omega)]; exact hRA,
                by rw [envSet_ne _ (by omega)]; exact hOR⟩)
            (fun j hj => by
              set jF : Fin N := ⟨j, hj⟩
              have hjs : j.size ≤ N := le_trans (nat_size_le_self j) (le_of_lt hj)
              have hOR_bl : (partialRow colF j (le_of_lt hj)).bitLen ≤ R_out := by
                have h1 := bitLen_partialRow_le colF j (le_of_lt hj) (B := 3 * (4 * b + N.size + 2) + 7)
                  (fun k => by
                    have ha := bitLen_valOfDyadicC_le (C iF k)
                    have hb := le_trans (C.coordBitLen_le_maxBitLen iF k) hCb; dsimp only [colF]; omega)
                have h2 : j * (1 + (3 * (4 * b + N.size + 2) + 7)) ≤ N * (3 * (4 * b + N.size + 2) + 8) := by
                  rw [show 1 + (3 * (4 * b + N.size + 2) + 7) = 3 * (4 * b + N.size + 2) + 8 by omega]
                  exact Nat.mul_le_mul_right _ (le_of_lt hj)
                omega
              have hJ1 : DetSpec (.assign rRowB (.get (.var rBT) (.var rJ)))
                  (fun e => MidInv j e ∧ e rJ = valOfNat j ∧ e rN = valOfNat N)
                  (fun _ e' => MidInv j e' ∧ e' rN = valOfNat N ∧
                    e' rRowB = valOfFinVec valOfDyadicC (BT jF))
                  (fun _ => 2 * M_al + 2 * N + 6) := by
                refine detSpec_weaken (detSpec_assign_const rRowB _ _
                  (fun _ => valOfFinVec valOfDyadicC (BT jF)) (2 * M_al + 2 * N + 6)
                  (fun e ⟨⟨_, ⟨_, _, hBT, _, _⟩, _, _⟩, hJ, _⟩ =>
                    (evalExpr_get_valOfDyadicMat BT e (.var rBT) (.var rJ) hj hBT hJ).1)
                  (fun e ⟨⟨_, ⟨_, _, hBT, _, _⟩, _, _⟩, hJ, _⟩ => by
                    rw [(evalExpr_get_valOfDyadicMat BT e (.var rBT) (.var rJ) hj hBT hJ).2]
                    simp only [evalExpr, hBT, hJ, bitLen_valOfNat]; omega))
                  (fun _ h => h) ?_ (fun _ _ => le_rfl)
                intro e e' ⟨⟨hj', ⟨hi', hA', hBT, hEO, hO⟩, hRA, hOR⟩, _, hN⟩ he' _
                exact ⟨⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA',
                  by rw [he', envSet_ne _ (by omega)]; exact hBT,
                  by rw [he', envSet_ne _ (by omega)]; exact hEO,
                  by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
                  by rw [he', envSet_ne _ (by omega)]; exact hRA,
                  by rw [he', envSet_ne _ (by omega)]; exact hOR⟩,
                  by rw [he', envSet_ne _ (by omega)]; exact hN, by rw [he', envSet_self]⟩
              set partRe : ∀ k, k ≤ N → ℤ := fun k hk =>
                ∑ t : Fin k, ((A' iF ⟨t.val, lt_of_lt_of_le t.isLt hk⟩).re *
                    (B' ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ jF).re -
                  (A' iF ⟨t.val, lt_of_lt_of_le t.isLt hk⟩).im *
                    (B' ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ jF).im)
              set partIm : ∀ k, k ≤ N → ℤ := fun k hk =>
                ∑ t : Fin k, ((A' iF ⟨t.val, lt_of_lt_of_le t.isLt hk⟩).re *
                    (B' ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ jF).im +
                  (A' iF ⟨t.val, lt_of_lt_of_le t.isLt hk⟩).im *
                    (B' ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ jF).re)
              set KInv : ℕ → (ℕ → Val) → Prop := fun k e =>
                ∃ hk : k ≤ N, MidInv j e ∧ e rRowB = valOfFinVec valOfDyadicC (BT jF) ∧
                  e rAccR = valOfInt (partRe k hk) ∧ e rAccI = valOfInt (partIm k hk)
              have hJ2 : DetSpec (.assign rAccR (.const 0))
                  (fun e => MidInv j e ∧ e rN = valOfNat N ∧
                    e rRowB = valOfFinVec valOfDyadicC (BT jF))
                  (fun _ e' => MidInv j e' ∧ e' rN = valOfNat N ∧
                    e' rRowB = valOfFinVec valOfDyadicC (BT jF) ∧ e' rAccR = valOfInt 0)
                  (fun _ => 2) := by
                refine detSpec_weaken (detSpec_assign_const rAccR (.const 0) _ (fun _ => valOfInt 0) 2
                  (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
                  (fun _ h => h) ?_ (fun _ _ => le_rfl)
                intro e e' ⟨⟨hj', ⟨hi', hA', hBT, hEO, hO⟩, hRA, hOR⟩, hN, hRB⟩ he' _
                exact ⟨⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA',
                  by rw [he', envSet_ne _ (by omega)]; exact hBT,
                  by rw [he', envSet_ne _ (by omega)]; exact hEO,
                  by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
                  by rw [he', envSet_ne _ (by omega)]; exact hRA,
                  by rw [he', envSet_ne _ (by omega)]; exact hOR⟩,
                  by rw [he', envSet_ne _ (by omega)]; exact hN,
                  by rw [he', envSet_ne _ (by omega)]; exact hRB, by rw [he', envSet_self]⟩
              have hJ3 : DetSpec (.assign rAccI (.const 0))
                  (fun e => MidInv j e ∧ e rN = valOfNat N ∧
                    e rRowB = valOfFinVec valOfDyadicC (BT jF) ∧ e rAccR = valOfInt 0)
                  (fun _ e' => KInv 0 e' ∧ e' rN = valOfNat N) (fun _ => 2) := by
                refine detSpec_weaken (detSpec_assign_const rAccI (.const 0) _ (fun _ => valOfInt 0) 2
                  (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
                  (fun _ h => h) ?_ (fun _ _ => le_rfl)
                intro e e' ⟨⟨hj', ⟨hi', hA', hBT, hEO, hO⟩, hRA, hOR⟩, hN, hRB, hAR⟩ he' _
                exact ⟨⟨Nat.zero_le N, ⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA',
                  by rw [he', envSet_ne _ (by omega)]; exact hBT,
                  by rw [he', envSet_ne _ (by omega)]; exact hEO,
                  by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
                  by rw [he', envSet_ne _ (by omega)]; exact hRA,
                  by rw [he', envSet_ne _ (by omega)]; exact hOR⟩,
                  by rw [he', envSet_ne _ (by omega)]; exact hRB,
                  by rw [he', envSet_ne _ (by omega)]; simpa [partRe] using hAR,
                  by rw [he', envSet_self]; simp [partIm]⟩,
                  by rw [he', envSet_ne _ (by omega)]; exact hN⟩
              have hForK := detSpec_for rK rN N bodyK KInv B_k (by omega)
                (by simp [bodyK, Stmt.mods]; omega) (by simp [bodyK, Stmt.mods]; omega)
                (fun k e v ⟨hk, ⟨hj', ⟨hi', hA', hBT, hEO, hO⟩, hRA, hOR⟩, hRB, hAR, hAI⟩ =>
                  ⟨hk, ⟨hj', ⟨hi', by rw [envSet_ne _ (by omega)]; exact hA',
                    by rw [envSet_ne _ (by omega)]; exact hBT,
                    by rw [envSet_ne _ (by omega)]; exact hEO,
                    by rw [envSet_ne _ (by omega)]; exact hO⟩,
                    by rw [envSet_ne _ (by omega)]; exact hRA,
                    by rw [envSet_ne _ (by omega)]; exact hOR⟩,
                    by rw [envSet_ne _ (by omega)]; exact hRB,
                    by rw [envSet_ne _ (by omega)]; exact hAR,
                    by rw [envSet_ne _ (by omega)]; exact hAI⟩)
                (fun k hk => by
                  set kF : Fin N := ⟨k, hk⟩
                  set x := A' iF kF
                  set y := B' kF jF
                  have hks : k.size ≤ N := le_trans (nat_size_le_self k) (le_of_lt hk)
                  have hxb : x.coordBitLen ≤ 2 * b := le_trans (A'.coordBitLen_le_maxBitLen iF kF) hA'b
                  have hyb : y.coordBitLen ≤ 2 * b := le_trans (B'.coordBitLen_le_maxBitLen kF jF) hB'b
                  have hxr : x.re.natAbs.size + 1 ≤ 2 * b := le_trans (dyadicC_re_size_le x) hxb
                  have hxi : x.im.natAbs.size + 1 ≤ 2 * b := le_trans (dyadicC_im_size_le x) hxb
                  have hyr : y.re.natAbs.size + 1 ≤ 2 * b := le_trans (dyadicC_re_size_le y) hyb
                  have hyi : y.im.natAbs.size + 1 ≤ 2 * b := le_trans (dyadicC_im_size_le y) hyb
                  have hLx : (valOfDyadicC x).bitLen ≤ 6 * b + 7 := by
                    have := bitLen_valOfDyadicC_le x; omega
                  have hLy : (valOfDyadicC y).bitLen ≤ 6 * b + 7 := by
                    have := bitLen_valOfDyadicC_le y; omega
                  have hpr_s : (partRe k (le_of_lt hk)).natAbs.size ≤ N.size + 4 * b + 1 := by
                    have h := sum_fin_natAbs_size_le
                      (fun t : Fin k => (A' iF ⟨t.val, lt_trans t.isLt hk⟩).re *
                          (B' ⟨t.val, lt_trans t.isLt hk⟩ jF).re -
                        (A' iF ⟨t.val, lt_trans t.isLt hk⟩).im *
                          (B' ⟨t.val, lt_trans t.isLt hk⟩ jF).im) (w := 4 * b + 1) (fun t => by
                      set tF : Fin N := ⟨t.val, lt_trans t.isLt hk⟩
                      have h1 := le_trans (dyadicC_re_size_le (A' iF tF))
                        (le_trans (A'.coordBitLen_le_maxBitLen iF tF) hA'b)
                      have h2 := le_trans (dyadicC_im_size_le (A' iF tF))
                        (le_trans (A'.coordBitLen_le_maxBitLen iF tF) hA'b)
                      have h3 := le_trans (dyadicC_re_size_le (B' tF jF))
                        (le_trans (B'.coordBitLen_le_maxBitLen tF jF) hB'b)
                      have h4 := le_trans (dyadicC_im_size_le (B' tF jF))
                        (le_trans (B'.coordBitLen_le_maxBitLen tF jF) hB'b)
                      have hs := int_natAbs_sub_size_le ((A' iF tF).re * (B' tF jF).re)
                        ((A' iF tF).im * (B' tF jF).im)
                      have hm1 := int_natAbs_mul_size_le (A' iF tF).re (B' tF jF).re
                      have hm2 := int_natAbs_mul_size_le (A' iF tF).im (B' tF jF).im
                      omega)
                    have hks' : k.size ≤ N.size := nat_size_mono (le_of_lt hk)
                    dsimp only [partRe]; omega
                  have hpi_s : (partIm k (le_of_lt hk)).natAbs.size ≤ N.size + 4 * b + 1 := by
                    have h := sum_fin_natAbs_size_le
                      (fun t : Fin k => (A' iF ⟨t.val, lt_trans t.isLt hk⟩).re *
                          (B' ⟨t.val, lt_trans t.isLt hk⟩ jF).im +
                        (A' iF ⟨t.val, lt_trans t.isLt hk⟩).im *
                          (B' ⟨t.val, lt_trans t.isLt hk⟩ jF).re) (w := 4 * b + 1) (fun t => by
                      set tF : Fin N := ⟨t.val, lt_trans t.isLt hk⟩
                      have h1 := le_trans (dyadicC_re_size_le (A' iF tF))
                        (le_trans (A'.coordBitLen_le_maxBitLen iF tF) hA'b)
                      have h2 := le_trans (dyadicC_im_size_le (A' iF tF))
                        (le_trans (A'.coordBitLen_le_maxBitLen iF tF) hA'b)
                      have h3 := le_trans (dyadicC_re_size_le (B' tF jF))
                        (le_trans (B'.coordBitLen_le_maxBitLen tF jF) hB'b)
                      have h4 := le_trans (dyadicC_im_size_le (B' tF jF))
                        (le_trans (B'.coordBitLen_le_maxBitLen tF jF) hB'b)
                      have hs := int_natAbs_add_size_le ((A' iF tF).re * (B' tF jF).im)
                        ((A' iF tF).im * (B' tF jF).re)
                      have hm1 := int_natAbs_mul_size_le (A' iF tF).re (B' tF jF).im
                      have hm2 := int_natAbs_mul_size_le (A' iF tF).im (B' tF jF).re
                      omega)
                    have hks' : k.size ≤ N.size := nat_size_mono (le_of_lt hk)
                    dsimp only [partIm]; omega
                  have hD6 : 6 * D ≤ D ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
                  have hProd : ∀ a₁ a₂ : ℕ, a₁ + 1 ≤ 2 * b → a₂ + 1 ≤ 2 * b →
                      (a₁ + 2) * (a₂ + 2) ≤ 4 * D ^ 2 := by
                    intro a₁ a₂ ha₁ ha₂
                    have : (a₁ + 2) * (a₂ + 2) ≤ (2 * D) * (2 * D) :=
                      Nat.mul_le_mul (by dsimp only [D]; omega) (by dsimp only [D]; omega)
                    linarith
                  have hK1 : DetSpec (.assign rX (.get (.var rRowA) (.var rK)))
                      (fun e => KInv k e ∧ e rK = valOfNat k ∧ e rN = valOfNat N)
                      (fun _ e' => KInv k e' ∧ e' rK = valOfNat k ∧ e' rX = valOfDyadicC x)
                      (fun _ => 2 * R_al + 2 * N + 6) := by
                    refine detSpec_weaken (detSpec_assign_const rX (.get (.var rRowA) (.var rK))
                      (fun e => KInv k e ∧ e rK = valOfNat k ∧ e rN = valOfNat N)
                      (fun _ => valOfDyadicC x) (2 * R_al + 2 * N + 6) ?_ ?_)
                      (fun _ h => h) ?_ (fun _ _ => le_rfl)
                    · intro e ⟨⟨hk', ⟨hj', _, hRA, _⟩, _, _, _⟩, hK, _⟩
                      exact (evalExpr_get_valOfFinVec valOfDyadicC (A' iF) e (.var rRowA) (.var rK) hk hRA hK).1
                    · intro e ⟨⟨hk', ⟨hj', _, hRA, _⟩, _, _, _⟩, hK, _⟩
                      rw [(evalExpr_get_valOfFinVec valOfDyadicC (A' iF) e (.var rRowA) (.var rK) hk hRA hK).2]
                      have := hRowA'_bl iF; simp only [evalExpr, hRA, hK, bitLen_valOfNat]; omega
                    · intro e e' ⟨⟨hk', ⟨hj', ⟨hi', hA', hBT, hEO, hO⟩, hRA, hOR⟩, hRB, hAR, hAI⟩, hK, _⟩ he' _
                      exact ⟨⟨hk', ⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA',
                        by rw [he', envSet_ne _ (by omega)]; exact hBT,
                        by rw [he', envSet_ne _ (by omega)]; exact hEO,
                        by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
                        by rw [he', envSet_ne _ (by omega)]; exact hRA,
                        by rw [he', envSet_ne _ (by omega)]; exact hOR⟩,
                        by rw [he', envSet_ne _ (by omega)]; exact hRB,
                        by rw [he', envSet_ne _ (by omega)]; exact hAR,
                        by rw [he', envSet_ne _ (by omega)]; exact hAI⟩,
                        by rw [he', envSet_ne _ (by omega)]; exact hK, by rw [he', envSet_self]⟩
                  have hK2 : DetSpec (.assign rY (.get (.var rRowB) (.var rK)))
                      (fun e => KInv k e ∧ e rK = valOfNat k ∧ e rX = valOfDyadicC x)
                      (fun _ e' => KInv k e' ∧ e' rX = valOfDyadicC x ∧ e' rY = valOfDyadicC y)
                      (fun _ => 2 * R_al + 2 * N + 6) := by
                    refine detSpec_weaken (detSpec_assign_const rY (.get (.var rRowB) (.var rK))
                      (fun e => KInv k e ∧ e rK = valOfNat k ∧ e rX = valOfDyadicC x)
                      (fun _ => valOfDyadicC y) (2 * R_al + 2 * N + 6) ?_ ?_)
                      (fun _ h => h) ?_ (fun _ _ => le_rfl)
                    · intro e ⟨⟨hk', _, hRB, _, _⟩, hK, _⟩
                      exact (evalExpr_get_valOfFinVec valOfDyadicC (BT jF) e (.var rRowB) (.var rK) hk hRB hK).1
                    · intro e ⟨⟨hk', _, hRB, _, _⟩, hK, _⟩
                      rw [(evalExpr_get_valOfFinVec valOfDyadicC (BT jF) e (.var rRowB) (.var rK) hk hRB hK).2]
                      have := hRowBT_bl jF; simp only [evalExpr, hRB, hK, bitLen_valOfNat]; omega
                    · intro e e' ⟨⟨hk', ⟨hj', ⟨hi', hA', hBT, hEO, hO⟩, hRA, hOR⟩, hRB, hAR, hAI⟩, _, hX⟩ he' _
                      exact ⟨⟨hk', ⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA',
                        by rw [he', envSet_ne _ (by omega)]; exact hBT,
                        by rw [he', envSet_ne _ (by omega)]; exact hEO,
                        by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
                        by rw [he', envSet_ne _ (by omega)]; exact hRA,
                        by rw [he', envSet_ne _ (by omega)]; exact hOR⟩,
                        by rw [he', envSet_ne _ (by omega)]; exact hRB,
                        by rw [he', envSet_ne _ (by omega)]; exact hAR,
                        by rw [he', envSet_ne _ (by omega)]; exact hAI⟩,
                        by rw [he', envSet_ne _ (by omega)]; exact hX, by rw [he', envSet_self]⟩
                  have hK3 : DetSpec
                      (.assign rAccR (.add (.var rAccR)
                        (.sub (.mul (.get (.var rX) (.const 0)) (.get (.var rY) (.const 0)))
                              (.mul (.get (.var rX) (.const 1)) (.get (.var rY) (.const 1))))))
                      (fun e => KInv k e ∧ e rX = valOfDyadicC x ∧ e rY = valOfDyadicC y)
                      (fun _ e' => MidInv j e' ∧ e' rRowB = valOfFinVec valOfDyadicC (BT jF) ∧
                        e' rAccR = valOfInt (partRe (k + 1) hk) ∧
                        e' rAccI = valOfInt (partIm k (le_of_lt hk)) ∧
                        e' rX = valOfDyadicC x ∧ e' rY = valOfDyadicC y)
                      (fun _ => 20 * D ^ 2) := by
                    refine detSpec_weaken (detSpec_assign_const rAccR _
                      (fun e => KInv k e ∧ e rX = valOfDyadicC x ∧ e rY = valOfDyadicC y)
                      (fun _ => valOfInt (partRe (k + 1) hk)) (20 * D ^ 2) ?_ ?_)
                      (fun _ h => h) ?_ (fun _ _ => le_rfl)
                    · intro e ⟨⟨hk', _, _, hAR, _⟩, hX, hY⟩
                      have hAR' : e rAccR = valOfInt (partRe k (le_of_lt hk)) := hAR
                      obtain ⟨g1, _⟩ := evalExpr_get_valOfDyadicC_0 e (.var rX) x hX
                      obtain ⟨g2, _⟩ := evalExpr_get_valOfDyadicC_0 e (.var rY) y hY
                      obtain ⟨g3, _⟩ := evalExpr_get_valOfDyadicC_1 e (.var rX) x hX
                      obtain ⟨g4, _⟩ := evalExpr_get_valOfDyadicC_1 e (.var rY) y hY
                      obtain ⟨m1, _⟩ := evalExpr_mul_int e _ _ x.re y.re g1 g2
                      obtain ⟨m2, _⟩ := evalExpr_mul_int e _ _ x.im y.im g3 g4
                      obtain ⟨sb, _⟩ := evalExpr_sub_int e _ _ _ _ m1 m2
                      obtain ⟨ad, _⟩ := evalExpr_add_int e (.var rAccR) _ _ _ hAR' sb
                      rw [ad]; congr 1; dsimp only [partRe]; rw [Fin.sum_univ_castSucc]; rfl
                    · intro e ⟨⟨hk', _, _, hAR, _⟩, hX, hY⟩
                      have hAR' : e rAccR = valOfInt (partRe k (le_of_lt hk)) := hAR
                      obtain ⟨g1, cg1⟩ := evalExpr_get_valOfDyadicC_0 e (.var rX) x hX
                      obtain ⟨g2, cg2⟩ := evalExpr_get_valOfDyadicC_0 e (.var rY) y hY
                      obtain ⟨g3, cg3⟩ := evalExpr_get_valOfDyadicC_1 e (.var rX) x hX
                      obtain ⟨g4, cg4⟩ := evalExpr_get_valOfDyadicC_1 e (.var rY) y hY
                      obtain ⟨m1, cm1⟩ := evalExpr_mul_int e _ _ x.re y.re g1 g2
                      obtain ⟨m2, cm2⟩ := evalExpr_mul_int e _ _ x.im y.im g3 g4
                      obtain ⟨sb, csb⟩ := evalExpr_sub_int e _ _ _ _ m1 m2
                      rw [(evalExpr_add_int e (.var rAccR) _ _ _ hAR' sb).2, csb, cm1, cm2,
                        cg1, cg2, cg3, cg4]
                      simp only [evalExpr, hAR', hX, hY, bitLen_valOfInt]
                      have hp1 := hProd _ _ hxr hyr; have hp2 := hProd _ _ hxi hyi
                      have hm1 := int_natAbs_mul_size_le x.re y.re
                      have hm2 := int_natAbs_mul_size_le x.im y.im
                      have hsb := int_natAbs_sub_size_le (x.re * y.re) (x.im * y.im)
                      omega
                    · intro e e' ⟨⟨_, ⟨hj', ⟨hi', hA', hBT, hEO, hO⟩, hRA, hOR⟩, hRB, _, hAI⟩, hX, hY⟩ he' _
                      exact ⟨⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA',
                        by rw [he', envSet_ne _ (by omega)]; exact hBT,
                        by rw [he', envSet_ne _ (by omega)]; exact hEO,
                        by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
                        by rw [he', envSet_ne _ (by omega)]; exact hRA,
                        by rw [he', envSet_ne _ (by omega)]; exact hOR⟩,
                        by rw [he', envSet_ne _ (by omega)]; exact hRB,
                        by rw [he', envSet_self],
                        by rw [he', envSet_ne _ (by omega)]; exact hAI,
                        by rw [he', envSet_ne _ (by omega)]; exact hX,
                        by rw [he', envSet_ne _ (by omega)]; exact hY⟩
                  have hK4 : DetSpec
                      (.assign rAccI (.add (.var rAccI)
                        (.add (.mul (.get (.var rX) (.const 0)) (.get (.var rY) (.const 1)))
                              (.mul (.get (.var rX) (.const 1)) (.get (.var rY) (.const 0))))))
                      (fun e => MidInv j e ∧ e rRowB = valOfFinVec valOfDyadicC (BT jF) ∧
                        e rAccR = valOfInt (partRe (k + 1) hk) ∧
                        e rAccI = valOfInt (partIm k (le_of_lt hk)) ∧
                        e rX = valOfDyadicC x ∧ e rY = valOfDyadicC y)
                      (fun _ e' => KInv (k + 1) e')
                      (fun _ => 20 * D ^ 2) := by
                    refine detSpec_weaken (detSpec_assign_const rAccI _ _
                      (fun _ => valOfInt (partIm (k + 1) hk)) (20 * D ^ 2)
                      (fun e ⟨_, _, _, hAI, hX, hY⟩ => by
                        obtain ⟨g1, _⟩ := evalExpr_get_valOfDyadicC_0 e (.var rX) x hX
                        obtain ⟨g2, _⟩ := evalExpr_get_valOfDyadicC_1 e (.var rY) y hY
                        obtain ⟨g3, _⟩ := evalExpr_get_valOfDyadicC_1 e (.var rX) x hX
                        obtain ⟨g4, _⟩ := evalExpr_get_valOfDyadicC_0 e (.var rY) y hY
                        obtain ⟨m1, _⟩ := evalExpr_mul_int e _ _ x.re y.im g1 g2
                        obtain ⟨m2, _⟩ := evalExpr_mul_int e _ _ x.im y.re g3 g4
                        obtain ⟨sb, _⟩ := evalExpr_add_int e _ _ _ _ m1 m2
                        obtain ⟨ad, _⟩ := evalExpr_add_int e (.var rAccI) _ _ _ hAI sb
                        rw [ad]; congr 1; dsimp only [partIm]; rw [Fin.sum_univ_castSucc]; rfl)
                      (fun e ⟨_, _, _, hAI, hX, hY⟩ => by
                        obtain ⟨g1, cg1⟩ := evalExpr_get_valOfDyadicC_0 e (.var rX) x hX
                        obtain ⟨g2, cg2⟩ := evalExpr_get_valOfDyadicC_1 e (.var rY) y hY
                        obtain ⟨g3, cg3⟩ := evalExpr_get_valOfDyadicC_1 e (.var rX) x hX
                        obtain ⟨g4, cg4⟩ := evalExpr_get_valOfDyadicC_0 e (.var rY) y hY
                        obtain ⟨m1, cm1⟩ := evalExpr_mul_int e _ _ x.re y.im g1 g2
                        obtain ⟨m2, cm2⟩ := evalExpr_mul_int e _ _ x.im y.re g3 g4
                        obtain ⟨sb, csb⟩ := evalExpr_add_int e _ _ _ _ m1 m2
                        rw [(evalExpr_add_int e (.var rAccI) _ _ _ hAI sb).2, csb, cm1, cm2,
                          cg1, cg2, cg3, cg4]
                        simp only [evalExpr, hAI, hX, hY, bitLen_valOfInt]
                        have hp1 := hProd _ _ hxr hyi; have hp2 := hProd _ _ hxi hyr
                        have hm1 := int_natAbs_mul_size_le x.re y.im
                        have hm2 := int_natAbs_mul_size_le x.im y.re
                        have hsb := int_natAbs_add_size_le (x.re * y.im) (x.im * y.re)
                        omega))
                      (fun _ h => h) ?_ (fun _ _ => le_rfl)
                    intro e e' ⟨⟨hj', ⟨hi', hA', hBT, hEO, hO⟩, hRA, hOR⟩, hRB, hAR, _, _, _⟩ he' _
                    exact ⟨hk, ⟨hj', ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA',
                      by rw [he', envSet_ne _ (by omega)]; exact hBT,
                      by rw [he', envSet_ne _ (by omega)]; exact hEO,
                      by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
                      by rw [he', envSet_ne _ (by omega)]; exact hRA,
                      by rw [he', envSet_ne _ (by omega)]; exact hOR⟩,
                      by rw [he', envSet_ne _ (by omega)]; exact hRB,
                      by rw [he', envSet_ne _ (by omega)]; exact hAR, by rw [he', envSet_self]⟩
                  have s3 := detSpec_seq_const hK3 hK4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
                  have s2 := detSpec_seq_const hK2 s3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
                  exact detSpec_seq_const hK1 s2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
              have hPushRow : DetSpec
                  (.assign rOutRow (.push (.var rOutRow) (eTriple (.var rAccR) (.var rAccI) (.var rEOut))))
                  (fun e => KInv N e ∧ e rK = valOfNat N ∧ e rN = valOfNat N)
                  (fun _ e' => MidInv (j + 1) e')
                  (fun _ => 2 * R_out + 50 * D) := by
                have hPartRe : partRe N le_rfl = (C iF jF).re :=
                  Finset.sum_congr rfl fun _ _ => rfl
                have hPartIm : partIm N le_rfl = (C iF jF).im :=
                  Finset.sum_congr rfl fun _ _ => rfl
                refine detSpec_weaken (detSpec_assign_const rOutRow _
                  (fun e => KInv N e ∧ e rK = valOfNat N ∧ e rN = valOfNat N)
                  (fun _ => partialRow colF (j + 1) hj) (2 * R_out + 50 * D) ?_ ?_)
                  (fun _ h => h) ?_ (fun _ _ => le_rfl)
                · intro e ⟨⟨hk', ⟨hj', ⟨hi', _, _, hEO, _⟩, _, hOR⟩, _, hAR, hAI⟩, _, _⟩
                  have hAR' : e rAccR = valOfInt (C iF jF).re := by
                    have : e rAccR = valOfInt (partRe N le_rfl) := hAR
                    rwa [hPartRe] at this
                  have hAI' : e rAccI = valOfInt (C iF jF).im := by
                    have : e rAccI = valOfInt (partIm N le_rfl) := hAI
                    rwa [hPartIm] at this
                  obtain ⟨ht, _⟩ := evalExpr_eTriple e (.var rAccR) (.var rAccI) (.var rEOut) _ _ _ hAR' hAI' hEO
                  exact (evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR ht).1
                · intro e ⟨⟨hk', ⟨hj', ⟨hi', _, _, hEO, _⟩, _, hOR⟩, _, hAR, hAI⟩, _, _⟩
                  have hAR' : e rAccR = valOfInt (C iF jF).re := by
                    have : e rAccR = valOfInt (partRe N le_rfl) := hAR
                    rwa [hPartRe] at this
                  have hAI' : e rAccI = valOfInt (C iF jF).im := by
                    have : e rAccI = valOfInt (partIm N le_rfl) := hAI
                    rwa [hPartIm] at this
                  obtain ⟨ht, ct⟩ := evalExpr_eTriple e (.var rAccR) (.var rAccI) (.var rEOut) _ _ _ hAR' hAI' hEO
                  rw [(evalExpr_push_partialRow colF hj e (.var rOutRow) _ hOR ht).2, ct]
                  have hcb := le_trans (C.coordBitLen_le_maxBitLen iF jF) hCb
                  have hcre := le_trans (dyadicC_re_size_le (C iF jF)) hcb
                  have hcim := le_trans (dyadicC_im_size_le (C iF jF)) hcb
                  have hLcj : (colF ⟨j, hj⟩).bitLen ≤ 3 * (4 * b + N.size + 2) + 7 := by
                    have h1 := bitLen_valOfDyadicC_le (C iF ⟨j, hj⟩)
                    have h2 := le_trans (C.coordBitLen_le_maxBitLen iF ⟨j, hj⟩) hCb
                    dsimp only [colF]; omega
                  simp only [evalExpr, hOR, hAR', hAI', hEO, bitLen_valOfInt, bitLen_valOfNat]
                  dsimp only [D]; omega
                · intro e e' ⟨⟨hk', ⟨hj', ⟨hi', hA', hBT, hEO, hO⟩, hRA, _⟩, _, _, _⟩, _, _⟩ he' _
                  exact ⟨hj, ⟨hi', by rw [he', envSet_ne _ (by omega)]; exact hA',
                    by rw [he', envSet_ne _ (by omega)]; exact hBT,
                    by rw [he', envSet_ne _ (by omega)]; exact hEO,
                    by rw [he', envSet_ne _ (by omega)]; exact hO⟩,
                    by rw [he', envSet_ne _ (by omega)]; exact hRA, by rw [he', envSet_self]⟩
              have s4 := detSpec_seq_const hForK hPushRow (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
              have s3 := detSpec_seq_const hJ3 s4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
              have s2 := detSpec_seq_const hJ2 s3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
              exact detSpec_seq_const hJ1 s2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
          have hPushOut : DetSpec (.assign rOut (.push (.var rOut) (.var rOutRow)))
              (fun e => MidInv N e ∧ e rJ = valOfNat N ∧ e rN = valOfNat N)
              (fun _ e' => OuterInv (i + 1) e')
              (fun _ => 2 * M_out + 2 * R_out) := by
            refine detSpec_weaken (detSpec_assign_const rOut _ _ (fun _ => partialRow rowF (i + 1) hi)
              (2 * M_out + 2 * R_out)
              (fun e ⟨⟨_, ⟨_, _, _, _, hO⟩, _, hOR⟩, _, _⟩ =>
                (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO
                  (hOR.trans (partialRow_valOfFinVec valOfDyadicC (C iF)))).1)
              (fun e ⟨⟨_, ⟨hi', _, _, _, hO⟩, _, hOR⟩, _, _⟩ => by
                have hOR' : e rOutRow = rowF ⟨i, hi⟩ :=
                  hOR.trans (partialRow_valOfFinVec valOfDyadicC (C iF))
                have hc := (evalExpr_push_partialRow rowF hi e (.var rOut) (.var rOutRow) hO hOR').2
                have h1 := bitLen_partialRow_le rowF i hi' (B := R_out) hRowC_bl
                have h2 : i * (1 + R_out) ≤ N * (1 + R_out) := Nat.mul_le_mul_right _ hi'
                have h3 : 1 + N * (1 + R_out) = M_out := by dsimp only [R_out, M_out]; ring
                have h4 : (rowF ⟨i, hi⟩).bitLen ≤ R_out := hRowC_bl ⟨i, hi⟩
                rw [hc]; simp only [evalExpr, hO, hOR']; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨_, ⟨_, hA', hBT, hEO, _⟩, _, _⟩, _, _⟩ he' _
            exact ⟨hi, by rw [he', envSet_ne _ (by omega)]; exact hA',
              by rw [he', envSet_ne _ (by omega)]; exact hBT,
              by rw [he', envSet_ne _ (by omega)]; exact hEO, by rw [he', envSet_self]⟩
          have s3 := detSpec_seq_const hForJ hPushOut (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          have s2 := detSpec_seq_const hG2 s3
            (fun _ _ _ ⟨h1, h2⟩ _ => ⟨⟨Nat.zero_le N, h1⟩, h2⟩) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
          exact detSpec_seq_const hG1 s2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
      have hT : DetSpec _ PreIte (fun _ e' => e' rOut = valOfDyadicMat C) (fun _ => 1 + B_eOut + B_forI) :=
        detSpec_seq_const hEOut_step hForI (fun _ _ _ hp _ => hp)
          (fun _ _ _ _ _ ⟨⟨_, _, _, _, hO⟩, _, _⟩ _ _ => by
            rw [hO]; exact partialRow_valOfFinVec (fun i : Fin N => valOfFinVec valOfDyadicC (C i)) id)
      exact hT env hP
    · intro env ⟨hP, hcond⟩
      have hN0 : N = 0 := by
        simp only [evalExpr, hP.2.2.1, valOfNat, Val.toBool_int] at hcond
        have : ¬ ((N : ℤ) ≠ 0) := of_decide_eq_false hcond
        omega
      have hF : DetSpec .skip PreIte (fun _ e' => e' rOut = valOfDyadicMat C) (fun _ => 1) := by
        refine detSpec_weaken (detSpec_skip _) (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨_, _, _, hO⟩ he' _
        rw [he', hO]
        subst hN0
        rfl
      exact hF env hP
  exact detSpec_weaken hIte (fun _ h => h) (fun _ _ _ hp _ => hp)
    (fun _ _ => progMatMulD_ite_cost_le N b)

theorem progMatMulD_spec (aReg bReg dst base N : ℕ)
    (A B : DyadicMat N) (hbReg : OutBlock bReg base 37) :
    DetSpec (progMatMulD aReg bReg dst base)
      (fun env => env aReg = valOfDyadicMat A ∧ env bReg = valOfDyadicMat B)
      (fun _ env' => env' dst = valOfDyadicMat (matMulD A B))
      (fun _ => costMatMulD N (max A.maxBitLen B.maxBitLen)) := by
  unfold progMatMulD
  set rA := base
  set rB := base + 1
  set rA' := base + 2
  set rB' := base + 3
  set rBT := base + 4
  set rN := base + 5
  set rOut := base + 17
  set b := max A.maxBitLen B.maxBitLen
  set A' := matAlignD A
  set B' := matAlignD B
  set BT := matTransposeD B'
  set C := matMulD A B
  set D := b + N.size + 6
  have hb_ne : bReg ≠ rA := outBlock_ne_inBlock hbReg ⟨by omega, by omega⟩
  have hAb : A.maxBitLen ≤ b := le_max_left _ _
  have hBb : B.maxBitLen ≤ b := le_max_right _ _
  have hA'b : A'.maxBitLen ≤ 2 * b := le_trans (matAlignD_maxBitLen_le A) (by omega)
  have hB'b : B'.maxBitLen ≤ 2 * b := le_trans (matAlignD_maxBitLen_le B) (by omega)
  have hCb : C.maxBitLen ≤ 4 * b + N.size + 2 := by
    have := matMulD_maxBitLen_le A B; dsimp only [C]; omega
  set M_in := 1 + 2 * N + N * N * (3 * b + 8)
  set M_al := 1 + 2 * N + N * N * (6 * b + 8)
  set M_out := 1 + 2 * N + N * N * (3 * (4 * b + N.size + 2) + 8)
  have hLenA : (valOfDyadicMat A).bitLen ≤ M_in := bitLen_valOfDyadicMat_bound A hAb
  have hLenB : (valOfDyadicMat B).bitLen ≤ M_in := bitLen_valOfDyadicMat_bound B hBb
  have hLenA' : (valOfDyadicMat A').bitLen ≤ M_al := by
    have := bitLen_valOfDyadicMat_bound A' hA'b
    simpa [show 3 * (2 * b) + 8 = 6 * b + 8 by omega] using this
  have hLenC : (valOfDyadicMat C).bitLen ≤ M_out := bitLen_valOfDyadicMat_bound C hCb
  set PreIte : (ℕ → Val) → Prop := fun e =>
    e rA' = valOfDyadicMat A' ∧ e rBT = valOfDyadicMat BT ∧
    e rN = valOfNat N ∧ e rOut = .arr []
  have hIte := progMatMulD_ite_spec base N A B
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun e => e aReg = valOfDyadicMat A ∧ e bReg = valOfDyadicMat B)
      (fun e e' => e' = envSet e rA (valOfDyadicMat A)) (fun _ => M_in) :=
    detSpec_assign_const rA _ _ (fun _ => valOfDyadicMat A) M_in
      (fun e h => by simp [evalExpr, h.1]) (fun e h => by simp [evalExpr, h.1]; exact hLenA)
  have hI2 : DetSpec (.assign rB (.var bReg))
      (fun e => e rA = valOfDyadicMat A ∧ e bReg = valOfDyadicMat B)
      (fun e e' => e' = envSet e rB (valOfDyadicMat B)) (fun _ => M_in) :=
    detSpec_assign_const rB _ _ (fun _ => valOfDyadicMat B) M_in
      (fun e h => by simp [evalExpr, h.2]) (fun e h => by simp [evalExpr, h.2]; exact hLenB)
  have hAlA : DetSpec (progMatAlignD rA rA' (base + 18))
      (fun e => e rA = valOfDyadicMat A ∧ e rB = valOfDyadicMat B)
      (fun _ e' => e' rA' = valOfDyadicMat A' ∧ e' rB = valOfDyadicMat B)
      (fun _ => costMatAlignD N b) := by
    refine detSpec_weaken (B' := fun _ => costMatAlignD N b)
      (progMatAlignD_spec rA rA' (base + 18) N A) (fun e h => h.1) ?_ ?_
    · intro e e' ⟨_, hB⟩ hp hfr
      have hno : rB ∉ (progMatAlignD rA rA' (base + 18)).mods := by
        intro hm; rcases progMatAlignD_mods rA rA' (base + 18) rB hm with h | ⟨h1, _⟩ <;> omega
      exact ⟨hp, by rw [hfr rB hno]; exact hB⟩
    · intro _ _; unfold costMatAlignD
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hAb 4)
  have hAlB : DetSpec (progMatAlignD rB rB' (base + 18))
      (fun e => e rA' = valOfDyadicMat A' ∧ e rB = valOfDyadicMat B)
      (fun _ e' => e' rA' = valOfDyadicMat A' ∧ e' rB' = valOfDyadicMat B')
      (fun _ => costMatAlignD N b) := by
    refine detSpec_weaken (B' := fun _ => costMatAlignD N b)
      (progMatAlignD_spec rB rB' (base + 18) N B) (fun e h => h.2) ?_ ?_
    · intro e e' ⟨hA', _⟩ hp hfr
      have hno : rA' ∉ (progMatAlignD rB rB' (base + 18)).mods := by
        intro hm; rcases progMatAlignD_mods rB rB' (base + 18) rA' hm with h | ⟨h1, _⟩ <;> omega
      exact ⟨by rw [hfr rA' hno]; exact hA', hp⟩
    · intro _ _; unfold costMatAlignD
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hBb 4)
  have hTrB : DetSpec (progMatTransposeD rB' rBT (base + 18))
      (fun e => e rA' = valOfDyadicMat A' ∧ e rB' = valOfDyadicMat B')
      (fun _ e' => e' rA' = valOfDyadicMat A' ∧ e' rBT = valOfDyadicMat BT)
      (fun _ => costMatTransOpD N (2 * b)) := by
    refine detSpec_weaken (B' := fun _ => costMatTransOpD N (2 * b))
      (progMatTransposeD_spec rB' rBT (base + 18) N B') (fun e h => h.2) ?_ ?_
    · intro e e' ⟨hA', _⟩ hp hfr
      have hno : rA' ∉ (progMatTransposeD rB' rBT (base + 18)).mods := by
        intro hm; rcases progMatTransposeD_mods rB' rBT (base + 18) rA' hm with h | ⟨h1, _⟩ <;> omega
      exact ⟨by rw [hfr rA' hno]; exact hA', hp⟩
    · intro _ _; unfold costMatTransOpD
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hB'b 4)
  have hLenN : DetSpec (.assign rN (.len (.var rA')))
      (fun e => e rA' = valOfDyadicMat A' ∧ e rBT = valOfDyadicMat BT)
      (fun e e' => e' = envSet e rN (valOfNat N)) (fun _ => 2 * M_al) :=
    detSpec_assign_const rN _ _ (fun _ => valOfNat N) (2 * M_al)
      (fun e h => (evalExpr_len_valOfDyadicMat A' e (.var rA') h.1).1)
      (fun e h => by
        rw [(evalExpr_len_valOfDyadicMat A' e (.var rA') h.1).2]; simp only [evalExpr, h.1]; omega)
  have hInitOut : DetSpec (.assign rOut .emptyArr)
      (fun e => e rA' = valOfDyadicMat A' ∧ e rBT = valOfDyadicMat BT ∧ e rN = valOfNat N)
      (fun _ e' => PreIte e') (fun _ => 1) := by
    refine detSpec_weaken (detSpec_assign_const rOut .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨hA', hBT, hN⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hA',
      by rw [he', envSet_ne _ (by omega)]; exact hBT,
      by rw [he', envSet_ne _ (by omega)]; exact hN, by rw [he', envSet_self]⟩
  have hFin : DetSpec (.assign dst (.var rOut))
      (fun e => e rOut = valOfDyadicMat C) (fun _ e' => e' dst = valOfDyadicMat C)
      (fun _ => M_out) := by
    refine detSpec_weaken (detSpec_assign_const dst (.var rOut) _ (fun _ => valOfDyadicMat C) M_out
      (fun e h => by simp [evalExpr, h]) (fun e h => by simp [evalExpr, h]; exact hLenC))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have s8 := detSpec_seq_const hIte hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s7 := detSpec_seq_const hInitOut s8 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s6 := detSpec_seq_const hLenN s7
    (fun e e₁ ⟨hA', hBT⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA',
      by rw [he₁, envSet_ne _ (by omega)]; exact hBT, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s5 := detSpec_seq_const hTrB s6 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s4 := detSpec_seq_const hAlB s5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const hAlA s4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const hI2 s3
    (fun e e₁ ⟨hA, _⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 s2
    (fun e e₁ ⟨_, hB⟩ he₁ _ => ⟨by rw [he₁, envSet_self], by rw [he₁, envSet_ne _ hb_ne]; exact hB⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costMatMulD costMatAlignD costMatTransOpD
  set N1 := N + 1
  set X1 := N1 * D
  set X2 := N1 ^ 2 * D
  set X3 := N1 ^ 3 * D
  set X4 := N1 ^ 4 * D
  set Y3 := N1 ^ 3 * D ^ 2
  have hD6 : 6 ≤ D := by omega
  have hN1_ge : 1 ≤ N1 := by omega
  have hX12 : X1 ≤ X2 := Nat.mul_le_mul_right D (Nat.le_self_pow (by decide) N1)
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right D (Nat.pow_le_pow_right hN1_ge (by decide))
  have hX34 : X3 ≤ X4 := Nat.mul_le_mul_right D (Nat.pow_le_pow_right hN1_ge (by decide))
  have hD_X1 : D ≤ X1 := Nat.le_mul_of_pos_left D (by omega)
  have hN1_sq : 1 + 2 * N + N * N = N1 ^ 2 := by dsimp only [N1]; ring
  have hMin : M_in ≤ 3 * X2 := by
    have h2 : 1 + 2 * N ≤ (1 + 2 * N) * (3 * D) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : N * N * (3 * b + 8) ≤ N * N * (3 * D) := Nat.mul_le_mul_left _ (by dsimp only [D]; omega)
    have h4 : (1 + 2 * N) * (3 * D) + N * N * (3 * D) = (1 + 2 * N + N * N) * (3 * D) := by ring
    have h5 : (1 + 2 * N + N * N) * (3 * D) = 3 * X2 := by rw [hN1_sq]; dsimp only [X2]; ring
    dsimp only [M_in]; omega
  have hMal : M_al ≤ 6 * X2 := by
    have h2 : 1 + 2 * N ≤ (1 + 2 * N) * (6 * D) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : N * N * (6 * b + 8) ≤ N * N * (6 * D) := Nat.mul_le_mul_left _ (by dsimp only [D]; omega)
    have h4 : (1 + 2 * N) * (6 * D) + N * N * (6 * D) = (1 + 2 * N + N * N) * (6 * D) := by ring
    have h5 : (1 + 2 * N + N * N) * (6 * D) = 6 * X2 := by rw [hN1_sq]; dsimp only [X2]; ring
    dsimp only [M_al]; omega
  have hMout : M_out ≤ 12 * X2 := by
    have h2 : 1 + 2 * N ≤ (1 + 2 * N) * (12 * D) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : N * N * (3 * (4 * b + N.size + 2) + 8) ≤ N * N * (12 * D) :=
      Nat.mul_le_mul_left _ (by dsimp only [D]; omega)
    have h4 : (1 + 2 * N) * (12 * D) + N * N * (12 * D) = (1 + 2 * N + N * N) * (12 * D) := by ring
    have h5 : (1 + 2 * N + N * N) * (12 * D) = 12 * X2 := by rw [hN1_sq]; dsimp only [X2]; ring
    dsimp only [M_out]; omega
  have hAlBd : 650 * N1 ^ 3 * (b + 4) ≤ 650 * X3 := by
    calc 650 * N1 ^ 3 * (b + 4) = 650 * (N1 ^ 3 * (b + 4)) := by ring
      _ ≤ 650 * X3 := Nat.mul_le_mul_left 650 (Nat.mul_le_mul_left _ (by dsimp only [D]; omega))
  have hTrBd : 200 * N1 ^ 4 * (2 * b + 4) ≤ 400 * X4 := by
    calc 200 * N1 ^ 4 * (2 * b + 4) = 200 * (N1 ^ 4 * (2 * b + 4)) := by ring
      _ ≤ 200 * (N1 ^ 4 * (2 * D)) := Nat.mul_le_mul_left 200 (Nat.mul_le_mul_left _ (by dsimp only [D]; omega))
      _ = 400 * X4 := by dsimp only [X4]; ring
  rw [show 420 * (N + 1) ^ 4 * D + 50 * (N + 1) ^ 3 * D ^ 2 = 420 * X4 + 50 * Y3 by
        dsimp only [X4, Y3, N1]; ring,
      show 2400 * (N + 1) ^ 4 * (b + N.size + 6) + 200 * (N + 1) ^ 3 * (b + N.size + 6) ^ 2 =
        2400 * X4 + 200 * Y3 by dsimp only [X4, Y3, N1, D]; ring]
  omega

/-- Exact squared Frobenius norm `matFnormSqD A = ⟨∑_{i,j} (re² + im²), 0, 2 * matMaxExp A⟩`.
Uses 28 scratch registers `[base, base + 28)`. -/
def progMatFnormSqD (aReg dst base : ℕ) : DetProg :=
  let rA := base
  let rA' := base + 1
  let rN := base + 2
  let rE := base + 3
  let rI := base + 4
  let rJ := base + 5
  let rRow := base + 6
  let rX := base + 7
  let rAcc := base + 8
  .assign rA (.var aReg) ;;
  progMatAlignD rA rA' (base + 9) ;;
  .assign rN (.len (.var rA')) ;;
  .assign rAcc (.const 0) ;;
  .assign rE (.const 0) ;;
  .ite (.var rN)
    (.assign rE (.get (.get (.get (.var rA') (.const 0)) (.const 0)) (.const 2)) ;;
     .assign rE (.add (.var rE) (.var rE)) ;;
     progFor rI rN (
       .assign rRow (.get (.var rA') (.var rI)) ;;
       progFor rJ rN (
         .assign rX (.get (.var rRow) (.var rJ)) ;;
         .assign rAcc (.add (.var rAcc)
           (.add (.mul (.get (.var rX) (.const 0)) (.get (.var rX) (.const 0)))
                 (.mul (.get (.var rX) (.const 1)) (.get (.var rX) (.const 1)))))
       )
     ))
    .skip ;;
  .assign dst (eTriple (.var rAcc) (.const 0) (.var rE))

lemma progMatFnormSqD_mods (aReg dst base : ℕ) :
    ∀ r ∈ (progMatFnormSqD aReg dst base).mods, r = dst ∨ InBlock r base 28 := by
  intro r hr
  simp only [progMatFnormSqD, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, or_false] at hr
  rcases hr with rfl | hAl | rfl | rfl | rfl |
      (rfl | rfl | (rfl | rfl | (rfl | rfl | rfl))) | rfl
  · exact Or.inr ⟨by omega, by omega⟩
  · rcases progMatAlignD_mods base (base + 1) (base + 9) r hAl with rfl | ⟨ha, hb⟩ <;>
      exact Or.inr ⟨by omega, by omega⟩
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

/-- Polynomial bit-cost bound for `progMatFnormSqD`. -/
def costMatFnormSqD (N b : ℕ) : ℕ :=
  900 * (N + 1) ^ 3 * (b + N.size + 6) + 100 * (N + 1) ^ 2 * (b + N.size + 6) ^ 2

theorem progMatFnormSqD_spec (aReg dst base N : ℕ) (A : DyadicMat N) :
    DetSpec (progMatFnormSqD aReg dst base)
      (fun env => env aReg = valOfDyadicMat A)
      (fun _ env' => env' dst = valOfDyadicC (matFnormSqD A))
      (fun _ => costMatFnormSqD N A.maxBitLen) := by
  unfold progMatFnormSqD
  set rA := base
  set rA' := base + 1
  set rN := base + 2
  set rE := base + 3
  set rI := base + 4
  set rJ := base + 5
  set rRow := base + 6
  set rX := base + 7
  set rAcc := base + 8
  set b := A.maxBitLen
  set A' := matAlignD A
  set outD := matFnormSqD A
  set D := b + N.size + 6
  have hA'b : A'.maxBitLen ≤ 2 * b := matAlignD_maxBitLen_le A
  have hE_le : matMaxExp A ≤ b := matMaxExp_le_maxBitLen A
  have hEs : (matMaxExp A).size ≤ b := le_trans (nat_size_le_self _) hE_le
  have h2Es : (2 * matMaxExp A).size ≤ 2 * b := le_trans (nat_size_le_self _) (by omega)
  have hOut_b : outD.coordBitLen ≤ 2 * N.size + 4 * b + 2 := matFnormSqD_coordBitLen_le A
  set R_al := 1 + N * (6 * b + 8)
  set M_in := 1 + 2 * N + N * N * (3 * b + 8)
  set M_al := 1 + 2 * N + N * N * (6 * b + 8)
  have hLenA : (valOfDyadicMat A).bitLen ≤ M_in := bitLen_valOfDyadicMat_bound A le_rfl
  have hLenA' : (valOfDyadicMat A').bitLen ≤ M_al := by
    have := bitLen_valOfDyadicMat_bound A' hA'b
    simpa [show 3 * (2 * b) + 8 = 6 * b + 8 by omega] using this
  have hRowA'_bl : ∀ i : Fin N, (valOfFinVec valOfDyadicC (A' i)).bitLen ≤ R_al := fun i => by
    have := bitLen_valOfDyadicRow_le (A' i) (fun j => le_trans (A'.coordBitLen_le_maxBitLen i j) hA'b)
    simpa [show 3 * (2 * b) + 8 = 6 * b + 8 by omega] using this
  have hNs : N.size ≤ N := nat_size_le_self N
  set rowSum : Fin N → ℤ := fun i =>
    ∑ j : Fin N, ((A' i j).re * (A' i j).re + (A' i j).im * (A' i j).im)
  set prefSum : ∀ i, i ≤ N → ℤ := fun i hi =>
    ∑ t : Fin i, rowSum ⟨t.val, lt_of_lt_of_le t.isLt hi⟩
  have hRowSum_s : ∀ i : Fin N, (rowSum i).natAbs.size ≤ N.size + 4 * b + 1 := fun i => by
    dsimp only [rowSum]
    exact sum_fin_natAbs_size_le
      (fun j : Fin N => ((A' i j).re * (A' i j).re + (A' i j).im * (A' i j).im))
      (w := 4 * b + 1) (fun j => by
      have hb1 := le_trans (A'.coordBitLen_le_maxBitLen i j) hA'b
      have hr := le_trans (dyadicC_re_size_le (A' i j)) hb1
      have hi := le_trans (dyadicC_im_size_le (A' i j)) hb1
      have hs := int_natAbs_add_size_le ((A' i j).re * (A' i j).re) ((A' i j).im * (A' i j).im)
      have hm1 := int_natAbs_mul_size_le (A' i j).re (A' i j).re
      have hm2 := int_natAbs_mul_size_le (A' i j).im (A' i j).im
      omega)
  set B_in : ℕ := 1 + (2 * R_al + 2 * N + 6) + 24 * D ^ 2
  set B_forJ : ℕ := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) + (5 * N.size + 17))
  set B_outer : ℕ := 1 + (2 * M_al + 2 * N + 6) + B_forJ
  set B_e : ℕ := 2 * M_al + 2 * R_al + 16 * b + 60
  set B_forI : ℕ := 1 + 2 + (N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10))) + (5 * N.size + 17))
  set PreIte : (ℕ → Val) → Prop := fun e =>
    e rA' = valOfDyadicMat A' ∧ e rN = valOfNat N ∧ e rAcc = valOfInt 0 ∧ e rE = valOfNat 0
  have hIte : DetSpec
      (.ite (.var rN)
        (.assign rE (.get (.get (.get (.var rA') (.const 0)) (.const 0)) (.const 2)) ;;
         .assign rE (.add (.var rE) (.var rE)) ;;
         progFor rI rN (
           .assign rRow (.get (.var rA') (.var rI)) ;;
           progFor rJ rN (
             .assign rX (.get (.var rRow) (.var rJ)) ;;
             .assign rAcc (.add (.var rAcc)
               (.add (.mul (.get (.var rX) (.const 0)) (.get (.var rX) (.const 0)))
                     (.mul (.get (.var rX) (.const 1)) (.get (.var rX) (.const 1)))))
           )
         ))
        .skip)
      PreIte (fun _ e' => e' rAcc = valOfInt outD.re ∧ e' rE = valOfNat outD.e)
      (fun _ => (N + 2) + max (1 + B_e + (1 + (4 * b + 8) + B_forI)) 1) := by
    refine detSpec_ite_const (Bg := N + 2)
      (fun e ⟨_, hN, _, _⟩ => by simp only [evalExpr, hN, bitLen_valOfNat]; omega) ?_ ?_
    · intro env ⟨hP, hcond⟩
      have hNpos : 0 < N := by
        simp only [evalExpr, hP.2.1, valOfNat, Val.toBool_int] at hcond
        have : (N : ℤ) ≠ 0 := of_decide_eq_true hcond
        omega
      set z0 : Fin N := ⟨0, hNpos⟩
      have hE1 : DetSpec (.assign rE (.get (.get (.get (.var rA') (.const 0)) (.const 0)) (.const 2)))
          PreIte
          (fun _ e' => e' rA' = valOfDyadicMat A' ∧ e' rN = valOfNat N ∧
            e' rAcc = valOfInt 0 ∧ e' rE = valOfNat (matMaxExp A))
          (fun _ => B_e) := by
        refine detSpec_weaken (detSpec_assign_const rE _ _ (fun _ => valOfNat (matMaxExp A)) B_e
          (fun e ⟨hA', _, _, _⟩ => by
            have h0 : (evalExpr e (.const 0)).1 = valOfNat 0 := rfl
            obtain ⟨ha1, _⟩ := evalExpr_get_valOfDyadicMat A' e (.var rA') (.const 0) hNpos hA' h0
            obtain ⟨ha2, _⟩ := evalExpr_get_valOfFinVec valOfDyadicC (A' z0) e _ (.const 0) hNpos ha1 h0
            obtain ⟨ha3, _⟩ := evalExpr_get_valOfDyadicC_2 e _ (A' z0 z0) ha2
            rwa [matAlignD_e A z0 z0] at ha3)
          (fun e ⟨hA', _, _, _⟩ => by
            have h0 : (evalExpr e (.const 0)).1 = valOfNat 0 := rfl
            obtain ⟨ha1, ca1⟩ := evalExpr_get_valOfDyadicMat A' e (.var rA') (.const 0) hNpos hA' h0
            obtain ⟨ha2, ca2⟩ := evalExpr_get_valOfFinVec valOfDyadicC (A' z0) e _ (.const 0) hNpos ha1 h0
            rw [(evalExpr_get_valOfDyadicC_2 e _ (A' z0 z0) ha2).2, ca2, ca1]
            have hRA0 := hRowA'_bl z0; have hLA0 := bitLen_valOfDyadicC_le (A' z0 z0)
            have hca := le_trans (A'.coordBitLen_le_maxBitLen z0 z0) hA'b
            simp only [evalExpr, hA', bitLen_valOfNat, Int.natAbs_zero, Nat.size_zero]
            dsimp only [B_e]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hA', hN, hAcc, _⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hA',
          by rw [he', envSet_ne _ (by omega)]; exact hN,
          by rw [he', envSet_ne _ (by omega)]; exact hAcc, by rw [he', envSet_self]⟩
      set OuterInv : ℕ → (ℕ → Val) → Prop := fun i e =>
        ∃ hi : i ≤ N, e rA' = valOfDyadicMat A' ∧ e rE = valOfNat (2 * matMaxExp A) ∧
          e rAcc = valOfInt (prefSum i hi)
      have hE2 : DetSpec (.assign rE (.add (.var rE) (.var rE)))
          (fun e => e rA' = valOfDyadicMat A' ∧ e rN = valOfNat N ∧
            e rAcc = valOfInt 0 ∧ e rE = valOfNat (matMaxExp A))
          (fun _ e' => OuterInv 0 e' ∧ e' rN = valOfNat N) (fun _ => 4 * b + 8) := by
        refine detSpec_weaken (detSpec_assign_const rE _ _ (fun _ => valOfNat (2 * matMaxExp A))
          (4 * b + 8)
          (fun e ⟨_, _, _, hE⟩ => by
            have := (evalExpr_add_nat e (.var rE) (.var rE) (matMaxExp A) (matMaxExp A) hE hE).1
            rw [this]; congr 1; omega)
          (fun e ⟨_, _, _, hE⟩ => by
            rw [(evalExpr_add_nat e (.var rE) (.var rE) (matMaxExp A) (matMaxExp A) hE hE).2]
            simp only [evalExpr, hE, bitLen_valOfNat]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hA', hN, hAcc, _⟩ he' _
        exact ⟨⟨Nat.zero_le N, by rw [he', envSet_ne _ (by omega)]; exact hA',
          by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; simpa [prefSum] using hAcc⟩,
          by rw [he', envSet_ne _ (by omega)]; exact hN⟩
      set bodyJ : DetProg :=
        .assign rX (.get (.var rRow) (.var rJ)) ;;
        .assign rAcc (.add (.var rAcc)
          (.add (.mul (.get (.var rX) (.const 0)) (.get (.var rX) (.const 0)))
                (.mul (.get (.var rX) (.const 1)) (.get (.var rX) (.const 1)))))
      set bodyI : DetProg :=
        .assign rRow (.get (.var rA') (.var rI)) ;;
        progFor rJ rN bodyJ
      have hForI := detSpec_for rI rN N bodyI OuterInv B_outer (by omega)
        (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
        (by simp [bodyI, bodyJ, progFor_mods, Stmt.mods]; omega)
        (fun i e v ⟨hi, hA', hE, hAcc⟩ => ⟨hi,
          by rw [envSet_ne _ (by omega)]; exact hA',
          by rw [envSet_ne _ (by omega)]; exact hE,
          by rw [envSet_ne _ (by omega)]; exact hAcc⟩)
        (fun i hi => by
          set iF : Fin N := ⟨i, hi⟩
          have his : i.size ≤ N := le_trans (nat_size_le_self i) (le_of_lt hi)
          set jSum : ∀ j, j ≤ N → ℤ := fun j hj =>
            prefSum i (le_of_lt hi) +
              ∑ t : Fin j, ((A' iF ⟨t.val, lt_of_lt_of_le t.isLt hj⟩).re *
                  (A' iF ⟨t.val, lt_of_lt_of_le t.isLt hj⟩).re +
                (A' iF ⟨t.val, lt_of_lt_of_le t.isLt hj⟩).im *
                  (A' iF ⟨t.val, lt_of_lt_of_le t.isLt hj⟩).im)
          have hG1 : DetSpec (.assign rRow (.get (.var rA') (.var rI)))
              (fun e => OuterInv i e ∧ e rI = valOfNat i ∧ e rN = valOfNat N)
              (fun _ e' => (∃ hj : 0 ≤ N, e' rA' = valOfDyadicMat A' ∧
                e' rE = valOfNat (2 * matMaxExp A) ∧
                e' rRow = valOfFinVec valOfDyadicC (A' iF) ∧
                e' rAcc = valOfInt (jSum 0 hj)) ∧ e' rN = valOfNat N)
              (fun _ => 2 * M_al + 2 * N + 6) := by
            refine detSpec_weaken (detSpec_assign_const rRow _ _
              (fun _ => valOfFinVec valOfDyadicC (A' iF)) (2 * M_al + 2 * N + 6)
              (fun e ⟨⟨_, hA', _, _⟩, hI, _⟩ =>
                (evalExpr_get_valOfDyadicMat A' e (.var rA') (.var rI) hi hA' hI).1)
              (fun e ⟨⟨_, hA', _, _⟩, hI, _⟩ => by
                rw [(evalExpr_get_valOfDyadicMat A' e (.var rA') (.var rI) hi hA' hI).2]
                simp only [evalExpr, hA', hI, bitLen_valOfNat]; omega))
              (fun _ h => h) ?_ (fun _ _ => le_rfl)
            intro e e' ⟨⟨hi', hA', hE, hAcc⟩, _, hN⟩ he' _
            exact ⟨⟨Nat.zero_le N, by rw [he', envSet_ne _ (by omega)]; exact hA',
              by rw [he', envSet_ne _ (by omega)]; exact hE, by rw [he', envSet_self],
              by rw [he', envSet_ne _ (by omega)]; simpa [jSum] using hAcc⟩,
              by rw [he', envSet_ne _ (by omega)]; exact hN⟩
          set InnerInv : ℕ → (ℕ → Val) → Prop := fun j e =>
            ∃ hj : j ≤ N, e rA' = valOfDyadicMat A' ∧ e rE = valOfNat (2 * matMaxExp A) ∧
              e rRow = valOfFinVec valOfDyadicC (A' iF) ∧ e rAcc = valOfInt (jSum j hj)
          have hForJ := detSpec_for rJ rN N bodyJ InnerInv B_in (by omega)
            (by simp [bodyJ, Stmt.mods]; omega) (by simp [bodyJ, Stmt.mods]; omega)
            (fun j e v ⟨hj, hA', hE, hRw, hAcc⟩ => ⟨hj,
              by rw [envSet_ne _ (by omega)]; exact hA',
              by rw [envSet_ne _ (by omega)]; exact hE,
              by rw [envSet_ne _ (by omega)]; exact hRw,
              by rw [envSet_ne _ (by omega)]; exact hAcc⟩)
            (fun j hj => by
              set jF : Fin N := ⟨j, hj⟩
              set x := A' iF jF
              have hjs : j.size ≤ N := le_trans (nat_size_le_self j) (le_of_lt hj)
              have hxb : x.coordBitLen ≤ 2 * b := le_trans (A'.coordBitLen_le_maxBitLen iF jF) hA'b
              have hxr : x.re.natAbs.size + 1 ≤ 2 * b := le_trans (dyadicC_re_size_le x) hxb
              have hxi : x.im.natAbs.size + 1 ≤ 2 * b := le_trans (dyadicC_im_size_le x) hxb
              have hLx : (valOfDyadicC x).bitLen ≤ 6 * b + 7 := by
                have := bitLen_valOfDyadicC_le x; omega
              have hj_s : (jSum j (le_of_lt hj)).natAbs.size ≤ 2 * N.size + 4 * b + 3 := by
                have h1 : (prefSum i (le_of_lt hi)).natAbs.size ≤ 2 * N.size + 4 * b + 1 := by
                  have h := sum_fin_natAbs_size_le
                    (fun t : Fin i => rowSum ⟨t.val, lt_trans t.isLt hi⟩)
                    (w := N.size + 4 * b + 1) (fun t => hRowSum_s _)
                  have his' : i.size ≤ N.size := nat_size_mono (le_of_lt hi)
                  dsimp only [prefSum]; omega
                have h2 : (∑ t : Fin j, ((A' iF ⟨t.val, lt_trans t.isLt hj⟩).re *
                    (A' iF ⟨t.val, lt_trans t.isLt hj⟩).re +
                  (A' iF ⟨t.val, lt_trans t.isLt hj⟩).im *
                    (A' iF ⟨t.val, lt_trans t.isLt hj⟩).im)).natAbs.size ≤ N.size + 4 * b + 1 := by
                  have h := sum_fin_natAbs_size_le
                    (fun t : Fin j => ((A' iF ⟨t.val, lt_trans t.isLt hj⟩).re *
                        (A' iF ⟨t.val, lt_trans t.isLt hj⟩).re +
                      (A' iF ⟨t.val, lt_trans t.isLt hj⟩).im *
                        (A' iF ⟨t.val, lt_trans t.isLt hj⟩).im))
                    (w := 4 * b + 1) (fun t => by
                      set tF : Fin N := ⟨t.val, lt_trans t.isLt hj⟩
                      have htb := le_trans (A'.coordBitLen_le_maxBitLen iF tF) hA'b
                      have hr' := le_trans (dyadicC_re_size_le (A' iF tF)) htb
                      have hi' := le_trans (dyadicC_im_size_le (A' iF tF)) htb
                      have hs := int_natAbs_add_size_le ((A' iF tF).re * (A' iF tF).re)
                        ((A' iF tF).im * (A' iF tF).im)
                      have hm1 := int_natAbs_mul_size_le (A' iF tF).re (A' iF tF).re
                      have hm2 := int_natAbs_mul_size_le (A' iF tF).im (A' iF tF).im
                      omega)
                  have hjs' : j.size ≤ N.size := nat_size_mono (le_of_lt hj)
                  omega
                have h3 := int_natAbs_add_size_le (prefSum i (le_of_lt hi))
                  (∑ t : Fin j, ((A' iF ⟨t.val, lt_trans t.isLt hj⟩).re *
                      (A' iF ⟨t.val, lt_trans t.isLt hj⟩).re +
                    (A' iF ⟨t.val, lt_trans t.isLt hj⟩).im *
                      (A' iF ⟨t.val, lt_trans t.isLt hj⟩).im))
                dsimp only [jSum]; omega
              have hD6 : 6 * D ≤ D ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
              have hProd : ∀ a : ℕ, a + 1 ≤ 2 * b → (a + 2) * (a + 2) ≤ 4 * D ^ 2 := by
                intro a ha
                have : (a + 2) * (a + 2) ≤ (2 * D) * (2 * D) :=
                  Nat.mul_le_mul (by dsimp only [D]; omega) (by dsimp only [D]; omega)
                linarith
              have hJ1 : DetSpec (.assign rX (.get (.var rRow) (.var rJ)))
                  (fun e => InnerInv j e ∧ e rJ = valOfNat j ∧ e rN = valOfNat N)
                  (fun _ e' => InnerInv j e' ∧ e' rX = valOfDyadicC x)
                  (fun _ => 2 * R_al + 2 * N + 6) := by
                refine detSpec_weaken (detSpec_assign_const rX _ _
                  (fun _ => valOfDyadicC x) (2 * R_al + 2 * N + 6)
                  (fun e ⟨⟨_, _, _, hRw, _⟩, hJ, _⟩ =>
                    (evalExpr_get_valOfFinVec valOfDyadicC (A' iF) e (.var rRow) (.var rJ) hj hRw hJ).1)
                  (fun e ⟨⟨_, _, _, hRw, _⟩, hJ, _⟩ => by
                    rw [(evalExpr_get_valOfFinVec valOfDyadicC (A' iF) e (.var rRow) (.var rJ) hj hRw hJ).2]
                    have := hRowA'_bl iF; simp only [evalExpr, hRw, hJ, bitLen_valOfNat]; omega))
                  (fun _ h => h) ?_ (fun _ _ => le_rfl)
                intro e e' ⟨⟨hj', hA', hE, hRw, hAcc⟩, _, _⟩ he' _
                exact ⟨⟨hj', by rw [he', envSet_ne _ (by omega)]; exact hA',
                  by rw [he', envSet_ne _ (by omega)]; exact hE,
                  by rw [he', envSet_ne _ (by omega)]; exact hRw,
                  by rw [he', envSet_ne _ (by omega)]; exact hAcc⟩, by rw [he', envSet_self]⟩
              have hJ2 : DetSpec
                  (.assign rAcc (.add (.var rAcc)
                    (.add (.mul (.get (.var rX) (.const 0)) (.get (.var rX) (.const 0)))
                          (.mul (.get (.var rX) (.const 1)) (.get (.var rX) (.const 1))))))
                  (fun e => InnerInv j e ∧ e rX = valOfDyadicC x)
                  (fun _ e' => InnerInv (j + 1) e')
                  (fun _ => 24 * D ^ 2) := by
                refine detSpec_weaken (detSpec_assign_const rAcc _
                  (fun e => InnerInv j e ∧ e rX = valOfDyadicC x)
                  (fun _ => valOfInt (jSum (j + 1) hj)) (24 * D ^ 2) ?_ ?_)
                  (fun _ h => h) ?_ (fun _ _ => le_rfl)
                · intro e ⟨⟨hj', _, _, _, hAcc⟩, hX⟩
                  have hAcc' : e rAcc = valOfInt (jSum j (le_of_lt hj)) := hAcc
                  obtain ⟨g1, _⟩ := evalExpr_get_valOfDyadicC_0 e (.var rX) x hX
                  obtain ⟨g2, _⟩ := evalExpr_get_valOfDyadicC_1 e (.var rX) x hX
                  obtain ⟨m1, _⟩ := evalExpr_mul_int e _ _ x.re x.re g1 g1
                  obtain ⟨m2, _⟩ := evalExpr_mul_int e _ _ x.im x.im g2 g2
                  obtain ⟨sa, _⟩ := evalExpr_add_int e _ _ _ _ m1 m2
                  obtain ⟨ad, _⟩ := evalExpr_add_int e (.var rAcc) _ _ _ hAcc' sa
                  rw [ad]; congr 1
                  dsimp only [jSum, x, jF]
                  rw [Fin.sum_univ_castSucc]
                  simp only [Fin.val_last, Fin.val_castSucc]
                  ring
                · intro e ⟨⟨hj', _, _, _, hAcc⟩, hX⟩
                  have hAcc' : e rAcc = valOfInt (jSum j (le_of_lt hj)) := hAcc
                  obtain ⟨g1, cg1⟩ := evalExpr_get_valOfDyadicC_0 e (.var rX) x hX
                  obtain ⟨g2, cg2⟩ := evalExpr_get_valOfDyadicC_1 e (.var rX) x hX
                  obtain ⟨m1, cm1⟩ := evalExpr_mul_int e _ _ x.re x.re g1 g1
                  obtain ⟨m2, cm2⟩ := evalExpr_mul_int e _ _ x.im x.im g2 g2
                  obtain ⟨sa, csa⟩ := evalExpr_add_int e _ _ _ _ m1 m2
                  rw [(evalExpr_add_int e (.var rAcc) _ _ _ hAcc' sa).2, csa, cm1, cm2, cg1, cg2]
                  simp only [evalExpr, hAcc', hX, bitLen_valOfInt]
                  have hp1 := hProd _ hxr; have hp2 := hProd _ hxi
                  have hm1 := int_natAbs_mul_size_le x.re x.re
                  have hm2 := int_natAbs_mul_size_le x.im x.im
                  have hsa := int_natAbs_add_size_le (x.re * x.re) (x.im * x.im)
                  omega
                · intro e e' ⟨⟨hj', hA', hE, hRw, _⟩, _⟩ he' _
                  exact ⟨hj, by rw [he', envSet_ne _ (by omega)]; exact hA',
                    by rw [he', envSet_ne _ (by omega)]; exact hE,
                    by rw [he', envSet_ne _ (by omega)]; exact hRw, by rw [he', envSet_self]⟩
              exact detSpec_seq_const hJ1 hJ2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
          have hStepEq : jSum N le_rfl = prefSum (i + 1) hi := by
            dsimp only [jSum, prefSum, rowSum]; rw [Fin.sum_univ_castSucc]; rfl
          exact detSpec_seq_const hG1 hForJ (fun _ _ _ hp _ => hp)
            (fun _ _ _ _ _ ⟨⟨hj', hA', hE, _, hAcc⟩, _, _⟩ _ _ => ⟨hi, hA', hE, by rwa [hStepEq] at hAcc⟩))
      have hFinEq : prefSum N le_rfl = outD.re :=
        Finset.sum_congr rfl fun _ _ => rfl
      have s2 : DetSpec _ _ (fun _ e' => e' rAcc = valOfInt outD.re ∧ e' rE = valOfNat outD.e) _ :=
        detSpec_seq_const hE2 hForI (fun _ _ _ hp _ => hp)
          (fun _ _ _ _ _ ⟨⟨_, _, hE, hAcc⟩, _, _⟩ _ _ => ⟨by rwa [hFinEq] at hAcc, hE⟩)
      have s1 := detSpec_seq_const hE1 s2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      exact s1 env hP
    · intro env ⟨hP, hcond⟩
      have hN0 : N = 0 := by
        simp only [evalExpr, hP.2.1, valOfNat, Val.toBool_int] at hcond
        have : ¬ ((N : ℤ) ≠ 0) := of_decide_eq_false hcond
        omega
      have hF : DetSpec .skip PreIte
          (fun _ e' => e' rAcc = valOfInt outD.re ∧ e' rE = valOfNat outD.e) (fun _ => 1) := by
        refine detSpec_weaken (detSpec_skip _) (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨_, _, hAcc, hE⟩ he' _
        rw [he']
        subst hN0
        simpa [outD, matFnormSqD, matMaxExp] using And.intro hAcc hE
      exact hF env hP
  have hI1 : DetSpec (.assign rA (.var aReg))
      (fun e => e aReg = valOfDyadicMat A) (fun e e' => e' = envSet e rA (valOfDyadicMat A))
      (fun _ => M_in) :=
    detSpec_assign_const rA _ _ (fun _ => valOfDyadicMat A) M_in
      (fun e h => by simp [evalExpr, h]) (fun e h => by simp [evalExpr, h]; exact hLenA)
  have hAl : DetSpec (progMatAlignD rA rA' (base + 9))
      (fun e => e rA = valOfDyadicMat A) (fun _ e' => e' rA' = valOfDyadicMat A')
      (fun _ => costMatAlignD N b) :=
    progMatAlignD_spec rA rA' (base + 9) N A
  have hI2 : DetSpec (.assign rN (.len (.var rA')))
      (fun e => e rA' = valOfDyadicMat A') (fun e e' => e' = envSet e rN (valOfNat N))
      (fun _ => 2 * M_al) :=
    detSpec_assign_const rN _ _ (fun _ => valOfNat N) (2 * M_al)
      (fun e h => (evalExpr_len_valOfDyadicMat A' e (.var rA') h).1)
      (fun e h => by
        rw [(evalExpr_len_valOfDyadicMat A' e (.var rA') h).2]; simp only [evalExpr, h]; omega)
  have hI3 : DetSpec (.assign rAcc (.const 0))
      (fun e => e rA' = valOfDyadicMat A' ∧ e rN = valOfNat N)
      (fun e e' => e' = envSet e rAcc (valOfInt 0)) (fun _ => 2) :=
    detSpec_assign_const rAcc (.const 0) _ (fun _ => valOfInt 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hI4 : DetSpec (.assign rE (.const 0))
      (fun e => e rA' = valOfDyadicMat A' ∧ e rN = valOfNat N ∧ e rAcc = valOfInt 0)
      (fun _ e' => PreIte e') (fun _ => 2) := by
    refine detSpec_weaken (detSpec_assign_const rE (.const 0) _ (fun _ => valOfNat 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨hA', hN, hAcc⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hA',
      by rw [he', envSet_ne _ (by omega)]; exact hN,
      by rw [he', envSet_ne _ (by omega)]; exact hAcc, by rw [he', envSet_self]⟩
  have hFin : DetSpec (.assign dst (eTriple (.var rAcc) (.const 0) (.var rE)))
      (fun e => e rAcc = valOfInt outD.re ∧ e rE = valOfNat outD.e)
      (fun _ e' => e' dst = valOfDyadicC outD) (fun _ => 30 * D) := by
    refine detSpec_weaken (detSpec_assign_const dst _ _ (fun _ => valOfDyadicC outD) (30 * D)
      (fun e ⟨hAcc, hE⟩ => (evalExpr_eTriple e (.var rAcc) (.const 0) (.var rE) _ _ _ hAcc rfl hE).1)
      (fun e ⟨hAcc, hE⟩ => by
        rw [(evalExpr_eTriple e (.var rAcc) (.const 0) (.var rE) _ _ _ hAcc rfl hE).2]
        have hre := le_trans (dyadicC_re_size_le outD) hOut_b
        have hoes : outD.e.size ≤ 2 * b := h2Es
        simp only [evalExpr, hAcc, hE, bitLen_valOfInt, bitLen_valOfNat, Val.bitLen_int,
          Int.natAbs_zero, Nat.size_zero]
        dsimp only [D]; omega))
      (fun _ h => h) (fun _ e' _ hp _ => by rw [hp, envSet_self]) (fun _ _ => le_rfl)
  have s6 := detSpec_seq_const hIte hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s5 := detSpec_seq_const hI4 s6 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s4 := detSpec_seq_const hI3 s5
    (fun e e₁ ⟨hA', hN⟩ he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA',
      by rw [he₁, envSet_ne _ (by omega)]; exact hN, by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const hI2 s4
    (fun e e₁ hA' he₁ _ => ⟨by rw [he₁, envSet_ne _ (by omega)]; exact hA', by rw [he₁, envSet_self]⟩)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const hAl s3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 s2
    (fun _ _ _ he₁ _ => by rw [he₁, envSet_self]) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costMatFnormSqD costMatAlignD
  set N1 := N + 1
  set X1 := N1 * D
  set X2 := N1 ^ 2 * D
  set X3 := N1 ^ 3 * D
  set Y0 := D ^ 2
  set Y1 := N1 * D ^ 2
  set Y2 := N1 ^ 2 * D ^ 2
  have hD6 : 6 ≤ D := by omega
  have hN1_ge : 1 ≤ N1 := by omega
  have hX12 : X1 ≤ X2 := Nat.mul_le_mul_right D (Nat.le_self_pow (by decide) N1)
  have hX23 : X2 ≤ X3 := Nat.mul_le_mul_right D (Nat.pow_le_pow_right hN1_ge (by decide))
  have h6N_X1 : 6 * N1 ≤ X1 := by rw [mul_comm]; exact Nat.mul_le_mul_left N1 hD6
  have hD_X1 : D ≤ X1 := Nat.le_mul_of_pos_left D (by omega)
  have hRal : R_al ≤ 6 * X1 := by
    have h1 : N * (6 * b + 8) ≤ N * (6 * D) := Nat.mul_le_mul_left N (by dsimp only [D]; omega)
    have h2 : 1 ≤ 6 * D := by dsimp only [D]; omega
    have h3 : 6 * D + N * (6 * D) = 6 * X1 := by dsimp only [X1, N1]; ring
    dsimp only [R_al]; omega
  have hN1_sq : 1 + 2 * N + N * N = N1 ^ 2 := by dsimp only [N1]; ring
  have hMin : M_in ≤ 3 * X2 := by
    have h2 : 1 + 2 * N ≤ (1 + 2 * N) * (3 * D) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : N * N * (3 * b + 8) ≤ N * N * (3 * D) := Nat.mul_le_mul_left _ (by dsimp only [D]; omega)
    have h4 : (1 + 2 * N) * (3 * D) + N * N * (3 * D) = (1 + 2 * N + N * N) * (3 * D) := by ring
    have h5 : (1 + 2 * N + N * N) * (3 * D) = 3 * X2 := by rw [hN1_sq]; dsimp only [X2]; ring
    dsimp only [M_in]; omega
  have hMal : M_al ≤ 6 * X2 := by
    have h2 : 1 + 2 * N ≤ (1 + 2 * N) * (6 * D) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : N * N * (6 * b + 8) ≤ N * N * (6 * D) := Nat.mul_le_mul_left _ (by dsimp only [D]; omega)
    have h4 : (1 + 2 * N) * (6 * D) + N * N * (6 * D) = (1 + 2 * N + N * N) * (6 * D) := by ring
    have h5 : (1 + 2 * N + N * N) * (6 * D) = 6 * X2 := by rw [hN1_sq]; dsimp only [X2]; ring
    dsimp only [M_al]; omega
  have hBin : B_in ≤ 18 * X1 + 24 * Y0 := by
    have hEq : B_in = 1 + (2 * R_al + 2 * N + 6) + 24 * Y0 := rfl
    omega
  have hForJ : B_forJ ≤ 32 * X2 + 24 * Y1 := by
    dsimp only [B_forJ]
    have h1 : (5 * N.size + 17) + (1 + B_in + (2 * N.size + 10)) ≤ 26 * X1 + 24 * Y0 := by omega
    have h2 : N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10))) ≤ 26 * X2 + 24 * Y1 := by
      calc N * ((5 * N.size + 17) + (1 + B_in + (2 * N.size + 10)))
          ≤ N1 * (26 * X1 + 24 * Y0) := Nat.mul_le_mul (by omega) h1
        _ = 26 * X2 + 24 * Y1 := by dsimp only [X1, X2, Y0, Y1]; ring
    omega
  have hOut : B_outer ≤ 50 * X2 + 24 * Y1 := by dsimp only [B_outer]; omega
  have hForI_bd : B_forI ≤ 70 * X3 + 24 * Y2 := by
    dsimp only [B_forI]
    have h1 : (5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10)) ≤ 58 * X2 + 24 * Y1 := by omega
    have h2 : N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10))) ≤ 58 * X3 + 24 * Y2 := by
      calc N * ((5 * N.size + 17) + (1 + B_outer + (2 * N.size + 10)))
          ≤ N1 * (58 * X2 + 24 * Y1) := Nat.mul_le_mul (by omega) h1
        _ = 58 * X3 + 24 * Y2 := by dsimp only [X2, X3, Y1, Y2]; ring
    omega
  have hBe : B_e ≤ 50 * X2 := by dsimp only [B_e]; omega
  have hmax : max (1 + B_e + (1 + (4 * b + 8) + B_forI)) 1 =
      1 + B_e + (1 + (4 * b + 8) + B_forI) := max_eq_left (by omega)
  have hAlBd : 650 * N1 ^ 3 * (b + 4) ≤ 650 * X3 := by
    calc 650 * N1 ^ 3 * (b + 4) = 650 * (N1 ^ 3 * (b + 4)) := by ring
      _ ≤ 650 * X3 := Nat.mul_le_mul_left 650 (Nat.mul_le_mul_left _ (by dsimp only [D]; omega))
  rw [hmax, show 900 * (N + 1) ^ 3 * (b + N.size + 6) + 100 * (N + 1) ^ 2 * (b + N.size + 6) ^ 2 =
      900 * X3 + 100 * Y2 by dsimp only [X3, Y2, N1, D]; ring]
  omega

/-! ### Section 7: Certified zero-GCD `BitWhile` approximation of `2 sin(π / 6434)` -/

lemma evalExpr_mul_nat (env : ℕ → Val) (e₁ e₂ : Expr) (a b : ℕ)
    (h₁ : (evalExpr env e₁).1 = valOfNat a) (h₂ : (evalExpr env e₂).1 = valOfNat b) :
    (evalExpr env (.mul e₁ e₂)).1 = valOfNat (a * b) ∧
    (evalExpr env (.mul e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfNat a).bitLen * (valOfNat b).bitLen := by
  simp [evalExpr, h₁, h₂, valOfNat]

lemma evalExpr_div_nat (env : ℕ → Val) (e₁ e₂ : Expr) (a b : ℕ)
    (h₁ : (evalExpr env e₁).1 = valOfNat a) (h₂ : (evalExpr env e₂).1 = valOfNat b) :
    (evalExpr env (.div e₁ e₂)).1 = valOfNat (a / b) ∧
    (evalExpr env (.div e₁ e₂)).2 = (evalExpr env e₁).2 + (evalExpr env e₂).2 +
      (valOfNat a).bitLen * (valOfNat b).bitLen := by
  simp only [evalExpr, h₁, h₂, valOfNat]
  exact ⟨rfl, trivial⟩

/-- Product of the first `m` odd integers: `∏_{j=0}^{m-1} (2j + 1)`. -/
def oddProd (m : ℕ) : ℕ :=
  ∏ j ∈ Finset.range m, (2 * j + 1)

@[simp] lemma oddProd_zero : oddProd 0 = 1 := by simp [oddProd]

lemma oddProd_succ (m : ℕ) : oddProd (m + 1) = oddProd m * (2 * m + 1) := by
  unfold oddProd; rw [Finset.prod_range_succ]

lemma oddProd_pos (m : ℕ) : 0 < oddProd m := by
  induction m with
  | zero => simp
  | succ m ih => rw [oddProd_succ]; exact Nat.mul_pos ih (by omega)

lemma oddProd_mono {a b : ℕ} (h : a ≤ b) : oddProd a ≤ oddProd b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [oddProd_succ]
    exact le_trans ih (Nat.le_mul_of_pos_right _ (by omega))

lemma dvd_oddProd {k m : ℕ} (hk : k < m) : (2 * k + 1) ∣ oddProd m :=
  Finset.dvd_prod_of_mem (fun j => 2 * j + 1) (Finset.mem_range.mpr hk)

lemma oddProd_size_le (m : ℕ) : (oddProd m).size ≤ m * (2 * m + 1).size + 1 := by
  induction m with
  | zero => simp [nat_size_one]
  | succ m ih =>
    rw [oddProd_succ]
    have hm := nat_size_mul_le (oddProd m) (2 * m + 1)
    have hmo : (2 * m + 1).size ≤ (2 * (m + 1) + 1).size := nat_size_mono (by omega)
    have hmul : m * (2 * m + 1).size ≤ m * (2 * (m + 1) + 1).size := Nat.mul_le_mul_left m hmo
    have hstep : (m + 1) * (2 * (m + 1) + 1).size =
        m * (2 * (m + 1) + 1).size + (2 * (m + 1) + 1).size := by ring
    omega

lemma factorial_size_le (m : ℕ) : (Nat.factorial m).size ≤ m * m.size + 1 := by
  induction m with
  | zero => simp [nat_size_one]
  | succ m ih =>
    rw [Nat.factorial_succ]
    have hm := nat_size_mul_le (m + 1) (Nat.factorial m)
    have hmo : m.size ≤ (m + 1).size := nat_size_mono (by omega)
    have hmul : m * m.size ≤ m * (m + 1).size := Nat.mul_le_mul_left m hmo
    have hstep : (m + 1) * (m + 1).size = m * (m + 1).size + (m + 1).size := by ring
    omega

/-- Common-denominator integer numerator for `CompilerMath.atanSumQ (1 / b) n`, scaled by
`oddProd (2 * K + 1) * b ^ (4 * K + 1)`. -/
def atanScaled (b K n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n,
    (-1 : ℤ) ^ k * ((oddProd (2 * K + 1) / (2 * k + 1) : ℕ) : ℤ) * ((b ^ (4 * K - 2 * k) : ℕ) : ℤ)

lemma atanScaled_rat (b K n : ℕ) (hb : 0 < b) (hn : n ≤ 2 * K + 1) :
    (atanScaled b K n : ℚ) / ((oddProd (2 * K + 1) : ℚ) * (b : ℚ) ^ (4 * K + 1)) =
      CompilerMath.atanSumQ (1 / (b : ℚ)) n := by
  unfold atanScaled CompilerMath.atanSumQ
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_lt : k < 2 * K + 1 := lt_of_lt_of_le (Finset.mem_range.mp hk) hn
  have hL_pos : (0 : ℚ) < (oddProd (2 * K + 1) : ℚ) := Nat.cast_pos.mpr (oddProd_pos _)
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hodd_pos : (0 : ℚ) < (2 * (k : ℚ) + 1) := by positivity
  have hdvd : oddProd (2 * K + 1) / (2 * k + 1) * (2 * k + 1) = oddProd (2 * K + 1) :=
    Nat.div_mul_cancel (dvd_oddProd hk_lt)
  have hdvdQ : ((oddProd (2 * K + 1) / (2 * k + 1) : ℕ) : ℚ) * (2 * (k : ℚ) + 1) =
      (oddProd (2 * K + 1) : ℚ) := by
    exact_mod_cast hdvd
  have hpow : b ^ (4 * K - 2 * k) * b ^ (2 * k + 1) = b ^ (4 * K + 1) := by
    rw [← pow_add]; congr 1; omega
  have hpowQ : (b : ℚ) ^ (4 * K - 2 * k) * (b : ℚ) ^ (2 * k + 1) = (b : ℚ) ^ (4 * K + 1) := by
    exact_mod_cast hpow
  push_cast
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_div]
  rw [div_eq_div_iff (mul_ne_zero hL_pos.ne' (pow_ne_zero _ hb_pos.ne'))
    (mul_ne_zero (pow_ne_zero _ hb_pos.ne') hodd_pos.ne')]
  calc (-1 : ℚ) ^ k * ↑(oddProd (2 * K + 1) / (2 * k + 1)) * (b : ℚ) ^ (4 * K - 2 * k) *
        ((b : ℚ) ^ (2 * k + 1) * (2 * (k : ℚ) + 1))
      = (-1 : ℚ) ^ k * (↑(oddProd (2 * K + 1) / (2 * k + 1)) * (2 * (k : ℚ) + 1)) *
        ((b : ℚ) ^ (4 * K - 2 * k) * (b : ℚ) ^ (2 * k + 1)) := by ring
    _ = (-1 : ℚ) ^ k * ((oddProd (2 * K + 1) : ℚ) * (b : ℚ) ^ (4 * K + 1)) := by
        rw [hdvdQ, hpowQ]; ring

lemma atanScaled_natAbs_le (b K n : ℕ) (hb : 1 ≤ b) :
    (atanScaled b K n).natAbs ≤ n * oddProd (2 * K + 1) * b ^ (4 * K) := by
  induction n with
  | zero => simp [atanScaled]
  | succ n ih =>
    unfold atanScaled
    rw [Finset.sum_range_succ]
    refine le_trans (Int.natAbs_add_le _ _) ?_
    have hterm : ((-1 : ℤ) ^ n * ((oddProd (2 * K + 1) / (2 * n + 1) : ℕ) : ℤ) *
        ((b ^ (4 * K - 2 * n) : ℕ) : ℤ)).natAbs ≤ oddProd (2 * K + 1) * b ^ (4 * K) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
        one_pow, one_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.pow_le_pow_right hb (Nat.sub_le _ _))
    have hstep : (n + 1) * oddProd (2 * K + 1) * b ^ (4 * K) =
        n * oddProd (2 * K + 1) * b ^ (4 * K) + oddProd (2 * K + 1) * b ^ (4 * K) := by ring
    change (atanScaled b K n).natAbs + _ ≤ _
    omega

/-- Exact common-denominator numerator of `CompilerMath.piLoQ K`. -/
def piNumZ (K : ℕ) : ℤ :=
  4 * (4 * atanScaled 5 K (2 * K) * ((239 ^ (4 * K + 1) : ℕ) : ℤ) -
       atanScaled 239 K (2 * K + 1) * ((5 ^ (4 * K + 1) : ℕ) : ℤ))

/-- Exact common-denominator positive integer denominator of `CompilerMath.piLoQ K`. -/
def piDenN (K : ℕ) : ℕ :=
  oddProd (2 * K + 1) * 5 ^ (4 * K + 1) * 239 ^ (4 * K + 1)

lemma piDenN_pos (K : ℕ) : 0 < piDenN K :=
  Nat.mul_pos (Nat.mul_pos (oddProd_pos _) (by positivity)) (by positivity)

lemma piNumZ_div_piDenN (K : ℕ) :
    (piNumZ K : ℚ) / (piDenN K : ℚ) = CompilerMath.piLoQ K := by
  have h5 := atanScaled_rat 5 K (2 * K) (by decide) (by omega)
  have h239 := atanScaled_rat 239 K (2 * K + 1) (by decide) le_rfl
  have h239_eq : CompilerMath.atanSumQ (1 / 239 : ℚ) (2 * K + 1) =
      CompilerMath.atanSumQ (1 / 239 : ℚ) (2 * K) +
        (1 / 239 : ℚ) ^ (4 * K + 1) / (4 * (K : ℚ) + 1) := by
    unfold CompilerMath.atanSumQ
    rw [Finset.sum_range_succ]
    have hev : (-1 : ℚ) ^ (2 * K) = 1 := by rw [pow_mul]; norm_num
    rw [hev, one_mul, show 2 * (2 * K) + 1 = 4 * K + 1 by ring]
    push_cast; ring
  have hLne : (oddProd (2 * K + 1) : ℚ) ≠ 0 := (Nat.cast_pos.mpr (oddProd_pos _)).ne'
  have h5ne : ((5 : ℚ) ^ (4 * K + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h239ne : ((239 : ℚ) ^ (4 * K + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold CompilerMath.piLoQ
  rw [← h239_eq]
  have h5' : CompilerMath.atanSumQ (1 / 5 : ℚ) (2 * K) =
      (atanScaled 5 K (2 * K) : ℚ) / ((oddProd (2 * K + 1) : ℚ) * (5 : ℚ) ^ (4 * K + 1)) := by
    simpa using h5.symm
  have h239' : CompilerMath.atanSumQ (1 / 239 : ℚ) (2 * K + 1) =
      (atanScaled 239 K (2 * K + 1) : ℚ) / ((oddProd (2 * K + 1) : ℚ) * (239 : ℚ) ^ (4 * K + 1)) := by
    simpa using h239.symm
  rw [h5', h239']
  unfold piNumZ piDenN
  push_cast
  field_simp [hLne, h5ne, h239ne]

lemma piNumZ_bounds {K : ℕ} (hK : 1 ≤ K) :
    0 < piNumZ K ∧ piNumZ K < 4 * (piDenN K : ℤ) := by
  have hpi := CompilerMath.piLoQ_bounds hK
  have h4 : Real.pi < 4 := Real.pi_lt_four
  have hd_pos : (0 : ℝ) < (piDenN K : ℝ) := Nat.cast_pos.mpr (piDenN_pos K)
  have hcast : (CompilerMath.piLoQ K : ℝ) = (piNumZ K : ℝ) / (piDenN K : ℝ) := by
    rw [← piNumZ_div_piDenN K]; push_cast; rfl
  rw [hcast] at hpi
  have hlo : (0 : ℝ) < (piNumZ K : ℝ) := (div_pos_iff_of_pos_right hd_pos).mp hpi.2.2
  have hhi : (piNumZ K : ℝ) < 4 * (piDenN K : ℝ) := by
    have : (piNumZ K : ℝ) / (piDenN K : ℝ) < 4 := lt_of_le_of_lt hpi.1 h4
    exact (div_lt_iff₀ hd_pos).mp this
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- Common-denominator integer numerator for `CompilerMath.sinSumQ (xN / xD) n`, scaled by
`xD ^ (4 * K - 1) * (4 * K - 1)!`. -/
def sinScaled (xN : ℤ) (xD K n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n,
    (-1 : ℤ) ^ k * xN ^ (2 * k + 1) * ((xD ^ (4 * K - 2 - 2 * k) : ℕ) : ℤ) *
      ((Nat.factorial (4 * K - 1) / Nat.factorial (2 * k + 1) : ℕ) : ℤ)

/-- Common-denominator positive integer denominator `xD ^ (4 * K - 1) * (4 * K - 1)!`. -/
def sinDenN (xD K : ℕ) : ℕ :=
  xD ^ (4 * K - 1) * Nat.factorial (4 * K - 1)

lemma sinDenN_pos {xD : ℕ} (hxD : 0 < xD) (K : ℕ) : 0 < sinDenN xD K :=
  Nat.mul_pos (Nat.pow_pos hxD) (Nat.factorial_pos _)

lemma sinScaled_rat (xN : ℤ) (xD K n : ℕ) (hK : 1 ≤ K) (hxD : 0 < xD) (hn : n ≤ 2 * K) :
    (sinScaled xN xD K n : ℚ) / (sinDenN xD K : ℚ) =
      CompilerMath.sinSumQ ((xN : ℚ) / (xD : ℚ)) n := by
  unfold sinScaled sinDenN CompilerMath.sinSumQ
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_lt : k < 2 * K := lt_of_lt_of_le (Finset.mem_range.mp hk) hn
  have hxD_pos : (0 : ℚ) < (xD : ℚ) := Nat.cast_pos.mpr hxD
  have hF_pos : (0 : ℚ) < (Nat.factorial (4 * K - 1) : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfk_pos : (0 : ℚ) < (Nat.factorial (2 * k + 1) : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdvd : Nat.factorial (4 * K - 1) / Nat.factorial (2 * k + 1) * Nat.factorial (2 * k + 1) =
      Nat.factorial (4 * K - 1) :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  have hdvdQ : ((Nat.factorial (4 * K - 1) / Nat.factorial (2 * k + 1) : ℕ) : ℚ) *
      (Nat.factorial (2 * k + 1) : ℚ) = (Nat.factorial (4 * K - 1) : ℚ) := by
    exact_mod_cast hdvd
  have hpow : xD ^ (4 * K - 2 - 2 * k) * xD ^ (2 * k + 1) = xD ^ (4 * K - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpowQ : (xD : ℚ) ^ (4 * K - 2 - 2 * k) * (xD : ℚ) ^ (2 * k + 1) = (xD : ℚ) ^ (4 * K - 1) := by
    exact_mod_cast hpow
  push_cast
  rw [div_pow, mul_div_assoc', div_div]
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hxD_pos.ne') hF_pos.ne')
    (mul_ne_zero (pow_ne_zero _ hxD_pos.ne') hfk_pos.ne')]
  calc (-1 : ℚ) ^ k * (xN : ℚ) ^ (2 * k + 1) * (xD : ℚ) ^ (4 * K - 2 - 2 * k) *
        ↑(Nat.factorial (4 * K - 1) / Nat.factorial (2 * k + 1)) *
        ((xD : ℚ) ^ (2 * k + 1) * (Nat.factorial (2 * k + 1) : ℚ))
      = (-1 : ℚ) ^ k * (xN : ℚ) ^ (2 * k + 1) *
        ((xD : ℚ) ^ (4 * K - 2 - 2 * k) * (xD : ℚ) ^ (2 * k + 1)) *
        (↑(Nat.factorial (4 * K - 1) / Nat.factorial (2 * k + 1)) * (Nat.factorial (2 * k + 1) : ℚ)) := by
          ring
    _ = (-1 : ℚ) ^ k * (xN : ℚ) ^ (2 * k + 1) *
        ((xD : ℚ) ^ (4 * K - 1) * (Nat.factorial (4 * K - 1) : ℚ)) := by
          rw [hpowQ, hdvdQ]; ring

lemma sinScaled_natAbs_le (xN : ℤ) (xD K n : ℕ) (hK : 1 ≤ K)
    (hxN : xN.natAbs ≤ xD) (hn : n ≤ 2 * K) :
    (sinScaled xN xD K n).natAbs ≤ n * sinDenN xD K := by
  induction n with
  | zero => simp [sinScaled]
  | succ n ih =>
    unfold sinScaled
    rw [Finset.sum_range_succ]
    refine le_trans (Int.natAbs_add_le _ _) ?_
    have hterm : ((-1 : ℤ) ^ n * xN ^ (2 * n + 1) * ((xD ^ (4 * K - 2 - 2 * n) : ℕ) : ℤ) *
        ((Nat.factorial (4 * K - 1) / Nat.factorial (2 * n + 1) : ℕ) : ℤ)).natAbs ≤
        sinDenN xD K := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
        Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      have hp1 : xN.natAbs ^ (2 * n + 1) ≤ xD ^ (2 * n + 1) := Nat.pow_le_pow_left hxN _
      have hp2 : xN.natAbs ^ (2 * n + 1) * xD ^ (4 * K - 2 - 2 * n) ≤ xD ^ (4 * K - 1) := by
        calc xN.natAbs ^ (2 * n + 1) * xD ^ (4 * K - 2 - 2 * n)
            ≤ xD ^ (2 * n + 1) * xD ^ (4 * K - 2 - 2 * n) := Nat.mul_le_mul_right _ hp1
          _ = xD ^ (4 * K - 1) := by rw [← pow_add]; congr 1; omega
      exact Nat.mul_le_mul hp2 (Nat.div_le_self _ _)
    have hih := ih (by omega)
    have hstep : (n + 1) * sinDenN xD K = n * sinDenN xD K + sinDenN xD K := by ring
    change (sinScaled xN xD K n).natAbs + _ ≤ _
    omega

lemma int_ediv_eq_rat_floor (a : ℤ) {d : ℕ} (hd : 0 < d) :
    a / (d : ℤ) = ((a : ℚ) / (d : ℚ)).floor := by
  set q : ℚ := (a : ℚ) / (d : ℚ)
  set f : ℤ := q.floor
  have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hf1 : (f : ℚ) ≤ q := Int.floor_le q
  have hf2 : q < (f : ℚ) + 1 := Int.lt_floor_add_one q
  have hf1' : (f : ℚ) * (d : ℚ) ≤ (a : ℚ) := (le_div_iff₀ hdQ).mp hf1
  have hf2' : (a : ℚ) < ((f : ℚ) + 1) * (d : ℚ) := (div_lt_iff₀ hdQ).mp hf2
  have hf1Z : f * (d : ℤ) ≤ a := by exact_mod_cast hf1'
  have hf2Z : a < (f + 1) * (d : ℤ) := by exact_mod_cast hf2'
  have hmod_nn : (0 : ℤ) ≤ a % (d : ℤ) := Int.emod_nonneg a (Int.natCast_ne_zero.mpr hd.ne')
  have hmod_lt : a % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos a (Int.natCast_pos.mpr hd)
  have heq : (d : ℤ) * (a / (d : ℤ)) + a % (d : ℤ) = a := Int.mul_ediv_add_emod a (d : ℤ)
  have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  nlinarith

lemma twoSinNum_eq_ediv (p : ℕ) :
    let K := p + 6
    let xN := piNumZ K
    let xD := 6434 * piDenN K
    ((2 * sinScaled xN xD K (2 * K)) * (2 : ℤ) ^ (p + 20)) / (sinDenN xD K : ℤ) =
      CompilerMath.twoSinNum p := by
  intro K xN xD
  have hd : 0 < sinDenN xD K := sinDenN_pos (Nat.mul_pos (by decide) (piDenN_pos K)) K
  rw [int_ediv_eq_rat_floor _ hd]
  unfold CompilerMath.twoSinNum CompilerMath.twoSinQ CompilerMath.twoSinExp
  congr 1
  have hpi : (xN : ℚ) / (xD : ℚ) = CompilerMath.piLoQ K / 6434 := by
    dsimp only [xN, xD]
    rw [← piNumZ_div_piDenN K]
    push_cast
    ring
  have hsin := sinScaled_rat xN xD K (2 * K) (by omega)
    (Nat.mul_pos (by decide) (piDenN_pos K)) le_rfl
  rw [← hpi, ← hsin]
  push_cast
  ring

/-! #### Certified integer helper subroutines for `progApproxTwoSin` -/

/-- Compute `oddProd m = ∏_{j=0}^{m-1} (2j + 1)`. Uses 4 scratch registers `[base, base + 4)`. -/
def progOddProd (mReg dst base : ℕ) : DetProg :=
  let rM := base
  let rAcc := base + 1
  let rOdd := base + 2
  let rI := base + 3
  .assign rM (.var mReg) ;;
  .assign rAcc (.const 1) ;;
  .assign rOdd (.const 1) ;;
  progFor rI rM (
    .assign rAcc (.mul (.var rAcc) (.var rOdd)) ;;
    .assign rOdd (.add (.var rOdd) (.const 2))
  ) ;;
  .assign dst (.var rAcc)

lemma progOddProd_mods (mReg dst base : ℕ) :
    ∀ r ∈ (progOddProd mReg dst base).mods, r = dst ∨ InBlock r base 4 := by
  intro r hr
  simp only [progOddProd, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, or_false] at hr
  rcases hr with rfl | rfl | rfl | (rfl | rfl | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progOddProd`. -/
def costOddProd (m : ℕ) : ℕ :=
  50 * (m + 1) * ((oddProd m).size + (2 * m + 1).size + 6) ^ 2

theorem progOddProd_spec (mReg dst base m : ℕ) :
    DetSpec (progOddProd mReg dst base)
      (fun env => env mReg = valOfNat m)
      (fun _ env' => env' dst = valOfNat (oddProd m))
      (fun _ => costOddProd m) := by
  unfold progOddProd
  set rM := base; set rAcc := base + 1; set rOdd := base + 2; set rI := base + 3
  set M := (oddProd m).size + (2 * m + 1).size + 6
  have hM6 : 6 ≤ M := by omega
  have hms : m.size ≤ (2 * m + 1).size := nat_size_mono (by omega)
  have hM_sq : 6 * M ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right M hM6
  set Inv : ℕ → (ℕ → Val) → Prop := fun k e =>
    k ≤ m ∧ e rAcc = valOfNat (oddProd k) ∧ e rOdd = valOfNat (2 * k + 1)
  set body : DetProg :=
    .assign rAcc (.mul (.var rAcc) (.var rOdd)) ;;
    .assign rOdd (.add (.var rOdd) (.const 2))
  have hFor := detSpec_for rI rM m body Inv (5 * M ^ 2) (by omega)
    (by simp [body, Stmt.mods]; omega) (by simp [body, Stmt.mods]; omega)
    (fun k e v ⟨hk, hA, hO⟩ => ⟨hk, by rw [envSet_ne _ (by omega)]; exact hA,
      by rw [envSet_ne _ (by omega)]; exact hO⟩)
    (fun k hk => by
      have ha_s : (oddProd k).size ≤ (oddProd m).size := nat_size_mono (oddProd_mono (le_of_lt hk))
      have ho_s : (2 * k + 1).size ≤ (2 * m + 1).size := nat_size_mono (by omega)
      have h1 : DetSpec (.assign rAcc (.mul (.var rAcc) (.var rOdd)))
          (fun e => Inv k e ∧ e rI = valOfNat k ∧ e rM = valOfNat m)
          (fun _ e' => e' rAcc = valOfNat (oddProd (k + 1)) ∧ e' rOdd = valOfNat (2 * k + 1))
          (fun _ => 3 * M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rAcc _ _ (fun _ => valOfNat (oddProd (k + 1))) (3 * M ^ 2)
          (fun e ⟨⟨_, hA, hO⟩, _, _⟩ => by
            rw [(evalExpr_mul_nat e (.var rAcc) (.var rOdd) _ _ hA hO).1, ← oddProd_succ])
          (fun e ⟨⟨_, hA, hO⟩, _, _⟩ => by
            rw [(evalExpr_mul_nat e (.var rAcc) (.var rOdd) _ _ hA hO).2]
            simp only [evalExpr, hA, hO, bitLen_valOfNat]
            have hp : ((oddProd k).size + 2) * ((2 * k + 1).size + 2) ≤ M ^ 2 := by
              rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
            omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, _, hO⟩, _, _⟩ he' _
        exact ⟨by rw [he', envSet_self], by rw [he', envSet_ne _ (by omega)]; exact hO⟩
      have h2 : DetSpec (.assign rOdd (.add (.var rOdd) (.const 2)))
          (fun e => e rAcc = valOfNat (oddProd (k + 1)) ∧ e rOdd = valOfNat (2 * k + 1))
          (fun _ e' => Inv (k + 1) e') (fun _ => M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rOdd _ _ (fun _ => valOfNat (2 * (k + 1) + 1)) (M ^ 2)
          (fun e ⟨_, hO⟩ => by
            have h2c : (evalExpr e (.const 2)).1 = valOfNat 2 := rfl
            rw [(evalExpr_add_nat e (.var rOdd) (.const 2) _ _ hO h2c).1]; congr 1)
          (fun e ⟨_, hO⟩ => by
            have h2c : (evalExpr e (.const 2)).1 = valOfNat 2 := rfl
            have h2s : (2 : ℕ).size = 2 := nat_size_two
            have h2a : (2 : ℤ).natAbs = 2 := rfl
            rw [(evalExpr_add_nat e (.var rOdd) (.const 2) _ _ hO h2c).2]
            simp only [evalExpr, hO, bitLen_valOfNat, h2a, h2s]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hA, _⟩ he' _
        exact ⟨hk, by rw [he', envSet_ne _ (by omega)]; exact hA, by rw [he', envSet_self]⟩
      refine detSpec_weaken (detSpec_seq_const h1 h2 (fun _ _ _ hp _ => hp)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)) (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => by omega))
  have hI1 : DetSpec (.assign rM (.var mReg)) (fun e => e mReg = valOfNat m)
      (fun _ e' => e' rM = valOfNat m) (fun _ => M) :=
    detSpec_weaken (detSpec_assign_const rM _ _ (fun _ => valOfNat m) M
      (fun e h => by simp [evalExpr, h]) (fun e h => by simp [evalExpr, h, bitLen_valOfNat]; omega))
      (fun _ h => h) (fun _ _ _ he' _ => by rw [he', envSet_self]) (fun _ _ => le_rfl)
  have hI2 : DetSpec (.assign rAcc (.const 1)) (fun e => e rM = valOfNat m)
      (fun _ e' => e' rM = valOfNat m ∧ e' rAcc = valOfNat 1) (fun _ => 3) :=
    detSpec_weaken (detSpec_assign_const rAcc (.const 1) _ (fun _ => valOfNat 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one]))
      (fun _ h => h) (fun e e' hM he' _ => ⟨by rw [he', envSet_ne _ (by omega)]; exact hM,
        by rw [he', envSet_self]⟩) (fun _ _ => le_rfl)
  have hI3 : DetSpec (.assign rOdd (.const 1))
      (fun e => e rM = valOfNat m ∧ e rAcc = valOfNat 1)
      (fun _ e' => Inv 0 e' ∧ e' rM = valOfNat m) (fun _ => 3) :=
    detSpec_weaken (detSpec_assign_const rOdd (.const 1) _ (fun _ => valOfNat 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one]))
      (fun _ h => h) (fun e e' ⟨hM, hA⟩ he' _ =>
        ⟨⟨Nat.zero_le m, by rw [he', envSet_ne _ (by omega)]; simpa using hA,
          by rw [he', envSet_self]⟩, by rw [he', envSet_ne _ (by omega)]; exact hM⟩)
      (fun _ _ => le_rfl)
  have hFin : DetSpec (.assign dst (.var rAcc))
      (fun e => Inv m e ∧ e rI = valOfNat m ∧ e rM = valOfNat m)
      (fun _ e' => e' dst = valOfNat (oddProd m)) (fun _ => M) :=
    detSpec_weaken (detSpec_assign_const dst _ _ (fun _ => valOfNat (oddProd m)) M
      (fun e ⟨⟨_, hA, _⟩, _, _⟩ => by simp [evalExpr, hA])
      (fun e ⟨⟨_, hA, _⟩, _, _⟩ => by simp [evalExpr, hA, bitLen_valOfNat]; omega))
      (fun _ h => h) (fun _ _ _ he' _ => by rw [he', envSet_self]) (fun _ _ => le_rfl)
  have s4 := detSpec_seq_const hFor hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const hI3 s4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const hI2 s3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 s2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costOddProd
  rw [show ((oddProd m).size + (2 * m + 1).size + 6) = M from rfl]
  have h1 : (5 * m.size + 17) + (1 + 5 * M ^ 2 + (2 * m.size + 10)) ≤ 10 * M ^ 2 := by omega
  have h2 : m * ((5 * m.size + 17) + (1 + 5 * M ^ 2 + (2 * m.size + 10))) ≤ m * (10 * M ^ 2) :=
    Nat.mul_le_mul_left m h1
  have h3 : 50 * (m + 1) * M ^ 2 = 50 * M ^ 2 + m * (50 * M ^ 2) := by ring
  have h4 : m * (10 * M ^ 2) ≤ m * (50 * M ^ 2) := Nat.mul_le_mul_left m (by omega)
  omega

/-- Compute `Nat.factorial m`. Uses 4 scratch registers `[base, base + 4)`. -/
def progFactorial (mReg dst base : ℕ) : DetProg :=
  let rM := base
  let rAcc := base + 1
  let rCur := base + 2
  let rI := base + 3
  .assign rM (.var mReg) ;;
  .assign rAcc (.const 1) ;;
  .assign rCur (.const 1) ;;
  progFor rI rM (
    .assign rAcc (.mul (.var rAcc) (.var rCur)) ;;
    .assign rCur (.add (.var rCur) (.const 1))
  ) ;;
  .assign dst (.var rAcc)

lemma progFactorial_mods (mReg dst base : ℕ) :
    ∀ r ∈ (progFactorial mReg dst base).mods, r = dst ∨ InBlock r base 4 := by
  intro r hr
  simp only [progFactorial, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, or_false] at hr
  rcases hr with rfl | rfl | rfl | (rfl | rfl | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progFactorial`. -/
def costFactorial (m : ℕ) : ℕ :=
  50 * (m + 1) * ((Nat.factorial m).size + (m + 1).size + 6) ^ 2

theorem progFactorial_spec (mReg dst base m : ℕ) :
    DetSpec (progFactorial mReg dst base)
      (fun env => env mReg = valOfNat m)
      (fun _ env' => env' dst = valOfNat (Nat.factorial m))
      (fun _ => costFactorial m) := by
  unfold progFactorial
  set rM := base; set rAcc := base + 1; set rCur := base + 2; set rI := base + 3
  set M := (Nat.factorial m).size + (m + 1).size + 6
  have hM6 : 6 ≤ M := by omega
  have hms : m.size ≤ (m + 1).size := nat_size_mono (by omega)
  have hM_sq : 6 * M ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right M hM6
  set Inv : ℕ → (ℕ → Val) → Prop := fun k e =>
    k ≤ m ∧ e rAcc = valOfNat (Nat.factorial k) ∧ e rCur = valOfNat (k + 1)
  set body : DetProg :=
    .assign rAcc (.mul (.var rAcc) (.var rCur)) ;;
    .assign rCur (.add (.var rCur) (.const 1))
  have hFor := detSpec_for rI rM m body Inv (5 * M ^ 2) (by omega)
    (by simp [body, Stmt.mods]; omega) (by simp [body, Stmt.mods]; omega)
    (fun k e v ⟨hk, hA, hC⟩ => ⟨hk, by rw [envSet_ne _ (by omega)]; exact hA,
      by rw [envSet_ne _ (by omega)]; exact hC⟩)
    (fun k hk => by
      have ha_s : (Nat.factorial k).size ≤ (Nat.factorial m).size :=
        nat_size_mono (Nat.factorial_le (le_of_lt hk))
      have hc_s : (k + 1).size ≤ (m + 1).size := nat_size_mono (by omega)
      have h1 : DetSpec (.assign rAcc (.mul (.var rAcc) (.var rCur)))
          (fun e => Inv k e ∧ e rI = valOfNat k ∧ e rM = valOfNat m)
          (fun _ e' => e' rAcc = valOfNat (Nat.factorial (k + 1)) ∧ e' rCur = valOfNat (k + 1))
          (fun _ => 3 * M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rAcc _ _
          (fun _ => valOfNat (Nat.factorial (k + 1))) (3 * M ^ 2)
          (fun e ⟨⟨_, hA, hC⟩, _, _⟩ => by
            rw [(evalExpr_mul_nat e (.var rAcc) (.var rCur) _ _ hA hC).1, mul_comm, ← Nat.factorial_succ])
          (fun e ⟨⟨_, hA, hC⟩, _, _⟩ => by
            rw [(evalExpr_mul_nat e (.var rAcc) (.var rCur) _ _ hA hC).2]
            simp only [evalExpr, hA, hC, bitLen_valOfNat]
            have hp : ((Nat.factorial k).size + 2) * ((k + 1).size + 2) ≤ M ^ 2 := by
              rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
            omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, _, hC⟩, _, _⟩ he' _
        exact ⟨by rw [he', envSet_self], by rw [he', envSet_ne _ (by omega)]; exact hC⟩
      have h2 : DetSpec (.assign rCur (.add (.var rCur) (.const 1)))
          (fun e => e rAcc = valOfNat (Nat.factorial (k + 1)) ∧ e rCur = valOfNat (k + 1))
          (fun _ e' => Inv (k + 1) e') (fun _ => M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rCur _ _ (fun _ => valOfNat (k + 2)) (M ^ 2)
          (fun e ⟨_, hC⟩ => by
            have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
            rw [(evalExpr_add_nat e (.var rCur) (.const 1) _ _ hC h1c).1])
          (fun e ⟨_, hC⟩ => by
            have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
            have h1s : (1 : ℕ).size = 1 := nat_size_one
            have h1a : (1 : ℤ).natAbs = 1 := rfl
            rw [(evalExpr_add_nat e (.var rCur) (.const 1) _ _ hC h1c).2]
            simp only [evalExpr, hC, bitLen_valOfNat, h1a, h1s]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hA, _⟩ he' _
        exact ⟨hk, by rw [he', envSet_ne _ (by omega)]; exact hA, by rw [he', envSet_self]⟩
      refine detSpec_weaken (detSpec_seq_const h1 h2 (fun _ _ _ hp _ => hp)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)) (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => by omega))
  have hI1 : DetSpec (.assign rM (.var mReg)) (fun e => e mReg = valOfNat m)
      (fun _ e' => e' rM = valOfNat m) (fun _ => M) :=
    detSpec_weaken (detSpec_assign_const rM _ _ (fun _ => valOfNat m) M
      (fun e h => by simp [evalExpr, h]) (fun e h => by simp [evalExpr, h, bitLen_valOfNat]; omega))
      (fun _ h => h) (fun _ _ _ he' _ => by rw [he', envSet_self]) (fun _ _ => le_rfl)
  have hI2 : DetSpec (.assign rAcc (.const 1)) (fun e => e rM = valOfNat m)
      (fun _ e' => e' rM = valOfNat m ∧ e' rAcc = valOfNat 1) (fun _ => 3) :=
    detSpec_weaken (detSpec_assign_const rAcc (.const 1) _ (fun _ => valOfNat 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one]))
      (fun _ h => h) (fun e e' hM he' _ => ⟨by rw [he', envSet_ne _ (by omega)]; exact hM,
        by rw [he', envSet_self]⟩) (fun _ _ => le_rfl)
  have hI3 : DetSpec (.assign rCur (.const 1))
      (fun e => e rM = valOfNat m ∧ e rAcc = valOfNat 1)
      (fun _ e' => Inv 0 e' ∧ e' rM = valOfNat m) (fun _ => 3) :=
    detSpec_weaken (detSpec_assign_const rCur (.const 1) _ (fun _ => valOfNat 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one]))
      (fun _ h => h) (fun e e' ⟨hM, hA⟩ he' _ =>
        ⟨⟨Nat.zero_le m, by rw [he', envSet_ne _ (by omega)]; simpa using hA,
          by rw [he', envSet_self]⟩, by rw [he', envSet_ne _ (by omega)]; exact hM⟩)
      (fun _ _ => le_rfl)
  have hFin : DetSpec (.assign dst (.var rAcc))
      (fun e => Inv m e ∧ e rI = valOfNat m ∧ e rM = valOfNat m)
      (fun _ e' => e' dst = valOfNat (Nat.factorial m)) (fun _ => M) :=
    detSpec_weaken (detSpec_assign_const dst _ _ (fun _ => valOfNat (Nat.factorial m)) M
      (fun e ⟨⟨_, hA, _⟩, _, _⟩ => by simp [evalExpr, hA])
      (fun e ⟨⟨_, hA, _⟩, _, _⟩ => by simp [evalExpr, hA, bitLen_valOfNat]; omega))
      (fun _ h => h) (fun _ _ _ he' _ => by rw [he', envSet_self]) (fun _ _ => le_rfl)
  have s4 := detSpec_seq_const hFor hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const hI3 s4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const hI2 s3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 s2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costFactorial
  rw [show ((Nat.factorial m).size + (m + 1).size + 6) = M from rfl]
  have h1 : (5 * m.size + 17) + (1 + 5 * M ^ 2 + (2 * m.size + 10)) ≤ 10 * M ^ 2 := by omega
  have h2 : m * ((5 * m.size + 17) + (1 + 5 * M ^ 2 + (2 * m.size + 10))) ≤ m * (10 * M ^ 2) :=
    Nat.mul_le_mul_left m h1
  have h3 : 50 * (m + 1) * M ^ 2 = 50 * M ^ 2 + m * (50 * M ^ 2) := by ring
  have h4 : m * (10 * M ^ 2) ≤ m * (50 * M ^ 2) := Nat.mul_le_mul_left m (by omega)
  omega

/-- Compute `atanScaled b K n` given `b`, `n`, `L = oddProd (2*K+1)`, and `P = b^(4*K)`.
Uses 11 scratch registers `[base, base + 11)`. -/
def progAtanScaled (bReg nReg lReg powReg dst base : ℕ) : DetProg :=
  let rB := base
  let rN := base + 1
  let rL := base + 2
  let rPow := base + 3
  let rB2 := base + 4
  let rAcc := base + 5
  let rSgn := base + 6
  let rOdd := base + 7
  let rK := base + 8
  let rQ := base + 9
  let rTerm := base + 10
  .assign rB (.var bReg) ;;
  .assign rN (.var nReg) ;;
  .assign rL (.var lReg) ;;
  .assign rPow (.var powReg) ;;
  .assign rB2 (.mul (.var rB) (.var rB)) ;;
  .assign rAcc (.const 0) ;;
  .assign rSgn (.const 1) ;;
  .assign rOdd (.const 1) ;;
  progFor rK rN (
    .assign rQ (.div (.var rL) (.var rOdd)) ;;
    .assign rTerm (.mul (.var rSgn) (.mul (.var rQ) (.var rPow))) ;;
    .assign rAcc (.add (.var rAcc) (.var rTerm)) ;;
    .assign rSgn (.sub (.const 0) (.var rSgn)) ;;
    .assign rOdd (.add (.var rOdd) (.const 2)) ;;
    .assign rPow (.div (.var rPow) (.var rB2))
  ) ;;
  .assign dst (.var rAcc)

lemma progAtanScaled_mods (bReg nReg lReg powReg dst base : ℕ) :
    ∀ r ∈ (progAtanScaled bReg nReg lReg powReg dst base).mods, r = dst ∨ InBlock r base 11 := by
  intro r hr
  simp only [progAtanScaled, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progAtanScaled`. -/
def costAtanScaled (b K : ℕ) : ℕ :=
  100 * (2 * K + 2) *
    ((oddProd (2 * K + 1)).size + (b ^ (4 * K)).size + (4 * K + 3).size + 2 * b.size + 10) ^ 2

theorem progAtanScaled_spec (bReg nReg lReg powReg dst base b K n : ℕ)
    (hb : 2 ≤ b) (hn : n ≤ 2 * K + 1)
    (hnO : OutBlock nReg base 11) (hlO : OutBlock lReg base 11) (hpO : OutBlock powReg base 11) :
    DetSpec (progAtanScaled bReg nReg lReg powReg dst base)
      (fun env => env bReg = valOfNat b ∧ env nReg = valOfNat n ∧
        env lReg = valOfNat (oddProd (2 * K + 1)) ∧ env powReg = valOfNat (b ^ (4 * K)))
      (fun _ env' => env' dst = valOfInt (atanScaled b K n))
      (fun _ => costAtanScaled b K) := by
  unfold progAtanScaled
  set rB := base; set rN := base + 1; set rL := base + 2; set rPow := base + 3
  set rB2 := base + 4; set rAcc := base + 5; set rSgn := base + 6; set rOdd := base + 7
  set rK := base + 8; set rQ := base + 9; set rTerm := base + 10
  set L := oddProd (2 * K + 1)
  set P0 := b ^ (4 * K)
  set M := L.size + P0.size + (4 * K + 3).size + 2 * b.size + 10
  have hM10 : 10 ≤ M := by omega
  have hM_sq : 10 * M ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right M hM10
  have hns : n.size ≤ (4 * K + 3).size := nat_size_mono (by omega)
  have hb2_s : (b * b).size ≤ 2 * b.size := by
    have := nat_size_mul_le b b; omega
  have hpowStep : ∀ k, k < n →
      b ^ (4 * K - 2 * k) / (b * b) = if k + 1 ≤ 2 * K then b ^ (4 * K - 2 * (k + 1)) else 0 := by
    intro k hk
    split_ifs with hlt
    · have heq : b ^ (4 * K - 2 * k) = b ^ (4 * K - 2 * (k + 1)) * (b * b) := by
        rw [show b * b = b ^ 2 by ring, ← pow_add]; congr 1; omega
      rw [heq, Nat.mul_div_cancel _ (by positivity)]
    · have hk2 : 4 * K - 2 * k = 0 := by omega
      rw [hk2, pow_zero]
      exact Nat.div_eq_of_lt (by nlinarith)
  set Inv : ℕ → (ℕ → Val) → Prop := fun k e =>
    k ≤ n ∧ e rL = valOfNat L ∧ e rB2 = valOfNat (b * b) ∧
    e rAcc = valOfInt (atanScaled b K k) ∧ e rSgn = valOfInt ((-1 : ℤ) ^ k) ∧
    e rOdd = valOfNat (2 * k + 1) ∧
    e rPow = valOfNat (if k ≤ 2 * K then b ^ (4 * K - 2 * k) else 0)
  set body : DetProg :=
    .assign rQ (.div (.var rL) (.var rOdd)) ;;
    .assign rTerm (.mul (.var rSgn) (.mul (.var rQ) (.var rPow))) ;;
    .assign rAcc (.add (.var rAcc) (.var rTerm)) ;;
    .assign rSgn (.sub (.const 0) (.var rSgn)) ;;
    .assign rOdd (.add (.var rOdd) (.const 2)) ;;
    .assign rPow (.div (.var rPow) (.var rB2))
  have hFor := detSpec_for rK rN n body Inv (16 * M ^ 2) (by omega)
    (by simp [body, Stmt.mods]; omega) (by simp [body, Stmt.mods]; omega)
    (fun k e v ⟨hk, hL, hB2, hA, hS, hO, hP⟩ => ⟨hk,
      by rw [envSet_ne _ (by omega)]; exact hL,
      by rw [envSet_ne _ (by omega)]; exact hB2,
      by rw [envSet_ne _ (by omega)]; exact hA,
      by rw [envSet_ne _ (by omega)]; exact hS,
      by rw [envSet_ne _ (by omega)]; exact hO,
      by rw [envSet_ne _ (by omega)]; exact hP⟩)
    (fun k hk => by
      have hk2K : k ≤ 2 * K := by omega
      set q := L / (2 * k + 1)
      set pk := b ^ (4 * K - 2 * k)
      set termZ : ℤ := (-1 : ℤ) ^ k * ((q : ℤ) * (pk : ℤ))
      have hq_s : q.size ≤ L.size := nat_size_mono (Nat.div_le_self _ _)
      have hpk_s : pk.size ≤ P0.size := nat_size_mono (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
      have ho_s : (2 * k + 1).size ≤ (4 * K + 3).size := nat_size_mono (by omega)
      have hqp_s : (q * pk).size ≤ L.size + P0.size := by
        have := nat_size_mul_le q pk; omega
      have hts : termZ.natAbs.size ≤ L.size + P0.size := by
        have hna : termZ.natAbs = q * pk := by
          dsimp only [termZ]
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
            Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        rw [hna]; exact hqp_s
      have hsgn_na : ((-1 : ℤ) ^ k).natAbs = 1 := by
        rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow]
      have hacc_s : (atanScaled b K k).natAbs.size ≤ (4 * K + 3).size + L.size + P0.size := by
        have h1 := atanScaled_natAbs_le b K k (by omega)
        have h2 : k * L * P0 ≤ (4 * K + 3) * (L * P0) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        have h3 := nat_size_mono (le_trans h1 h2)
        have h4 := nat_size_mul_le (4 * K + 3) (L * P0)
        have h5 := nat_size_mul_le L P0
        omega
      have hProdM : ∀ a₁ a₂ : ℕ, a₁ + 2 ≤ M → a₂ + 2 ≤ M → (a₁ + 2) * (a₂ + 2) ≤ M ^ 2 := by
        intro a₁ a₂ h1 h2; rw [sq]; exact Nat.mul_le_mul h1 h2
      have h1 : DetSpec (.assign rQ (.div (.var rL) (.var rOdd)))
          (fun e => Inv k e ∧ e rK = valOfNat k ∧ e rN = valOfNat n)
          (fun _ e' => Inv k e' ∧ e' rQ = valOfNat q) (fun _ => 3 * M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rQ _ _ (fun _ => valOfNat q) (3 * M ^ 2)
          (fun e ⟨⟨_, hL, _, _, _, hO, _⟩, _, _⟩ =>
            (evalExpr_div_nat e (.var rL) (.var rOdd) L (2 * k + 1) hL hO).1)
          (fun e ⟨⟨_, hL, _, _, _, hO, _⟩, _, _⟩ => by
            rw [(evalExpr_div_nat e (.var rL) (.var rOdd) L (2 * k + 1) hL hO).2]
            simp only [evalExpr, hL, hO, bitLen_valOfNat]
            have := hProdM L.size (2 * k + 1).size (by omega) (by omega); omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hk', hL, hB2, hA, hS, hO, hP⟩, _, _⟩ he' _
        exact ⟨⟨hk', by rw [he', envSet_ne _ (by omega)]; exact hL,
          by rw [he', envSet_ne _ (by omega)]; exact hB2,
          by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hS,
          by rw [he', envSet_ne _ (by omega)]; exact hO,
          by rw [he', envSet_ne _ (by omega)]; exact hP⟩, by rw [he', envSet_self]⟩
      have h2 : DetSpec (.assign rTerm (.mul (.var rSgn) (.mul (.var rQ) (.var rPow))))
          (fun e => Inv k e ∧ e rQ = valOfNat q)
          (fun _ e' => Inv k e' ∧ e' rTerm = valOfInt termZ) (fun _ => 4 * M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rTerm _ _ (fun _ => valOfInt termZ) (4 * M ^ 2)
          (fun e ⟨⟨_, _, _, _, hS, _, hP⟩, hQ⟩ => by
            have hP' : e rPow = valOfNat pk := by simpa [hk2K] using hP
            obtain ⟨m1, _⟩ := evalExpr_mul_nat e (.var rQ) (.var rPow) q pk hQ hP'
            have m1' : (evalExpr e (.mul (.var rQ) (.var rPow))).1 = valOfInt ((q : ℤ) * (pk : ℤ)) := by
              simpa [valOfNat, valOfInt] using m1
            exact (evalExpr_mul_int e (.var rSgn) _ ((-1 : ℤ) ^ k) ((q : ℤ) * (pk : ℤ)) hS m1').1)
          (fun e ⟨⟨_, _, _, _, hS, _, hP⟩, hQ⟩ => by
            have hP' : e rPow = valOfNat pk := by simpa [hk2K] using hP
            obtain ⟨m1, cm1⟩ := evalExpr_mul_nat e (.var rQ) (.var rPow) q pk hQ hP'
            have m1' : (evalExpr e (.mul (.var rQ) (.var rPow))).1 = valOfInt ((q : ℤ) * (pk : ℤ)) := by
              simpa [valOfNat, valOfInt] using m1
            rw [(evalExpr_mul_int e (.var rSgn) _ ((-1 : ℤ) ^ k) ((q : ℤ) * (pk : ℤ)) hS m1').2, cm1]
            simp only [evalExpr, hS, hQ, hP', bitLen_valOfNat, bitLen_valOfInt, hsgn_na, nat_size_one,
              int_natAbs_natCast_mul]
            have hp1 := hProdM q.size pk.size (by omega) (by omega)
            have hp2 := hProdM 1 (q * pk).size (by omega) (by omega)
            omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hk', hL, hB2, hA, hS, hO, hP⟩, _⟩ he' _
        exact ⟨⟨hk', by rw [he', envSet_ne _ (by omega)]; exact hL,
          by rw [he', envSet_ne _ (by omega)]; exact hB2,
          by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hS,
          by rw [he', envSet_ne _ (by omega)]; exact hO,
          by rw [he', envSet_ne _ (by omega)]; exact hP⟩, by rw [he', envSet_self]⟩
      have h3 : DetSpec (.assign rAcc (.add (.var rAcc) (.var rTerm)))
          (fun e => Inv k e ∧ e rTerm = valOfInt termZ)
          (fun _ e' => e' rL = valOfNat L ∧ e' rB2 = valOfNat (b * b) ∧
            e' rAcc = valOfInt (atanScaled b K (k + 1)) ∧ e' rSgn = valOfInt ((-1 : ℤ) ^ k) ∧
            e' rOdd = valOfNat (2 * k + 1) ∧ e' rPow = valOfNat pk) (fun _ => M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rAcc _ _
          (fun _ => valOfInt (atanScaled b K (k + 1))) (M ^ 2)
          (fun e ⟨⟨_, _, _, hA, _, _, _⟩, hT⟩ => by
            rw [(evalExpr_add_int e (.var rAcc) (.var rTerm) _ _ hA hT).1]
            congr 1; unfold atanScaled; rw [Finset.sum_range_succ]; dsimp only [termZ, q, pk]; ring)
          (fun e ⟨⟨_, _, _, hA, _, _, _⟩, hT⟩ => by
            rw [(evalExpr_add_int e (.var rAcc) (.var rTerm) _ _ hA hT).2]
            simp only [evalExpr, hA, hT, bitLen_valOfInt]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, hL, hB2, _, hS, hO, hP⟩, _⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hL,
          by rw [he', envSet_ne _ (by omega)]; exact hB2,
          by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; exact hS,
          by rw [he', envSet_ne _ (by omega)]; exact hO,
          by rw [he', envSet_ne _ (by omega)]; simpa [hk2K] using hP⟩
      have h4 : DetSpec (.assign rSgn (.sub (.const 0) (.var rSgn)))
          (fun e => e rL = valOfNat L ∧ e rB2 = valOfNat (b * b) ∧
            e rAcc = valOfInt (atanScaled b K (k + 1)) ∧ e rSgn = valOfInt ((-1 : ℤ) ^ k) ∧
            e rOdd = valOfNat (2 * k + 1) ∧ e rPow = valOfNat pk)
          (fun _ e' => e' rL = valOfNat L ∧ e' rB2 = valOfNat (b * b) ∧
            e' rAcc = valOfInt (atanScaled b K (k + 1)) ∧ e' rSgn = valOfInt ((-1 : ℤ) ^ (k + 1)) ∧
            e' rOdd = valOfNat (2 * k + 1) ∧ e' rPow = valOfNat pk) (fun _ => M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rSgn _ _
          (fun _ => valOfInt ((-1 : ℤ) ^ (k + 1))) (M ^ 2)
          (fun e ⟨_, _, _, hS, _, _⟩ => by
            have h0c : (evalExpr e (.const 0)).1 = valOfInt 0 := rfl
            rw [(evalExpr_sub_int e (.const 0) (.var rSgn) 0 ((-1 : ℤ) ^ k) h0c hS).1]
            congr 1; rw [pow_succ]; ring)
          (fun e ⟨_, _, _, hS, _, _⟩ => by
            have h0c : (evalExpr e (.const 0)).1 = valOfInt 0 := rfl
            rw [(evalExpr_sub_int e (.const 0) (.var rSgn) 0 ((-1 : ℤ) ^ k) h0c hS).2]
            simp only [evalExpr, hS, bitLen_valOfInt, hsgn_na, nat_size_one,
              Int.natAbs_zero, Nat.size_zero]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hL, hB2, hA, _, hO, hP⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hL,
          by rw [he', envSet_ne _ (by omega)]; exact hB2,
          by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; exact hO,
          by rw [he', envSet_ne _ (by omega)]; exact hP⟩
      have h5 : DetSpec (.assign rOdd (.add (.var rOdd) (.const 2)))
          (fun e => e rL = valOfNat L ∧ e rB2 = valOfNat (b * b) ∧
            e rAcc = valOfInt (atanScaled b K (k + 1)) ∧ e rSgn = valOfInt ((-1 : ℤ) ^ (k + 1)) ∧
            e rOdd = valOfNat (2 * k + 1) ∧ e rPow = valOfNat pk)
          (fun _ e' => e' rL = valOfNat L ∧ e' rB2 = valOfNat (b * b) ∧
            e' rAcc = valOfInt (atanScaled b K (k + 1)) ∧ e' rSgn = valOfInt ((-1 : ℤ) ^ (k + 1)) ∧
            e' rOdd = valOfNat (2 * (k + 1) + 1) ∧ e' rPow = valOfNat pk) (fun _ => M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rOdd _ _
          (fun _ => valOfNat (2 * (k + 1) + 1)) (M ^ 2)
          (fun e ⟨_, _, _, _, hO, _⟩ => by
            have h2c : (evalExpr e (.const 2)).1 = valOfNat 2 := rfl
            rw [(evalExpr_add_nat e (.var rOdd) (.const 2) _ _ hO h2c).1]; congr 1)
          (fun e ⟨_, _, _, _, hO, _⟩ => by
            have h2c : (evalExpr e (.const 2)).1 = valOfNat 2 := rfl
            have h2s : (2 : ℕ).size = 2 := nat_size_two
            have h2a : (2 : ℤ).natAbs = 2 := rfl
            rw [(evalExpr_add_nat e (.var rOdd) (.const 2) _ _ hO h2c).2]
            simp only [evalExpr, hO, bitLen_valOfNat, h2a, h2s]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hL, hB2, hA, hS, _, hP⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact hL,
          by rw [he', envSet_ne _ (by omega)]; exact hB2,
          by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hS,
          by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; exact hP⟩
      have h6 : DetSpec (.assign rPow (.div (.var rPow) (.var rB2)))
          (fun e => e rL = valOfNat L ∧ e rB2 = valOfNat (b * b) ∧
            e rAcc = valOfInt (atanScaled b K (k + 1)) ∧ e rSgn = valOfInt ((-1 : ℤ) ^ (k + 1)) ∧
            e rOdd = valOfNat (2 * (k + 1) + 1) ∧ e rPow = valOfNat pk)
          (fun _ e' => Inv (k + 1) e') (fun _ => 3 * M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rPow _ _
          (fun _ => valOfNat (if k + 1 ≤ 2 * K then b ^ (4 * K - 2 * (k + 1)) else 0)) (3 * M ^ 2)
          (fun e ⟨_, hB2, _, _, _, hP⟩ => by
            rw [(evalExpr_div_nat e (.var rPow) (.var rB2) pk (b * b) hP hB2).1, hpowStep k hk])
          (fun e ⟨_, hB2, _, _, _, hP⟩ => by
            rw [(evalExpr_div_nat e (.var rPow) (.var rB2) pk (b * b) hP hB2).2]
            simp only [evalExpr, hP, hB2, bitLen_valOfNat]
            have := hProdM pk.size (b * b).size (by omega) (by omega); omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨hL, hB2, hA, hS, hO, _⟩ he' _
        exact ⟨hk, by rw [he', envSet_ne _ (by omega)]; exact hL,
          by rw [he', envSet_ne _ (by omega)]; exact hB2,
          by rw [he', envSet_ne _ (by omega)]; exact hA,
          by rw [he', envSet_ne _ (by omega)]; exact hS,
          by rw [he', envSet_ne _ (by omega)]; exact hO, by rw [he', envSet_self]⟩
      have s5 := detSpec_seq_const h5 h6 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s4 := detSpec_seq_const h4 s5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s3 := detSpec_seq_const h3 s4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s2 := detSpec_seq_const h2 s3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      refine detSpec_weaken (detSpec_seq_const h1 s2 (fun _ _ _ hp _ => hp)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)) (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => by omega))
  have hI1 : DetSpec (.assign rB (.var bReg))
      (fun e => e bReg = valOfNat b ∧ e nReg = valOfNat n ∧ e lReg = valOfNat L ∧ e powReg = valOfNat P0)
      (fun _ e' => e' rB = valOfNat b ∧ e' nReg = valOfNat n ∧ e' lReg = valOfNat L ∧ e' powReg = valOfNat P0)
      (fun _ => M) := by
    refine detSpec_weaken (detSpec_assign_const rB _ _ (fun _ => valOfNat b) M
      (fun e h => by simp [evalExpr, h.1]) (fun e h => by simp [evalExpr, h.1, bitLen_valOfNat]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨_, h2, h3, h4⟩ he' _
    exact ⟨by rw [he', envSet_self],
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hnO ⟨by omega, by omega⟩)]; exact h2,
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hlO ⟨by omega, by omega⟩)]; exact h3,
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hpO ⟨by omega, by omega⟩)]; exact h4⟩
  have hI2 : DetSpec (.assign rN (.var nReg))
      (fun e => e rB = valOfNat b ∧ e nReg = valOfNat n ∧ e lReg = valOfNat L ∧ e powReg = valOfNat P0)
      (fun _ e' => e' rB = valOfNat b ∧ e' rN = valOfNat n ∧ e' lReg = valOfNat L ∧ e' powReg = valOfNat P0)
      (fun _ => M) := by
    refine detSpec_weaken (detSpec_assign_const rN _ _ (fun _ => valOfNat n) M
      (fun e h => by simp [evalExpr, h.2.1]) (fun e h => by simp [evalExpr, h.2.1, bitLen_valOfNat]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _, h3, h4⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1, by rw [he', envSet_self],
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hlO ⟨by omega, by omega⟩)]; exact h3,
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hpO ⟨by omega, by omega⟩)]; exact h4⟩
  have hI3 : DetSpec (.assign rL (.var lReg))
      (fun e => e rB = valOfNat b ∧ e rN = valOfNat n ∧ e lReg = valOfNat L ∧ e powReg = valOfNat P0)
      (fun _ e' => e' rB = valOfNat b ∧ e' rN = valOfNat n ∧ e' rL = valOfNat L ∧ e' powReg = valOfNat P0)
      (fun _ => M) := by
    refine detSpec_weaken (detSpec_assign_const rL _ _ (fun _ => valOfNat L) M
      (fun e h => by simp [evalExpr, h.2.2.1]) (fun e h => by simp [evalExpr, h.2.2.1, bitLen_valOfNat]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, _, h4⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2, by rw [he', envSet_self],
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hpO ⟨by omega, by omega⟩)]; exact h4⟩
  have hI4 : DetSpec (.assign rPow (.var powReg))
      (fun e => e rB = valOfNat b ∧ e rN = valOfNat n ∧ e rL = valOfNat L ∧ e powReg = valOfNat P0)
      (fun _ e' => e' rB = valOfNat b ∧ e' rN = valOfNat n ∧ e' rL = valOfNat L ∧ e' rPow = valOfNat P0)
      (fun _ => M) := by
    refine detSpec_weaken (detSpec_assign_const rPow _ _ (fun _ => valOfNat P0) M
      (fun e h => by simp [evalExpr, h.2.2.2]) (fun e h => by simp [evalExpr, h.2.2.2, bitLen_valOfNat]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, _⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3, by rw [he', envSet_self]⟩
  have hI5 : DetSpec (.assign rB2 (.mul (.var rB) (.var rB)))
      (fun e => e rB = valOfNat b ∧ e rN = valOfNat n ∧ e rL = valOfNat L ∧ e rPow = valOfNat P0)
      (fun _ e' => e' rN = valOfNat n ∧ e' rL = valOfNat L ∧ e' rPow = valOfNat P0 ∧
        e' rB2 = valOfNat (b * b)) (fun _ => 3 * M ^ 2) := by
    refine detSpec_weaken (detSpec_assign_const rB2 _ _ (fun _ => valOfNat (b * b)) (3 * M ^ 2)
      (fun e ⟨hB, _, _, _⟩ => (evalExpr_mul_nat e (.var rB) (.var rB) b b hB hB).1)
      (fun e ⟨hB, _, _, _⟩ => by
        rw [(evalExpr_mul_nat e (.var rB) (.var rB) b b hB hB).2]
        simp only [evalExpr, hB, bitLen_valOfNat]
        have hp : (b.size + 2) * (b.size + 2) ≤ M ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨_, h2, h3, h4⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4, by rw [he', envSet_self]⟩
  have hI6 : DetSpec (.assign rAcc (.const 0))
      (fun e => e rN = valOfNat n ∧ e rL = valOfNat L ∧ e rPow = valOfNat P0 ∧ e rB2 = valOfNat (b * b))
      (fun _ e' => e' rN = valOfNat n ∧ e' rL = valOfNat L ∧ e' rPow = valOfNat P0 ∧
        e' rB2 = valOfNat (b * b) ∧ e' rAcc = valOfInt 0) (fun _ => 2) :=
    detSpec_weaken (detSpec_assign_const rAcc (.const 0) _ (fun _ => valOfInt 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3,
         by rw [he', envSet_ne _ (by omega)]; exact h4, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have hI7 : DetSpec (.assign rSgn (.const 1))
      (fun e => e rN = valOfNat n ∧ e rL = valOfNat L ∧ e rPow = valOfNat P0 ∧
        e rB2 = valOfNat (b * b) ∧ e rAcc = valOfInt 0)
      (fun _ e' => e' rN = valOfNat n ∧ e' rL = valOfNat L ∧ e' rPow = valOfNat P0 ∧
        e' rB2 = valOfNat (b * b) ∧ e' rAcc = valOfInt 0 ∧ e' rSgn = valOfInt 1) (fun _ => 3) :=
    detSpec_weaken (detSpec_assign_const rSgn (.const 1) _ (fun _ => valOfInt 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one]))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4, h5⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3,
         by rw [he', envSet_ne _ (by omega)]; exact h4,
         by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have hI8 : DetSpec (.assign rOdd (.const 1))
      (fun e => e rN = valOfNat n ∧ e rL = valOfNat L ∧ e rPow = valOfNat P0 ∧
        e rB2 = valOfNat (b * b) ∧ e rAcc = valOfInt 0 ∧ e rSgn = valOfInt 1)
      (fun _ e' => Inv 0 e' ∧ e' rN = valOfNat n) (fun _ => 3) :=
    detSpec_weaken (detSpec_assign_const rOdd (.const 1) _ (fun _ => valOfNat 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one]))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4, h5, h6⟩ he' _ =>
        ⟨⟨Nat.zero_le n, by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h4,
          by rw [he', envSet_ne _ (by omega)]; simpa [atanScaled] using h5,
          by rw [he', envSet_ne _ (by omega)]; simpa using h6,
          by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; simpa [P0] using h3⟩,
         by rw [he', envSet_ne _ (by omega)]; exact h1⟩)
      (fun _ _ => le_rfl)
  have hFin : DetSpec (.assign dst (.var rAcc))
      (fun e => Inv n e ∧ e rK = valOfNat n ∧ e rN = valOfNat n)
      (fun _ e' => e' dst = valOfInt (atanScaled b K n)) (fun _ => M) := by
    have hacc_n : (atanScaled b K n).natAbs.size ≤ (4 * K + 3).size + L.size + P0.size := by
      have h1 := atanScaled_natAbs_le b K n (by omega)
      have h2 : n * L * P0 ≤ (4 * K + 3) * (L * P0) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      have h3 := nat_size_mono (le_trans h1 h2)
      have h4 := nat_size_mul_le (4 * K + 3) (L * P0)
      have h5 := nat_size_mul_le L P0
      omega
    exact detSpec_weaken (detSpec_assign_const dst _ _ (fun _ => valOfInt (atanScaled b K n)) M
      (fun e ⟨⟨_, _, _, hA, _, _, _⟩, _, _⟩ => by simp [evalExpr, hA])
      (fun e ⟨⟨_, _, _, hA, _, _, _⟩, _, _⟩ => by simp [evalExpr, hA, bitLen_valOfInt]; omega))
      (fun _ h => h) (fun _ _ _ he' _ => by rw [he', envSet_self]) (fun _ _ => le_rfl)
  have s9 := detSpec_seq_const hFor hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s8 := detSpec_seq_const hI8 s9 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s7 := detSpec_seq_const hI7 s8 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s6 := detSpec_seq_const hI6 s7 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s5 := detSpec_seq_const hI5 s6 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s4 := detSpec_seq_const hI4 s5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const hI3 s4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const hI2 s3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hI1 s2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costAtanScaled
  rw [show ((oddProd (2 * K + 1)).size + (b ^ (4 * K)).size + (4 * K + 3).size + 2 * b.size + 10) = M from rfl]
  have h1 : (5 * n.size + 17) + (1 + 16 * M ^ 2 + (2 * n.size + 10)) ≤ 25 * M ^ 2 := by omega
  have h2 : n * ((5 * n.size + 17) + (1 + 16 * M ^ 2 + (2 * n.size + 10))) ≤
      (2 * K + 1) * (25 * M ^ 2) := Nat.mul_le_mul hn h1
  have h3 : 100 * (2 * K + 2) * M ^ 2 = 100 * M ^ 2 + (2 * K + 1) * (100 * M ^ 2) := by ring
  have h4 : (2 * K + 1) * (25 * M ^ 2) ≤ (2 * K + 1) * (100 * M ^ 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Inner Taylor-sum loop of `progSinScaled`. -/
def progSinScaledLoop (base : ℕ) : DetProg :=
  let rLim := base + 2
  let rF := base + 3
  let rPowD := base + 4
  let rXN2 := base + 5
  let rXD2 := base + 6
  let rPowN := base + 7
  let rFac := base + 8
  let rAcc := base + 9
  let rSgn := base + 10
  let rOdd := base + 11
  let rK := base + 12
  let rQ := base + 13
  let rTerm := base + 14
  progFor rK rLim (
    .assign rQ (.div (.var rF) (.var rFac)) ;;
    .assign rTerm (.mul (.var rSgn) (.mul (.var rPowN) (.mul (.var rPowD) (.var rQ)))) ;;
    .assign rAcc (.add (.var rAcc) (.var rTerm)) ;;
    .assign rSgn (.sub (.const 0) (.var rSgn)) ;;
    .assign rPowN (.mul (.var rPowN) (.var rXN2)) ;;
    .assign rPowD (.div (.var rPowD) (.var rXD2)) ;;
    .assign rOdd (.add (.var rOdd) (.const 1)) ;;
    .assign rFac (.mul (.var rFac) (.var rOdd)) ;;
    .assign rOdd (.add (.var rOdd) (.const 1)) ;;
    .assign rFac (.mul (.var rFac) (.var rOdd))
  )

/-- Initialization prefix of `progSinScaled`. -/
def progSinScaledInit (xNReg xDReg limReg fReg powDReg base : ℕ) : DetProg :=
  let rXN := base
  let rXD := base + 1
  let rLim := base + 2
  let rF := base + 3
  let rPowD := base + 4
  let rXN2 := base + 5
  let rXD2 := base + 6
  let rPowN := base + 7
  let rFac := base + 8
  let rAcc := base + 9
  let rSgn := base + 10
  let rOdd := base + 11
  (.assign rXN (.var xNReg) ;;
   .assign rXD (.var xDReg) ;;
   .assign rLim (.var limReg) ;;
   .assign rF (.var fReg) ;;
   .assign rPowD (.var powDReg) ;;
   .assign rXN2 (.mul (.var rXN) (.var rXN))) ;;
  .assign rXD2 (.mul (.var rXD) (.var rXD)) ;;
  .assign rPowN (.var rXN) ;;
  .assign rFac (.const 1) ;;
  .assign rAcc (.const 0) ;;
  .assign rSgn (.const 1) ;;
  .assign rOdd (.const 1)

/-- Compute `sinScaled xN xD K (2 * K)` given `xN`, `xD`, `lim = 2 * K`, `F = (4 * K - 1)!`,
and `powD = xD ^ (4 * K - 2)`. Uses 15 scratch registers `[base, base + 15)`. -/
def progSinScaled (xNReg xDReg limReg fReg powDReg dst base : ℕ) : DetProg :=
  let rAcc := base + 9
  progSinScaledInit xNReg xDReg limReg fReg powDReg base ;;
  progSinScaledLoop base ;;
  .assign dst (.var rAcc)

lemma progSinScaled_mods (xNReg xDReg limReg fReg powDReg dst base : ℕ) :
    ∀ r ∈ (progSinScaled xNReg xDReg limReg fReg powDReg dst base).mods,
      r = dst ∨ InBlock r base 15 := by
  intro r hr
  simp only [progSinScaled, progSinScaledInit, progSinScaledLoop, progFor_mods, Stmt.mods,
    Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progSinScaled`. -/
def costSinScaled (xD K : ℕ) : ℕ :=
  200 * (2 * K + 1) *
    ((4 * K + 1) * xD.size + (Nat.factorial (4 * K + 1)).size + (4 * K + 3).size + 10) ^ 2

private lemma progSinScaled_for_spec (base : ℕ) (xN : ℤ) (xD K : ℕ)
    (hK : 1 ≤ K) (hxD : 2 ≤ xD) (hxN : xN.natAbs ≤ xD) :
    DetSpec (progSinScaledLoop base)
      (fun e => (0 ≤ 2 * K ∧ e (base + 3) = valOfNat (Nat.factorial (4 * K - 1)) ∧
        e (base + 5) = valOfInt (xN * xN) ∧ e (base + 6) = valOfNat (xD * xD) ∧
        e (base + 7) = valOfInt (xN ^ 1) ∧
        e (base + 4) = valOfNat (if 0 < 2 * K then xD ^ (4 * K - 2 - 2 * 0) else 0) ∧
        e (base + 8) = valOfNat (Nat.factorial 1) ∧ e (base + 9) = valOfInt (sinScaled xN xD K 0) ∧
        e (base + 10) = valOfInt ((-1 : ℤ) ^ 0) ∧ e (base + 11) = valOfNat 1) ∧
        e (base + 2) = valOfNat (2 * K))
      (fun _ e' => e' (base + 9) = valOfInt (sinScaled xN xD K (2 * K)))
      (fun _ => 60 * (2 * K + 1) *
        ((4 * K + 1) * xD.size + (Nat.factorial (4 * K + 1)).size + (4 * K + 3).size + 10) ^ 2) := by
  unfold progSinScaledLoop
  set rLim := base + 2; set rF := base + 3; set rPowD := base + 4; set rXN2 := base + 5
  set rXD2 := base + 6; set rPowN := base + 7; set rFac := base + 8; set rAcc := base + 9
  set rSgn := base + 10; set rOdd := base + 11; set rK := base + 12; set rQ := base + 13
  set rTerm := base + 14
  set F := Nat.factorial (4 * K - 1)
  set M := (4 * K + 1) * xD.size + (Nat.factorial (4 * K + 1)).size + (4 * K + 3).size + 10
  have hM10 : 10 ≤ M := by omega
  have hM_sq : 10 * M ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right M hM10
  have hxNs : xN.natAbs.size ≤ xD.size := nat_size_mono hxN
  have h2Ks : (2 * K).size ≤ (4 * K + 3).size := nat_size_mono (by omega)
  have hFs : F.size ≤ (Nat.factorial (4 * K + 1)).size :=
    nat_size_mono (Nat.factorial_le (by omega))
  have hxD_ge2 : 2 * xD.size ≤ (4 * K + 1) * xD.size :=
    Nat.mul_le_mul_right _ (by omega)
  have hxN2_s : (xN * xN).natAbs.size ≤ 2 * xD.size := by
    have := int_natAbs_mul_size_le xN xN; omega
  have hxD2_s : (xD * xD).size ≤ 2 * xD.size := by
    have := nat_size_mul_le xD xD; omega
  have hpowStep : ∀ k, k < 2 * K →
      xD ^ (4 * K - 2 - 2 * k) / (xD * xD) =
        if k + 1 < 2 * K then xD ^ (4 * K - 2 - 2 * (k + 1)) else 0 := by
    intro k hk
    split_ifs with hlt
    · have heq : xD ^ (4 * K - 2 - 2 * k) = xD ^ (4 * K - 2 - 2 * (k + 1)) * (xD * xD) := by
        rw [show xD * xD = xD ^ 2 by ring, ← pow_add]; congr 1; omega
      rw [heq, Nat.mul_div_cancel _ (by positivity)]
    · have hk2 : 4 * K - 2 - 2 * k = 0 := by omega
      rw [hk2, pow_zero]
      exact Nat.div_eq_of_lt (by nlinarith)
  have hProdM : ∀ a₁ a₂ : ℕ, a₁ + 2 ≤ M → a₂ + 2 ≤ M → (a₁ + 2) * (a₂ + 2) ≤ M ^ 2 := by
    intro a₁ a₂ h1 h2; rw [sq]; exact Nat.mul_le_mul h1 h2
  set Inv : ℕ → (ℕ → Val) → Prop := fun k e =>
    k ≤ 2 * K ∧ e rF = valOfNat F ∧ e rXN2 = valOfInt (xN * xN) ∧ e rXD2 = valOfNat (xD * xD) ∧
    e rPowN = valOfInt (xN ^ (2 * k + 1)) ∧
    e rPowD = valOfNat (if k < 2 * K then xD ^ (4 * K - 2 - 2 * k) else 0) ∧
    e rFac = valOfNat (Nat.factorial (2 * k + 1)) ∧
    e rAcc = valOfInt (sinScaled xN xD K k) ∧ e rSgn = valOfInt ((-1 : ℤ) ^ k) ∧
    e rOdd = valOfNat (2 * k + 1)
  set body : DetProg :=
    .assign rQ (.div (.var rF) (.var rFac)) ;;
    .assign rTerm (.mul (.var rSgn) (.mul (.var rPowN) (.mul (.var rPowD) (.var rQ)))) ;;
    .assign rAcc (.add (.var rAcc) (.var rTerm)) ;;
    .assign rSgn (.sub (.const 0) (.var rSgn)) ;;
    .assign rPowN (.mul (.var rPowN) (.var rXN2)) ;;
    .assign rPowD (.div (.var rPowD) (.var rXD2)) ;;
    .assign rOdd (.add (.var rOdd) (.const 1)) ;;
    .assign rFac (.mul (.var rFac) (.var rOdd)) ;;
    .assign rOdd (.add (.var rOdd) (.const 1)) ;;
    .assign rFac (.mul (.var rFac) (.var rOdd))
  have hFor := detSpec_for rK rLim (2 * K) body Inv (40 * M ^ 2) (by omega)
    (by simp [body, Stmt.mods]; omega) (by simp [body, Stmt.mods]; omega)
    (fun k e v ⟨hk, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨hk,
      by rw [envSet_ne _ (by omega)]; exact h1,
      by rw [envSet_ne _ (by omega)]; exact h2,
      by rw [envSet_ne _ (by omega)]; exact h3,
      by rw [envSet_ne _ (by omega)]; exact h4,
      by rw [envSet_ne _ (by omega)]; exact h5,
      by rw [envSet_ne _ (by omega)]; exact h6,
      by rw [envSet_ne _ (by omega)]; exact h7,
      by rw [envSet_ne _ (by omega)]; exact h8,
      by rw [envSet_ne _ (by omega)]; exact h9⟩)
    (fun k hk => by
      set q := F / Nat.factorial (2 * k + 1)
      set pd := xD ^ (4 * K - 2 - 2 * k)
      set pn : ℤ := xN ^ (2 * k + 1)
      set termZ : ℤ := (-1 : ℤ) ^ k * (pn * ((pd : ℤ) * (q : ℤ)))
      have hfac_s : (Nat.factorial (2 * k + 1)).size ≤ (Nat.factorial (4 * K + 1)).size :=
        nat_size_mono (Nat.factorial_le (by omega))
      have hfac1_s : (Nat.factorial (2 * k + 2)).size ≤ (Nat.factorial (4 * K + 1)).size :=
        nat_size_mono (Nat.factorial_le (by omega))
      have hq_s : q.size ≤ (Nat.factorial (4 * K + 1)).size :=
        le_trans (nat_size_mono (Nat.div_le_self _ _)) hFs
      have hpd_s : pd.size ≤ (4 * K + 1) * xD.size + 1 := by
        have h1 := nat_size_pow_le xD (4 * K - 2 - 2 * k)
        have h2 : (4 * K - 2 - 2 * k) * xD.size ≤ (4 * K + 1) * xD.size :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only [pd]; omega
      have hpn_s : pn.natAbs.size ≤ (4 * K + 1) * xD.size + 1 := by
        have h1 : pn.natAbs ≤ xD ^ (2 * k + 1) := by
          dsimp only [pn]; rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left hxN _
        have h2 := le_trans (nat_size_mono h1) (nat_size_pow_le xD (2 * k + 1))
        have h3 : (2 * k + 1) * xD.size ≤ (4 * K + 1) * xD.size := Nat.mul_le_mul_right _ (by omega)
        omega
      have hpdq_s : (pd * q).size ≤ (4 * K + 1) * xD.size + 1 + (Nat.factorial (4 * K + 1)).size := by
        have := nat_size_mul_le pd q; omega
      have hmid_na : (pn * ((pd : ℤ) * (q : ℤ))).natAbs ≤ sinDenN xD K := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        have hp1 : pn.natAbs ≤ xD ^ (2 * k + 1) := by
          dsimp only [pn]; rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left hxN _
        have hp2 : pn.natAbs * pd ≤ xD ^ (4 * K - 1) := by
          calc pn.natAbs * pd ≤ xD ^ (2 * k + 1) * xD ^ (4 * K - 2 - 2 * k) :=
                Nat.mul_le_mul_right _ hp1
            _ = xD ^ (4 * K - 1) := by rw [← pow_add]; congr 1; omega
        rw [← mul_assoc]
        exact Nat.mul_le_mul hp2 (Nat.div_le_self _ _)
      have hsinDen_s : (sinDenN xD K).size ≤
          (4 * K + 1) * xD.size + 1 + (Nat.factorial (4 * K + 1)).size := by
        unfold sinDenN
        have h1 := nat_size_mul_le (xD ^ (4 * K - 1)) (Nat.factorial (4 * K - 1))
        have h2 := nat_size_pow_le xD (4 * K - 1)
        have h3 : (4 * K - 1) * xD.size ≤ (4 * K + 1) * xD.size := Nat.mul_le_mul_right _ (by omega)
        dsimp only [F] at hFs; omega
      have hmid_s : (pn * ((pd : ℤ) * (q : ℤ))).natAbs.size ≤
          (4 * K + 1) * xD.size + 1 + (Nat.factorial (4 * K + 1)).size :=
        le_trans (nat_size_mono hmid_na) hsinDen_s
      have hsgn_na : ((-1 : ℤ) ^ k).natAbs = 1 := by
        rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow]
      have hterm_s : termZ.natAbs.size ≤
          (4 * K + 1) * xD.size + 1 + (Nat.factorial (4 * K + 1)).size := by
        have hna : termZ.natAbs = (pn * ((pd : ℤ) * (q : ℤ))).natAbs := by
          dsimp only [termZ]
          rw [Int.natAbs_mul, hsgn_na, one_mul]
        rw [hna]; exact hmid_s
      have hacc_s : (sinScaled xN xD K k).natAbs.size ≤
          (4 * K + 3).size + (4 * K + 1) * xD.size + 1 + (Nat.factorial (4 * K + 1)).size := by
        have h1 := sinScaled_natAbs_le xN xD K k hK hxN (le_of_lt hk)
        have h2 : k * sinDenN xD K ≤ (4 * K + 3) * sinDenN xD K := Nat.mul_le_mul_right _ (by omega)
        have h3 := nat_size_mono (le_trans h1 h2)
        have h4 := nat_size_mul_le (4 * K + 3) (sinDenN xD K)
        omega
      have ho_s : (2 * k + 1).size ≤ (4 * K + 3).size := nat_size_mono (by omega)
      have ho1_s : (2 * k + 2).size ≤ (4 * K + 3).size := nat_size_mono (by omega)
      have ho2_s : (2 * k + 3).size ≤ (4 * K + 3).size := nat_size_mono (by omega)
      have h1 : DetSpec (.assign rQ (.div (.var rF) (.var rFac)))
          (fun e => Inv k e ∧ e rK = valOfNat k ∧ e rLim = valOfNat (2 * K))
          (fun _ e' => Inv k e' ∧ e' rQ = valOfNat q) (fun _ => 3 * M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rQ _ _ (fun _ => valOfNat q) (3 * M ^ 2)
          (fun e ⟨⟨_, h1, _, _, _, _, h6, _, _, _⟩, _, _⟩ =>
            (evalExpr_div_nat e (.var rF) (.var rFac) F _ h1 h6).1)
          (fun e ⟨⟨_, h1, _, _, _, _, h6, _, _, _⟩, _, _⟩ => by
            rw [(evalExpr_div_nat e (.var rF) (.var rFac) F _ h1 h6).2]
            simp only [evalExpr, h1, h6, bitLen_valOfNat]
            have := hProdM F.size (Nat.factorial (2 * k + 1)).size (by omega) (by omega); omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hk', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, _, _⟩ he' _
        exact ⟨⟨hk', by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h3,
          by rw [he', envSet_ne _ (by omega)]; exact h4,
          by rw [he', envSet_ne _ (by omega)]; exact h5,
          by rw [he', envSet_ne _ (by omega)]; exact h6,
          by rw [he', envSet_ne _ (by omega)]; exact h7,
          by rw [he', envSet_ne _ (by omega)]; exact h8,
          by rw [he', envSet_ne _ (by omega)]; exact h9⟩, by rw [he', envSet_self]⟩
      have h2 : DetSpec (.assign rTerm (.mul (.var rSgn) (.mul (.var rPowN) (.mul (.var rPowD) (.var rQ)))))
          (fun e => Inv k e ∧ e rQ = valOfNat q)
          (fun _ e' => Inv k e' ∧ e' rTerm = valOfInt termZ) (fun _ => 7 * M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rTerm _ _ (fun _ => valOfInt termZ) (7 * M ^ 2)
          (fun e ⟨⟨_, _, _, _, h4, h5, _, _, h8, _⟩, hQ⟩ => by
            have h5' : e rPowD = valOfNat pd := by simpa [hk] using h5
            obtain ⟨m1, _⟩ := evalExpr_mul_nat e (.var rPowD) (.var rQ) pd q h5' hQ
            have m1' : (evalExpr e (.mul (.var rPowD) (.var rQ))).1 = valOfInt ((pd : ℤ) * (q : ℤ)) := by
              simpa [valOfNat, valOfInt] using m1
            obtain ⟨m2, _⟩ := evalExpr_mul_int e (.var rPowN) _ pn ((pd : ℤ) * (q : ℤ)) h4 m1'
            exact (evalExpr_mul_int e (.var rSgn) _ ((-1 : ℤ) ^ k) _ h8 m2).1)
          (fun e ⟨⟨_, _, _, _, h4, h5, _, _, h8, _⟩, hQ⟩ => by
            have h4' : e rPowN = valOfInt pn := h4
            have h5' : e rPowD = valOfNat pd := by simpa [hk] using h5
            set e1 : Expr := .mul (.var rPowD) (.var rQ)
            set e2 : Expr := .mul (.var rPowN) e1
            obtain ⟨m1, cm1⟩ := evalExpr_mul_nat e (.var rPowD) (.var rQ) pd q h5' hQ
            have m1' : (evalExpr e e1).1 = valOfInt ((pd : ℤ) * (q : ℤ)) := by
              simpa [e1, valOfNat, valOfInt] using m1
            obtain ⟨m2, cm2⟩ := evalExpr_mul_int e (.var rPowN) e1 pn ((pd : ℤ) * (q : ℤ)) h4' m1'
            obtain ⟨_, cm3⟩ := evalExpr_mul_int e (.var rSgn) e2 ((-1 : ℤ) ^ k) _ h8 m2
            change (evalExpr e (.mul (.var rSgn) e2)).2 ≤ 7 * M ^ 2
            rw [cm3, cm2, cm1]
            simp only [evalExpr, h8, h4', h5', hQ, bitLen_valOfNat, bitLen_valOfInt, hsgn_na,
              nat_size_one, int_natAbs_natCast_mul]
            have hp1 := hProdM pd.size q.size (by omega) (by omega)
            have hp2 := hProdM pn.natAbs.size (pd * q).size (by omega) (by omega)
            have hp3 := hProdM 1 (pn * ((pd : ℤ) * (q : ℤ))).natAbs.size (by omega) (by omega)
            omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨hk', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, _⟩ he' _
        exact ⟨⟨hk', by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h3,
          by rw [he', envSet_ne _ (by omega)]; exact h4,
          by rw [he', envSet_ne _ (by omega)]; exact h5,
          by rw [he', envSet_ne _ (by omega)]; exact h6,
          by rw [he', envSet_ne _ (by omega)]; exact h7,
          by rw [he', envSet_ne _ (by omega)]; exact h8,
          by rw [he', envSet_ne _ (by omega)]; exact h9⟩, by rw [he', envSet_self]⟩
      set St : ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → (ℕ → Val) → Prop := fun a s pn' pd' fac' odd' e =>
        e rF = valOfNat F ∧ e rXN2 = valOfInt (xN * xN) ∧ e rXD2 = valOfNat (xD * xD) ∧
        e rAcc = valOfInt a ∧ e rSgn = valOfInt s ∧ e rPowN = valOfInt pn' ∧
        e rPowD = valOfNat pd' ∧ e rFac = valOfNat fac' ∧ e rOdd = valOfNat odd'
      have h3 : DetSpec (.assign rAcc (.add (.var rAcc) (.var rTerm)))
          (fun e => Inv k e ∧ e rTerm = valOfInt termZ)
          (fun _ e' => St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ k) pn pd
            (Nat.factorial (2 * k + 1)) (2 * k + 1) e') (fun _ => M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rAcc _ _
          (fun _ => valOfInt (sinScaled xN xD K (k + 1))) (M ^ 2)
          (fun e ⟨⟨_, _, _, _, _, _, _, h7, _, _⟩, hT⟩ => by
            rw [(evalExpr_add_int e (.var rAcc) (.var rTerm) _ _ h7 hT).1]
            congr 1; unfold sinScaled; rw [Finset.sum_range_succ]; dsimp only [termZ, pn, pd, q, F]; ring)
          (fun e ⟨⟨_, _, _, _, _, _, _, h7, _, _⟩, hT⟩ => by
            rw [(evalExpr_add_int e (.var rAcc) (.var rTerm) _ _ h7 hT).2]
            simp only [evalExpr, h7, hT, bitLen_valOfInt]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨⟨_, h1, h2, h3, h4, h5, h6, _, h8, h9⟩, _⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h3, by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; exact h8,
          by rw [he', envSet_ne _ (by omega)]; exact h4,
          by rw [he', envSet_ne _ (by omega)]; simpa [hk] using h5,
          by rw [he', envSet_ne _ (by omega)]; exact h6,
          by rw [he', envSet_ne _ (by omega)]; exact h9⟩
      have h4 : DetSpec (.assign rSgn (.sub (.const 0) (.var rSgn)))
          (St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ k) pn pd (Nat.factorial (2 * k + 1)) (2 * k + 1))
          (fun _ e' => St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ (k + 1)) pn pd
            (Nat.factorial (2 * k + 1)) (2 * k + 1) e') (fun _ => M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rSgn _ _
          (fun _ => valOfInt ((-1 : ℤ) ^ (k + 1))) (M ^ 2)
          (fun e ⟨_, _, _, _, hS, _, _, _, _⟩ => by
            have h0c : (evalExpr e (.const 0)).1 = valOfInt 0 := rfl
            rw [(evalExpr_sub_int e (.const 0) (.var rSgn) 0 _ h0c hS).1]
            congr 1; rw [pow_succ]; ring)
          (fun e ⟨_, _, _, _, hS, _, _, _, _⟩ => by
            have h0c : (evalExpr e (.const 0)).1 = valOfInt 0 := rfl
            rw [(evalExpr_sub_int e (.const 0) (.var rSgn) 0 _ h0c hS).2]
            simp only [evalExpr, hS, bitLen_valOfInt, hsgn_na, nat_size_one,
              Int.natAbs_zero, Nat.size_zero]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨h1, h2, h3, h4, _, h6, h7, h8, h9⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h3,
          by rw [he', envSet_ne _ (by omega)]; exact h4, by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; exact h6,
          by rw [he', envSet_ne _ (by omega)]; exact h7,
          by rw [he', envSet_ne _ (by omega)]; exact h8,
          by rw [he', envSet_ne _ (by omega)]; exact h9⟩
      have h5 : DetSpec (.assign rPowN (.mul (.var rPowN) (.var rXN2)))
          (St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ (k + 1)) pn pd (Nat.factorial (2 * k + 1)) (2 * k + 1))
          (fun _ e' => St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ (k + 1)) (xN ^ (2 * (k + 1) + 1)) pd
            (Nat.factorial (2 * k + 1)) (2 * k + 1) e') (fun _ => 3 * M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rPowN _ _
          (fun _ => valOfInt (xN ^ (2 * (k + 1) + 1))) (3 * M ^ 2)
          (fun e ⟨_, h2, _, _, _, h6, _, _, _⟩ => by
            rw [(evalExpr_mul_int e (.var rPowN) (.var rXN2) pn (xN * xN) h6 h2).1]
            congr 1; dsimp only [pn]; ring)
          (fun e ⟨_, h2, _, _, _, h6, _, _, _⟩ => by
            rw [(evalExpr_mul_int e (.var rPowN) (.var rXN2) pn (xN * xN) h6 h2).2]
            simp only [evalExpr, h6, h2, bitLen_valOfInt]
            have := hProdM pn.natAbs.size (xN * xN).natAbs.size (by omega) (by omega); omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨h1, h2, h3, h4, h5, _, h7, h8, h9⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h3,
          by rw [he', envSet_ne _ (by omega)]; exact h4,
          by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; exact h7,
          by rw [he', envSet_ne _ (by omega)]; exact h8,
          by rw [he', envSet_ne _ (by omega)]; exact h9⟩
      set pd1 := if k + 1 < 2 * K then xD ^ (4 * K - 2 - 2 * (k + 1)) else 0
      have h6 : DetSpec (.assign rPowD (.div (.var rPowD) (.var rXD2)))
          (St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ (k + 1)) (xN ^ (2 * (k + 1) + 1)) pd
            (Nat.factorial (2 * k + 1)) (2 * k + 1))
          (fun _ e' => St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ (k + 1)) (xN ^ (2 * (k + 1) + 1)) pd1
            (Nat.factorial (2 * k + 1)) (2 * k + 1) e') (fun _ => 3 * M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rPowD _ _ (fun _ => valOfNat pd1) (3 * M ^ 2)
          (fun e ⟨_, _, h3, _, _, _, h7, _, _⟩ => by
            rw [(evalExpr_div_nat e (.var rPowD) (.var rXD2) pd (xD * xD) h7 h3).1, hpowStep k hk])
          (fun e ⟨_, _, h3, _, _, _, h7, _, _⟩ => by
            rw [(evalExpr_div_nat e (.var rPowD) (.var rXD2) pd (xD * xD) h7 h3).2]
            simp only [evalExpr, h7, h3, bitLen_valOfNat]
            have := hProdM pd.size (xD * xD).size (by omega) (by omega); omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h3,
          by rw [he', envSet_ne _ (by omega)]; exact h4,
          by rw [he', envSet_ne _ (by omega)]; exact h5,
          by rw [he', envSet_ne _ (by omega)]; exact h6, by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; exact h8,
          by rw [he', envSet_ne _ (by omega)]; exact h9⟩
      have h7 : DetSpec (.assign rOdd (.add (.var rOdd) (.const 1)))
          (St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ (k + 1)) (xN ^ (2 * (k + 1) + 1)) pd1
            (Nat.factorial (2 * k + 1)) (2 * k + 1))
          (fun _ e' => St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ (k + 1)) (xN ^ (2 * (k + 1) + 1)) pd1
            (Nat.factorial (2 * k + 1)) (2 * k + 2) e') (fun _ => M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rOdd _ _ (fun _ => valOfNat (2 * k + 2)) (M ^ 2)
          (fun e ⟨_, _, _, _, _, _, _, _, h9⟩ => by
            have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
            rw [(evalExpr_add_nat e (.var rOdd) (.const 1) _ _ h9 h1c).1])
          (fun e ⟨_, _, _, _, _, _, _, _, h9⟩ => by
            have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
            have h1s : (1 : ℕ).size = 1 := nat_size_one
            have h1a : (1 : ℤ).natAbs = 1 := rfl
            rw [(evalExpr_add_nat e (.var rOdd) (.const 1) _ _ h9 h1c).2]
            simp only [evalExpr, h9, bitLen_valOfNat, h1a, h1s]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h3,
          by rw [he', envSet_ne _ (by omega)]; exact h4,
          by rw [he', envSet_ne _ (by omega)]; exact h5,
          by rw [he', envSet_ne _ (by omega)]; exact h6,
          by rw [he', envSet_ne _ (by omega)]; exact h7,
          by rw [he', envSet_ne _ (by omega)]; exact h8, by rw [he', envSet_self]⟩
      have h8 : DetSpec (.assign rFac (.mul (.var rFac) (.var rOdd)))
          (St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ (k + 1)) (xN ^ (2 * (k + 1) + 1)) pd1
            (Nat.factorial (2 * k + 1)) (2 * k + 2))
          (fun _ e' => St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ (k + 1)) (xN ^ (2 * (k + 1) + 1)) pd1
            (Nat.factorial (2 * k + 2)) (2 * k + 2) e') (fun _ => 3 * M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rFac _ _
          (fun _ => valOfNat (Nat.factorial (2 * k + 2))) (3 * M ^ 2)
          (fun e ⟨_, _, _, _, _, _, _, h8, h9⟩ => by
            rw [(evalExpr_mul_nat e (.var rFac) (.var rOdd) _ _ h8 h9).1, mul_comm, ← Nat.factorial_succ])
          (fun e ⟨_, _, _, _, _, _, _, h8, h9⟩ => by
            rw [(evalExpr_mul_nat e (.var rFac) (.var rOdd) _ _ h8 h9).2]
            simp only [evalExpr, h8, h9, bitLen_valOfNat]
            have := hProdM (Nat.factorial (2 * k + 1)).size (2 * k + 2).size (by omega) (by omega)
            omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h3,
          by rw [he', envSet_ne _ (by omega)]; exact h4,
          by rw [he', envSet_ne _ (by omega)]; exact h5,
          by rw [he', envSet_ne _ (by omega)]; exact h6,
          by rw [he', envSet_ne _ (by omega)]; exact h7, by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; exact h9⟩
      have h9 : DetSpec (.assign rOdd (.add (.var rOdd) (.const 1)))
          (St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ (k + 1)) (xN ^ (2 * (k + 1) + 1)) pd1
            (Nat.factorial (2 * k + 2)) (2 * k + 2))
          (fun _ e' => St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ (k + 1)) (xN ^ (2 * (k + 1) + 1)) pd1
            (Nat.factorial (2 * k + 2)) (2 * (k + 1) + 1) e') (fun _ => M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rOdd _ _
          (fun _ => valOfNat (2 * (k + 1) + 1)) (M ^ 2)
          (fun e ⟨_, _, _, _, _, _, _, _, h9⟩ => by
            have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
            rw [(evalExpr_add_nat e (.var rOdd) (.const 1) _ _ h9 h1c).1]; congr 1)
          (fun e ⟨_, _, _, _, _, _, _, _, h9⟩ => by
            have h1c : (evalExpr e (.const 1)).1 = valOfNat 1 := rfl
            have h1s : (1 : ℕ).size = 1 := nat_size_one
            have h1a : (1 : ℤ).natAbs = 1 := rfl
            rw [(evalExpr_add_nat e (.var rOdd) (.const 1) _ _ h9 h1c).2]
            simp only [evalExpr, h9, bitLen_valOfNat, h1a, h1s]; omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ he' _
        exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h3,
          by rw [he', envSet_ne _ (by omega)]; exact h4,
          by rw [he', envSet_ne _ (by omega)]; exact h5,
          by rw [he', envSet_ne _ (by omega)]; exact h6,
          by rw [he', envSet_ne _ (by omega)]; exact h7,
          by rw [he', envSet_ne _ (by omega)]; exact h8, by rw [he', envSet_self]⟩
      have h10 : DetSpec (.assign rFac (.mul (.var rFac) (.var rOdd)))
          (St (sinScaled xN xD K (k + 1)) ((-1 : ℤ) ^ (k + 1)) (xN ^ (2 * (k + 1) + 1)) pd1
            (Nat.factorial (2 * k + 2)) (2 * (k + 1) + 1))
          (fun _ e' => Inv (k + 1) e') (fun _ => 3 * M ^ 2) := by
        refine detSpec_weaken (detSpec_assign_const rFac _ _
          (fun _ => valOfNat (Nat.factorial (2 * (k + 1) + 1))) (3 * M ^ 2)
          (fun e ⟨_, _, _, _, _, _, _, h8, h9⟩ => by
            rw [(evalExpr_mul_nat e (.var rFac) (.var rOdd) _ _ h8 h9).1, mul_comm,
              show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, ← Nat.factorial_succ])
          (fun e ⟨_, _, _, _, _, _, _, h8, h9⟩ => by
            rw [(evalExpr_mul_nat e (.var rFac) (.var rOdd) _ _ h8 h9).2]
            simp only [evalExpr, h8, h9, bitLen_valOfNat]
            have ho2_s' : (2 * (k + 1) + 1).size ≤ (4 * K + 3).size := by
              rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]; exact ho2_s
            have := hProdM (Nat.factorial (2 * k + 2)).size (2 * (k + 1) + 1).size
              (by omega) (by omega)
            omega))
          (fun _ h => h) ?_ (fun _ _ => le_rfl)
        intro e e' ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩ he' _
        exact ⟨hk, by rw [he', envSet_ne _ (by omega)]; exact h1,
          by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h3,
          by rw [he', envSet_ne _ (by omega)]; exact h6,
          by rw [he', envSet_ne _ (by omega)]; exact h7, by rw [he', envSet_self],
          by rw [he', envSet_ne _ (by omega)]; exact h4,
          by rw [he', envSet_ne _ (by omega)]; exact h5,
          by rw [he', envSet_ne _ (by omega)]; exact h9⟩
      have s9 := detSpec_seq_const h9 h10 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s8 := detSpec_seq_const h8 s9 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s7 := detSpec_seq_const h7 s8 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s6 := detSpec_seq_const h6 s7 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s5 := detSpec_seq_const h5 s6 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s4 := detSpec_seq_const h4 s5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s3 := detSpec_seq_const h3 s4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      have s2 := detSpec_seq_const h2 s3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
      refine detSpec_weaken (detSpec_seq_const h1 s2 (fun _ _ _ hp _ => hp)
        (fun _ _ _ _ _ hp₂ _ _ => hp₂)) (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => by omega))
  refine detSpec_weaken hFor (fun _ h => h) (fun _ _ _ ⟨⟨_, _, _, _, _, _, _, h7, _, _⟩, _, _⟩ _ => h7) ?_
  intro _ _
  have h1 : (5 * (2 * K).size + 17) + (1 + 40 * M ^ 2 + (2 * (2 * K).size + 10)) ≤ 50 * M ^ 2 := by omega
  have h2 : (2 * K) * ((5 * (2 * K).size + 17) + (1 + 40 * M ^ 2 + (2 * (2 * K).size + 10))) ≤
      (2 * K) * (50 * M ^ 2) := Nat.mul_le_mul_left _ h1
  have h3 : 60 * (2 * K + 1) * M ^ 2 = 60 * M ^ 2 + (2 * K) * (60 * M ^ 2) := by ring
  have h4 : (2 * K) * (50 * M ^ 2) ≤ (2 * K) * (60 * M ^ 2) := Nat.mul_le_mul_left _ (by omega)
  change _ ≤ 60 * (2 * K + 1) * M ^ 2
  omega

private lemma progSinScaled_init_spec (xNReg xDReg limReg fReg powDReg base : ℕ)
    (xN : ℤ) (xD K : ℕ) (hK : 1 ≤ K) (hxN : xN.natAbs ≤ xD)
    (hD : OutBlock xDReg base 15) (hL : OutBlock limReg base 15)
    (hF : OutBlock fReg base 15) (hP : OutBlock powDReg base 15) :
    DetSpec (progSinScaledInit xNReg xDReg limReg fReg powDReg base)
      (fun env => env xNReg = valOfInt xN ∧ env xDReg = valOfNat xD ∧
        env limReg = valOfNat (2 * K) ∧ env fReg = valOfNat (Nat.factorial (4 * K - 1)) ∧
        env powDReg = valOfNat (xD ^ (4 * K - 2)))
      (fun _ e' => (0 ≤ 2 * K ∧ e' (base + 3) = valOfNat (Nat.factorial (4 * K - 1)) ∧
        e' (base + 5) = valOfInt (xN * xN) ∧ e' (base + 6) = valOfNat (xD * xD) ∧
        e' (base + 7) = valOfInt (xN ^ 1) ∧
        e' (base + 4) = valOfNat (if 0 < 2 * K then xD ^ (4 * K - 2 - 2 * 0) else 0) ∧
        e' (base + 8) = valOfNat (Nat.factorial 1) ∧ e' (base + 9) = valOfInt (sinScaled xN xD K 0) ∧
        e' (base + 10) = valOfInt ((-1 : ℤ) ^ 0) ∧ e' (base + 11) = valOfNat 1) ∧
        e' (base + 2) = valOfNat (2 * K))
      (fun _ => 20 *
        ((4 * K + 1) * xD.size + (Nat.factorial (4 * K + 1)).size + (4 * K + 3).size + 10) ^ 2) := by
  unfold progSinScaledInit
  set rXN := base; set rXD := base + 1; set rLim := base + 2; set rF := base + 3
  set rPowD := base + 4; set rXN2 := base + 5; set rXD2 := base + 6; set rPowN := base + 7
  set rFac := base + 8; set rAcc := base + 9; set rSgn := base + 10; set rOdd := base + 11
  set F := Nat.factorial (4 * K - 1)
  set P0 := xD ^ (4 * K - 2)
  set M := (4 * K + 1) * xD.size + (Nat.factorial (4 * K + 1)).size + (4 * K + 3).size + 10
  have hM10 : 10 ≤ M := by omega
  have hM_sq : 10 * M ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right M hM10
  have hxNs : xN.natAbs.size ≤ xD.size := nat_size_mono hxN
  have h2Ks : (2 * K).size ≤ (4 * K + 3).size := nat_size_mono (by omega)
  have hFs : F.size ≤ (Nat.factorial (4 * K + 1)).size :=
    nat_size_mono (Nat.factorial_le (by omega))
  have hxD_ge2 : 2 * xD.size ≤ (4 * K + 1) * xD.size :=
    Nat.mul_le_mul_right _ (by omega)
  have hP0_s : P0.size ≤ (4 * K + 1) * xD.size + 1 := by
    have h1 := nat_size_pow_le xD (4 * K - 2)
    have h2 : (4 * K - 2) * xD.size ≤ (4 * K + 1) * xD.size := Nat.mul_le_mul_right _ (by omega)
    dsimp only [P0]; omega
  have hProdM : ∀ a₁ a₂ : ℕ, a₁ + 2 ≤ M → a₂ + 2 ≤ M → (a₁ + 2) * (a₂ + 2) ≤ M ^ 2 := by
    intro a₁ a₂ h1 h2; rw [sq]; exact Nat.mul_le_mul h1 h2
  have hI1 : DetSpec (.assign rXN (.var xNReg))
      (fun e => e xNReg = valOfInt xN ∧ e xDReg = valOfNat xD ∧ e limReg = valOfNat (2 * K) ∧
        e fReg = valOfNat F ∧ e powDReg = valOfNat P0)
      (fun _ e' => e' rXN = valOfInt xN ∧ e' xDReg = valOfNat xD ∧ e' limReg = valOfNat (2 * K) ∧
        e' fReg = valOfNat F ∧ e' powDReg = valOfNat P0) (fun _ => M) := by
    refine detSpec_weaken (detSpec_assign_const rXN _ _ (fun _ => valOfInt xN) M
      (fun e h => by simp [evalExpr, h.1]) (fun e h => by simp [evalExpr, h.1, bitLen_valOfInt]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨_, h2, h3, h4, h5⟩ he' _
    exact ⟨by rw [he', envSet_self],
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hD ⟨by omega, by omega⟩)]; exact h2,
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hL ⟨by omega, by omega⟩)]; exact h3,
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hF ⟨by omega, by omega⟩)]; exact h4,
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hP ⟨by omega, by omega⟩)]; exact h5⟩
  have hI2 : DetSpec (.assign rXD (.var xDReg))
      (fun e => e rXN = valOfInt xN ∧ e xDReg = valOfNat xD ∧ e limReg = valOfNat (2 * K) ∧
        e fReg = valOfNat F ∧ e powDReg = valOfNat P0)
      (fun _ e' => e' rXN = valOfInt xN ∧ e' rXD = valOfNat xD ∧ e' limReg = valOfNat (2 * K) ∧
        e' fReg = valOfNat F ∧ e' powDReg = valOfNat P0) (fun _ => M) := by
    refine detSpec_weaken (detSpec_assign_const rXD _ _ (fun _ => valOfNat xD) M
      (fun e h => by simp [evalExpr, h.2.1]) (fun e h => by simp [evalExpr, h.2.1, bitLen_valOfNat]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _, h3, h4, h5⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1, by rw [he', envSet_self],
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hL ⟨by omega, by omega⟩)]; exact h3,
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hF ⟨by omega, by omega⟩)]; exact h4,
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hP ⟨by omega, by omega⟩)]; exact h5⟩
  have hI3 : DetSpec (.assign rLim (.var limReg))
      (fun e => e rXN = valOfInt xN ∧ e rXD = valOfNat xD ∧ e limReg = valOfNat (2 * K) ∧
        e fReg = valOfNat F ∧ e powDReg = valOfNat P0)
      (fun _ e' => e' rXN = valOfInt xN ∧ e' rXD = valOfNat xD ∧ e' rLim = valOfNat (2 * K) ∧
        e' fReg = valOfNat F ∧ e' powDReg = valOfNat P0) (fun _ => M) := by
    refine detSpec_weaken (detSpec_assign_const rLim _ _ (fun _ => valOfNat (2 * K)) M
      (fun e h => by simp [evalExpr, h.2.2.1])
      (fun e h => by simp [evalExpr, h.2.2.1, bitLen_valOfNat]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, _, h4, h5⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2, by rw [he', envSet_self],
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hF ⟨by omega, by omega⟩)]; exact h4,
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hP ⟨by omega, by omega⟩)]; exact h5⟩
  have hI4 : DetSpec (.assign rF (.var fReg))
      (fun e => e rXN = valOfInt xN ∧ e rXD = valOfNat xD ∧ e rLim = valOfNat (2 * K) ∧
        e fReg = valOfNat F ∧ e powDReg = valOfNat P0)
      (fun _ e' => e' rXN = valOfInt xN ∧ e' rXD = valOfNat xD ∧ e' rLim = valOfNat (2 * K) ∧
        e' rF = valOfNat F ∧ e' powDReg = valOfNat P0) (fun _ => M) := by
    refine detSpec_weaken (detSpec_assign_const rF _ _ (fun _ => valOfNat F) M
      (fun e h => by simp [evalExpr, h.2.2.2.1])
      (fun e h => by simp [evalExpr, h.2.2.2.1, bitLen_valOfNat]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, _, h5⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3, by rw [he', envSet_self],
      by rw [he', envSet_ne _ (outBlock_ne_inBlock hP ⟨by omega, by omega⟩)]; exact h5⟩
  have hI5 : DetSpec (.assign rPowD (.var powDReg))
      (fun e => e rXN = valOfInt xN ∧ e rXD = valOfNat xD ∧ e rLim = valOfNat (2 * K) ∧
        e rF = valOfNat F ∧ e powDReg = valOfNat P0)
      (fun _ e' => e' rXN = valOfInt xN ∧ e' rXD = valOfNat xD ∧ e' rLim = valOfNat (2 * K) ∧
        e' rF = valOfNat F ∧ e' rPowD = valOfNat P0) (fun _ => M) := by
    refine detSpec_weaken (detSpec_assign_const rPowD _ _ (fun _ => valOfNat P0) M
      (fun e h => by simp [evalExpr, h.2.2.2.2])
      (fun e h => by simp [evalExpr, h.2.2.2.2, bitLen_valOfNat]; omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, _⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4, by rw [he', envSet_self]⟩
  have hI6 : DetSpec (.assign rXN2 (.mul (.var rXN) (.var rXN)))
      (fun e => e rXN = valOfInt xN ∧ e rXD = valOfNat xD ∧ e rLim = valOfNat (2 * K) ∧
        e rF = valOfNat F ∧ e rPowD = valOfNat P0)
      (fun _ e' => e' rXN = valOfInt xN ∧ e' rXD = valOfNat xD ∧ e' rLim = valOfNat (2 * K) ∧
        e' rF = valOfNat F ∧ e' rPowD = valOfNat P0 ∧ e' rXN2 = valOfInt (xN * xN))
      (fun _ => 3 * M ^ 2) := by
    refine detSpec_weaken (detSpec_assign_const rXN2 _ _ (fun _ => valOfInt (xN * xN)) (3 * M ^ 2)
      (fun e ⟨h1, _, _, _, _⟩ => (evalExpr_mul_int e (.var rXN) (.var rXN) xN xN h1 h1).1)
      (fun e ⟨h1, _, _, _, _⟩ => by
        rw [(evalExpr_mul_int e (.var rXN) (.var rXN) xN xN h1 h1).2]
        simp only [evalExpr, h1, bitLen_valOfInt]
        have := hProdM xN.natAbs.size xN.natAbs.size (by omega) (by omega); omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self]⟩
  have hI7 : DetSpec (.assign rXD2 (.mul (.var rXD) (.var rXD)))
      (fun e => e rXN = valOfInt xN ∧ e rXD = valOfNat xD ∧ e rLim = valOfNat (2 * K) ∧
        e rF = valOfNat F ∧ e rPowD = valOfNat P0 ∧ e rXN2 = valOfInt (xN * xN))
      (fun _ e' => e' rXN = valOfInt xN ∧ e' rLim = valOfNat (2 * K) ∧ e' rF = valOfNat F ∧
        e' rPowD = valOfNat P0 ∧ e' rXN2 = valOfInt (xN * xN) ∧ e' rXD2 = valOfNat (xD * xD))
      (fun _ => 3 * M ^ 2) := by
    refine detSpec_weaken (detSpec_assign_const rXD2 _ _ (fun _ => valOfNat (xD * xD)) (3 * M ^ 2)
      (fun e ⟨_, h2, _, _, _, _⟩ => (evalExpr_mul_nat e (.var rXD) (.var rXD) xD xD h2 h2).1)
      (fun e ⟨_, h2, _, _, _, _⟩ => by
        rw [(evalExpr_mul_nat e (.var rXD) (.var rXD) xD xD h2 h2).2]
        simp only [evalExpr, h2, bitLen_valOfNat]
        have := hProdM xD.size xD.size (by omega) (by omega); omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _, h3, h4, h5, h6⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6, by rw [he', envSet_self]⟩
  have hI8 : DetSpec (.assign rPowN (.var rXN))
      (fun e => e rXN = valOfInt xN ∧ e rLim = valOfNat (2 * K) ∧ e rF = valOfNat F ∧
        e rPowD = valOfNat P0 ∧ e rXN2 = valOfInt (xN * xN) ∧ e rXD2 = valOfNat (xD * xD))
      (fun _ e' => e' rLim = valOfNat (2 * K) ∧ e' rF = valOfNat F ∧ e' rPowD = valOfNat P0 ∧
        e' rXN2 = valOfInt (xN * xN) ∧ e' rXD2 = valOfNat (xD * xD) ∧ e' rPowN = valOfInt xN)
      (fun _ => M) :=
    detSpec_weaken (detSpec_assign_const rPowN _ _ (fun _ => valOfInt xN) M
      (fun e h => by simp [evalExpr, h.1]) (fun e h => by simp [evalExpr, h.1, bitLen_valOfInt]; omega))
      (fun _ h => h) (fun e e' ⟨_, h2, h3, h4, h5, h6⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3,
         by rw [he', envSet_ne _ (by omega)]; exact h4,
         by rw [he', envSet_ne _ (by omega)]; exact h5,
         by rw [he', envSet_ne _ (by omega)]; exact h6, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have hI9 : DetSpec (.assign rFac (.const 1))
      (fun e => e rLim = valOfNat (2 * K) ∧ e rF = valOfNat F ∧ e rPowD = valOfNat P0 ∧
        e rXN2 = valOfInt (xN * xN) ∧ e rXD2 = valOfNat (xD * xD) ∧ e rPowN = valOfInt xN)
      (fun _ e' => e' rLim = valOfNat (2 * K) ∧ e' rF = valOfNat F ∧ e' rPowD = valOfNat P0 ∧
        e' rXN2 = valOfInt (xN * xN) ∧ e' rXD2 = valOfNat (xD * xD) ∧ e' rPowN = valOfInt xN ∧
        e' rFac = valOfNat 1) (fun _ => 3) :=
    detSpec_weaken (detSpec_assign_const rFac (.const 1) _ (fun _ => valOfNat 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one]))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4, h5, h6⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3,
         by rw [he', envSet_ne _ (by omega)]; exact h4,
         by rw [he', envSet_ne _ (by omega)]; exact h5,
         by rw [he', envSet_ne _ (by omega)]; exact h6, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have hI10 : DetSpec (.assign rAcc (.const 0))
      (fun e => e rLim = valOfNat (2 * K) ∧ e rF = valOfNat F ∧ e rPowD = valOfNat P0 ∧
        e rXN2 = valOfInt (xN * xN) ∧ e rXD2 = valOfNat (xD * xD) ∧ e rPowN = valOfInt xN ∧
        e rFac = valOfNat 1)
      (fun _ e' => e' rLim = valOfNat (2 * K) ∧ e' rF = valOfNat F ∧ e' rPowD = valOfNat P0 ∧
        e' rXN2 = valOfInt (xN * xN) ∧ e' rXD2 = valOfNat (xD * xD) ∧ e' rPowN = valOfInt xN ∧
        e' rFac = valOfNat 1 ∧ e' rAcc = valOfInt 0) (fun _ => 2) :=
    detSpec_weaken (detSpec_assign_const rAcc (.const 0) _ (fun _ => valOfInt 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr]))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4, h5, h6, h7⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3,
         by rw [he', envSet_ne _ (by omega)]; exact h4,
         by rw [he', envSet_ne _ (by omega)]; exact h5,
         by rw [he', envSet_ne _ (by omega)]; exact h6,
         by rw [he', envSet_ne _ (by omega)]; exact h7, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have hI11 : DetSpec (.assign rSgn (.const 1))
      (fun e => e rLim = valOfNat (2 * K) ∧ e rF = valOfNat F ∧ e rPowD = valOfNat P0 ∧
        e rXN2 = valOfInt (xN * xN) ∧ e rXD2 = valOfNat (xD * xD) ∧ e rPowN = valOfInt xN ∧
        e rFac = valOfNat 1 ∧ e rAcc = valOfInt 0)
      (fun _ e' => e' rLim = valOfNat (2 * K) ∧ e' rF = valOfNat F ∧ e' rPowD = valOfNat P0 ∧
        e' rXN2 = valOfInt (xN * xN) ∧ e' rXD2 = valOfNat (xD * xD) ∧ e' rPowN = valOfInt xN ∧
        e' rFac = valOfNat 1 ∧ e' rAcc = valOfInt 0 ∧ e' rSgn = valOfInt 1) (fun _ => 3) :=
    detSpec_weaken (detSpec_assign_const rSgn (.const 1) _ (fun _ => valOfInt 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one]))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3,
         by rw [he', envSet_ne _ (by omega)]; exact h4,
         by rw [he', envSet_ne _ (by omega)]; exact h5,
         by rw [he', envSet_ne _ (by omega)]; exact h6,
         by rw [he', envSet_ne _ (by omega)]; exact h7,
         by rw [he', envSet_ne _ (by omega)]; exact h8, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have hI12 : DetSpec (.assign rOdd (.const 1))
      (fun e => e rLim = valOfNat (2 * K) ∧ e rF = valOfNat F ∧ e rPowD = valOfNat P0 ∧
        e rXN2 = valOfInt (xN * xN) ∧ e rXD2 = valOfNat (xD * xD) ∧ e rPowN = valOfInt xN ∧
        e rFac = valOfNat 1 ∧ e rAcc = valOfInt 0 ∧ e rSgn = valOfInt 1)
      (fun _ e' => (0 ≤ 2 * K ∧ e' rF = valOfNat F ∧ e' rXN2 = valOfInt (xN * xN) ∧
        e' rXD2 = valOfNat (xD * xD) ∧ e' rPowN = valOfInt (xN ^ 1) ∧
        e' rPowD = valOfNat (if 0 < 2 * K then xD ^ (4 * K - 2 - 2 * 0) else 0) ∧
        e' rFac = valOfNat (Nat.factorial 1) ∧ e' rAcc = valOfInt (sinScaled xN xD K 0) ∧
        e' rSgn = valOfInt ((-1 : ℤ) ^ 0) ∧ e' rOdd = valOfNat 1) ∧ e' rLim = valOfNat (2 * K))
      (fun _ => 3) :=
    detSpec_weaken (detSpec_assign_const rOdd (.const 1) _ (fun _ => valOfNat 1) 3
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr, nat_size_one]))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ he' _ =>
        ⟨⟨Nat.zero_le _, by rw [he', envSet_ne _ (by omega)]; exact h2,
          by rw [he', envSet_ne _ (by omega)]; exact h4,
          by rw [he', envSet_ne _ (by omega)]; exact h5,
          by rw [he', envSet_ne _ (by omega)]; simpa using h6,
          by rw [he', envSet_ne _ (by omega)]; simpa [show 0 < 2 * K by omega, P0] using h3,
          by rw [he', envSet_ne _ (by omega)]; simpa using h7,
          by rw [he', envSet_ne _ (by omega)]; simpa [sinScaled] using h8,
          by rw [he', envSet_ne _ (by omega)]; simpa using h9,
          by rw [he', envSet_self]⟩,
         by rw [he', envSet_ne _ (by omega)]; exact h1⟩)
      (fun _ _ => le_rfl)
  have p5 := detSpec_seq_const hI5 hI6 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have p4 := detSpec_seq_const hI4 p5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have p3 := detSpec_seq_const hI3 p4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have p2 := detSpec_seq_const hI2 p3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hFirst : DetSpec _ _
      (fun _ e' => e' rXN = valOfInt xN ∧ e' rXD = valOfNat xD ∧ e' rLim = valOfNat (2 * K) ∧
        e' rF = valOfNat F ∧ e' rPowD = valOfNat P0 ∧ e' rXN2 = valOfInt (xN * xN))
      (fun _ => 10 * M ^ 2) :=
    detSpec_weaken (detSpec_seq_const hI1 p2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => by omega)
  have q11 := detSpec_seq_const hI11 hI12 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have q10 := detSpec_seq_const hI10 q11 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have q9 := detSpec_seq_const hI9 q10 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have q8 := detSpec_seq_const hI8 q9 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hSecond : DetSpec _ _
      (fun _ e' => (0 ≤ 2 * K ∧ e' rF = valOfNat F ∧ e' rXN2 = valOfInt (xN * xN) ∧
        e' rXD2 = valOfNat (xD * xD) ∧ e' rPowN = valOfInt (xN ^ 1) ∧
        e' rPowD = valOfNat (if 0 < 2 * K then xD ^ (4 * K - 2 - 2 * 0) else 0) ∧
        e' rFac = valOfNat (Nat.factorial 1) ∧ e' rAcc = valOfInt (sinScaled xN xD K 0) ∧
        e' rSgn = valOfInt ((-1 : ℤ) ^ 0) ∧ e' rOdd = valOfNat 1) ∧ e' rLim = valOfNat (2 * K))
      (fun _ => 9 * M ^ 2) :=
    detSpec_weaken (detSpec_seq_const hI7 q8 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂))
      (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => by omega)
  refine detSpec_weaken (detSpec_seq_const hFirst hSecond (fun _ _ _ hp _ => hp)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)) (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  change _ ≤ 20 * M ^ 2
  omega

theorem progSinScaled_spec (xNReg xDReg limReg fReg powDReg dst base : ℕ)
    (xN : ℤ) (xD K : ℕ) (hK : 1 ≤ K) (hxD : 2 ≤ xD) (hxN : xN.natAbs ≤ xD)
    (hD : OutBlock xDReg base 15) (hL : OutBlock limReg base 15)
    (hF : OutBlock fReg base 15) (hP : OutBlock powDReg base 15) :
    DetSpec (progSinScaled xNReg xDReg limReg fReg powDReg dst base)
      (fun env => env xNReg = valOfInt xN ∧ env xDReg = valOfNat xD ∧
        env limReg = valOfNat (2 * K) ∧ env fReg = valOfNat (Nat.factorial (4 * K - 1)) ∧
        env powDReg = valOfNat (xD ^ (4 * K - 2)))
      (fun _ env' => env' dst = valOfInt (sinScaled xN xD K (2 * K)))
      (fun _ => costSinScaled xD K) := by
  unfold progSinScaled
  set rAcc := base + 9
  set M := (4 * K + 1) * xD.size + (Nat.factorial (4 * K + 1)).size + (4 * K + 3).size + 10
  have hM10 : 10 ≤ M := by omega
  have hM_sq : 10 * M ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right M hM10
  have hFs : (Nat.factorial (4 * K - 1)).size ≤ (Nat.factorial (4 * K + 1)).size :=
    nat_size_mono (Nat.factorial_le (by omega))
  have hInit := progSinScaled_init_spec xNReg xDReg limReg fReg powDReg base xN xD K hK hxN hD hL hF hP
  have hFor := progSinScaled_for_spec base xN xD K hK hxD hxN
  have hFin : DetSpec (.assign dst (.var rAcc))
      (fun e => e rAcc = valOfInt (sinScaled xN xD K (2 * K)))
      (fun _ e' => e' dst = valOfInt (sinScaled xN xD K (2 * K))) (fun _ => M) := by
    have hacc_fin : (sinScaled xN xD K (2 * K)).natAbs.size ≤
        (4 * K + 3).size + (4 * K + 1) * xD.size + 1 + (Nat.factorial (4 * K + 1)).size := by
      have h1 := sinScaled_natAbs_le xN xD K (2 * K) hK hxN le_rfl
      have h2 : 2 * K * sinDenN xD K ≤ (4 * K + 3) * sinDenN xD K := Nat.mul_le_mul_right _ (by omega)
      have h3 := nat_size_mono (le_trans h1 h2)
      have h4 := nat_size_mul_le (4 * K + 3) (sinDenN xD K)
      have h5 : (sinDenN xD K).size ≤
          (4 * K + 1) * xD.size + 1 + (Nat.factorial (4 * K + 1)).size := by
        unfold sinDenN
        have ha := nat_size_mul_le (xD ^ (4 * K - 1)) (Nat.factorial (4 * K - 1))
        have hb := nat_size_pow_le xD (4 * K - 1)
        have hc : (4 * K - 1) * xD.size ≤ (4 * K + 1) * xD.size := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    exact detSpec_weaken (detSpec_assign_const dst _ _
      (fun _ => valOfInt (sinScaled xN xD K (2 * K))) M
      (fun e (h7 : e rAcc = valOfInt (sinScaled xN xD K (2 * K))) => by simp [evalExpr, h7])
      (fun e (h7 : e rAcc = valOfInt (sinScaled xN xD K (2 * K))) => by
        simp [evalExpr, h7, bitLen_valOfInt]; omega))
      (fun _ h => h) (fun _ _ _ he' _ => by rw [he', envSet_self]) (fun _ _ => le_rfl)
  have s1 := detSpec_seq_const hFor hFin (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hInit s1 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costSinScaled
  change 1 + 20 * M ^ 2 + (1 + 60 * (2 * K + 1) * M ^ 2 + M) ≤ 200 * (2 * K + 1) * M ^ 2
  have h1 : 100 * M ^ 2 ≤ 100 * (2 * K + 1) * M ^ 2 := by
    rw [show 100 * (2 * K + 1) * M ^ 2 = (2 * K + 1) * (100 * M ^ 2) by ring]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 60 * (2 * K + 1) * M ^ 2 + 100 * (2 * K + 1) * M ^ 2 = 160 * (2 * K + 1) * M ^ 2 := by ring
  have h3 : 160 * (2 * K + 1) * M ^ 2 ≤ 200 * (2 * K + 1) * M ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  omega

/-! #### Main `progApproxTwoSin` program and `O((p + 2)^6)` bit-cost theorem -/

/-- Parameter setup block of `progApproxTwoSinPhase1`. -/
def progApproxTwoSinSetup (pReg base : ℕ) : DetProg :=
  let rP := base
  let rK := base + 1
  let r2K := base + 2
  let r2K1 := base + 3
  let r4K := base + 4
  let r4Km1 := base + 5
  let r4Km2 := base + 6
  let rC5 := base + 7
  let rC239 := base + 8
  .assign rP (.var pReg) ;;
  .assign rK (.add (.var rP) (.const 6)) ;;
  .assign r2K (.add (.var rK) (.var rK)) ;;
  .assign r2K1 (.add (.var r2K) (.const 1)) ;;
  .assign r4K (.add (.var r2K) (.var r2K)) ;;
  .assign r4Km1 (.sub (.var r4K) (.const 1)) ;;
  .assign r4Km2 (.sub (.var r4K) (.const 2)) ;;
  .assign rC5 (.const 5) ;;
  .assign rC239 (.const 239)

/-- Machin rational-combination block of `progApproxTwoSinPhase1`. -/
def progApproxTwoSinCombine (base : ℕ) : DetProg :=
  let rL := base + 9
  let rP5 := base + 10
  let rP239 := base + 11
  let rA5 := base + 12
  let rA239 := base + 13
  let rP5p := base + 14
  let rP239p := base + 15
  let rPiN := base + 16
  let rPiD := base + 17
  let rXD := base + 18
  .assign rP5p (.mul (.var rP5) (.const 5)) ;;
  .assign rP239p (.mul (.var rP239) (.const 239)) ;;
  .assign rPiN (.mul (.const 4)
    (.sub (.mul (.const 4) (.mul (.var rA5) (.var rP239p)))
          (.mul (.var rA239) (.var rP5p)))) ;;
  .assign rPiD (.mul (.var rL) (.mul (.var rP5p) (.var rP239p))) ;;
  .assign rXD (.mul (.const 6434) (.var rPiD))

/-- Phase 1 of `progApproxTwoSin`: computes `(p, 2K, 4K-1, 4K-2, piNumZ K, 6434 * piDenN K)`. -/
def progApproxTwoSinPhase1 (pReg base : ℕ) : DetProg :=
  let r2K := base + 2
  let r2K1 := base + 3
  let r4K := base + 4
  let rC5 := base + 7
  let rC239 := base + 8
  let rL := base + 9
  let rP5 := base + 10
  let rP239 := base + 11
  let rA5 := base + 12
  let rA239 := base + 13
  let sc := base + 24
  progApproxTwoSinSetup pReg base ;;
  progOddProd r2K1 rL sc ;;
  progNatPow rC5 r4K rP5 sc ;;
  progNatPow rC239 r4K rP239 sc ;;
  progAtanScaled rC5 r2K rL rP5 rA5 sc ;;
  progAtanScaled rC239 r2K1 rL rP239 rA239 sc ;;
  progApproxTwoSinCombine base

/-- Deterministic zero-GCD `BitWhile` subroutine taking `pReg = valOfNat p` and writing
`valOfDyadicC ⟨CompilerMath.twoSinNum p, 0, CompilerMath.twoSinExp p⟩` into `dst`.
Uses 39 scratch registers `[base, base + 39)`. -/
def progApproxTwoSin (pReg dst base : ℕ) : DetProg :=
  let rP := base
  let r2K := base + 2
  let r4Km1 := base + 5
  let r4Km2 := base + 6
  let rPiN := base + 16
  let rXD := base + 18
  let rF := base + 19
  let rPowD := base + 20
  let rSinN := base + 21
  let rSinD := base + 22
  let rExp := base + 23
  let sc := base + 24
  progApproxTwoSinPhase1 pReg base ;;
  progFactorial r4Km1 rF sc ;;
  progNatPow rXD r4Km2 rPowD sc ;;
  progSinScaled rPiN rXD r2K rF rPowD rSinN sc ;;
  .assign rSinD (.mul (.mul (.var rPowD) (.var rXD)) (.var rF)) ;;
  .assign rExp (.add (.var rP) (.const 20)) ;;
  .assign dst (eTriple
    (.div (.shiftL (.mul (.const 2) (.var rSinN)) (.var rExp)) (.var rSinD))
    (.const 0) (.var rExp))

lemma progApproxTwoSin_mods (pReg dst base : ℕ) :
    ∀ r ∈ (progApproxTwoSin pReg dst base).mods, r = dst ∨ InBlock r base 39 := by
  intro r hr
  simp only [progApproxTwoSin, progApproxTwoSinPhase1, progApproxTwoSinSetup,
    progApproxTwoSinCombine, Stmt.mods, Finset.mem_union, Finset.mem_singleton, or_assoc] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      hm1 | hm2 | hm3 | hm4 | hm5 | rfl | rfl | rfl | rfl | rfl |
      hm6 | hm7 | hm8 | rfl | rfl | rfl
  all_goals try exact Or.inl rfl
  all_goals try exact Or.inr ⟨by omega, by omega⟩
  · rcases progOddProd_mods _ _ _ r hm1 with rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progNatPow_mods _ _ _ _ r hm2 with rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progNatPow_mods _ _ _ _ r hm3 with rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progAtanScaled_mods _ _ _ _ _ _ r hm4 with rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progAtanScaled_mods _ _ _ _ _ _ r hm5 with rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progFactorial_mods _ _ _ r hm6 with rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progNatPow_mods _ _ _ _ r hm7 with rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · rcases progSinScaled_mods _ _ _ _ _ _ _ r hm8 with rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial `O((p + 2)^6)` bit-cost bound for `progApproxTwoSin`. -/
def costApproxTwoSin (p : ℕ) : ℕ :=
  80000000000 * (p + 2) ^ 6

private lemma four_mul_add_three_size_bounds (K : ℕ) (hK : 6 ≤ K) :
    5 ≤ (4 * K + 3).size ∧ (4 * K + 3).size ≤ K ∧ (4 * K + 3).size ^ 2 ≤ 20 * K := by
  have h5 : 5 ≤ (4 * K + 3).size := by
    have h27 : (27 : ℕ).size = 5 := by decide
    rw [← h27]; exact nat_size_mono (by omega)
  have hle : (4 * K + 3).size ≤ K := by
    apply Nat.size_le.mpr
    have hpow : ∀ n, 6 ≤ n → 4 * n + 3 < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        rw [pow_succ']
        omega
    exact hpow K hK
  have hsq : (4 * K + 3).size ^ 2 ≤ 20 * K := by
    have := nat_size_sq_le (4 * K + 3); omega
  exact ⟨h5, hle, hsq⟩

private lemma pi_sizes_le (K : ℕ) (hK : 6 ≤ K) :
    let S := (4 * K + 3).size
    (oddProd (2 * K + 1)).size ≤ 3 * (K * S) ∧
    (5 ^ (4 * K)).size ≤ 3 * (K * S) ∧
    (5 ^ (4 * K + 1)).size ≤ 3 * (K * S) ∧
    (239 ^ (4 * K)).size ≤ 7 * (K * S) ∧
    (239 ^ (4 * K + 1)).size ≤ 7 * (K * S) ∧
    (piDenN K).size ≤ 13 * (K * S) ∧
    (6434 * piDenN K).size ≤ 14 * (K * S) ∧
    (Nat.factorial (4 * K + 1)).size ≤ 5 * (K * S) := by
  intro S
  obtain ⟨hS5, _, _⟩ := four_mul_add_three_size_bounds K hK
  have hKS : 30 ≤ K * S := by
    calc 30 = 6 * 5 := by norm_num
      _ ≤ K * S := Nat.mul_le_mul hK hS5
  have h5s : (5 : ℕ).size = 3 := by decide
  have h239s : (239 : ℕ).size = 8 := by decide
  have h6434s : (6434 : ℕ).size = 13 := by decide
  have hL : (oddProd (2 * K + 1)).size ≤ 3 * (K * S) := by
    have h1 := oddProd_size_le (2 * K + 1)
    have h2 : (2 * (2 * K + 1) + 1) = 4 * K + 3 := by ring
    rw [h2] at h1
    have h3 : (2 * K + 1) * S + 1 ≤ 3 * (K * S) := by
      have : (2 * K + 1) * S + S ≤ 3 * (K * S) := by
        rw [show (2 * K + 1) * S + S = (2 * K + 2) * S by ring,
            show 3 * (K * S) = (3 * K) * S by ring]
        exact Nat.mul_le_mul_right S (by omega)
      omega
    exact le_trans h1 h3
  have h5p : (5 ^ (4 * K + 1)).size ≤ 3 * (K * S) := by
    have h1 := nat_size_pow_le 5 (4 * K + 1); rw [h5s] at h1
    have h2 : 15 * K ≤ 3 * (K * S) := by
      rw [show 15 * K = 3 * (K * 5) by ring]
      exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left K hS5)
    omega
  have h5_4K : (5 ^ (4 * K)).size ≤ 3 * (K * S) :=
    le_trans (nat_size_mono (Nat.pow_le_pow_right (by decide) (by omega))) h5p
  have h239p : (239 ^ (4 * K + 1)).size ≤ 7 * (K * S) := by
    have h1 := nat_size_pow_le 239 (4 * K + 1); rw [h239s] at h1
    have h2 : 35 * K ≤ 7 * (K * S) := by
      rw [show 35 * K = 7 * (K * 5) by ring]
      exact Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left K hS5)
    omega
  have h239_4K : (239 ^ (4 * K)).size ≤ 7 * (K * S) :=
    le_trans (nat_size_mono (Nat.pow_le_pow_right (by decide) (by omega))) h239p
  have hPiD : (piDenN K).size ≤ 13 * (K * S) := by
    unfold piDenN
    have h1 := nat_size_mul_le (oddProd (2 * K + 1) * 5 ^ (4 * K + 1)) (239 ^ (4 * K + 1))
    have h2 := nat_size_mul_le (oddProd (2 * K + 1)) (5 ^ (4 * K + 1))
    omega
  have hxD : (6434 * piDenN K).size ≤ 14 * (K * S) := by
    have h1 := nat_size_mul_le 6434 (piDenN K); rw [h6434s] at h1
    omega
  have hFac : (Nat.factorial (4 * K + 1)).size ≤ 5 * (K * S) := by
    have h1 := factorial_size_le (4 * K + 1)
    have h2 : (4 * K + 1).size ≤ S := nat_size_mono (by omega)
    have h3 : (4 * K + 1) * (4 * K + 1).size ≤ (4 * K + 1) * S := Nat.mul_le_mul_left _ h2
    have h4 : (4 * K + 1) * S + S ≤ 5 * (K * S) := by
      rw [show (4 * K + 1) * S + S = (4 * K + 2) * S by ring,
          show 5 * (K * S) = (5 * K) * S by ring]
      exact Nat.mul_le_mul_right S (by omega)
    omega
  exact ⟨hL, h5_4K, h5p, h239_4K, h239p, hPiD, hxD, hFac⟩

private lemma progApproxTwoSin_setup_spec (pReg base p : ℕ) :
    DetSpec (progApproxTwoSinSetup pReg base)
      (fun e => e pReg = valOfNat p)
      (fun _ e' => e' base = valOfNat p ∧ e' (base + 2) = valOfNat (2 * (p + 6)) ∧
        e' (base + 3) = valOfNat (2 * (p + 6) + 1) ∧ e' (base + 4) = valOfNat (4 * (p + 6)) ∧
        e' (base + 5) = valOfNat (4 * (p + 6) - 1) ∧ e' (base + 6) = valOfNat (4 * (p + 6) - 2) ∧
        e' (base + 7) = valOfNat 5 ∧ e' (base + 8) = valOfNat 239)
      (fun _ => 50 * ((p + 6) * (4 * (p + 6) + 3).size)) := by
  unfold progApproxTwoSinSetup
  set rP := base; set rK := base + 1; set r2K := base + 2; set r2K1 := base + 3
  set r4K := base + 4; set r4Km1 := base + 5; set r4Km2 := base + 6; set rC5 := base + 7
  set rC239 := base + 8; set K := p + 6; set S := (4 * K + 3).size; set U := K * S
  have hK6 : 6 ≤ K := by omega
  obtain ⟨hS5, _, _⟩ := four_mul_add_three_size_bounds K hK6
  have hU30 : 30 ≤ U := by
    calc 30 = 6 * 5 := by norm_num
      _ ≤ K * S := Nat.mul_le_mul hK6 hS5
  have hps : p.size ≤ S := nat_size_mono (by omega)
  have hKs : K.size ≤ S := nat_size_mono (by omega)
  have h2Ks : (2 * K).size ≤ S := nat_size_mono (by omega)
  have h4Ks : (4 * K).size ≤ S := nat_size_mono (by omega)
  have h1s : (1 : ℕ).size = 1 := nat_size_one
  have h2s : (2 : ℕ).size = 2 := nat_size_two
  have h5s : (5 : ℕ).size = 3 := by decide
  have h6s : (6 : ℕ).size = 3 := by decide
  have h239s : (239 : ℕ).size = 8 := by decide
  have hS_U : S ≤ U := Nat.le_mul_of_pos_left S (by omega)
  have a1 : DetSpec (.assign rP (.var pReg)) (fun e => e pReg = valOfNat p)
      (fun _ e' => e' rP = valOfNat p) (fun _ => 5 * U) :=
    detSpec_weaken (detSpec_assign_const rP _ _ (fun _ => valOfNat p) (5 * U)
      (fun e (h : e pReg = valOfNat p) => by simp [evalExpr, h])
      (fun e (h : e pReg = valOfNat p) => by simp [evalExpr, h, bitLen_valOfNat]; omega))
      (fun _ h => h) (fun _ _ _ he' _ => by rw [he', envSet_self]) (fun _ _ => le_rfl)
  have a2 : DetSpec (.assign rK (.add (.var rP) (.const 6))) (fun e => e rP = valOfNat p)
      (fun _ e' => e' rP = valOfNat p ∧ e' rK = valOfNat K) (fun _ => 5 * U) :=
    detSpec_weaken (detSpec_assign_const rK _ _ (fun _ => valOfNat K) (5 * U)
      (fun e (h : e rP = valOfNat p) => (evalExpr_add_nat e (.var rP) (.const 6) p 6 h rfl).1)
      (fun e (h : e rP = valOfNat p) => by
        rw [(evalExpr_add_nat e (.var rP) (.const 6) p 6 h rfl).2]
        simp only [evalExpr, h, bitLen_valOfNat, show (6 : ℤ).natAbs = 6 from rfl, h6s]; omega))
      (fun _ h => h) (fun e e' h1 he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have a3 : DetSpec (.assign r2K (.add (.var rK) (.var rK)))
      (fun e => e rP = valOfNat p ∧ e rK = valOfNat K)
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K)) (fun _ => 5 * U) :=
    detSpec_weaken (detSpec_assign_const r2K _ _ (fun _ => valOfNat (2 * K)) (5 * U)
      (fun e ⟨_, h⟩ => by
        rw [(evalExpr_add_nat e (.var rK) (.var rK) K K h h).1]; exact congrArg valOfNat (by omega))
      (fun e ⟨_, h⟩ => by
        rw [(evalExpr_add_nat e (.var rK) (.var rK) K K h h).2]
        simp only [evalExpr, h, bitLen_valOfNat]; omega))
      (fun _ h => h) (fun e e' ⟨h1, _⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have a4 : DetSpec (.assign r2K1 (.add (.var r2K) (.const 1)))
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K))
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧ e' r2K1 = valOfNat (2 * K + 1))
      (fun _ => 5 * U) :=
    detSpec_weaken (detSpec_assign_const r2K1 _ _ (fun _ => valOfNat (2 * K + 1)) (5 * U)
      (fun e ⟨_, h⟩ => (evalExpr_add_nat e (.var r2K) (.const 1) (2 * K) 1 h rfl).1)
      (fun e ⟨_, h⟩ => by
        rw [(evalExpr_add_nat e (.var r2K) (.const 1) (2 * K) 1 h rfl).2]
        simp only [evalExpr, h, bitLen_valOfNat, show (1 : ℤ).natAbs = 1 from rfl, h1s]; omega))
      (fun _ h => h) (fun e e' ⟨h1, h2⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have a5 : DetSpec (.assign r4K (.add (.var r2K) (.var r2K)))
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧ e r2K1 = valOfNat (2 * K + 1))
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧
        e' r2K1 = valOfNat (2 * K + 1) ∧ e' r4K = valOfNat (4 * K)) (fun _ => 5 * U) :=
    detSpec_weaken (detSpec_assign_const r4K _ _ (fun _ => valOfNat (4 * K)) (5 * U)
      (fun e ⟨_, h, _⟩ => by
        rw [(evalExpr_add_nat e (.var r2K) (.var r2K) _ _ h h).1]; exact congrArg valOfNat (by omega))
      (fun e ⟨_, h, _⟩ => by
        rw [(evalExpr_add_nat e (.var r2K) (.var r2K) _ _ h h).2]
        simp only [evalExpr, h, bitLen_valOfNat]; omega))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have a6 : DetSpec (.assign r4Km1 (.sub (.var r4K) (.const 1)))
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧
        e r2K1 = valOfNat (2 * K + 1) ∧ e r4K = valOfNat (4 * K))
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧
        e' r2K1 = valOfNat (2 * K + 1) ∧ e' r4K = valOfNat (4 * K) ∧
        e' r4Km1 = valOfNat (4 * K - 1)) (fun _ => 5 * U) :=
    detSpec_weaken (detSpec_assign_const r4Km1 _ _ (fun _ => valOfNat (4 * K - 1)) (5 * U)
      (fun e ⟨_, _, _, h⟩ => (evalExpr_sub_nat e (.var r4K) (.const 1) (4 * K) 1 (by omega) h rfl).1)
      (fun e ⟨_, _, _, h⟩ => by
        rw [(evalExpr_sub_nat e (.var r4K) (.const 1) (4 * K) 1 (by omega) h rfl).2]
        simp only [evalExpr, h, bitLen_valOfNat, show (1 : ℤ).natAbs = 1 from rfl, h1s]; omega))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3,
         by rw [he', envSet_ne _ (by omega)]; exact h4, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have a7 : DetSpec (.assign r4Km2 (.sub (.var r4K) (.const 2)))
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧
        e r2K1 = valOfNat (2 * K + 1) ∧ e r4K = valOfNat (4 * K) ∧
        e r4Km1 = valOfNat (4 * K - 1))
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧
        e' r2K1 = valOfNat (2 * K + 1) ∧ e' r4K = valOfNat (4 * K) ∧
        e' r4Km1 = valOfNat (4 * K - 1) ∧ e' r4Km2 = valOfNat (4 * K - 2)) (fun _ => 5 * U) :=
    detSpec_weaken (detSpec_assign_const r4Km2 _ _ (fun _ => valOfNat (4 * K - 2)) (5 * U)
      (fun e ⟨_, _, _, h, _⟩ => (evalExpr_sub_nat e (.var r4K) (.const 2) (4 * K) 2 (by omega) h rfl).1)
      (fun e ⟨_, _, _, h, _⟩ => by
        rw [(evalExpr_sub_nat e (.var r4K) (.const 2) (4 * K) 2 (by omega) h rfl).2]
        simp only [evalExpr, h, bitLen_valOfNat, show (2 : ℤ).natAbs = 2 from rfl, h2s]; omega))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4, h5⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3,
         by rw [he', envSet_ne _ (by omega)]; exact h4,
         by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have a8 : DetSpec (.assign rC5 (.const 5))
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧
        e r2K1 = valOfNat (2 * K + 1) ∧ e r4K = valOfNat (4 * K) ∧
        e r4Km1 = valOfNat (4 * K - 1) ∧ e r4Km2 = valOfNat (4 * K - 2))
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧
        e' r2K1 = valOfNat (2 * K + 1) ∧ e' r4K = valOfNat (4 * K) ∧
        e' r4Km1 = valOfNat (4 * K - 1) ∧ e' r4Km2 = valOfNat (4 * K - 2) ∧ e' rC5 = valOfNat 5)
      (fun _ => U) :=
    detSpec_weaken (detSpec_assign_const rC5 (.const 5) _ (fun _ => valOfNat 5) U
      (fun _ _ => rfl) (fun _ _ => by
        simp only [evalExpr, show (5 : ℤ).natAbs = 5 from rfl, h5s]; omega))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4, h5, h6⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3,
         by rw [he', envSet_ne _ (by omega)]; exact h4,
         by rw [he', envSet_ne _ (by omega)]; exact h5,
         by rw [he', envSet_ne _ (by omega)]; exact h6, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have a9 : DetSpec (.assign rC239 (.const 239))
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧
        e r2K1 = valOfNat (2 * K + 1) ∧ e r4K = valOfNat (4 * K) ∧
        e r4Km1 = valOfNat (4 * K - 1) ∧ e r4Km2 = valOfNat (4 * K - 2) ∧ e rC5 = valOfNat 5)
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧
        e' r2K1 = valOfNat (2 * K + 1) ∧ e' r4K = valOfNat (4 * K) ∧
        e' r4Km1 = valOfNat (4 * K - 1) ∧ e' r4Km2 = valOfNat (4 * K - 2) ∧
        e' rC5 = valOfNat 5 ∧ e' rC239 = valOfNat 239) (fun _ => U) :=
    detSpec_weaken (detSpec_assign_const rC239 (.const 239) _ (fun _ => valOfNat 239) U
      (fun _ _ => rfl) (fun _ _ => by
        simp only [evalExpr, show (239 : ℤ).natAbs = 239 from rfl, h239s]; omega))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4, h5, h6, h7⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3,
         by rw [he', envSet_ne _ (by omega)]; exact h4,
         by rw [he', envSet_ne _ (by omega)]; exact h5,
         by rw [he', envSet_ne _ (by omega)]; exact h6,
         by rw [he', envSet_ne _ (by omega)]; exact h7, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have t8 := detSpec_seq_const a8 a9 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have t7 := detSpec_seq_const a7 t8 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have t6 := detSpec_seq_const a6 t7 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have t5 := detSpec_seq_const a5 t6 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have t4 := detSpec_seq_const a4 t5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have t3 := detSpec_seq_const a3 t4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have t2 := detSpec_seq_const a2 t3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  exact detSpec_weaken (detSpec_seq_const a1 t2 (fun _ _ _ hp _ => hp)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)) (fun _ h => h) (fun _ _ _ hp _ => hp)
    (fun _ _ => by change _ ≤ 50 * U; omega)

private lemma progApproxTwoSin_combine_spec (base p : ℕ) :
    DetSpec (progApproxTwoSinCombine base)
      (fun e => e base = valOfNat p ∧ e (base + 2) = valOfNat (2 * (p + 6)) ∧
        e (base + 5) = valOfNat (4 * (p + 6) - 1) ∧ e (base + 6) = valOfNat (4 * (p + 6) - 2) ∧
        e (base + 9) = valOfNat (oddProd (2 * (p + 6) + 1)) ∧
        e (base + 10) = valOfNat (5 ^ (4 * (p + 6))) ∧
        e (base + 11) = valOfNat (239 ^ (4 * (p + 6))) ∧
        e (base + 12) = valOfInt (atanScaled 5 (p + 6) (2 * (p + 6))) ∧
        e (base + 13) = valOfInt (atanScaled 239 (p + 6) (2 * (p + 6) + 1)))
      (fun _ e' => e' base = valOfNat p ∧ e' (base + 2) = valOfNat (2 * (p + 6)) ∧
        e' (base + 5) = valOfNat (4 * (p + 6) - 1) ∧ e' (base + 6) = valOfNat (4 * (p + 6) - 2) ∧
        e' (base + 16) = valOfInt (piNumZ (p + 6)) ∧
        e' (base + 18) = valOfNat (6434 * piDenN (p + 6)))
      (fun _ => 500 * ((p + 6) * (4 * (p + 6) + 3).size) ^ 2) := by
  unfold progApproxTwoSinCombine
  set rP := base; set r2K := base + 2; set r4Km1 := base + 5; set r4Km2 := base + 6
  set rL := base + 9; set rP5 := base + 10; set rP239 := base + 11; set rA5 := base + 12
  set rA239 := base + 13; set rP5p := base + 14; set rP239p := base + 15; set rPiN := base + 16
  set rPiD := base + 17; set rXD := base + 18; set K := p + 6; set S := (4 * K + 3).size
  set U := K * S
  have hK6 : 6 ≤ K := by omega
  obtain ⟨hS5, _, _⟩ := four_mul_add_three_size_bounds K hK6
  obtain ⟨hLs, h5_4Ks, h5ps, h239_4Ks, h239ps, hPiDs, _, _⟩ := pi_sizes_le K hK6
  have hKS_eq : K * (4 * K + 3).size = U := rfl
  rw [hKS_eq] at hLs h5_4Ks h5ps h239_4Ks h239ps hPiDs
  have hU30 : 30 ≤ U := by
    calc 30 = 6 * 5 := by norm_num
      _ ≤ K * S := Nat.mul_le_mul hK6 hS5
  have hS_U : S ≤ U := Nat.le_mul_of_pos_left S (by omega)
  have h2Ks : (2 * K).size ≤ S := nat_size_mono (by omega)
  have h2K1s : (2 * K + 1).size ≤ S := nat_size_mono (by omega)
  have h4s : (4 : ℕ).size = 3 := by decide
  have h5s : (5 : ℕ).size = 3 := by decide
  have h239s : (239 : ℕ).size = 8 := by decide
  have h6434s : (6434 : ℕ).size = 13 := by decide
  have hA5_s : (atanScaled 5 K (2 * K)).natAbs.size ≤ 7 * U := by
    have h1 := atanScaled_natAbs_le 5 K (2 * K) (by decide)
    have h2 := nat_size_mono h1
    have h3 := nat_size_mul_le (2 * K * oddProd (2 * K + 1)) (5 ^ (4 * K))
    have h4 := nat_size_mul_le (2 * K) (oddProd (2 * K + 1))
    omega
  have hA239_s : (atanScaled 239 K (2 * K + 1)).natAbs.size ≤ 11 * U := by
    have h1 := atanScaled_natAbs_le 239 K (2 * K + 1) (by decide)
    have h2 := nat_size_mono h1
    have h3 := nat_size_mul_le ((2 * K + 1) * oddProd (2 * K + 1)) (239 ^ (4 * K))
    have h4 := nat_size_mul_le (2 * K + 1) (oddProd (2 * K + 1))
    omega
  have hMulU : ∀ a₁ a₂ c₁ c₂ : ℕ, a₁ ≤ c₁ * U → a₂ ≤ c₂ * U →
      (a₁ + 2) * (a₂ + 2) ≤ (c₁ + 1) * (c₂ + 1) * U ^ 2 := by
    intro a₁ a₂ c₁ c₂ h1 h2
    have e1 : (c₁ + 1) * U = c₁ * U + U := by ring
    have e2 : (c₂ + 1) * U = c₂ * U + U := by ring
    calc (a₁ + 2) * (a₂ + 2) ≤ ((c₁ + 1) * U) * ((c₂ + 1) * U) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = (c₁ + 1) * (c₂ + 1) * U ^ 2 := by ring
  have hU_sq' : 30 * U ≤ U ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right U hU30
  have b1 : DetSpec (.assign rP5p (.mul (.var rP5) (.const 5)))
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧
        e r4Km1 = valOfNat (4 * K - 1) ∧ e r4Km2 = valOfNat (4 * K - 2) ∧
        e rL = valOfNat (oddProd (2 * K + 1)) ∧ e rP5 = valOfNat (5 ^ (4 * K)) ∧
        e rP239 = valOfNat (239 ^ (4 * K)) ∧ e rA5 = valOfInt (atanScaled 5 K (2 * K)) ∧
        e rA239 = valOfInt (atanScaled 239 K (2 * K + 1)))
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧
        e' r4Km1 = valOfNat (4 * K - 1) ∧ e' r4Km2 = valOfNat (4 * K - 2) ∧
        e' rL = valOfNat (oddProd (2 * K + 1)) ∧ e' rP5p = valOfNat (5 ^ (4 * K + 1)) ∧
        e' rP239 = valOfNat (239 ^ (4 * K)) ∧ e' rA5 = valOfInt (atanScaled 5 K (2 * K)) ∧
        e' rA239 = valOfInt (atanScaled 239 K (2 * K + 1))) (fun _ => 30 * U ^ 2) :=
    detSpec_weaken (detSpec_assign_const rP5p _ _ (fun _ => valOfNat (5 ^ (4 * K + 1))) (30 * U ^ 2)
      (fun e h => by
        rw [(evalExpr_mul_nat e (.var rP5) (.const 5) (5 ^ (4 * K)) 5 h.2.2.2.2.2.1 rfl).1]
        exact congrArg valOfNat (pow_succ 5 (4 * K)).symm)
      (fun e h => by
        rw [(evalExpr_mul_nat e (.var rP5) (.const 5) (5 ^ (4 * K)) 5 h.2.2.2.2.2.1 rfl).2]
        simp only [evalExpr, h.2.2.2.2.2.1, bitLen_valOfNat, show (5 : ℤ).natAbs = 5 from rfl, h5s]
        have := hMulU (5 ^ (4 * K)).size 3 3 1 h5_4Ks (by omega); omega))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4, h5, _, h7, h8, h9⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3,
         by rw [he', envSet_ne _ (by omega)]; exact h4,
         by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self],
         by rw [he', envSet_ne _ (by omega)]; exact h7,
         by rw [he', envSet_ne _ (by omega)]; exact h8,
         by rw [he', envSet_ne _ (by omega)]; exact h9⟩)
      (fun _ _ => le_rfl)
  have b2 : DetSpec (.assign rP239p (.mul (.var rP239) (.const 239)))
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧
        e r4Km1 = valOfNat (4 * K - 1) ∧ e r4Km2 = valOfNat (4 * K - 2) ∧
        e rL = valOfNat (oddProd (2 * K + 1)) ∧ e rP5p = valOfNat (5 ^ (4 * K + 1)) ∧
        e rP239 = valOfNat (239 ^ (4 * K)) ∧ e rA5 = valOfInt (atanScaled 5 K (2 * K)) ∧
        e rA239 = valOfInt (atanScaled 239 K (2 * K + 1)))
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧
        e' r4Km1 = valOfNat (4 * K - 1) ∧ e' r4Km2 = valOfNat (4 * K - 2) ∧
        e' rL = valOfNat (oddProd (2 * K + 1)) ∧ e' rP5p = valOfNat (5 ^ (4 * K + 1)) ∧
        e' rP239p = valOfNat (239 ^ (4 * K + 1)) ∧ e' rA5 = valOfInt (atanScaled 5 K (2 * K)) ∧
        e' rA239 = valOfInt (atanScaled 239 K (2 * K + 1))) (fun _ => 30 * U ^ 2) :=
    detSpec_weaken (detSpec_assign_const rP239p _ _ (fun _ => valOfNat (239 ^ (4 * K + 1))) (30 * U ^ 2)
      (fun e h => by
        rw [(evalExpr_mul_nat e (.var rP239) (.const 239) (239 ^ (4 * K)) 239 h.2.2.2.2.2.2.1 rfl).1]
        exact congrArg valOfNat (pow_succ 239 (4 * K)).symm)
      (fun e h => by
        rw [(evalExpr_mul_nat e (.var rP239) (.const 239) (239 ^ (4 * K)) 239 h.2.2.2.2.2.2.1 rfl).2]
        simp only [evalExpr, h.2.2.2.2.2.2.1, bitLen_valOfNat, show (239 : ℤ).natAbs = 239 from rfl, h239s]
        have := hMulU (239 ^ (4 * K)).size 8 7 1 h239_4Ks (by omega); omega))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3,
         by rw [he', envSet_ne _ (by omega)]; exact h4,
         by rw [he', envSet_ne _ (by omega)]; exact h5,
         by rw [he', envSet_ne _ (by omega)]; exact h6, by rw [he', envSet_self],
         by rw [he', envSet_ne _ (by omega)]; exact h8,
         by rw [he', envSet_ne _ (by omega)]; exact h9⟩)
      (fun _ _ => le_rfl)
  have b3 : DetSpec
      (.assign rPiN (.mul (.const 4)
        (.sub (.mul (.const 4) (.mul (.var rA5) (.var rP239p)))
              (.mul (.var rA239) (.var rP5p)))))
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧
        e r4Km1 = valOfNat (4 * K - 1) ∧ e r4Km2 = valOfNat (4 * K - 2) ∧
        e rL = valOfNat (oddProd (2 * K + 1)) ∧ e rP5p = valOfNat (5 ^ (4 * K + 1)) ∧
        e rP239p = valOfNat (239 ^ (4 * K + 1)) ∧ e rA5 = valOfInt (atanScaled 5 K (2 * K)) ∧
        e rA239 = valOfInt (atanScaled 239 K (2 * K + 1)))
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧
        e' r4Km1 = valOfNat (4 * K - 1) ∧ e' r4Km2 = valOfNat (4 * K - 2) ∧
        e' rL = valOfNat (oddProd (2 * K + 1)) ∧ e' rP5p = valOfNat (5 ^ (4 * K + 1)) ∧
        e' rP239p = valOfNat (239 ^ (4 * K + 1)) ∧ e' rPiN = valOfInt (piNumZ K))
      (fun _ => 250 * U ^ 2) := by
    refine detSpec_weaken (detSpec_assign_const rPiN _ _ (fun _ => valOfInt (piNumZ K)) (250 * U ^ 2)
      (fun e ⟨_, _, _, _, _, h5p, h239p, hA5, hA239⟩ => by
        have h5p' : e rP5p = valOfInt ((5 ^ (4 * K + 1) : ℕ) : ℤ) := h5p
        have h239p' : e rP239p = valOfInt ((239 ^ (4 * K + 1) : ℕ) : ℤ) := h239p
        set ea : Expr := .mul (.var rA5) (.var rP239p)
        set eb : Expr := .mul (.const 4) ea
        set ec : Expr := .mul (.var rA239) (.var rP5p)
        set ed : Expr := .sub eb ec
        obtain ⟨m1, _⟩ := evalExpr_mul_int e (.var rA5) (.var rP239p) _ _ hA5 h239p'
        obtain ⟨m2, _⟩ := evalExpr_mul_int e (.const 4) ea 4 _ rfl m1
        obtain ⟨m3, _⟩ := evalExpr_mul_int e (.var rA239) (.var rP5p) _ _ hA239 h5p'
        obtain ⟨sb, _⟩ := evalExpr_sub_int e eb ec _ _ m2 m3
        obtain ⟨m4, _⟩ := evalExpr_mul_int e (.const 4) ed 4 _ rfl sb
        change (evalExpr e (.mul (.const 4) ed)).1 = valOfInt (piNumZ K)
        rw [m4]; exact congrArg valOfInt (by unfold piNumZ; ring))
      (fun e ⟨_, _, _, _, _, h5p, h239p, hA5, hA239⟩ => by
        have h5p' : e rP5p = valOfInt ((5 ^ (4 * K + 1) : ℕ) : ℤ) := h5p
        have h239p' : e rP239p = valOfInt ((239 ^ (4 * K + 1) : ℕ) : ℤ) := h239p
        set ea : Expr := .mul (.var rA5) (.var rP239p)
        set eb : Expr := .mul (.const 4) ea
        set ec : Expr := .mul (.var rA239) (.var rP5p)
        set ed : Expr := .sub eb ec
        obtain ⟨m1, cm1⟩ := evalExpr_mul_int e (.var rA5) (.var rP239p) _ _ hA5 h239p'
        obtain ⟨m2, cm2⟩ := evalExpr_mul_int e (.const 4) ea 4 _ rfl m1
        obtain ⟨m3, cm3⟩ := evalExpr_mul_int e (.var rA239) (.var rP5p) _ _ hA239 h5p'
        obtain ⟨sb, csb⟩ := evalExpr_sub_int e eb ec _ _ m2 m3
        obtain ⟨_, cm4⟩ := evalExpr_mul_int e (.const 4) ed 4 _ rfl sb
        change (evalExpr e (.mul (.const 4) ed)).2 ≤ 250 * U ^ 2
        rw [cm4, csb, cm2, cm1, cm3]
        simp only [evalExpr, hA5, hA239, h5p', h239p', bitLen_valOfInt, Int.natAbs_natCast,
          show (4 : ℤ).natAbs = 4 from rfl, h4s]
        have hs1 : (atanScaled 5 K (2 * K) * ((239 ^ (4 * K + 1) : ℕ) : ℤ)).natAbs.size ≤ 14 * U := by
          have := int_natAbs_mul_size_le (atanScaled 5 K (2 * K)) ((239 ^ (4 * K + 1) : ℕ) : ℤ)
          rw [Int.natAbs_natCast] at this; omega
        have hs2 : (4 * (atanScaled 5 K (2 * K) * ((239 ^ (4 * K + 1) : ℕ) : ℤ))).natAbs.size ≤ 15 * U := by
          have := int_natAbs_mul_size_le 4 (atanScaled 5 K (2 * K) * ((239 ^ (4 * K + 1) : ℕ) : ℤ))
          have : (4 : ℤ).natAbs.size = 3 := by decide
          omega
        have hs3 : (atanScaled 239 K (2 * K + 1) * ((5 ^ (4 * K + 1) : ℕ) : ℤ)).natAbs.size ≤ 14 * U := by
          have := int_natAbs_mul_size_le (atanScaled 239 K (2 * K + 1)) ((5 ^ (4 * K + 1) : ℕ) : ℤ)
          rw [Int.natAbs_natCast] at this; omega
        have hs4 : (4 * (atanScaled 5 K (2 * K) * ((239 ^ (4 * K + 1) : ℕ) : ℤ)) -
            atanScaled 239 K (2 * K + 1) * ((5 ^ (4 * K + 1) : ℕ) : ℤ)).natAbs.size ≤ 16 * U := by
          have := int_natAbs_sub_size_le (4 * (atanScaled 5 K (2 * K) * ((239 ^ (4 * K + 1) : ℕ) : ℤ)))
            (atanScaled 239 K (2 * K + 1) * ((5 ^ (4 * K + 1) : ℕ) : ℤ))
          omega
        have hp1 := hMulU _ _ 7 7 hA5_s h239ps
        have hp2 := hMulU 3 _ 1 14 (by omega) hs1
        have hp3 := hMulU _ _ 11 3 hA239_s h5ps
        have hp4 := hMulU 3 _ 1 16 (by omega) hs4
        omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h5,
      by rw [he', envSet_ne _ (by omega)]; exact h6,
      by rw [he', envSet_ne _ (by omega)]; exact h7, by rw [he', envSet_self]⟩
  have b4 : DetSpec (.assign rPiD (.mul (.var rL) (.mul (.var rP5p) (.var rP239p))))
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧
        e r4Km1 = valOfNat (4 * K - 1) ∧ e r4Km2 = valOfNat (4 * K - 2) ∧
        e rL = valOfNat (oddProd (2 * K + 1)) ∧ e rP5p = valOfNat (5 ^ (4 * K + 1)) ∧
        e rP239p = valOfNat (239 ^ (4 * K + 1)) ∧ e rPiN = valOfInt (piNumZ K))
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧
        e' r4Km1 = valOfNat (4 * K - 1) ∧ e' r4Km2 = valOfNat (4 * K - 2) ∧
        e' rPiN = valOfInt (piNumZ K) ∧ e' rPiD = valOfNat (piDenN K)) (fun _ => 100 * U ^ 2) := by
    refine detSpec_weaken (detSpec_assign_const rPiD _ _ (fun _ => valOfNat (piDenN K)) (100 * U ^ 2)
      (fun e ⟨_, _, _, _, hL, h5p, h239p, _⟩ => by
        set ea : Expr := .mul (.var rP5p) (.var rP239p)
        obtain ⟨m1, _⟩ := evalExpr_mul_nat e (.var rP5p) (.var rP239p) _ _ h5p h239p
        obtain ⟨m2, _⟩ := evalExpr_mul_nat e (.var rL) ea _ _ hL m1
        change (evalExpr e (.mul (.var rL) ea)).1 = valOfNat (piDenN K)
        rw [m2]; exact congrArg valOfNat (by unfold piDenN; ring))
      (fun e ⟨_, _, _, _, hL, h5p, h239p, _⟩ => by
        set ea : Expr := .mul (.var rP5p) (.var rP239p)
        obtain ⟨m1, cm1⟩ := evalExpr_mul_nat e (.var rP5p) (.var rP239p) _ _ h5p h239p
        obtain ⟨_, cm2⟩ := evalExpr_mul_nat e (.var rL) ea _ _ hL m1
        change (evalExpr e (.mul (.var rL) ea)).2 ≤ 100 * U ^ 2
        rw [cm2, cm1]
        simp only [evalExpr, hL, h5p, h239p, bitLen_valOfNat]
        have hs1 : (5 ^ (4 * K + 1) * 239 ^ (4 * K + 1)).size ≤ 10 * U := by
          have := nat_size_mul_le (5 ^ (4 * K + 1)) (239 ^ (4 * K + 1)); omega
        have hp1 := hMulU _ _ 3 7 h5ps h239ps
        have hp2 := hMulU _ _ 3 10 hLs hs1
        omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, _, _, _, h8⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3,
      by rw [he', envSet_ne _ (by omega)]; exact h4,
      by rw [he', envSet_ne _ (by omega)]; exact h8, by rw [he', envSet_self]⟩
  have b5 : DetSpec (.assign rXD (.mul (.const 6434) (.var rPiD)))
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧
        e r4Km1 = valOfNat (4 * K - 1) ∧ e r4Km2 = valOfNat (4 * K - 2) ∧
        e rPiN = valOfInt (piNumZ K) ∧ e rPiD = valOfNat (piDenN K))
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧
        e' r4Km1 = valOfNat (4 * K - 1) ∧ e' r4Km2 = valOfNat (4 * K - 2) ∧
        e' rPiN = valOfInt (piNumZ K) ∧ e' rXD = valOfNat (6434 * piDenN K))
      (fun _ => 50 * U ^ 2) :=
    detSpec_weaken (detSpec_assign_const rXD _ _ (fun _ => valOfNat (6434 * piDenN K)) (50 * U ^ 2)
      (fun e h => (evalExpr_mul_nat e (.const 6434) (.var rPiD) 6434 (piDenN K) rfl h.2.2.2.2.2).1)
      (fun e h => by
        rw [(evalExpr_mul_nat e (.const 6434) (.var rPiD) 6434 (piDenN K) rfl h.2.2.2.2.2).2]
        simp only [evalExpr, h.2.2.2.2.2, bitLen_valOfNat,
          show (6434 : ℤ).natAbs = 6434 from rfl, h6434s]
        have hp := hMulU 13 _ 1 13 (by omega) hPiDs
        omega))
      (fun _ h => h) (fun e e' ⟨h1, h2, h3, h4, h5, _⟩ he' _ =>
        ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
         by rw [he', envSet_ne _ (by omega)]; exact h2,
         by rw [he', envSet_ne _ (by omega)]; exact h3,
         by rw [he', envSet_ne _ (by omega)]; exact h4,
         by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self]⟩)
      (fun _ _ => le_rfl)
  have q4 := detSpec_seq_const b4 b5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have q3 := detSpec_seq_const b3 q4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have q2 := detSpec_seq_const b2 q3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  exact detSpec_weaken (detSpec_seq_const b1 q2 (fun _ _ _ hp _ => hp)
    (fun _ _ _ _ _ hp₂ _ _ => hp₂)) (fun _ h => h) (fun _ _ _ hp _ => hp)
    (fun _ _ => by change _ ≤ 500 * U ^ 2; omega)

private lemma phase1_cost_le (K : ℕ) (hK6 : 6 ≤ K) :
    1 + 50 * (K * (4 * K + 3).size) +
      (1 + costOddProd (2 * K + 1) +
        (1 + costNatPow 5 (4 * K) +
          (1 + costNatPow 239 (4 * K) +
            (1 + costAtanScaled 5 K +
              (1 + costAtanScaled 239 K + 500 * (K * (4 * K + 3).size) ^ 2))))) ≤
    2000000 * K ^ 6 := by
  obtain ⟨hS5, hSK, hSsq⟩ := four_mul_add_three_size_bounds K hK6
  obtain ⟨hLs, h5_4Ks, _, h239_4Ks, _, _, _, _⟩ := pi_sizes_le K hK6
  set S := (4 * K + 3).size
  set U := K * S
  have hU30 : 30 ≤ U := by
    calc 30 = 6 * 5 := by norm_num
      _ ≤ K * S := Nat.mul_le_mul hK6 hS5
  have hU_sq : U ^ 2 ≤ 20 * K ^ 3 := by
    calc U ^ 2 = K ^ 2 * S ^ 2 := by dsimp only [U]; ring
      _ ≤ K ^ 2 * (20 * K) := Nat.mul_le_mul_left _ hSsq
      _ = 20 * K ^ 3 := by ring
  have h4Ks : (4 * K).size ≤ S := nat_size_mono (by omega)
  have h5s : (5 : ℕ).size = 3 := by decide
  have h239s : (239 : ℕ).size = 8 := by decide
  have hS_U : S ≤ U := Nat.le_mul_of_pos_left S (by omega)
  have hK1_le : 1 ≤ K ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hK3_K6 : K ^ 3 ≤ K ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hK4_K6 : K ^ 4 ≤ K ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hU_K3 : U ≤ K ^ 3 := by
    calc U = K * S := rfl
      _ ≤ K * K := Nat.mul_le_mul_left K hSK
      _ = K ^ 2 := (sq K).symm
      _ ≤ K ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hC1 : costOddProd (2 * K + 1) ≤ 100000 * K ^ 4 := by
    unfold costOddProd
    have h1 : (oddProd (2 * K + 1)).size + (2 * (2 * K + 1) + 1).size + 6 ≤ 5 * U := by
      rw [show 2 * (2 * K + 1) + 1 = 4 * K + 3 by ring]; omega
    have hA : 50 * (2 * K + 1 + 1) ≤ 50 * (3 * K) := Nat.mul_le_mul_left 50 (by omega)
    have hB : ((oddProd (2 * K + 1)).size + (2 * (2 * K + 1) + 1).size + 6) ^ 2 ≤ (5 * U) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    have hC : 50 * (3 * K) * (5 * U) ^ 2 = 3750 * K * U ^ 2 := by ring
    have hD : 3750 * K * U ^ 2 ≤ 3750 * K * (20 * K ^ 3) := Nat.mul_le_mul_left _ hU_sq
    have hE : 3750 * K * (20 * K ^ 3) = 75000 * K ^ 4 := by ring
    have hF : 75000 * K ^ 4 ≤ 100000 * K ^ 4 := Nat.mul_le_mul_right _ (by decide)
    exact le_trans (Nat.mul_le_mul hA hB) (le_trans (hC ▸ hD) (hE ▸ hF))
  have hC2 : costNatPow 5 (4 * K) ≤ 50000 * K ^ 4 := by
    unfold costNatPow
    have h1 : (5 ^ (4 * K)).size + (5 : ℕ).size + (4 * K).size + 4 ≤ 5 * U := by omega
    have hA : 30 * ((4 * K).size + 1) ≤ 30 * (2 * K) := Nat.mul_le_mul_left 30 (by omega)
    have hB : ((5 ^ (4 * K)).size + (5 : ℕ).size + (4 * K).size + 4) ^ 2 ≤ (5 * U) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    have hC : 30 * (2 * K) * (5 * U) ^ 2 = 1500 * K * U ^ 2 := by ring
    have hD : 1500 * K * U ^ 2 ≤ 1500 * K * (20 * K ^ 3) := Nat.mul_le_mul_left _ hU_sq
    have hE : 1500 * K * (20 * K ^ 3) = 30000 * K ^ 4 := by ring
    have hF : 30000 * K ^ 4 ≤ 50000 * K ^ 4 := Nat.mul_le_mul_right _ (by decide)
    exact le_trans (Nat.mul_le_mul hA hB) (le_trans (hC ▸ hD) (hE ▸ hF))
  have hC3 : costNatPow 239 (4 * K) ≤ 100000 * K ^ 4 := by
    unfold costNatPow
    have h1 : (239 ^ (4 * K)).size + (239 : ℕ).size + (4 * K).size + 4 ≤ 9 * U := by omega
    have hA : 30 * ((4 * K).size + 1) ≤ 30 * (2 * K) := Nat.mul_le_mul_left 30 (by omega)
    have hB : ((239 ^ (4 * K)).size + (239 : ℕ).size + (4 * K).size + 4) ^ 2 ≤ (9 * U) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    have hC : 30 * (2 * K) * (9 * U) ^ 2 = 4860 * K * U ^ 2 := by ring
    have hD : 4860 * K * U ^ 2 ≤ 4860 * K * (20 * K ^ 3) := Nat.mul_le_mul_left _ hU_sq
    have hE : 4860 * K * (20 * K ^ 3) = 97200 * K ^ 4 := by ring
    have hF : 97200 * K ^ 4 ≤ 100000 * K ^ 4 := Nat.mul_le_mul_right _ (by decide)
    exact le_trans (Nat.mul_le_mul hA hB) (le_trans (hC ▸ hD) (hE ▸ hF))
  have hC4 : costAtanScaled 5 K ≤ 400000 * K ^ 4 := by
    unfold costAtanScaled
    change 100 * (2 * K + 2) *
      ((oddProd (2 * K + 1)).size + (5 ^ (4 * K)).size + S + 2 * (5 : ℕ).size + 10) ^ 2 ≤ _
    have h1 : (oddProd (2 * K + 1)).size + (5 ^ (4 * K)).size + S + 2 * (5 : ℕ).size + 10 ≤ 8 * U := by
      omega
    have hA : 100 * (2 * K + 2) ≤ 100 * (3 * K) := Nat.mul_le_mul_left 100 (by omega)
    have hB : ((oddProd (2 * K + 1)).size + (5 ^ (4 * K)).size + S + 2 * (5 : ℕ).size + 10) ^ 2 ≤
        (8 * U) ^ 2 := Nat.pow_le_pow_left h1 2
    have hC : 100 * (3 * K) * (8 * U) ^ 2 = 19200 * K * U ^ 2 := by ring
    have hD : 19200 * K * U ^ 2 ≤ 19200 * K * (20 * K ^ 3) := Nat.mul_le_mul_left _ hU_sq
    have hE : 19200 * K * (20 * K ^ 3) = 384000 * K ^ 4 := by ring
    have hF : 384000 * K ^ 4 ≤ 400000 * K ^ 4 := Nat.mul_le_mul_right _ (by decide)
    exact le_trans (Nat.mul_le_mul hA hB) (le_trans (hC ▸ hD) (hE ▸ hF))
  have hC5 : costAtanScaled 239 K ≤ 1000000 * K ^ 4 := by
    unfold costAtanScaled
    change 100 * (2 * K + 2) *
      ((oddProd (2 * K + 1)).size + (239 ^ (4 * K)).size + S + 2 * (239 : ℕ).size + 10) ^ 2 ≤ _
    have h1 : (oddProd (2 * K + 1)).size + (239 ^ (4 * K)).size + S + 2 * (239 : ℕ).size + 10 ≤ 12 * U := by
      omega
    have hA : 100 * (2 * K + 2) ≤ 100 * (3 * K) := Nat.mul_le_mul_left 100 (by omega)
    have hB : ((oddProd (2 * K + 1)).size + (239 ^ (4 * K)).size + S + 2 * (239 : ℕ).size + 10) ^ 2 ≤
        (12 * U) ^ 2 := Nat.pow_le_pow_left h1 2
    have hC : 100 * (3 * K) * (12 * U) ^ 2 = 43200 * K * U ^ 2 := by ring
    have hD : 43200 * K * U ^ 2 ≤ 43200 * K * (20 * K ^ 3) := Nat.mul_le_mul_left _ hU_sq
    have hE : 43200 * K * (20 * K ^ 3) = 864000 * K ^ 4 := by ring
    have hF : 864000 * K ^ 4 ≤ 1000000 * K ^ 4 := Nat.mul_le_mul_right _ (by decide)
    exact le_trans (Nat.mul_le_mul hA hB) (le_trans (hC ▸ hD) (hE ▸ hF))
  omega

private lemma progApproxTwoSin_phase1_spec (pReg base p : ℕ) :
    DetSpec (progApproxTwoSinPhase1 pReg base)
      (fun env => env pReg = valOfNat p)
      (fun _ env' => env' base = valOfNat p ∧ env' (base + 2) = valOfNat (2 * (p + 6)) ∧
        env' (base + 5) = valOfNat (4 * (p + 6) - 1) ∧ env' (base + 6) = valOfNat (4 * (p + 6) - 2) ∧
        env' (base + 16) = valOfInt (piNumZ (p + 6)) ∧
        env' (base + 18) = valOfNat (6434 * piDenN (p + 6)))
      (fun _ => 2000000 * (p + 6) ^ 6) := by
  unfold progApproxTwoSinPhase1
  set rP := base; set r2K := base + 2; set r2K1 := base + 3; set r4K := base + 4
  set r4Km1 := base + 5; set r4Km2 := base + 6; set rC5 := base + 7; set rC239 := base + 8
  set rL := base + 9; set rP5 := base + 10; set rP239 := base + 11; set rA5 := base + 12
  set rA239 := base + 13; set sc := base + 24; set K := p + 6
  have hSetup := progApproxTwoSin_setup_spec pReg base p
  have hBaseEq : ∀ (P : DetProg) (d : ℕ) (w : ℕ),
      (∀ r ∈ P.mods, r = d ∨ InBlock r sc w) →
      ∀ r, r < sc → r ≠ d → r ∉ P.mods := by
    intro P d w hm r hr hne hmem
    rcases hm r hmem with rfl | ⟨h1, _⟩
    · exact hne rfl
    · omega
  set Inv0 : (ℕ → Val) → Prop := fun e =>
    e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧ e r2K1 = valOfNat (2 * K + 1) ∧
    e r4K = valOfNat (4 * K) ∧ e r4Km1 = valOfNat (4 * K - 1) ∧ e r4Km2 = valOfNat (4 * K - 2) ∧
    e rC5 = valOfNat 5 ∧ e rC239 = valOfNat 239
  have hCall1 : DetSpec (progOddProd r2K1 rL sc) Inv0
      (fun _ e' => Inv0 e' ∧ e' rL = valOfNat (oddProd (2 * K + 1)))
      (fun _ => costOddProd (2 * K + 1)) := by
    refine detSpec_weaken (progOddProd_spec r2K1 rL sc (2 * K + 1)) (fun e h => h.2.2.1) ?_
      (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ hp hfr
    have hno := hBaseEq _ rL 4 (progOddProd_mods r2K1 rL sc)
    exact ⟨⟨by rw [hfr rP (hno _ (by omega) (by omega))]; exact h1,
      by rw [hfr r2K (hno _ (by omega) (by omega))]; exact h2,
      by rw [hfr r2K1 (hno _ (by omega) (by omega))]; exact h3,
      by rw [hfr r4K (hno _ (by omega) (by omega))]; exact h4,
      by rw [hfr r4Km1 (hno _ (by omega) (by omega))]; exact h5,
      by rw [hfr r4Km2 (hno _ (by omega) (by omega))]; exact h6,
      by rw [hfr rC5 (hno _ (by omega) (by omega))]; exact h7,
      by rw [hfr rC239 (hno _ (by omega) (by omega))]; exact h8⟩, hp⟩
  have hCall2 : DetSpec (progNatPow rC5 r4K rP5 sc)
      (fun e => Inv0 e ∧ e rL = valOfNat (oddProd (2 * K + 1)))
      (fun _ e' => Inv0 e' ∧ e' rL = valOfNat (oddProd (2 * K + 1)) ∧ e' rP5 = valOfNat (5 ^ (4 * K)))
      (fun _ => costNatPow 5 (4 * K)) := by
    refine detSpec_weaken (progNatPow_spec rC5 r4K rP5 sc 5 (4 * K) (Or.inl (by omega)))
      (fun e ⟨h0, _⟩ => ⟨h0.2.2.2.2.2.2.1, h0.2.2.2.1⟩) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hL⟩ hp hfr
    have hno := hBaseEq _ rP5 3 (progNatPow_mods rC5 r4K rP5 sc)
    exact ⟨⟨by rw [hfr rP (hno _ (by omega) (by omega))]; exact h1,
      by rw [hfr r2K (hno _ (by omega) (by omega))]; exact h2,
      by rw [hfr r2K1 (hno _ (by omega) (by omega))]; exact h3,
      by rw [hfr r4K (hno _ (by omega) (by omega))]; exact h4,
      by rw [hfr r4Km1 (hno _ (by omega) (by omega))]; exact h5,
      by rw [hfr r4Km2 (hno _ (by omega) (by omega))]; exact h6,
      by rw [hfr rC5 (hno _ (by omega) (by omega))]; exact h7,
      by rw [hfr rC239 (hno _ (by omega) (by omega))]; exact h8⟩,
      by rw [hfr rL (hno _ (by omega) (by omega))]; exact hL, hp⟩
  have hCall3 : DetSpec (progNatPow rC239 r4K rP239 sc)
      (fun e => Inv0 e ∧ e rL = valOfNat (oddProd (2 * K + 1)) ∧ e rP5 = valOfNat (5 ^ (4 * K)))
      (fun _ e' => Inv0 e' ∧ e' rL = valOfNat (oddProd (2 * K + 1)) ∧
        e' rP5 = valOfNat (5 ^ (4 * K)) ∧ e' rP239 = valOfNat (239 ^ (4 * K)))
      (fun _ => costNatPow 239 (4 * K)) := by
    refine detSpec_weaken (progNatPow_spec rC239 r4K rP239 sc 239 (4 * K) (Or.inl (by omega)))
      (fun e ⟨h0, _, _⟩ => ⟨h0.2.2.2.2.2.2.2, h0.2.2.2.1⟩) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hL, hP5⟩ hp hfr
    have hno := hBaseEq _ rP239 3 (progNatPow_mods rC239 r4K rP239 sc)
    exact ⟨⟨by rw [hfr rP (hno _ (by omega) (by omega))]; exact h1,
      by rw [hfr r2K (hno _ (by omega) (by omega))]; exact h2,
      by rw [hfr r2K1 (hno _ (by omega) (by omega))]; exact h3,
      by rw [hfr r4K (hno _ (by omega) (by omega))]; exact h4,
      by rw [hfr r4Km1 (hno _ (by omega) (by omega))]; exact h5,
      by rw [hfr r4Km2 (hno _ (by omega) (by omega))]; exact h6,
      by rw [hfr rC5 (hno _ (by omega) (by omega))]; exact h7,
      by rw [hfr rC239 (hno _ (by omega) (by omega))]; exact h8⟩,
      by rw [hfr rL (hno _ (by omega) (by omega))]; exact hL,
      by rw [hfr rP5 (hno _ (by omega) (by omega))]; exact hP5, hp⟩
  have hCall4 : DetSpec (progAtanScaled rC5 r2K rL rP5 rA5 sc)
      (fun e => Inv0 e ∧ e rL = valOfNat (oddProd (2 * K + 1)) ∧
        e rP5 = valOfNat (5 ^ (4 * K)) ∧ e rP239 = valOfNat (239 ^ (4 * K)))
      (fun _ e' => Inv0 e' ∧ e' rL = valOfNat (oddProd (2 * K + 1)) ∧
        e' rP5 = valOfNat (5 ^ (4 * K)) ∧ e' rP239 = valOfNat (239 ^ (4 * K)) ∧
        e' rA5 = valOfInt (atanScaled 5 K (2 * K)))
      (fun _ => costAtanScaled 5 K) := by
    refine detSpec_weaken
      (progAtanScaled_spec rC5 r2K rL rP5 rA5 sc 5 K (2 * K) (by decide) (by omega)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      (fun e ⟨h0, hL, hP5, _⟩ => ⟨h0.2.2.2.2.2.2.1, h0.2.1, hL, hP5⟩) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hL, hP5, hP239⟩ hp hfr
    have hno := hBaseEq _ rA5 11 (progAtanScaled_mods rC5 r2K rL rP5 rA5 sc)
    exact ⟨⟨by rw [hfr rP (hno _ (by omega) (by omega))]; exact h1,
      by rw [hfr r2K (hno _ (by omega) (by omega))]; exact h2,
      by rw [hfr r2K1 (hno _ (by omega) (by omega))]; exact h3,
      by rw [hfr r4K (hno _ (by omega) (by omega))]; exact h4,
      by rw [hfr r4Km1 (hno _ (by omega) (by omega))]; exact h5,
      by rw [hfr r4Km2 (hno _ (by omega) (by omega))]; exact h6,
      by rw [hfr rC5 (hno _ (by omega) (by omega))]; exact h7,
      by rw [hfr rC239 (hno _ (by omega) (by omega))]; exact h8⟩,
      by rw [hfr rL (hno _ (by omega) (by omega))]; exact hL,
      by rw [hfr rP5 (hno _ (by omega) (by omega))]; exact hP5,
      by rw [hfr rP239 (hno _ (by omega) (by omega))]; exact hP239, hp⟩
  have hCall5 : DetSpec (progAtanScaled rC239 r2K1 rL rP239 rA239 sc)
      (fun e => Inv0 e ∧ e rL = valOfNat (oddProd (2 * K + 1)) ∧
        e rP5 = valOfNat (5 ^ (4 * K)) ∧ e rP239 = valOfNat (239 ^ (4 * K)) ∧
        e rA5 = valOfInt (atanScaled 5 K (2 * K)))
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧
        e' r4Km1 = valOfNat (4 * K - 1) ∧ e' r4Km2 = valOfNat (4 * K - 2) ∧
        e' rL = valOfNat (oddProd (2 * K + 1)) ∧ e' rP5 = valOfNat (5 ^ (4 * K)) ∧
        e' rP239 = valOfNat (239 ^ (4 * K)) ∧ e' rA5 = valOfInt (atanScaled 5 K (2 * K)) ∧
        e' rA239 = valOfInt (atanScaled 239 K (2 * K + 1)))
      (fun _ => costAtanScaled 239 K) := by
    refine detSpec_weaken
      (progAtanScaled_spec rC239 r2K1 rL rP239 rA239 sc 239 K (2 * K + 1) (by decide) le_rfl
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      (fun e ⟨h0, hL, _, hP239, _⟩ => ⟨h0.2.2.2.2.2.2.2, h0.2.2.1, hL, hP239⟩) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨⟨h1, h2, _, _, h5, h6, _, _⟩, hL, hP5, hP239, hA5⟩ hp hfr
    have hno := hBaseEq _ rA239 11 (progAtanScaled_mods rC239 r2K1 rL rP239 rA239 sc)
    exact ⟨by rw [hfr rP (hno _ (by omega) (by omega))]; exact h1,
      by rw [hfr r2K (hno _ (by omega) (by omega))]; exact h2,
      by rw [hfr r4Km1 (hno _ (by omega) (by omega))]; exact h5,
      by rw [hfr r4Km2 (hno _ (by omega) (by omega))]; exact h6,
      by rw [hfr rL (hno _ (by omega) (by omega))]; exact hL,
      by rw [hfr rP5 (hno _ (by omega) (by omega))]; exact hP5,
      by rw [hfr rP239 (hno _ (by omega) (by omega))]; exact hP239,
      by rw [hfr rA5 (hno _ (by omega) (by omega))]; exact hA5, hp⟩
  have hPost := progApproxTwoSin_combine_spec base p
  have c5 := detSpec_seq_const hCall5 hPost (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have c4 := detSpec_seq_const hCall4 c5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have c3 := detSpec_seq_const hCall3 c4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have c2 := detSpec_seq_const hCall2 c3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have c1 := detSpec_seq_const hCall1 c2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hSetup c1 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  exact detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp)
    (fun _ _ => phase1_cost_le K (by omega))

theorem progApproxTwoSin_spec (pReg dst base p : ℕ) :
    DetSpec (progApproxTwoSin pReg dst base)
      (fun env => env pReg = valOfNat p)
      (fun _ env' => env' dst = valOfDyadicC ⟨CompilerMath.twoSinNum p, 0, CompilerMath.twoSinExp p⟩)
      (fun _ => costApproxTwoSin p) := by
  unfold progApproxTwoSin
  set rP := base; set r2K := base + 2; set r4Km1 := base + 5; set r4Km2 := base + 6
  set rPiN := base + 16; set rXD := base + 18; set rF := base + 19; set rPowD := base + 20
  set rSinN := base + 21; set rSinD := base + 22; set rExp := base + 23; set sc := base + 24
  set K := p + 6
  set xN := piNumZ K
  set xD := 6434 * piDenN K
  set F := Nat.factorial (4 * K - 1)
  set P0 := xD ^ (4 * K - 2)
  set S := (4 * K + 3).size
  set W := K ^ 2 * S
  have hK6 : 6 ≤ K := by omega
  obtain ⟨hS5, hSK, hSsq⟩ := four_mul_add_three_size_bounds K hK6
  obtain ⟨_, _, _, _, _, hPiDs, hxDs, hFacs⟩ := pi_sizes_le K hK6
  have hKS_eq : K * (4 * K + 3).size = K * S := rfl
  rw [hKS_eq] at hPiDs hxDs hFacs
  have hPiB := piNumZ_bounds (K := K) (by omega)
  have hxD_ge2 : 2 ≤ xD := by
    have := piDenN_pos K; dsimp only [xD]; omega
  have hxN_le_xD : xN.natAbs ≤ xD := by
    have h1 : (xN.natAbs : ℤ) = xN := Int.natAbs_of_nonneg hPiB.1.le
    have h2 : (xN.natAbs : ℤ) ≤ (xD : ℤ) := by dsimp only [xD]; omega
    exact_mod_cast h2
  have hW_ge : 180 ≤ W := by
    calc 180 = 6 ^ 2 * 5 := by norm_num
      _ ≤ K ^ 2 * S := Nat.mul_le_mul (Nat.pow_le_pow_left hK6 2) hS5
  have hW_sq : W ^ 2 ≤ 20 * K ^ 5 := by
    calc W ^ 2 = K ^ 4 * S ^ 2 := by dsimp only [W]; ring
      _ ≤ K ^ 4 * (20 * K) := Nat.mul_le_mul_left _ hSsq
      _ = 20 * K ^ 5 := by ring
  have hKS_W : K * S ≤ W := by
    dsimp only [W]; rw [sq, mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hS_W : S ≤ W := le_trans (Nat.le_mul_of_pos_left S (by omega)) hKS_W
  have hK_W : K ≤ W := by
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * S := Nat.mul_le_mul_left K (by omega)
      _ ≤ W := hKS_W
  have hFs : F.size ≤ 5 * (K * S) :=
    le_trans (nat_size_mono (Nat.factorial_le (by omega))) hFacs
  have hP0s : P0.size ≤ 57 * W := by
    have h1 := nat_size_pow_le xD (4 * K - 2)
    have h2 : (4 * K - 2) * xD.size ≤ 4 * K * (14 * (K * S)) :=
      Nat.mul_le_mul (by omega) hxDs
    have h3 : 4 * K * (14 * (K * S)) = 56 * W := by dsimp only [W]; ring
    dsimp only [P0]; omega
  have hSinDs : (sinDenN xD K).size ≤ 62 * W := by
    unfold sinDenN
    have h1 := nat_size_mul_le (xD ^ (4 * K - 1)) (Nat.factorial (4 * K - 1))
    have h2 := nat_size_pow_le xD (4 * K - 1)
    have h3 : (4 * K - 1) * xD.size ≤ 4 * K * (14 * (K * S)) := Nat.mul_le_mul (by omega) hxDs
    have h4 : 4 * K * (14 * (K * S)) = 56 * W := by dsimp only [W]; ring
    have h5 : 5 * (K * S) ≤ 5 * W := Nat.mul_le_mul_left 5 hKS_W
    dsimp only [F] at hFs; omega
  have hSinNs : (sinScaled xN xD K (2 * K)).natAbs.size ≤ 63 * W := by
    have h1 := sinScaled_natAbs_le xN xD K (2 * K) (by omega) hxN_le_xD le_rfl
    have h2 := nat_size_mono h1
    have h3 := nat_size_mul_le (2 * K) (sinDenN xD K)
    have h4 : (2 * K).size ≤ S := nat_size_mono (by omega)
    omega
  have hBaseEq : ∀ (P : DetProg) (d w : ℕ),
      (∀ r ∈ P.mods, r = d ∨ InBlock r sc w) →
      ∀ r, r < sc → r ≠ d → r ∉ P.mods := by
    intro P d w hm r hr hne hmem
    rcases hm r hmem with rfl | ⟨h1, _⟩
    · exact hne rfl
    · omega
  have hP1 := progApproxTwoSin_phase1_spec pReg base p
  have hCall6 : DetSpec (progFactorial r4Km1 rF sc)
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧
        e r4Km1 = valOfNat (4 * K - 1) ∧ e r4Km2 = valOfNat (4 * K - 2) ∧
        e rPiN = valOfInt xN ∧ e rXD = valOfNat xD)
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧
        e' r4Km2 = valOfNat (4 * K - 2) ∧ e' rPiN = valOfInt xN ∧
        e' rXD = valOfNat xD ∧ e' rF = valOfNat F)
      (fun _ => costFactorial (4 * K - 1)) := by
    refine detSpec_weaken (progFactorial_spec r4Km1 rF sc (4 * K - 1)) (fun e h => h.2.2.1) ?_
      (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, _, h4, h5, h6⟩ hp hfr
    have hno := hBaseEq _ rF 4 (progFactorial_mods r4Km1 rF sc)
    exact ⟨by rw [hfr rP (hno _ (by omega) (by omega))]; exact h1,
      by rw [hfr r2K (hno _ (by omega) (by omega))]; exact h2,
      by rw [hfr r4Km2 (hno _ (by omega) (by omega))]; exact h4,
      by rw [hfr rPiN (hno _ (by omega) (by omega))]; exact h5,
      by rw [hfr rXD (hno _ (by omega) (by omega))]; exact h6, hp⟩
  have hCall7 : DetSpec (progNatPow rXD r4Km2 rPowD sc)
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧
        e r4Km2 = valOfNat (4 * K - 2) ∧ e rPiN = valOfInt xN ∧
        e rXD = valOfNat xD ∧ e rF = valOfNat F)
      (fun _ e' => e' rP = valOfNat p ∧ e' r2K = valOfNat (2 * K) ∧
        e' rPiN = valOfInt xN ∧ e' rXD = valOfNat xD ∧
        e' rF = valOfNat F ∧ e' rPowD = valOfNat P0)
      (fun _ => costNatPow xD (4 * K - 2)) := by
    refine detSpec_weaken (progNatPow_spec rXD r4Km2 rPowD sc xD (4 * K - 2) (Or.inl (by omega)))
      (fun e h => ⟨h.2.2.2.2.1, h.2.2.1⟩) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, h2, _, h4, h5, h6⟩ hp hfr
    have hno := hBaseEq _ rPowD 3 (progNatPow_mods rXD r4Km2 rPowD sc)
    exact ⟨by rw [hfr rP (hno _ (by omega) (by omega))]; exact h1,
      by rw [hfr r2K (hno _ (by omega) (by omega))]; exact h2,
      by rw [hfr rPiN (hno _ (by omega) (by omega))]; exact h4,
      by rw [hfr rXD (hno _ (by omega) (by omega))]; exact h5,
      by rw [hfr rF (hno _ (by omega) (by omega))]; exact h6, hp⟩
  have hCall8 : DetSpec (progSinScaled rPiN rXD r2K rF rPowD rSinN sc)
      (fun e => e rP = valOfNat p ∧ e r2K = valOfNat (2 * K) ∧
        e rPiN = valOfInt xN ∧ e rXD = valOfNat xD ∧
        e rF = valOfNat F ∧ e rPowD = valOfNat P0)
      (fun _ e' => e' rP = valOfNat p ∧ e' rXD = valOfNat xD ∧
        e' rF = valOfNat F ∧ e' rPowD = valOfNat P0 ∧
        e' rSinN = valOfInt (sinScaled xN xD K (2 * K)))
      (fun _ => costSinScaled xD K) := by
    refine detSpec_weaken
      (progSinScaled_spec rPiN rXD r2K rF rPowD rSinN sc xN xD K (by omega) hxD_ge2 hxN_le_xD
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      (fun e ⟨_, h2, h3, h4, h5, h6⟩ => ⟨h3, h4, h2, h5, h6⟩) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _, _, h4, h5, h6⟩ hp hfr
    have hno := hBaseEq _ rSinN 15 (progSinScaled_mods rPiN rXD r2K rF rPowD rSinN sc)
    exact ⟨by rw [hfr rP (hno _ (by omega) (by omega))]; exact h1,
      by rw [hfr rXD (hno _ (by omega) (by omega))]; exact h4,
      by rw [hfr rF (hno _ (by omega) (by omega))]; exact h5,
      by rw [hfr rPowD (hno _ (by omega) (by omega))]; exact h6, hp⟩
  have hMulW : ∀ a₁ a₂ c₁ c₂ : ℕ, a₁ ≤ c₁ * W → a₂ ≤ c₂ * W →
      (a₁ + 2) * (a₂ + 2) ≤ (c₁ + 1) * (c₂ + 1) * W ^ 2 := by
    intro a₁ a₂ c₁ c₂ h1 h2
    have e1 : (c₁ + 1) * W = c₁ * W + W := by ring
    have e2 : (c₂ + 1) * W = c₂ * W + W := by ring
    calc (a₁ + 2) * (a₂ + 2) ≤ ((c₁ + 1) * W) * ((c₂ + 1) * W) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = (c₁ + 1) * (c₂ + 1) * W ^ 2 := by ring
  have hW_sq' : 180 * W ≤ W ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right W hW_ge
  have hSinD_step : DetSpec (.assign rSinD (.mul (.mul (.var rPowD) (.var rXD)) (.var rF)))
      (fun e => e rP = valOfNat p ∧ e rXD = valOfNat xD ∧ e rF = valOfNat F ∧
        e rPowD = valOfNat P0 ∧ e rSinN = valOfInt (sinScaled xN xD K (2 * K)))
      (fun _ e' => e' rP = valOfNat p ∧ e' rSinN = valOfInt (sinScaled xN xD K (2 * K)) ∧
        e' rSinD = valOfNat (sinDenN xD K)) (fun _ => 2000 * W ^ 2) := by
    refine detSpec_weaken (detSpec_assign_const rSinD _ _ (fun _ => valOfNat (sinDenN xD K))
      (2000 * W ^ 2)
      (fun e ⟨_, hXD, hF, hP0, _⟩ => by
        set ea : Expr := .mul (.var rPowD) (.var rXD)
        obtain ⟨m1, _⟩ := evalExpr_mul_nat e (.var rPowD) (.var rXD) P0 xD hP0 hXD
        obtain ⟨m2, _⟩ := evalExpr_mul_nat e ea (.var rF) (P0 * xD) F m1 hF
        change (evalExpr e (.mul ea (.var rF))).1 = valOfNat (sinDenN xD K)
        rw [m2]
        exact congrArg valOfNat (by
          unfold sinDenN; dsimp only [P0, F]
          rw [← pow_succ, show 4 * K - 2 + 1 = 4 * K - 1 by omega]))
      (fun e ⟨_, hXD, hF, hP0, _⟩ => by
        set ea : Expr := .mul (.var rPowD) (.var rXD)
        obtain ⟨m1, cm1⟩ := evalExpr_mul_nat e (.var rPowD) (.var rXD) P0 xD hP0 hXD
        obtain ⟨_, cm2⟩ := evalExpr_mul_nat e ea (.var rF) (P0 * xD) F m1 hF
        change (evalExpr e (.mul ea (.var rF))).2 ≤ 2000 * W ^ 2
        rw [cm2, cm1]
        simp only [evalExpr, hP0, hXD, hF, bitLen_valOfNat]
        have hxD_W : xD.size ≤ 14 * W := le_trans hxDs (Nat.mul_le_mul_left 14 hKS_W)
        have hF_W : F.size ≤ 5 * W := le_trans hFs (Nat.mul_le_mul_left 5 hKS_W)
        have hP0xD_W : (P0 * xD).size ≤ 71 * W := by
          have := nat_size_mul_le P0 xD; omega
        have hp1 := hMulW _ _ 57 14 hP0s hxD_W
        have hp2 := hMulW _ _ 71 5 hP0xD_W hF_W
        omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨h1, _, _, _, h5⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h1,
      by rw [he', envSet_ne _ (by omega)]; exact h5, by rw [he', envSet_self]⟩
  have hExp_step : DetSpec (.assign rExp (.add (.var rP) (.const 20)))
      (fun e => e rP = valOfNat p ∧ e rSinN = valOfInt (sinScaled xN xD K (2 * K)) ∧
        e rSinD = valOfNat (sinDenN xD K))
      (fun _ e' => e' rSinN = valOfInt (sinScaled xN xD K (2 * K)) ∧
        e' rSinD = valOfNat (sinDenN xD K) ∧ e' rExp = valOfNat (CompilerMath.twoSinExp p))
      (fun _ => 20 * W) := by
    refine detSpec_weaken (detSpec_assign_const rExp _ _
      (fun _ => valOfNat (CompilerMath.twoSinExp p)) (20 * W)
      (fun e ⟨hP, _, _⟩ => (evalExpr_add_nat e (.var rP) (.const 20) p 20 hP rfl).1)
      (fun e ⟨hP, _, _⟩ => by
        rw [(evalExpr_add_nat e (.var rP) (.const 20) p 20 hP rfl).2]
        have h20s : (20 : ℕ).size = 5 := by decide
        have hps : p.size ≤ S := nat_size_mono (by omega)
        simp only [evalExpr, hP, bitLen_valOfNat, show (20 : ℤ).natAbs = 20 from rfl, h20s]
        omega))
      (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro e e' ⟨_, h2, h3⟩ he' _
    exact ⟨by rw [he', envSet_ne _ (by omega)]; exact h2,
      by rw [he', envSet_ne _ (by omega)]; exact h3, by rw [he', envSet_self]⟩
  have hFin_step : DetSpec
      (.assign dst (eTriple
        (.div (.shiftL (.mul (.const 2) (.var rSinN)) (.var rExp)) (.var rSinD))
        (.const 0) (.var rExp)))
      (fun e => e rSinN = valOfInt (sinScaled xN xD K (2 * K)) ∧
        e rSinD = valOfNat (sinDenN xD K) ∧ e rExp = valOfNat (CompilerMath.twoSinExp p))
      (fun _ e' => e' dst = valOfDyadicC ⟨CompilerMath.twoSinNum p, 0, CompilerMath.twoSinExp p⟩)
      (fun _ => 6000 * W ^ 2) := by
    refine detSpec_weaken (detSpec_assign_const dst _ _
      (fun _ => valOfDyadicC ⟨CompilerMath.twoSinNum p, 0, CompilerMath.twoSinExp p⟩)
      (6000 * W ^ 2)
      (fun e ⟨hSN, hSD, hEx⟩ => by
        have hSD' : e rSinD = valOfInt (sinDenN xD K : ℤ) := hSD
        set e1 : Expr := .mul (.const 2) (.var rSinN)
        set e2 : Expr := .shiftL e1 (.var rExp)
        set e3 : Expr := .div e2 (.var rSinD)
        obtain ⟨m2, _⟩ := evalExpr_mul_int e (.const 2) (.var rSinN) 2 _ rfl hSN
        obtain ⟨sh, _⟩ := evalExpr_shiftL_int e e1 (.var rExp) _ (CompilerMath.twoSinExp p) m2 hEx
        obtain ⟨dv, _⟩ := evalExpr_div_int e e2 (.var rSinD) _ (sinDenN xD K : ℤ) sh hSD'
        have hdv_eq : (evalExpr e e3).1 = valOfInt (CompilerMath.twoSinNum p) := by
          rw [dv]; exact congrArg valOfInt (twoSinNum_eq_ediv p)
        exact (evalExpr_eTriple e e3 (.const 0) (.var rExp) _ (valOfInt 0)
          (valOfNat (CompilerMath.twoSinExp p)) hdv_eq rfl hEx).1)
      (fun e ⟨hSN, hSD, hEx⟩ => by
        have hSD' : e rSinD = valOfInt (sinDenN xD K : ℤ) := hSD
        set e1 : Expr := .mul (.const 2) (.var rSinN)
        set e2 : Expr := .shiftL e1 (.var rExp)
        set e3 : Expr := .div e2 (.var rSinD)
        obtain ⟨m2, cm2⟩ := evalExpr_mul_int e (.const 2) (.var rSinN) 2 _ rfl hSN
        obtain ⟨sh, csh⟩ := evalExpr_shiftL_int e e1 (.var rExp) _ (CompilerMath.twoSinExp p) m2 hEx
        obtain ⟨dv, cdv⟩ := evalExpr_div_int e e2 (.var rSinD) _ (sinDenN xD K : ℤ) sh hSD'
        have hdv_eq : (evalExpr e e3).1 = valOfInt (CompilerMath.twoSinNum p) := by
          rw [dv]; exact congrArg valOfInt (twoSinNum_eq_ediv p)
        change (evalExpr e (eTriple e3 (.const 0) (.var rExp))).2 ≤ 6000 * W ^ 2
        rw [(evalExpr_eTriple e e3 (.const 0) (.var rExp) _ (valOfInt 0)
          (valOfNat (CompilerMath.twoSinExp p)) hdv_eq rfl hEx).2, cdv, csh, cm2]
        have h2s : (2 : ℕ).size = 2 := nat_size_two
        have hEx_le : CompilerMath.twoSinExp p ≤ 4 * K := by unfold CompilerMath.twoSinExp; omega
        have hEx_s : (CompilerMath.twoSinExp p).size ≤ 4 * K :=
          le_trans (nat_size_le_self _) hEx_le
        have h2SN_s : (2 * sinScaled xN xD K (2 * K)).natAbs.size ≤ 64 * W := by
          have := int_natAbs_mul_size_le 2 (sinScaled xN xD K (2 * K))
          have : (2 : ℤ).natAbs.size = 2 := by decide
          omega
        have hSh_s : ((2 * sinScaled xN xD K (2 * K)) *
            (2 : ℤ) ^ CompilerMath.twoSinExp p).natAbs.size ≤ 68 * W := by
          have := int_natAbs_mul_two_pow_size_le (2 * sinScaled xN xD K (2 * K))
            (CompilerMath.twoSinExp p)
          omega
        have hNum_s : (CompilerMath.twoSinNum p).natAbs.size ≤ 4 * K := by
          have h1 := CompilerMath.twoSinNum_natAbs_lt p
          have h2 : (CompilerMath.twoSinNum p).natAbs.size ≤ CompilerMath.twoSinExp p :=
            Nat.size_le.mpr h1
          omega
        simp only [evalExpr, hSN, hSD', hEx, bitLen_valOfInt, bitLen_valOfNat, Int.natAbs_natCast,
          Int.natAbs_zero, Nat.size_zero, show (2 : ℤ).natAbs = 2 from rfl, h2s]
        have hp1 := hMulW 2 _ 1 63 (by omega) hSinNs
        have hp2 := hMulW _ _ 68 62 hSh_s hSinDs
        omega))
      (fun _ h => h) (fun _ _ _ he' _ => by rw [he', envSet_self]) (fun _ _ => le_rfl)
  have s5 := detSpec_seq_const hExp_step hFin_step (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s4 := detSpec_seq_const hSinD_step s5 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s3 := detSpec_seq_const hCall8 s4 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s2 := detSpec_seq_const hCall7 s3 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have s1 := detSpec_seq_const hCall6 s2 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  have hAll := detSpec_seq_const hP1 s1 (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp₂ _ _ => hp₂)
  refine detSpec_weaken hAll (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  unfold costApproxTwoSin
  have hK1_le : 1 ≤ K ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hK5_K6 : K ^ 5 ≤ K ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hC6 : costFactorial (4 * K - 1) ≤ 1000000 * K ^ 6 := by
    unfold costFactorial
    change 50 * (4 * K - 1 + 1) * (F.size + (4 * K - 1 + 1).size + 6) ^ 2 ≤ _
    have h1 : F.size + (4 * K - 1 + 1).size + 6 ≤ 7 * W := by
      have ha : (4 * K - 1 + 1).size ≤ S := nat_size_mono (by omega)
      have hb : 5 * (K * S) ≤ 5 * W := Nat.mul_le_mul_left 5 hKS_W
      omega
    calc 50 * (4 * K - 1 + 1) * (F.size + (4 * K - 1 + 1).size + 6) ^ 2
        ≤ 50 * (4 * K) * (7 * W) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 50 (by omega)) (Nat.pow_le_pow_left h1 2)
      _ = 9800 * K * W ^ 2 := by ring
      _ ≤ 9800 * K * (20 * K ^ 5) := Nat.mul_le_mul_left _ hW_sq
      _ = 196000 * K ^ 6 := by ring
      _ ≤ 1000000 * K ^ 6 := Nat.mul_le_mul_right _ (by decide)
  have hC7 : costNatPow xD (4 * K - 2) ≤ 7000000 * K ^ 6 := by
    unfold costNatPow
    change 30 * ((4 * K - 2).size + 1) * (P0.size + xD.size + (4 * K - 2).size + 4) ^ 2 ≤ _
    have hxD_W : xD.size ≤ 14 * W := le_trans hxDs (Nat.mul_le_mul_left 14 hKS_W)
    have h4K2_s : (4 * K - 2).size ≤ S := nat_size_mono (by omega)
    have h1 : P0.size + xD.size + (4 * K - 2).size + 4 ≤ 73 * W := by omega
    calc 30 * ((4 * K - 2).size + 1) * (P0.size + xD.size + (4 * K - 2).size + 4) ^ 2
        ≤ 30 * (2 * K) * (73 * W) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 30 (by omega)) (Nat.pow_le_pow_left h1 2)
      _ = 319740 * K * W ^ 2 := by ring
      _ ≤ 319740 * K * (20 * K ^ 5) := Nat.mul_le_mul_left _ hW_sq
      _ = 6394800 * K ^ 6 := by ring
      _ ≤ 7000000 * K ^ 6 := Nat.mul_le_mul_right _ (by decide)
  have hC8 : costSinScaled xD K ≤ 75000000 * K ^ 6 := by
    unfold costSinScaled
    change 200 * (2 * K + 1) *
      ((4 * K + 1) * xD.size + (Nat.factorial (4 * K + 1)).size + S + 10) ^ 2 ≤ _
    have h1 : (4 * K + 1) * xD.size + (Nat.factorial (4 * K + 1)).size + S + 10 ≤ 77 * W := by
      have ha : (4 * K + 1) * xD.size ≤ 5 * K * (14 * (K * S)) := Nat.mul_le_mul (by omega) hxDs
      have hb : 5 * K * (14 * (K * S)) = 70 * W := by dsimp only [W]; ring
      have hc : 5 * (K * S) ≤ 5 * W := Nat.mul_le_mul_left 5 hKS_W
      omega
    calc 200 * (2 * K + 1) *
          ((4 * K + 1) * xD.size + (Nat.factorial (4 * K + 1)).size + S + 10) ^ 2
        ≤ 200 * (3 * K) * (77 * W) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 200 (by omega)) (Nat.pow_le_pow_left h1 2)
      _ = 3557400 * K * W ^ 2 := by ring
      _ ≤ 3557400 * K * (20 * K ^ 5) := Nat.mul_le_mul_left _ hW_sq
      _ = 71148000 * K ^ 6 := by ring
      _ ≤ 75000000 * K ^ 6 := Nat.mul_le_mul_right _ (by decide)
  have hK6_p : K ^ 6 ≤ 729 * (p + 2) ^ 6 := by
    calc K ^ 6 ≤ (3 * (p + 2)) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      _ = 729 * (p + 2) ^ 6 := by ring
  have hTotK : 1 + (2000000 * K ^ 6) +
      (1 + costFactorial (4 * K - 1) +
        (1 + costNatPow xD (4 * K - 2) +
          (1 + costSinScaled xD K + (1 + 2000 * W ^ 2 + (1 + 20 * W + 6000 * W ^ 2))))) ≤
      100000000 * K ^ 6 := by
    have hW_K6 : W ≤ K ^ 6 := by
      have : W ≤ W ^ 2 := Nat.le_self_pow (by decide) W
      omega
    omega
  change 1 + (2000000 * K ^ 6) +
      (1 + costFactorial (4 * K - 1) +
        (1 + costNatPow xD (4 * K - 2) +
          (1 + costSinScaled xD K + (1 + 2000 * W ^ 2 + (1 + 20 * W + 6000 * W ^ 2))))) ≤
      80000000000 * (p + 2) ^ 6
  calc 1 + (2000000 * K ^ 6) +
        (1 + costFactorial (4 * K - 1) +
          (1 + costNatPow xD (4 * K - 2) +
            (1 + costSinScaled xD K + (1 + 2000 * W ^ 2 + (1 + 20 * W + 6000 * W ^ 2)))))
      ≤ 100000000 * K ^ 6 := hTotK
    _ ≤ 100000000 * (729 * (p + 2) ^ 6) := Nat.mul_le_mul_left _ hK6_p
    _ ≤ 80000000000 * (p + 2) ^ 6 := by omega

/-- Standalone top-level `BitWhile` program computing
`valOfDyadicC ⟨CompilerMath.twoSinNum p, 0, CompilerMath.twoSinExp p⟩` from input register `0`
(`valOfNat p`) into output register `1`. -/
def progApproxTwoSinTop : DetProg := progApproxTwoSin 0 1 2

theorem progApproxTwoSin_runs (p : ℕ) :
    Runs progApproxTwoSinTop (valOfNat p)
      (valOfDyadicC ⟨CompilerMath.twoSinNum p, 0, CompilerMath.twoSinExp p⟩)
      (costApproxTwoSin p) :=
  detSpec_to_runs (progApproxTwoSin_spec 0 1 2 p) rfl (fun _ hp _ => hp) le_rfl

end Graded.BitWhile
