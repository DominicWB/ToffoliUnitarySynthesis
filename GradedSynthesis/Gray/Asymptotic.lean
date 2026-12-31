import GradedSynthesis.Gray.Map
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Asymptotic gate count of the rectangular binary linear map circuit

With block length `r = max 1 ⌊log₂ b⌋`, the circuit `Gray.xorMap r B x y c` for a binary `b × a`
matrix `B` uses at most `⌈a / r⌉ · 3 b` CNOT gates, hence at most
`9 (a b / log₂ (2 + b) + b)`: it XORs `B` applied to an `a`-bit input into a `b`-bit output with
`O(a b / log (2 + b) + b)` CNOT gates and a single clean auxiliary wire.

* `Gray.blockLen b = max 1 ⌊log₂ b⌋`, the block length; `2 ^ blockLen b ≤ b + 1` for `b ≥ 1`, so
  each block costs at most `3 b` CNOTs.
* `Gray.logb_two_add_le`: `log₂ (2 + b) ≤ ⌊log₂ b⌋ + 2`.
* `Gray.length_xorMap_blockLen_le`: the bound `⌈a / r⌉ · 3 b` in natural numbers.
* `Gray.length_xorMap_le_logb`: the bound `9 (a b / log₂ (2 + b) + b)`.
-/

namespace Graded

namespace Gray

variable {ι : Type*} {a b : ℕ}

/-- The block length `max 1 ⌊log₂ b⌋` used for `b` outputs. -/
def blockLen (b : ℕ) : ℕ := max 1 (Nat.log 2 b)

lemma blockLen_pos (b : ℕ) : 0 < blockLen b := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

/-- With at least one output, `2 ^ blockLen b ≤ b + 1`. -/
lemma two_pow_blockLen_le (hb : 0 < b) : 2 ^ blockLen b ≤ b + 1 := by
  rcases le_total 1 (Nat.log 2 b) with h | h
  · rw [blockLen, max_eq_right h]
    have := Nat.pow_log_le_self 2 hb.ne'
    omega
  · rw [blockLen, max_eq_left h, pow_one]
    omega

/-- `log₂ (2 + b) ≤ ⌊log₂ b⌋ + 2`. -/
lemma logb_two_add_le (b : ℕ) : Real.logb 2 (2 + b) ≤ Nat.log 2 b + 2 := by
  have h₁ : b < 2 ^ Nat.log 2 b * 2 := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
    rwa [pow_succ] at this
  have h₀ : 1 ≤ 2 ^ Nat.log 2 b := Nat.one_le_two_pow
  have h₂ : 2 + b ≤ 2 ^ (Nat.log 2 b + 2) := by
    rw [pow_add]
    omega
  have h₃ : (2 + b : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 b + 2) := by exact_mod_cast h₂
  calc Real.logb 2 (2 + b) ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 b + 2)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h₃
    _ = Nat.log 2 b + 2 := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        push_cast
        ring

/-- **Gate count with block length `max 1 ⌊log₂ b⌋`:** every block costs at most `3 b` CNOTs,
so the circuit has at most `⌈a / r⌉ · 3 b` gates. Without outputs the circuit is empty. -/
theorem length_xorMap_blockLen_le (B : Fin b → Fin a → Bool) (x : Fin a → ι) (y : Fin b → ι)
    (c : ι) : (xorMap (blockLen b) B x y c).length ≤
      (a + blockLen b - 1) / blockLen b * (3 * b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have h : xorMap (blockLen 0) B x y c = [] := by
      rw [xorMap, List.flatMap_eq_nil_iff]
      intro js _
      rw [List.finRange_zero, tree_nil_right]
    rw [h]
    simp
  · refine (length_xorMap_le _ B x y c (blockLen_pos b)).trans (Nat.mul_le_mul_left _ ?_)
    have := two_pow_blockLen_le hb
    omega

/-- The real-number estimate behind the asymptotic bound: if `N r ≤ a + r` with
`1 ≤ r` and `⌊log₂ b⌋ ≤ r`, then `3 N b ≤ 9 (a b / log₂ (2 + b) + b)`. -/
lemma mul_three_le_logb_of_mul_le {r N : ℕ} (hr : 0 < r) (hlog : Nat.log 2 b ≤ r)
    (hN : N * r ≤ a + r) : (N : ℝ) * (3 * b) ≤ 9 * ((a : ℝ) * b / Real.logb 2 (2 + b) + b) := by
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := by linarith
  have hlog' : (Nat.log 2 b : ℝ) ≤ r := by exact_mod_cast hlog
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hL : 0 < Real.logb 2 (2 + b) := Real.logb_pos (by norm_num) (by linarith)
  have hLr : Real.logb 2 (2 + b) ≤ 3 * r := by
    have := logb_two_add_le b
    linarith
  have hNr : (N : ℝ) * r ≤ a + r := by exact_mod_cast hN
  have h₁ : (N : ℝ) ≤ a / r + 1 := by
    rw [div_add_one hrpos.ne', le_div_iff₀ hrpos]
    exact hNr
  have h₂ : (a : ℝ) / r ≤ 3 * a / Real.logb 2 (2 + b) := by
    rw [div_le_div_iff₀ hrpos hL]
    nlinarith
  calc (N : ℝ) * (3 * b) ≤ (3 * a / Real.logb 2 (2 + b) + 1) * (3 * b) := by
        gcongr
        linarith
    _ = 9 * (a * b / Real.logb 2 (2 + b)) + 3 * b := by ring
    _ ≤ 9 * (a * b / Real.logb 2 (2 + b) + b) := by linarith

/-- **Asymptotic gate count of the rectangular binary linear map circuit.** With block length
`r = max 1 ⌊log₂ b⌋`, the circuit for a binary `b × a` matrix has at most
`9 (a b / log₂ (2 + b) + b)` gates, all of them CNOTs, and uses one clean auxiliary wire. -/
theorem length_xorMap_le_logb (B : Fin b → Fin a → Bool) (x : Fin a → ι) (y : Fin b → ι)
    (c : ι) :
    ((xorMap (max 1 (Nat.log 2 b)) B x y c).length : ℝ) ≤
      9 * ((a : ℝ) * b / Real.logb 2 (2 + b) + b) := by
  have hlen := length_xorMap_blockLen_le B x y c
  have hN : (a + blockLen b - 1) / blockLen b * blockLen b ≤ a + blockLen b :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  calc ((xorMap (max 1 (Nat.log 2 b)) B x y c).length : ℝ)
      ≤ (((a + blockLen b - 1) / blockLen b : ℕ) : ℝ) * (3 * b) := by exact_mod_cast hlen
    _ ≤ 9 * ((a : ℝ) * b / Real.logb 2 (2 + b) + b) :=
        mul_three_le_logb_of_mul_le (blockLen_pos b) (le_max_right 1 (Nat.log 2 b)) hN

/-- The operation count of the linear map circuit with block length `max 1 ⌊log₂ b⌋` is at most
`9 (a b / log₂ (2 + b) + b)`. -/
theorem opCount_xorMap_le_logb (B : Fin b → Fin a → Bool) (x : Fin a → ι) (y : Fin b → ι)
    (c : ι) :
    ((Circ.ofList (xorMap (max 1 (Nat.log 2 b)) B x y c)).opCount : ℝ) ≤
      9 * ((a : ℝ) * b / Real.logb 2 (2 + b) + b) := by
  rw [Circ.opCount_ofList]
  exact length_xorMap_le_logb B x y c

end Gray

end Graded
