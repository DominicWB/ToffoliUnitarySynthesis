import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-!
# Binary polynomials as bit masks

A polynomial over `𝔽₂ = ZMod 2` is stored as a natural number whose binary digits are its
coefficients: bit `i` of the mask `n` is the coefficient of `X^i`.

* `ofMask n`: the binary polynomial of the mask `n`; its coefficients are the bits of `n`
  (`coeff_ofMask`).
* Exclusive or is addition and a left shift by `k` is multiplication by `X^k` (`ofMask_xor`,
  `ofMask_shiftLeft`); `ofMask 0 = 0`, `ofMask 1 = 1` and `ofMask (2^k) = X^k`.
* `ofMask` is a bijection between masks and binary polynomials: it is injective
  (`ofMask_injective`) and every binary polynomial is the polynomial of a mask (`exists_ofMask`),
  namely of `toMask p` (`ofMask_toMask`, `toMask_ofMask`).
* The degree is the bit length less one: `natDegree_ofMask : (ofMask n).natDegree = n.size - 1`,
  and every nonzero mask gives a monic polynomial (`monic_ofMask`). The masks `m` with
  `2^q ≤ m < 2^(q+1)` are exactly the monic polynomials of degree `q` (`natDegree_ofMask_of_mem`,
  `toMask_mem_of_natDegree`).
-/

open Polynomial

namespace Graded

namespace Field

/-! ### Bits and bit lengths -/

/-- The bits of a number at or above its bit length vanish. -/
lemma testBit_eq_false_of_size_le {n i : ℕ} (h : n.size ≤ i) : n.testBit i = false :=
  Nat.testBit_lt_two_pow ((Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by norm_num) h))

/-- **The top bit**: bit `size n - 1` of a nonzero number is set. -/
lemma testBit_size_sub_one {n : ℕ} (hn : n ≠ 0) : n.testBit (n.size - 1) = true := by
  have hs : 0 < n.size := Nat.size_pos.2 (Nat.pos_of_ne_zero hn)
  apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
  · exact Nat.lt_size.1 (by omega)
  · rw [Nat.sub_add_cancel hs]
    exact Nat.lt_size_self n

/-- A number in `[2^k, 2^(k+1))` has `k + 1` bits. -/
lemma size_eq_of_mem {n k : ℕ} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) : n.size = k + 1 :=
  le_antisymm (Nat.size_le.2 h2) (Nat.lt_size.2 h1)

/-! ### The polynomial of a mask -/

/-- **The binary polynomial of a mask**: the coefficient of `X^i` is bit `i` of `n`. -/
noncomputable def ofMask (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n.size, monomial i (if n.testBit i then (1 : ZMod 2) else 0)

/-- **The coefficients of `ofMask n` are the bits of `n`.** -/
theorem coeff_ofMask (n i : ℕ) : (ofMask n).coeff i = if n.testBit i then 1 else 0 := by
  simp only [ofMask, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · rw [testBit_eq_false_of_size_le (by simpa using h1)] at h2
    exact absurd h2 (by simp)
  · rfl

/-- Two masks with the same bits have the same polynomial, and conversely (`ofMask_injective`). -/
lemma ofMask_ext {n : ℕ} {p : (ZMod 2)[X]} (h : ∀ i, p.coeff i = if n.testBit i then 1 else 0) :
    ofMask n = p := by
  ext i
  rw [coeff_ofMask, h]

@[simp] theorem ofMask_zero : ofMask 0 = 0 := by simp [ofMask]

@[simp] theorem ofMask_one : ofMask 1 = 1 := by
  refine ofMask_ext fun i => ?_
  rw [coeff_one]
  rcases i with _ | i
  · simp
  · rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]
    simp

/-- **Exclusive or is addition** of binary polynomials. -/
theorem ofMask_xor (n m : ℕ) : ofMask (n ^^^ m) = ofMask n + ofMask m := by
  ext i
  rw [coeff_add, coeff_ofMask, coeff_ofMask, coeff_ofMask, Nat.testBit_xor]
  cases n.testBit i <;> cases m.testBit i <;> decide

/-- **A left shift by `k` is multiplication by `X^k`.** -/
theorem ofMask_shiftLeft (n k : ℕ) : ofMask (n <<< k) = X ^ k * ofMask n := by
  ext i
  rw [coeff_ofMask, coeff_X_pow_mul', Nat.testBit_shiftLeft]
  by_cases h : k ≤ i
  · simp [h, coeff_ofMask]
  · simp [h]

/-- The mask `2^k` is the monomial `X^k`. -/
@[simp] theorem ofMask_two_pow (k : ℕ) : ofMask (2 ^ k) = X ^ k := by
  have h : (2 : ℕ) ^ k = 1 <<< k := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h, ofMask_shiftLeft, ofMask_one, mul_one]

/-- **Different masks give different polynomials.** -/
theorem ofMask_injective : Function.Injective ofMask := by
  intro n m h
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun p => Polynomial.coeff p i) h
  simp only [coeff_ofMask] at hi
  cases hn : n.testBit i <;> cases hm : m.testBit i <;> simp_all

@[simp] theorem ofMask_inj {n m : ℕ} : ofMask n = ofMask m ↔ n = m :=
  ofMask_injective.eq_iff

@[simp] theorem ofMask_eq_zero {n : ℕ} : ofMask n = 0 ↔ n = 0 := by
  rw [← ofMask_zero, ofMask_inj]

theorem ofMask_ne_zero {n : ℕ} (hn : n ≠ 0) : ofMask n ≠ 0 :=
  fun h => hn (ofMask_eq_zero.1 h)

/-! ### Degree and leading coefficient -/

/-- **The degree of `ofMask n` is the bit length of `n` less one** (both sides vanish at
`n = 0`). -/
theorem natDegree_ofMask (n : ℕ) : (ofMask n).natDegree = n.size - 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_ofMask, testBit_eq_false_of_size_le (by omega)]
    simp
  · rw [coeff_ofMask, testBit_size_sub_one hn]
    simp

/-- The leading coefficient of the polynomial of a nonzero mask is its top bit, `1`. -/
theorem leadingCoeff_ofMask {n : ℕ} (hn : n ≠ 0) : (ofMask n).leadingCoeff = 1 := by
  rw [leadingCoeff, natDegree_ofMask, coeff_ofMask, testBit_size_sub_one hn]
  simp

/-- **The polynomial of a nonzero mask is monic.** -/
theorem monic_ofMask {n : ℕ} (hn : n ≠ 0) : (ofMask n).Monic :=
  leadingCoeff_ofMask hn

/-- The masks in `[2^k, 2^(k+1))` are the polynomials of degree `k`. -/
theorem natDegree_ofMask_of_mem {n k : ℕ} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) :
    (ofMask n).natDegree = k := by
  rw [natDegree_ofMask, size_eq_of_mem h1 h2, Nat.add_sub_cancel]

/-- A nonzero mask has bit length one more than the degree of its polynomial. -/
theorem size_eq_natDegree_add_one {n : ℕ} (hn : n ≠ 0) : n.size = (ofMask n).natDegree + 1 := by
  have : 0 < n.size := Nat.size_pos.2 (Nat.pos_of_ne_zero hn)
  rw [natDegree_ofMask]
  omega

/-! ### Every binary polynomial is the polynomial of a mask -/

/-- **Every binary polynomial is the polynomial of a mask**: masks add by exclusive or, and the
monomials `0` and `X^k` are the masks `0` and `2^k`. -/
theorem exists_ofMask (p : (ZMod 2)[X]) : ∃ n, ofMask n = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n, rfl⟩ := hp
    obtain ⟨m, rfl⟩ := hq
    exact ⟨n ^^^ m, ofMask_xor n m⟩
  | monomial k a =>
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨2 ^ k, by rw [ofMask_two_pow, ← monomial_one_right_eq_X_pow]⟩

/-- **The mask of a binary polynomial**: the unique `n` with `ofMask n = p`. -/
noncomputable def toMask (p : (ZMod 2)[X]) : ℕ :=
  Classical.choose (exists_ofMask p)

@[simp] theorem ofMask_toMask (p : (ZMod 2)[X]) : ofMask (toMask p) = p :=
  Classical.choose_spec (exists_ofMask p)

@[simp] theorem toMask_ofMask (n : ℕ) : toMask (ofMask n) = n :=
  ofMask_injective (ofMask_toMask _)

theorem toMask_eq_zero {p : (ZMod 2)[X]} : toMask p = 0 ↔ p = 0 := by
  rw [← ofMask_eq_zero, ofMask_toMask]

/-- **The masks of the polynomials of degree `d ≥ 1`** lie in `[2^d, 2^(d+1))`; in particular they
are at least `2`. -/
theorem toMask_mem_of_natDegree {p : (ZMod 2)[X]} (hp : p ≠ 0) :
    2 ^ p.natDegree ≤ toMask p ∧ toMask p < 2 ^ (p.natDegree + 1) := by
  have hn : toMask p ≠ 0 := fun h => hp (toMask_eq_zero.1 h)
  have hs := size_eq_natDegree_add_one hn
  rw [ofMask_toMask] at hs
  exact ⟨Nat.lt_size.1 (by omega), Nat.size_le.1 hs.le⟩

end Field

end Graded
