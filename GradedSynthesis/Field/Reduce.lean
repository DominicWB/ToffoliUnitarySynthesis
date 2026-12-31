import GradedSynthesis.Field.Mask
import GradedSynthesis.Exec.Cnt

/-!
# The remainder of binary polynomials by shifted exclusive or

The remainder of `ofMask a` modulo `ofMask b` is computed on the masks by the schoolbook
reduction: while the current value `x` has at least as many bits as `b`, the divisor is shifted
to the bit length of `x` and added by exclusive or, which cancels the top bit of `x`.

* `pmodF b f x`: the reduction loop with fuel `f`; `pmodM a b = pmodF b (size a) a`.
* **`ofMask_pmodM`**: `ofMask (pmodM a b) = ofMask a %ₘ ofMask b` (for `b = 0` both sides are
  `ofMask a`); `pmodM_eq_zero_iff`: for `b ≠ 0` the remainder vanishes iff `ofMask b` divides
  `ofMask a`; `size_pmodM_lt`: for `b ≠ 0` the remainder has fewer bits than `b`.
* `pmodC a b`: the same loop in the counted monad `Exec.Cnt`. Each round charges one operation
  `cN` for the comparison of the bit lengths of `x` and `b`, and, when it does not stop, one for
  the shifted divisor `y = b <<< (size x - size b)` and one for the exclusive or `x ^^^ y`.
  **`pmodC_val`**: its value is `pmodM a b`; **`pmodC_cost_le`**: for `a, b < 2^Z` it costs at
  most `3 Z · cB Z` bit operations.
-/

open Polynomial

namespace Graded

namespace Field

open Exec

/-! ### One reduction step -/

/-- The divisor shifted to the bit length of `x` stays below `2^Z` together with `x`. -/
lemma shift_lt_two_pow {x b Z : ℕ} (hx : x < 2 ^ Z) (h : b.size ≤ x.size) :
    b <<< (x.size - b.size) < 2 ^ Z := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hy : (b <<< (x.size - b.size)).size = x.size := by
      rw [Nat.size_shiftLeft hb]
      omega
    exact Nat.size_le.1 (hy.trans_le (Nat.size_le.2 hx))

/-- The exclusive or of two nonzero numbers of the same bit length has fewer bits. -/
lemma size_xor_lt_of_size_eq {x y : ℕ} (hx : x ≠ 0) (h : y.size = x.size) :
    (x ^^^ y).size < x.size := by
  have hxs : 0 < x.size := Nat.size_pos.2 (Nat.pos_of_ne_zero hx)
  have hy : y ≠ 0 := by
    rintro rfl
    rw [Nat.size_zero] at h
    omega
  have key : x ^^^ y < 2 ^ (x.size - 1) := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Nat.testBit_xor]
    rcases Nat.eq_or_lt_of_le hi with h' | h'
    · rw [← h', testBit_size_sub_one hx, ← h, testBit_size_sub_one hy]
      rfl
    · rw [testBit_eq_false_of_size_le (by omega), testBit_eq_false_of_size_le (by omega)]
      rfl
  have := Nat.size_le.2 key
  omega

/-- **One reduction step lowers the bit length**: adding the divisor shifted to the bit length of
`x` cancels the top bit of `x`. -/
lemma size_xor_shift_lt {x b : ℕ} (hb : b ≠ 0) (h : b.size ≤ x.size) :
    (x ^^^ (b <<< (x.size - b.size))).size < x.size := by
  have hbs : 0 < b.size := Nat.size_pos.2 (Nat.pos_of_ne_zero hb)
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
    omega
  apply size_xor_lt_of_size_eq hx
  rw [Nat.size_shiftLeft hb]
  omega

/-- A polynomial with fewer bits than the divisor is its own remainder. -/
lemma modByMonic_ofMask_of_size_lt {x b : ℕ} (hb : b ≠ 0) (h : x.size < b.size) :
    ofMask x %ₘ ofMask b = ofMask x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [modByMonic_eq_self_iff (monic_ofMask hb)]
  apply degree_lt_degree
  rw [natDegree_ofMask, natDegree_ofMask]
  have : 0 < x.size := Nat.size_pos.2 (Nat.pos_of_ne_zero hx)
  omega

/-! ### The reduction loop -/

/-- **The reduction loop** with fuel `f`: while `x` has at least as many bits as `b`, add to it
the divisor `b` shifted to the bit length of `x`. -/
def pmodF (b : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if x.size < b.size then x else pmodF b f (x ^^^ (b <<< (x.size - b.size)))

/-- **The remainder of binary polynomials on masks**: the reduction loop with fuel `size a`. -/
def pmodM (a b : ℕ) : ℕ := pmodF b a.size a

/-- With the zero divisor the loop changes nothing. -/
lemma pmodF_zero_right : ∀ f x : ℕ, pmodF 0 f x = x
  | 0, _ => rfl
  | f + 1, x => by
    rw [pmodF, if_neg (by simp), Nat.zero_shiftLeft, Nat.xor_zero, pmodF_zero_right f x]

/-- **The loop computes the remainder** when its fuel exceeds the number of extra bits. -/
theorem ofMask_pmodF {b : ℕ} (hb : b ≠ 0) :
    ∀ f x : ℕ, x.size < f + b.size → ofMask (pmodF b f x) = ofMask x %ₘ ofMask b
  | 0, x, h => by
    rw [pmodF]
    exact (modByMonic_ofMask_of_size_lt hb (by omega)).symm
  | f + 1, x, h => by
    rw [pmodF]
    split_ifs with h'
    · exact (modByMonic_ofMask_of_size_lt hb h').symm
    · have h2 := size_xor_shift_lt hb (not_lt.1 h')
      rw [ofMask_pmodF hb f _ (by omega), ofMask_xor, ofMask_shiftLeft, add_modByMonic,
        (modByMonic_eq_zero_iff_dvd (monic_ofMask hb)).2 (dvd_mul_left _ _), add_zero]

/-- The loop ends with fewer bits than the divisor when its fuel exceeds the extra bits. -/
lemma size_pmodF_lt {b : ℕ} (hb : b ≠ 0) :
    ∀ f x : ℕ, x.size < f + b.size → (pmodF b f x).size < b.size
  | 0, x, h => by
    rw [pmodF]
    omega
  | f + 1, x, h => by
    rw [pmodF]
    split_ifs with h'
    · exact h'
    · have h2 := size_xor_shift_lt hb (not_lt.1 h')
      exact size_pmodF_lt hb f _ (by omega)

/-- The loop stays below `2^Z` when `x` and `b` are below `2^Z`. -/
lemma pmodF_lt_two_pow {b Z : ℕ} (hb : b < 2 ^ Z) :
    ∀ f x : ℕ, x < 2 ^ Z → pmodF b f x < 2 ^ Z
  | 0, _, hx => hx
  | f + 1, x, hx => by
    rw [pmodF]
    split_ifs with h
    · exact hx
    · exact pmodF_lt_two_pow hb f _ (Nat.xor_lt_two_pow hx (shift_lt_two_pow hx (not_lt.1 h)))

/-- **The remainder on masks is the remainder of binary polynomials**: `ofMask (pmodM a b)` is
`ofMask a %ₘ ofMask b` (`ofMask b` is monic for `b ≠ 0`, and for `b = 0` both sides are
`ofMask a`). -/
theorem ofMask_pmodM (a b : ℕ) : ofMask (pmodM a b) = ofMask a %ₘ ofMask b := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [pmodM, pmodF_zero_right, ofMask_zero, modByMonic_zero]
  · exact ofMask_pmodF hb _ _ (by have := Nat.size_pos.2 (Nat.pos_of_ne_zero hb); omega)

/-- **Divisibility by the remainder test**: for `b ≠ 0`, the remainder vanishes iff `ofMask b`
divides `ofMask a`. -/
theorem pmodM_eq_zero_iff {a b : ℕ} (hb : b ≠ 0) : pmodM a b = 0 ↔ ofMask b ∣ ofMask a := by
  rw [← modByMonic_eq_zero_iff_dvd (monic_ofMask hb), ← ofMask_pmodM, ofMask_eq_zero]

/-- For `b ≠ 0` the remainder has fewer bits than `b`. -/
theorem size_pmodM_lt (a : ℕ) {b : ℕ} (hb : b ≠ 0) : (pmodM a b).size < b.size :=
  size_pmodF_lt hb _ _ (by have := Nat.size_pos.2 (Nat.pos_of_ne_zero hb); omega)

/-- The remainder stays below `2^Z` when `a` and `b` are below `2^Z`. -/
theorem pmodM_lt_two_pow {a b Z : ℕ} (ha : a < 2 ^ Z) (hb : b < 2 ^ Z) : pmodM a b < 2 ^ Z :=
  pmodF_lt_two_pow hb _ _ ha

/-! ### The counted remainder -/

/-- **The counted reduction loop**: each round charges the comparison of the bit lengths of `x`
and `b`, and, unless it stops, the shifted divisor `y = b <<< (size x - size b)` and the exclusive
or `x ^^^ y`, each as one operation `cN` on its operands. -/
def pmodCF (b : ℕ) : ℕ → ℕ → Cnt ℕ
  | 0, x => pure x
  | f + 1, x => do
    tick (cN x b)
    if x.size < b.size then
      pure x
    else
      tick (cN (b <<< (x.size - b.size)) (x.size - b.size))
      tick (cN x (b <<< (x.size - b.size)))
      pmodCF b f (x ^^^ (b <<< (x.size - b.size)))

/-- **The counted remainder of binary polynomials on masks.** -/
def pmodC (a b : ℕ) : Cnt ℕ := pmodCF b a.size a

theorem pmodCF_val (b : ℕ) : ∀ f x : ℕ, (pmodCF b f x).val = pmodF b f x
  | 0, _ => rfl
  | f + 1, x => by
    simp only [pmodCF, pmodF, val_bind]
    split_ifs with h
    · rfl
    · simp only [val_bind]
      exact pmodCF_val b f _

/-- **The counted remainder computes the remainder.** -/
@[simp] theorem pmodC_val (a b : ℕ) : (pmodC a b).val = pmodM a b :=
  pmodCF_val b _ _

/-- Each round of the counted loop costs at most three operations on numbers below `2^Z`. -/
theorem pmodCF_cost_le {b Z : ℕ} (hb : b < 2 ^ Z) :
    ∀ f x : ℕ, x < 2 ^ Z → (pmodCF b f x).cost ≤ 3 * f * cB Z
  | 0, _, _ => by simp [pmodCF]
  | f + 1, x, hx => by
    have h1 : cN x b ≤ cB Z := cN_le_cB hx hb
    simp only [pmodCF, cost_bind, cost_tick]
    split_ifs with h
    · simp only [cost_pure]
      nlinarith
    · have hy := shift_lt_two_pow hx (not_lt.1 h)
      have hk : x.size - b.size < 2 ^ Z :=
        lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.size_le.2 hx)) Nat.lt_two_pow_self
      have h2 := cN_le_cB hy hk
      have h3 := cN_le_cB hx hy
      have ih := pmodCF_cost_le hb f _ (Nat.xor_lt_two_pow hx hy)
      simp only [cost_bind, cost_tick]
      nlinarith

/-- **The cost of the counted remainder**: for `a, b < 2^Z`, at most `3 Z` operations on numbers
below `2^Z`, i.e. `3 Z · cB Z` bit operations. -/
theorem pmodC_cost_le {a b Z : ℕ} (ha : a < 2 ^ Z) (hb : b < 2 ^ Z) :
    (pmodC a b).cost ≤ 3 * Z * cB Z := by
  have h := pmodCF_cost_le hb a.size a ha
  have hs : a.size ≤ Z := Nat.size_le.2 ha
  calc (pmodC a b).cost ≤ 3 * a.size * cB Z := h
    _ ≤ 3 * Z * cB Z := by gcongr

/-- The cost of the counted remainder in terms of the bit lengths of its arguments: at most
`3 size a` operations on numbers of at most `max (size a) (size b)` bits. -/
theorem pmodC_cost_le_size (a b : ℕ) :
    (pmodC a b).cost ≤ 3 * a.size * cB (max a.size b.size) :=
  pmodCF_cost_le ((Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by norm_num)
    (le_max_right _ _))) a.size a ((Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right
    (by norm_num) (le_max_left _ _)))

end Field

end Graded
