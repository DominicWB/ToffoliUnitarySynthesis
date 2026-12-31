import GradedSynthesis.Walsh.Balance
import GradedSynthesis.Walsh.Lemma41
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Nat.Bitwise

/-!
# Computable binary-field Walsh basis words (`minIrredMask`, `AdjoinRoot`, `polyWalshFam`)

Section 8.1 mathematical foundations:
* Bitmask encoding `polyOfMask : ℕ → Polynomial (ZMod 2)` and computable binary polynomial
  arithmetic (`polyXorMask`, `polyMulMask`, `polyModMask`) proved to match `Polynomial (ZMod 2)`.
* Computable trial-division irreducibility test `isIrredMask q m` and least irreducible degree-`q`
  mask `minIrredMask q`, proved valid for every `q ≥ 1` via existence of `minpoly` of `Walsh.gfPB q`.
* Explicit quotient field `KF q hq := AdjoinRoot (polyOfMask (minIrredMask q))`, coordinate
  equivalence `kfPhi : Bits (Fin q) ≃ KF q hq`, constant-term functional `kfBit : KF q hq →+ ZMod 2`,
  and exact correspondence with bitmask arithmetic mod `minIrredMask q`.
* Seeded Walsh words `polyWalshWord`, `polyWalshUB`, `polyWalshFam : ∀ l, Round.SeedFamily l`,
  exact moment equality with `Walsh.walshWord`, and transport of `polyWalshUB_cells_prob`,
  `seedProb_polyWalshFam`, and `absSupply_polyWalshFam`.
* Computable integer matrix `polyWalshIntMat` with
  `polyWalshWord q hq t ω = ((2 : ℂ) ^ (4 * t * q))⁻¹ • (polyWalshIntMat q t ω).map Int.cast`
  and tight entry bound `|polyWalshIntMat q t ω x y| ≤ 2 ^ (4 * t * q)`.
-/

open Matrix Polynomial
open scoped BigOperators Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace CompilerMath

/-! ### Bit length and bitmask polynomials over `𝔽₂` -/

/-- Number of bits needed to represent `m : ℕ` (`0` for `m = 0`, `⌊log₂ m⌋ + 1` for `m > 0`). -/
def bitLen (m : ℕ) : ℕ :=
  if m = 0 then 0 else Nat.log 2 m + 1

lemma lt_two_pow_bitLen (m : ℕ) : m < 2 ^ bitLen m := by
  unfold bitLen
  split_ifs with h
  · subst h; norm_num
  · exact Nat.lt_pow_succ_log_self (by norm_num) m

lemma testBit_eq_false_of_lt_two_pow {m i : ℕ} (h : m < 2 ^ i) : m.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  decide

lemma testBit_eq_false_of_bitLen_le {m i : ℕ} (h : bitLen m ≤ i) : m.testBit i = false := by
  apply testBit_eq_false_of_lt_two_pow
  exact lt_of_lt_of_le (lt_two_pow_bitLen m) (Nat.pow_le_pow_right (by norm_num) h)

lemma testBit_log_two {m : ℕ} (hm : m ≠ 0) : m.testBit (Nat.log 2 m) = true := by
  have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm
  have h2 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hdiv : m / 2 ^ Nat.log 2 m = 1 := by
    apply Nat.le_antisymm
    · have : m < 2 * 2 ^ Nat.log 2 m := by simpa [pow_succ, mul_comm] using h2
      have hlt : m / 2 ^ Nat.log 2 m < 2 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at this)
      omega
    · exact Nat.div_pos h1 (by positivity)
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  decide

/-- The binary polynomial encoded by bitmask `m`: coefficient `i` is `1` iff bit `i` of `m` is `1`. -/
noncomputable def polyOfMask (m : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (bitLen m), if m.testBit i then Polynomial.X ^ i else 0

lemma coeff_polyOfMask (m i : ℕ) :
    (polyOfMask m).coeff i = if m.testBit i then 1 else 0 := by
  unfold polyOfMask
  rw [Polynomial.finset_sum_coeff]
  by_cases hi : i < bitLen m
  · rw [Finset.sum_eq_single i]
    · split_ifs <;> simp [Polynomial.coeff_X_pow]
    · intro j _ hji
      split_ifs
      · simp [Polynomial.coeff_X_pow, Ne.symm hji]
      · simp
    · intro h
      exact absurd (Finset.mem_range.2 hi) h
  · have hfalse : m.testBit i = false := testBit_eq_false_of_bitLen_le (Nat.le_of_not_lt hi)
    rw [hfalse, if_neg Bool.false_ne_true]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.1 hj) (Nat.le_of_not_lt hi))
    split_ifs
    · simp [Polynomial.coeff_X_pow, Ne.symm hji]
    · simp

@[simp] lemma polyOfMask_zero : polyOfMask 0 = 0 := by
  ext i; simp [coeff_polyOfMask]

@[simp] lemma polyOfMask_one : polyOfMask 1 = 1 := by
  ext i
  rw [coeff_polyOfMask, Polynomial.coeff_one]
  cases i with
  | zero => simp
  | succ i =>
    have h : (1 : ℕ) < 2 ^ (i + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    simp [testBit_eq_false_of_lt_two_pow h]

lemma polyOfMask_injective : Function.Injective polyOfMask := by
  intro a b h
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun p : Polynomial (ZMod 2) => p.coeff i) h
  simp only [coeff_polyOfMask] at hi
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

lemma polyOfMask_eq_zero_iff (m : ℕ) : polyOfMask m = 0 ↔ m = 0 := by
  constructor
  · intro h; exact polyOfMask_injective (h.trans polyOfMask_zero.symm)
  · rintro rfl; exact polyOfMask_zero

lemma polyOfMask_natDegree_le_of_lt {m d : ℕ} (h : m < 2 ^ (d + 1)) :
    (polyOfMask m).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_polyOfMask, testBit_eq_false_of_lt_two_pow]
  · simp
  · exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hi)

lemma polyOfMask_natDegree {m : ℕ} (hm : m ≠ 0) :
    (polyOfMask m).natDegree = Nat.log 2 m := by
  apply le_antisymm
  · exact polyOfMask_natDegree_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) m)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_polyOfMask, testBit_log_two hm]
    simp

lemma polyOfMask_monic {m : ℕ} (hm : m ≠ 0) : (polyOfMask m).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyOfMask_natDegree hm, coeff_polyOfMask,
    testBit_log_two hm]
  simp

lemma polyOfMask_monic_and_natDegree_iff (q m : ℕ) :
    ((polyOfMask m).Monic ∧ (polyOfMask m).natDegree = q) ↔ 2 ^ q ≤ m ∧ m < 2 ^ (q + 1) := by
  constructor
  · rintro ⟨hm, hdeg⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [polyOfMask_zero] at hm
      exact Polynomial.not_monic_zero hm
    have hlog : Nat.log 2 m = q := by rw [← polyOfMask_natDegree hm0, hdeg]
    rw [← hlog]
    exact ⟨Nat.pow_log_le_self 2 hm0, Nat.lt_pow_succ_log_self (by norm_num) m⟩
  · rintro ⟨hlo, hhi⟩
    have hm0 : m ≠ 0 := by
      have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      omega
    have hlog : Nat.log 2 m = q := (Nat.log_eq_iff (Or.inr ⟨by norm_num, hm0⟩)).2 ⟨hlo, hhi⟩
    exact ⟨polyOfMask_monic hm0, by rw [polyOfMask_natDegree hm0, hlog]⟩

/-- Sum of distinct powers of `2` below `2^j` is strictly less than `2^j`. -/
lemma sum_two_pow_filter_lt (s : Finset ℕ) (j : ℕ) :
    ∑ i ∈ s.filter (· < j), 2 ^ i < 2 ^ j := by
  have hsub : s.filter (· < j) ⊆ Finset.range j := fun i hi =>
    Finset.mem_range.2 (Finset.mem_filter.1 hi).2
  have h1 : ∑ i ∈ s.filter (· < j), 2 ^ i ≤ ∑ i ∈ Finset.range j, 2 ^ i :=
    Finset.sum_le_sum_of_subset hsub
  have h2 : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := h2 j
  omega

/-- Bit `j` of `∑ i ∈ s, 2^i` is `true` iff `j ∈ s`. -/
lemma testBit_sum_two_pow (s : Finset ℕ) (j : ℕ) :
    (∑ i ∈ s, 2 ^ i).testBit j = decide (j ∈ s) := by
  set lo := s.filter (· < j)
  set ge := s.filter (fun i => ¬ i < j)
  set hi := ge.filter (· ≠ j)
  have hsplit1 : ∑ i ∈ s, 2 ^ i = ∑ i ∈ lo, 2 ^ i + ∑ i ∈ ge, 2 ^ i := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hhi_div : 2 ^ (j + 1) ∣ ∑ i ∈ hi, 2 ^ i := by
    apply Finset.dvd_sum
    intro i hmem
    have hge : ¬ i < j := (Finset.mem_filter.1 (Finset.mem_filter.1 hmem).1).2
    have hne : i ≠ j := (Finset.mem_filter.1 hmem).2
    exact Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨q, hq⟩ := hhi_div
  have hge_eq : ∑ i ∈ ge, 2 ^ i = (if j ∈ s then 2 ^ j else 0) + 2 ^ (j + 1) * q := by
    have hmem : j ∈ ge ↔ j ∈ s := by simp [ge]
    by_cases hj : j ∈ s
    · have hjg : j ∈ ge := hmem.2 hj
      have h1 : ∑ i ∈ ge, 2 ^ i = 2 ^ j + ∑ i ∈ ge.erase j, 2 ^ i :=
        (Finset.add_sum_erase ge (fun i => 2 ^ i) hjg).symm
      have her : ge.erase j = hi := by
        ext i; simp [hi, Finset.mem_erase, and_comm]
      rw [h1, her, hq, if_pos hj]
    · have hjg : j ∉ ge := fun h => hj (hmem.1 h)
      have her : ge = hi := by
        ext i
        simp only [hi, Finset.mem_filter]
        exact ⟨fun h => ⟨h, fun heq => hjg (heq ▸ h)⟩, fun h => h.1⟩
      rw [her, hq, if_neg hj, zero_add]
  have hlo : ∑ i ∈ lo, 2 ^ i < 2 ^ j := sum_two_pow_filter_lt s j
  have h2j : 0 < 2 ^ j := by positivity
  rw [hsplit1, hge_eq]
  have hdiv : (∑ i ∈ lo, 2 ^ i + ((if j ∈ s then 2 ^ j else 0) + 2 ^ (j + 1) * q)) / 2 ^ j =
      (if j ∈ s then 1 else 0) + 2 * q := by
    have hmul : (if j ∈ s then 2 ^ j else 0) + 2 ^ (j + 1) * q =
        2 ^ j * ((if j ∈ s then 1 else 0) + 2 * q) := by
      split_ifs <;> rw [pow_succ] <;> ring
    rw [hmul, Nat.add_mul_div_left _ _ h2j, Nat.div_eq_of_lt hlo, zero_add]
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  by_cases hj : j ∈ s
  · simp [hj]
  · simp [hj]

/-- Inverse of `polyOfMask`: bitmask of the support of a polynomial over `ZMod 2`. -/
noncomputable def maskOfPoly (p : Polynomial (ZMod 2)) : ℕ :=
  ∑ i ∈ p.support, 2 ^ i

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

lemma polyOfMask_maskOfPoly (p : Polynomial (ZMod 2)) : polyOfMask (maskOfPoly p) = p := by
  ext i
  rw [coeff_polyOfMask, maskOfPoly, testBit_sum_two_pow]
  by_cases h : i ∈ p.support
  · rw [decide_eq_true h, if_pos rfl]
    exact (zmod2_eq_one_of_ne_zero (Polynomial.mem_support_iff.1 h)).symm
  · rw [decide_eq_false h, if_neg Bool.false_ne_true]
    exact (not_not.1 fun hne => h (Polynomial.mem_support_iff.2 hne)).symm

lemma maskOfPoly_polyOfMask (m : ℕ) : maskOfPoly (polyOfMask m) = m :=
  polyOfMask_injective (polyOfMask_maskOfPoly _)

/-! ### Computable binary polynomial operations on bitmasks -/

/-- Computable addition/subtraction in `𝔽₂[X]` via bitwise XOR. -/
def polyXorMask (a b : ℕ) : ℕ := a ^^^ b

lemma polyOfMask_xor (a b : ℕ) :
    polyOfMask (polyXorMask a b) = polyOfMask a + polyOfMask b := by
  ext i
  simp only [Polynomial.coeff_add, coeff_polyOfMask, polyXorMask, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

lemma polyOfMask_shiftLeft (b k : ℕ) :
    polyOfMask (b <<< k) = polyOfMask b * Polynomial.X ^ k := by
  ext i
  rw [coeff_polyOfMask, Polynomial.coeff_mul_X_pow', coeff_polyOfMask, Nat.testBit_shiftLeft]
  by_cases h : k ≤ i
  · simp [h]
  · simp [h]

/-- Auxiliary structural recursion for binary polynomial multiplication. -/
def polyMulMaskAux (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let prev := polyMulMaskAux a b k
    if a.testBit k then prev ^^^ (b <<< k) else prev

/-- Computable multiplication in `𝔽₂[X]` on bitmasks. -/
def polyMulMask (a b : ℕ) : ℕ := polyMulMaskAux a b (bitLen a)

lemma polyOfMask_mulAux (a b : ℕ) :
    ∀ k : ℕ, polyOfMask (polyMulMaskAux a b k) =
      (∑ i ∈ Finset.range k, if a.testBit i then Polynomial.X ^ i else 0) * polyOfMask b
  | 0 => by simp [polyMulMaskAux]
  | k + 1 => by
    simp only [polyMulMaskAux, Finset.sum_range_succ, add_mul]
    split_ifs with h
    · rw [show polyMulMaskAux a b k ^^^ (b <<< k) =
          polyXorMask (polyMulMaskAux a b k) (b <<< k) from rfl,
        polyOfMask_xor, polyOfMask_mulAux a b k, polyOfMask_shiftLeft, mul_comm (polyOfMask b)]
    · rw [polyOfMask_mulAux a b k, zero_mul, add_zero]

lemma polyOfMask_mul (a b : ℕ) :
    polyOfMask (polyMulMask a b) = polyOfMask a * polyOfMask b := by
  unfold polyMulMask
  rw [polyOfMask_mulAux]
  rfl

/-- Auxiliary structural recursion for binary polynomial remainder modulo a monic degree-`d` mask. -/
def polyModMaskAux (m d : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r =>
    let r' := if r.testBit (d + k) then r ^^^ (m <<< k) else r
    polyModMaskAux m d k r'

/-- Computable remainder in `𝔽₂[X]` on bitmasks (`polyModMask a m` represents `a mod m`). -/
def polyModMask (a m : ℕ) : ℕ :=
  if m = 0 then a
  else
    let d := Nat.log 2 m
    if bitLen a ≤ d then a
    else polyModMaskAux m d (bitLen a - d) a

lemma xor_lt_two_pow {x y n : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) : x ^^^ y < 2 ^ n := by
  by_contra h
  have hge : 2 ^ n ≤ x ^^^ y := Nat.le_of_not_lt h
  have hne : x ^^^ y ≠ 0 := by have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
  have hlog : n ≤ Nat.log 2 (x ^^^ y) := Nat.le_log_of_pow_le (by norm_num) hge
  have ht := testBit_log_two hne
  rw [Nat.testBit_xor] at ht
  have hx0 : x.testBit (Nat.log 2 (x ^^^ y)) = false :=
    testBit_eq_false_of_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hlog))
  have hy0 : y.testBit (Nat.log 2 (x ^^^ y)) = false :=
    testBit_eq_false_of_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hlog))
  rw [hx0, hy0] at ht
  cases ht

lemma lt_two_pow_of_testBit_false {x n : ℕ} (hx : x < 2 ^ (n + 1)) (ht : x.testBit n = false) :
    x < 2 ^ n := by
  by_contra h
  have hge : 2 ^ n ≤ x := Nat.le_of_not_lt h
  have hne : x ≠ 0 := by have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
  have hlog : Nat.log 2 x = n := (Nat.log_eq_iff (Or.inr ⟨by norm_num, hne⟩)).2 ⟨hge, hx⟩
  have := testBit_log_two hne
  rw [hlog, ht] at this
  cases this

lemma polyModMaskAux_spec {m d : ℕ} (hm0 : m ≠ 0) (hd : Nat.log 2 m = d) :
    ∀ k r : ℕ, r < 2 ^ (d + k) →
      polyModMaskAux m d k r < 2 ^ d ∧
      ∃ q : Polynomial (ZMod 2), polyOfMask r = polyOfMask m * q + polyOfMask (polyModMaskAux m d k r)
  | 0, r, hr => ⟨hr, 0, by simp [polyModMaskAux]⟩
  | k + 1, r, hr => by
    have hm_lt : m < 2 ^ (d + 1) := by rw [← hd]; exact Nat.lt_pow_succ_log_self (by norm_num) m
    have hm_bit : m.testBit d = true := by rw [← hd]; exact testBit_log_two hm0
    have hshift_lt : m <<< k < 2 ^ (d + (k + 1)) := by
      rw [Nat.shiftLeft_eq]
      calc m * 2 ^ k < 2 ^ (d + 1) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hm_lt (by positivity)
        _ = 2 ^ (d + (k + 1)) := by rw [← pow_add]; congr 1; omega
    set r' := if r.testBit (d + k) then r ^^^ (m <<< k) else r with hr'
    have hr'_lt : r' < 2 ^ (d + k) := by
      by_cases hb : r.testBit (d + k) = true
      · rw [hr', if_pos hb]
        apply lt_two_pow_of_testBit_false
        · rw [show d + k + 1 = d + (k + 1) by omega]
          exact xor_lt_two_pow hr hshift_lt
        · rw [Nat.testBit_xor, hb, Nat.testBit_shiftLeft]
          have : k ≤ d + k := by omega
          have hsub : d + k - k = d := by omega
          simp [this, hsub, hm_bit]
      · rw [hr', if_neg hb]
        have hbf : r.testBit (d + k) = false := Bool.eq_false_iff.2 hb
        exact lt_two_pow_of_testBit_false (by simpa [Nat.add_assoc] using hr) hbf
    obtain ⟨hlt, q, hq⟩ := polyModMaskAux_spec hm0 hd k r' hr'_lt
    refine ⟨hlt, ?_⟩
    show ∃ q' : Polynomial (ZMod 2),
      polyOfMask r = polyOfMask m * q' + polyOfMask (polyModMaskAux m d k r')
    by_cases hb : r.testBit (d + k) = true
    · refine ⟨q + Polynomial.X ^ k, ?_⟩
      have heq : polyOfMask r' = polyOfMask r + polyOfMask m * Polynomial.X ^ k := by
        rw [hr', if_pos hb]
        exact (polyOfMask_xor r (m <<< k)).trans (by rw [polyOfMask_shiftLeft])
      have hchar2 : ∀ x : Polynomial (ZMod 2), x + x = 0 := fun x => by
        ext i
        simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
        generalize x.coeff i = c
        fin_cases c <;> decide
      calc polyOfMask r = polyOfMask r' + polyOfMask m * Polynomial.X ^ k := by
            rw [heq, add_assoc, hchar2, add_zero]
        _ = (polyOfMask m * q + polyOfMask (polyModMaskAux m d k r')) +
            polyOfMask m * Polynomial.X ^ k := by rw [hq]
        _ = polyOfMask m * (q + Polynomial.X ^ k) + polyOfMask (polyModMaskAux m d k r') := by ring
    · refine ⟨q, ?_⟩
      simpa [hr', if_neg hb] using hq

lemma polyModMask_lt (a m : ℕ) (hm : m ≠ 0) : polyModMask a m < 2 ^ Nat.log 2 m := by
  unfold polyModMask
  rw [if_neg hm]
  dsimp only
  split_ifs with h
  · exact lt_of_lt_of_le (lt_two_pow_bitLen a) (Nat.pow_le_pow_right (by norm_num) h)
  · have hlt : a < 2 ^ (Nat.log 2 m + (bitLen a - Nat.log 2 m)) := by
      rw [Nat.add_sub_of_le (by omega)]
      exact lt_two_pow_bitLen a
    exact (polyModMaskAux_spec hm rfl (bitLen a - Nat.log 2 m) a hlt).1

lemma degree_polyOfMask_lt_of_lt {r d : ℕ} (hr : r < 2 ^ d) :
    (polyOfMask r).degree < (d : WithBot ℕ) := by
  by_cases hr0 : r = 0
  · subst hr0; simp [Polynomial.degree_zero]
  · rw [Polynomial.degree_eq_natDegree (by rwa [ne_eq, polyOfMask_eq_zero_iff]),
      polyOfMask_natDegree hr0]
    have hlog : Nat.log 2 r < d := Nat.log_lt_of_lt_pow hr0 hr
    exact_mod_cast hlog

/-- **`polyModMask` matches polynomial remainder in `𝔽₂[X]`** (`%ₘ` and `%`). -/
theorem polyOfMask_modByMonic (a m : ℕ) (hm : m ≠ 0) :
    polyOfMask (polyModMask a m) = polyOfMask a %ₘ polyOfMask m := by
  have hmon : (polyOfMask m).Monic := polyOfMask_monic hm
  have hdeg_m : (polyOfMask m).degree = (Nat.log 2 m : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, polyOfMask_natDegree hm]
  have hspec : polyModMask a m < 2 ^ Nat.log 2 m ∧
      ∃ q : Polynomial (ZMod 2), polyOfMask a = polyOfMask m * q + polyOfMask (polyModMask a m) := by
    unfold polyModMask
    rw [if_neg hm]
    dsimp only
    split_ifs with h
    · exact ⟨lt_of_lt_of_le (lt_two_pow_bitLen a) (Nat.pow_le_pow_right (by norm_num) h),
        0, by simp⟩
    · have hlt : a < 2 ^ (Nat.log 2 m + (bitLen a - Nat.log 2 m)) := by
        rw [Nat.add_sub_of_le (by omega)]
        exact lt_two_pow_bitLen a
      exact polyModMaskAux_spec hm rfl (bitLen a - Nat.log 2 m) a hlt
  obtain ⟨hlt, q, hq⟩ := hspec
  have hdeg_r : (polyOfMask (polyModMask a m)).degree < (polyOfMask m).degree := by
    rw [hdeg_m]
    exact degree_polyOfMask_lt_of_lt hlt
  have hmul0 : (polyOfMask m * q) %ₘ polyOfMask m = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmon).2 (dvd_mul_right _ _)
  rw [hq, Polynomial.add_modByMonic, hmul0, zero_add,
    (Polynomial.modByMonic_eq_self_iff hmon).2 hdeg_r]

theorem polyOfMask_mod (a m : ℕ) (hm : m ≠ 0) :
    polyOfMask (polyModMask a m) = polyOfMask a % polyOfMask m := by
  rw [polyOfMask_modByMonic a m hm, Polynomial.modByMonic_eq_mod _ (polyOfMask_monic hm)]

theorem polyModMask_eq_zero_iff (a m : ℕ) (hm : m ≠ 0) :
    polyModMask a m = 0 ↔ polyOfMask m ∣ polyOfMask a := by
  rw [← polyOfMask_eq_zero_iff, polyOfMask_modByMonic a m hm,
    Polynomial.modByMonic_eq_zero_iff_dvd (polyOfMask_monic hm)]

/-! ### Computable irreducibility test and least irreducible mask -/

/-- Computable trial-division irreducibility test over `𝔽₂[X]`: checks `q ≠ 0`, `2^q ≤ m < 2^(q+1)`,
and that no divisor `2 ≤ d < 2^(q/2 + 1)` divides `m` in `𝔽₂[X]`. -/
def isIrredMask (q m : ℕ) : Bool :=
  decide (q ≠ 0 ∧ 2 ^ q ≤ m ∧ m < 2 ^ (q + 1)) &&
    (List.range (2 ^ (q / 2 + 1) - 2)).all (fun i => decide (polyModMask m (i + 2) ≠ 0))

theorem isIrredMask_eq_true_iff (q m : ℕ) :
    isIrredMask q m = true ↔
      (polyOfMask m).Monic ∧ (polyOfMask m).natDegree = q ∧ Irreducible (polyOfMask m) := by
  unfold isIrredMask
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hq, hlo, hhi⟩, hnodiv⟩
    have ⟨hmon, hdeg⟩ := (polyOfMask_monic_and_natDegree_iff q m).2 ⟨hlo, hhi⟩
    refine ⟨hmon, hdeg, ?_⟩
    have hnotu : ¬ IsUnit (polyOfMask m) := by
      intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    refine ⟨hnotu, fun a b hab => ?_⟩
    by_contra hboth
    push Not at hboth
    obtain ⟨ha, hb⟩ := hboth
    have ha0 : a ≠ 0 := fun h => by subst h; simp [hmon.ne_zero] at hab
    have hb0 : b ≠ 0 := fun h => by subst h; simp [hmon.ne_zero] at hab
    have hadeg : 1 ≤ a.natDegree := by
      by_contra h0
      have hda : a.natDegree = 0 := by omega
      have : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hda
      have hc0 : a.coeff 0 ≠ 0 := fun hc => ha0 (by rw [this, hc, map_zero])
      rw [this, zmod2_eq_one_of_ne_zero hc0, map_one] at ha
      exact ha isUnit_one
    have hbdeg : 1 ≤ b.natDegree := by
      by_contra h0
      have hdb : b.natDegree = 0 := by omega
      have : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdb
      have hc0 : b.coeff 0 ≠ 0 := fun hc => hb0 (by rw [this, hc, map_zero])
      rw [this, zmod2_eq_one_of_ne_zero hc0, map_one] at hb
      exact hb isUnit_one
    have hsum : a.natDegree + b.natDegree = q := by
      rw [← hdeg, hab, Polynomial.natDegree_mul ha0 hb0]
    have hmin : ∃ f : Polynomial (ZMod 2), f ∣ polyOfMask m ∧ 1 ≤ f.natDegree ∧ f.natDegree ≤ q / 2 := by
      by_cases hle : a.natDegree ≤ b.natDegree
      · exact ⟨a, ⟨b, hab⟩, hadeg, by omega⟩
      · exact ⟨b, ⟨a, by rw [mul_comm]; exact hab⟩, hbdeg, by omega⟩
    obtain ⟨f, hdvd, hf1, hfq⟩ := hmin
    have hf0 : f ≠ 0 := fun h => by subst h; simp at hf1
    set d := maskOfPoly f with hd
    have hpf : polyOfMask d = f := polyOfMask_maskOfPoly f
    have hd0 : d ≠ 0 := fun h => hf0 (by rw [← hpf, h, polyOfMask_zero])
    have hdlog : Nat.log 2 d = f.natDegree := by rw [← polyOfMask_natDegree hd0, hpf]
    have hd_lo : 2 ≤ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ f.natDegree := Nat.pow_le_pow_right (by norm_num) hf1
        _ = 2 ^ Nat.log 2 d := by rw [hdlog]
        _ ≤ d := Nat.pow_log_le_self 2 hd0
    have hd_hi : d < 2 ^ (q / 2 + 1) := by
      calc d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
        _ = 2 ^ (f.natDegree + 1) := by rw [hdlog]
        _ ≤ 2 ^ (q / 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbad := hnodiv (d - 2) (by omega)
    rw [show d - 2 + 2 = d by omega] at hbad
    exact hbad ((polyModMask_eq_zero_iff m d hd0).2 (hpf.symm ▸ hdvd))
  · rintro ⟨hmon, hdeg, hirr⟩
    have hq : q ≠ 0 := by
      rintro rfl
      have h1 : polyOfMask m = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
      rw [h1] at hirr
      exact not_irreducible_one hirr
    have ⟨hlo, hhi⟩ := (polyOfMask_monic_and_natDegree_iff q m).1 ⟨hmon, hdeg⟩
    refine ⟨⟨hq, hlo, hhi⟩, fun i hi => ?_⟩
    set d := i + 2
    have hd0 : d ≠ 0 := by omega
    intro hmod
    have hdvd : polyOfMask d ∣ polyOfMask m := (polyModMask_eq_zero_iff m d hd0).1 hmod
    obtain ⟨b, hb⟩ := hdvd
    have hdd1 : 1 ≤ (polyOfMask d).natDegree := by
      rw [polyOfMask_natDegree hd0]
      exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hdd_lt : (polyOfMask d).natDegree < q := by
      rw [polyOfMask_natDegree hd0]
      have hlt : Nat.log 2 d < q / 2 + 1 := Nat.log_lt_of_lt_pow hd0 (by omega)
      omega
    have hb0 : b ≠ 0 := fun h => by subst h; simp [hmon.ne_zero] at hb
    have hb1 : 1 ≤ b.natDegree := by
      have hsum : (polyOfMask d).natDegree + b.natDegree = q := by
        rw [← hdeg, hb, Polynomial.natDegree_mul (by rwa [ne_eq, polyOfMask_eq_zero_iff]) hb0]
      omega
    rcases hirr.isUnit_or_isUnit hb with hu | hu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega

/-- Linear search over `fuel` consecutive masks starting at `m`. -/
def findIrredFrom (q m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if isIrredMask q m then m else findIrredFrom q (m + 1) k

/-- Computable least bitmask `m ∈ [2^q, 2^(q+1))` of a monic irreducible degree-`q` polynomial over `𝔽₂`. -/
def minIrredMask (q : ℕ) : ℕ :=
  findIrredFrom q (2 ^ q) (2 ^ q)

lemma findIrredFrom_spec (q : ℕ) :
    ∀ (fuel m : ℕ), (∃ r < fuel, isIrredMask q (m + r) = true) →
      isIrredMask q (findIrredFrom q m fuel) = true ∧
      m ≤ findIrredFrom q m fuel ∧
      ∀ k, m ≤ k → k < findIrredFrom q m fuel → isIrredMask q k = false
  | 0, _, ⟨_, hr, _⟩ => absurd hr (Nat.not_lt_zero _)
  | fuel + 1, m, ⟨r, hr, hok⟩ => by
    unfold findIrredFrom
    by_cases hm : isIrredMask q m = true
    · rw [if_pos hm]
      exact ⟨hm, le_rfl, fun k h1 h2 => absurd h2 (not_lt.2 h1)⟩
    · rw [if_neg hm]
      have hr0 : r ≠ 0 := by rintro rfl; simp [hm] at hok
      have hex : ∃ r' < fuel, isIrredMask q ((m + 1) + r') = true :=
        ⟨r - 1, by omega, by simpa [show m + 1 + (r - 1) = m + r by omega] using hok⟩
      obtain ⟨h1, h2, h3⟩ := findIrredFrom_spec q fuel (m + 1) hex
      refine ⟨h1, by omega, fun k hk1 hk2 => ?_⟩
      by_cases hkm : k = m
      · subst hkm; exact Bool.eq_false_iff.2 hm
      · exact h3 k (by omega) hk2

lemma exists_irredMask {q : ℕ} (hq : q ≠ 0) :
    ∃ m : ℕ, 2 ^ q ≤ m ∧ m < 2 ^ (q + 1) ∧ isIrredMask q m = true := by
  let f : Polynomial (ZMod 2) := minpoly (ZMod 2) (Walsh.gfPB q).gen
  have hint : IsIntegral (ZMod 2) (Walsh.gfPB q).gen := Algebra.IsIntegral.isIntegral _
  have hmon : f.Monic := minpoly.monic hint
  have hirr : Irreducible f := minpoly.irreducible hint
  have hdeg : f.natDegree = q := by
    dsimp only [f]
    rw [(Walsh.gfPB q).natDegree_minpoly, Walsh.gfPB_dim hq]
  refine ⟨maskOfPoly f, ?_, ?_, ?_⟩
  · exact ((polyOfMask_monic_and_natDegree_iff q (maskOfPoly f)).1
      ⟨by rwa [polyOfMask_maskOfPoly], by rwa [polyOfMask_maskOfPoly]⟩).1
  · exact ((polyOfMask_monic_and_natDegree_iff q (maskOfPoly f)).1
      ⟨by rwa [polyOfMask_maskOfPoly], by rwa [polyOfMask_maskOfPoly]⟩).2
  · rw [isIrredMask_eq_true_iff, polyOfMask_maskOfPoly]
    exact ⟨hmon, hdeg, hirr⟩

theorem isIrredMask_minIrredMask {q : ℕ} (hq : q ≠ 0) :
    isIrredMask q (minIrredMask q) = true := by
  obtain ⟨m, hlo, hhi, hok⟩ := exists_irredMask hq
  have hex : ∃ r < 2 ^ q, isIrredMask q (2 ^ q + r) = true :=
    ⟨m - 2 ^ q, by rw [pow_succ] at hhi; omega, by rwa [Nat.add_sub_of_le hlo]⟩
  exact (findIrredFrom_spec q (2 ^ q) (2 ^ q) hex).1

theorem minIrredMask_minimal {q m : ℕ} (hq : q ≠ 0) (hm : m < minIrredMask q) :
    isIrredMask q m = false := by
  by_cases hlo : 2 ^ q ≤ m
  · obtain ⟨m₀, hlo₀, hhi₀, hok₀⟩ := exists_irredMask hq
    have hex : ∃ r < 2 ^ q, isIrredMask q (2 ^ q + r) = true :=
      ⟨m₀ - 2 ^ q, by rw [pow_succ] at hhi₀; omega, by rwa [Nat.add_sub_of_le hlo₀]⟩
    exact (findIrredFrom_spec q (2 ^ q) (2 ^ q) hex).2.2 m hlo hm
  · unfold isIrredMask
    simp [hlo]

/-! ### Explicit quotient field `KF q hq = AdjoinRoot (polyOfMask (minIrredMask q))` -/

/-- The irreducible degree-`q` polynomial over `𝔽₂` selected by `minIrredMask q`. -/
noncomputable abbrev irredPoly (q : ℕ) : Polynomial (ZMod 2) := polyOfMask (minIrredMask q)

lemma irredPoly_spec {q : ℕ} (hq : q ≠ 0) :
    (irredPoly q).Monic ∧ (irredPoly q).natDegree = q ∧ Irreducible (irredPoly q) :=
  (isIrredMask_eq_true_iff q (minIrredMask q)).1 (isIrredMask_minIrredMask hq)

lemma irredPoly_monic {q : ℕ} (hq : q ≠ 0) : (irredPoly q).Monic := (irredPoly_spec hq).1
lemma irredPoly_natDegree {q : ℕ} (hq : q ≠ 0) : (irredPoly q).natDegree = q := (irredPoly_spec hq).2.1
lemma irredPoly_irreducible {q : ℕ} (hq : q ≠ 0) : Irreducible (irredPoly q) := (irredPoly_spec hq).2.2

lemma minIrredMask_ne_zero {q : ℕ} (hq : q ≠ 0) : minIrredMask q ≠ 0 := by
  intro h0
  have := (irredPoly_monic hq).ne_zero
  rw [irredPoly, h0, polyOfMask_zero] at this
  exact this rfl

lemma log_two_minIrredMask {q : ℕ} (hq : q ≠ 0) : Nat.log 2 (minIrredMask q) = q := by
  rw [← polyOfMask_natDegree (minIrredMask_ne_zero hq), irredPoly_natDegree hq]

/-- The explicit finite field `𝔽₂[X] / (polyOfMask (minIrredMask q))`. -/
abbrev KF (q : ℕ) (_hq : q ≠ 0) : Type := AdjoinRoot (irredPoly q)

instance instFactIrredPolyNeZero (q : ℕ) [NeZero q] : Fact (Irreducible (irredPoly q)) :=
  ⟨irredPoly_irreducible (NeZero.ne q)⟩

noncomputable def kfField {q : ℕ} (hq : q ≠ 0) : Field (KF q hq) :=
  letI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
  AdjoinRoot.instField

noncomputable def kfCharP {q : ℕ} (hq : q ≠ 0) : CharP (KF q hq) 2 :=
  haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot (irredPoly q))).injective 2

/-- Power basis `1, X, …, X^{q-1}` of `KF q hq`. -/
noncomputable def kfPB (q : ℕ) (hq : q ≠ 0) : PowerBasis (ZMod 2) (KF q hq) :=
  AdjoinRoot.powerBasis' (irredPoly_monic hq)

lemma kfPB_dim {q : ℕ} (hq : q ≠ 0) : (kfPB q hq).dim = q := by
  simp [kfPB, irredPoly_natDegree hq]

/-- Polynomial basis `1, α, …, α^{q-1}` of `KF q hq` indexed by `Fin q`. -/
noncomputable def kfBasis (q : ℕ) (hq : q ≠ 0) : Module.Basis (Fin q) (ZMod 2) (KF q hq) :=
  (kfPB q hq).basis.reindex (finCongr (kfPB_dim hq))

lemma kfBasis_apply {q : ℕ} (hq : q ≠ 0) (i : Fin q) :
    kfBasis q hq i = (AdjoinRoot.root (irredPoly q)) ^ (i : ℕ) := by
  simp [kfBasis, kfPB, Module.Basis.reindex_apply, PowerBasis.coe_basis]

/-- Coordinate equivalence `Bits (Fin q) ≃ KF q hq` in the polynomial basis. -/
noncomputable def kfPhi (q : ℕ) (hq : q ≠ 0) : Bits (Fin q) ≃ KF q hq :=
  (Equiv.piCongrRight fun _ => Walsh.boolZ).trans (kfBasis q hq).equivFun.toEquiv.symm

noncomputable def kfFintype {q : ℕ} (hq : q ≠ 0) : Fintype (KF q hq) :=
  Fintype.ofEquiv (Bits (Fin q)) (kfPhi q hq)

noncomputable def kfDecidableEq {q : ℕ} (hq : q ≠ 0) : DecidableEq (KF q hq) :=
  Classical.decEq _

/-- Constant-term `𝔽₂`-linear map `KF q hq →+ ZMod 2` (coordinate of `1 = α^0`). -/
noncomputable def kfBit (q : ℕ) (hq : q ≠ 0) : KF q hq →+ ZMod 2 :=
  ((LinearMap.proj (⟨0, Nat.pos_of_ne_zero hq⟩ : Fin q)).comp
    (kfBasis q hq).equivFun.toLinearMap).toAddMonoidHom

lemma kfBit_basis_zero {q : ℕ} (hq : q ≠ 0) :
    kfBit q hq (kfBasis q hq ⟨0, Nat.pos_of_ne_zero hq⟩) = 1 := by
  simp [kfBit, Module.Basis.equivFun_self]

lemma kfBit_one {q : ℕ} (hq : q ≠ 0) : kfBit q hq 1 = 1 := by
  have h1 : (1 : KF q hq) = kfBasis q hq ⟨0, Nat.pos_of_ne_zero hq⟩ := by
    rw [kfBasis_apply, Fin.val_mk, pow_zero]
  rw [h1]
  exact kfBit_basis_zero hq

lemma kfPhi_eq {q : ℕ} (hq : q ≠ 0) (b : Bits (Fin q)) :
    kfPhi q hq b = ∑ i : Fin q, bv (b i) • (AdjoinRoot.root (irredPoly q)) ^ (i : ℕ) := by
  show (kfBasis q hq).equivFun.symm (fun i => Walsh.boolZ (b i)) = _
  rw [Module.Basis.equivFun_symm_apply]
  simp only [kfBasis_apply]
  rfl

lemma kfBit_kfPhi {q : ℕ} (hq : q ≠ 0) (b : Bits (Fin q)) :
    kfBit q hq (kfPhi q hq b) = bv (b ⟨0, Nat.pos_of_ne_zero hq⟩) := by
  have h := congrFun ((kfBasis q hq).equivFun.apply_symm_apply
    ((Equiv.piCongrRight fun _ => Walsh.boolZ) b)) ⟨0, Nat.pos_of_ne_zero hq⟩
  simpa [kfBit, kfPhi, Walsh.boolZ] using h

/-! ### Bitmask encoding of `Bits (Fin q)` and exact arithmetic correspondence -/

/-- Pack `q` bits into an integer `< 2^q`. -/
def maskOfBits {q : ℕ} (b : Bits (Fin q)) : ℕ :=
  ∑ i : Fin q, if b i then 2 ^ (i : ℕ) else 0

/-- Unpack the lowest `q` bits of an integer. -/
def bitsOfMask (q m : ℕ) : Bits (Fin q) := fun i => m.testBit (i : ℕ)

lemma maskOfBits_eq_sum_filter {q : ℕ} (b : Bits (Fin q)) :
    maskOfBits b = ∑ i ∈ (Finset.range q).filter (fun n => if h : n < q then b ⟨n, h⟩ else false),
      2 ^ i := by
  unfold maskOfBits
  rw [Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (i : ℕ) (hi : i ∈ Finset.range q) => (⟨i, Finset.mem_range.1 hi⟩ : Fin q))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun j _ => ⟨j.1, Finset.mem_range.2 j.2, rfl⟩)
    (fun i hi => by simp [Finset.mem_range.1 hi])

lemma testBit_maskOfBits {q : ℕ} (b : Bits (Fin q)) (j : ℕ) :
    (maskOfBits b).testBit j = if h : j < q then b ⟨j, h⟩ else false := by
  rw [maskOfBits_eq_sum_filter, testBit_sum_two_pow]
  by_cases h : j < q
  · simp [h]
  · simp [h]

lemma maskOfBits_lt {q : ℕ} (b : Bits (Fin q)) : maskOfBits b < 2 ^ q := by
  rw [maskOfBits_eq_sum_filter]
  have hsub : (Finset.range q).filter (fun n => if h : n < q then b ⟨n, h⟩ else false) =
      ((Finset.range q).filter (fun n => if h : n < q then b ⟨n, h⟩ else false)).filter (· < q) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; tauto
  rw [hsub]
  exact sum_two_pow_filter_lt _ q

lemma bitsOfMask_maskOfBits {q : ℕ} (b : Bits (Fin q)) : bitsOfMask q (maskOfBits b) = b := by
  funext i
  simp [bitsOfMask, testBit_maskOfBits, i.2]

lemma maskOfBits_bitsOfMask {q m : ℕ} (hm : m < 2 ^ q) : maskOfBits (bitsOfMask q m) = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_maskOfBits]
  by_cases hj : j < q
  · simp [hj, bitsOfMask]
  · rw [dif_neg hj]
    exact (testBit_eq_false_of_lt_two_pow
      (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)))).symm

lemma polyOfMask_maskOfBits {q : ℕ} (b : Bits (Fin q)) :
    polyOfMask (maskOfBits b) = ∑ i : Fin q, Polynomial.C (bv (b i)) * Polynomial.X ^ (i : ℕ) := by
  ext j
  rw [coeff_polyOfMask, testBit_maskOfBits, Polynomial.finset_sum_coeff]
  by_cases hj : j < q
  · rw [dif_pos hj, Finset.sum_eq_single (⟨j, hj⟩ : Fin q)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      cases b ⟨j, hj⟩ <;> rfl
    · intro i _ hij
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (fun h => hij (Fin.ext h.symm)),
        mul_zero]
    · simp
  · rw [dif_neg hj, if_neg Bool.false_ne_true]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

/-- `kfPhi` is literally `AdjoinRoot.mk (irredPoly q) ∘ polyOfMask ∘ maskOfBits`. -/
theorem kfPhi_eq_mk {q : ℕ} (hq : q ≠ 0) (b : Bits (Fin q)) :
    kfPhi q hq b = AdjoinRoot.mk (irredPoly q) (polyOfMask (maskOfBits b)) := by
  rw [kfPhi_eq, polyOfMask_maskOfBits, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, Algebra.smul_def]
  rfl

theorem kfPhi_bitsOfMask_eq_mk {q : ℕ} (hq : q ≠ 0) {m : ℕ} (hm : m < 2 ^ q) :
    kfPhi q hq (bitsOfMask q m) = AdjoinRoot.mk (irredPoly q) (polyOfMask m) := by
  rw [kfPhi_eq_mk, maskOfBits_bitsOfMask hm]

/-- Canonical `q`-bit addition mod `minIrredMask q` matches addition in `KF q hq`. -/
theorem kfPhi_xor_bits {q : ℕ} (hq : q ≠ 0) (a b : Bits (Fin q)) :
    kfPhi q hq (bitsOfMask q (polyXorMask (maskOfBits a) (maskOfBits b))) =
      kfPhi q hq a + kfPhi q hq b := by
  have hlt : polyXorMask (maskOfBits a) (maskOfBits b) < 2 ^ q :=
    xor_lt_two_pow (maskOfBits_lt a) (maskOfBits_lt b)
  rw [kfPhi_bitsOfMask_eq_mk hq hlt, polyOfMask_xor, map_add, kfPhi_eq_mk, kfPhi_eq_mk]

/-- Computable multiplication in `𝔽_{2^q}` on bitmasks mod `minIrredMask q`. -/
def kfMulMask (q a b : ℕ) : ℕ :=
  polyModMask (polyMulMask a b) (minIrredMask q)

lemma kfMulMask_lt {q : ℕ} (hq : q ≠ 0) (a b : ℕ) : kfMulMask q a b < 2 ^ q := by
  unfold kfMulMask
  simpa [log_two_minIrredMask hq] using polyModMask_lt (polyMulMask a b) (minIrredMask q) (minIrredMask_ne_zero hq)

/-- Canonical `q`-bit multiplication mod `minIrredMask q` matches multiplication in `KF q hq`. -/
theorem kfPhi_mul_bits {q : ℕ} (hq : q ≠ 0) (a b : Bits (Fin q)) :
    kfPhi q hq (bitsOfMask q (kfMulMask q (maskOfBits a) (maskOfBits b))) =
      kfPhi q hq a * kfPhi q hq b := by
  rw [kfPhi_bitsOfMask_eq_mk hq (kfMulMask_lt hq _ _), kfMulMask,
    polyOfMask_modByMonic _ _ (minIrredMask_ne_zero hq), polyOfMask_mul, kfPhi_eq_mk, kfPhi_eq_mk,
    ← map_mul]
  rw [AdjoinRoot.mk_eq_mk]
  have hdiv := Polynomial.modByMonic_add_div (polyOfMask (maskOfBits a) * polyOfMask (maskOfBits b))
    (irredPoly q)
  refine ⟨-(polyOfMask (maskOfBits a) * polyOfMask (maskOfBits b) /ₘ irredPoly q), ?_⟩
  linear_combination hdiv

/-- Computable reduction column `kfRedCol q b k`: bit `b` of `X^k mod minIrredMask q`. -/
def kfRedCol (q : ℕ) (b : Fin q) (k : Fin (q + q)) : Bool :=
  (polyModMask (1 <<< (k : ℕ)) (minIrredMask q)).testBit (b : ℕ)

theorem sum_kfRedCol {q : ℕ} (hq : q ≠ 0) (k : Fin (q + q)) :
    ∑ b : Fin q, bv (kfRedCol q b k) • (AdjoinRoot.root (irredPoly q)) ^ (b : ℕ) =
      (AdjoinRoot.root (irredPoly q)) ^ (k : ℕ) := by
  set r := polyModMask (1 <<< (k : ℕ)) (minIrredMask q)
  have hr : r < 2 ^ q := by
    simpa [log_two_minIrredMask hq] using polyModMask_lt (1 <<< (k : ℕ)) (minIrredMask q) (minIrredMask_ne_zero hq)
  have h1 : (∑ b : Fin q, bv (kfRedCol q b k) • (AdjoinRoot.root (irredPoly q)) ^ (b : ℕ)) =
      kfPhi q hq (bitsOfMask q r) := by
    rw [kfPhi_eq]; rfl
  rw [h1, kfPhi_bitsOfMask_eq_mk hq hr, polyOfMask_modByMonic _ _ (minIrredMask_ne_zero hq),
    polyOfMask_shiftLeft, polyOfMask_one, one_mul]
  have hpow : (AdjoinRoot.root (irredPoly q)) ^ (k : ℕ) =
      AdjoinRoot.mk (irredPoly q) (Polynomial.X ^ (k : ℕ)) := by
    rw [map_pow, AdjoinRoot.mk_X]
  rw [hpow, AdjoinRoot.mk_eq_mk]
  have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ (k : ℕ)) (irredPoly q)
  exact ⟨-(Polynomial.X ^ (k : ℕ) /ₘ irredPoly q), by linear_combination hdiv⟩

/-! ### `polyWalshWord`, `polyWalshUB`, `polyWalshFam` and moment transport -/

/-- The basis word (A4) using the computable field `KF q hq = AdjoinRoot (irredPoly q)`. -/
noncomputable def polyWalshWord (q : ℕ) (hq : q ≠ 0) (t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) : Op (Fin q) :=
  haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
  letI : Fintype (KF q hq) := kfFintype hq
  letI : DecidableEq (KF q hq) := kfDecidableEq hq
  Walsh.seedWord (kfPhi q hq) (kfBit q hq) (8 * t) (2 * t) ω

lemma polyWalshWord_mem_unitary {q : ℕ} (hq : q ≠ 0) (t : ℕ) (ω) :
    polyWalshWord q hq t ω ∈ Matrix.unitaryGroup (Bits (Fin q)) ℂ := by
  haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
  letI : Fintype (KF q hq) := kfFintype hq
  letI : DecidableEq (KF q hq) := kfDecidableEq hq
  exact Walsh.word_mem_unitary _ _ _ _

lemma polyWalshWord_real {q : ℕ} (hq : q ≠ 0) (t : ℕ) (ω) (x y : Bits (Fin q)) :
    (polyWalshWord q hq t ω x y).im = 0 := by
  haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
  letI : Fintype (KF q hq) := kfFintype hq
  letI : DecidableEq (KF q hq) := kfDecidableEq hq
  exact Walsh.word_real _ _ _ _ x y

lemma polyWalshWord_dyadic {q : ℕ} (hq : q ≠ 0) (t : ℕ) (ω) (x y : Bits (Fin q)) :
    ∃ c : ℤ, polyWalshWord q hq t ω x y = (c : ℂ) / 2 ^ (4 * t * q) := by
  haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
  letI : Fintype (KF q hq) := kfFintype hq
  letI : DecidableEq (KF q hq) := kfDecidableEq hq
  exact Walsh.word_dyadic (kfPhi q hq) (kfBit q hq) (m := 2 * t) (8 * t) (4 * t) (by ring)
    (Walsh.seedEquiv (kfPhi q hq) (8 * t) (2 * t) ω) x y

/-- **Identical `2t`-th tensor moment** to `Walsh.walshWord`. -/
theorem EM_tensPow_polyWalshWord {q : ℕ} (hq : q ≠ 0) {t : ℕ} (ht : 0 < t) :
    (bitsLaw (Walsh.seedLen (8 * t) (2 * t) q)).EM
        (fun ω => tensPow (2 * t) (polyWalshWord q hq t ω)) =
      (Walsh.evenProj q (2 * t) * tensPow (2 * t) (Walsh.walshH q) *
        Walsh.evenProj q (2 * t)) ^ (8 * t) := by
  haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
  letI : Fintype (KF q hq) := kfFintype hq
  letI : DecidableEq (KF q hq) := kfDecidableEq hq
  letI : CharP (KF q hq) 2 := kfCharP hq
  exact Walsh.EM_tensPow_seedWord_pos (kfPhi q hq) (kfBit q hq) (kfBit_one hq) (by omega) (2 * t)

theorem EM_tensPow_polyWalshWord_eq_walshWord {q : ℕ} (hq : q ≠ 0) {t : ℕ} (ht : 0 < t) :
    (bitsLaw (Walsh.seedLen (8 * t) (2 * t) q)).EM
        (fun ω => tensPow (2 * t) (polyWalshWord q hq t ω)) =
      Walsh.basisMoment hq t := by
  rw [EM_tensPow_polyWalshWord hq ht, Walsh.basisMoment, Walsh.EM_tensPow_walshWord hq ht]

/-- **Exact equality of centred `2n`-th vector-statistic moments** between `polyWalshWord` and
`Walsh.walshWord`. -/
theorem polyWalsh_vstat_moment_eq {q : ℕ} (hq : q ≠ 0) {n : ℕ} (hn0 : 0 < n)
    (S : Finset (Bits (Fin q))) {x : Bits (Fin q) → ℂ} (hx : ∑ j, ‖x j‖ ^ 2 = 1) :
    (bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)).E
        (fun ω => (Sec3.vstat S x (polyWalshWord q hq (2 * n) ω) -
          S.card / Fintype.card (Bits (Fin q))) ^ (2 * n)) =
      (bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)).E
        (fun ω => (Sec3.vstat S x (Walsh.walshWord q hq (2 * n) ω) -
          S.card / Fintype.card (Bits (Fin q))) ^ (2 * n)) := by
  set t := 2 * n
  set m : ℝ := S.card / Fintype.card (Bits (Fin q))
  set w := Walsh.testW t (Walsh.wS S)
  set v := Walsh.testV t (Walsh.xX x)
  have hcast : ∀ (W : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q)) → Op (Fin q)),
      (∀ ω, W ω ∈ Matrix.unitaryGroup (Bits (Fin q)) ℂ) →
      (∀ ω a b, (W ω a b).im = 0) →
      (((bitsLaw (Walsh.seedLen (8 * t) (2 * t) q)).E
        (fun ω => (Sec3.vstat S x (W ω) - m) ^ t) : ℝ) : ℂ) =
        w ⬝ᵥ ((bitsLaw (Walsh.seedLen (8 * t) (2 * t) q)).EM (fun ω => tensPow (2 * t) (W ω)) *ᵥ v) := by
    intro W hWu hWre
    rw [← Walsh.EC_dot_mulVec]
    have e : (fun ω => w ⬝ᵥ (tensPow (2 * t) (W ω) *ᵥ v)) =
        fun ω => (((Sec3.vstat S x (W ω) - m) ^ t : ℝ) : ℂ) := funext fun ω => by
      rw [Complex.ofReal_pow]
      exact (Walsh.vstat_pow_eq S hx (hWu ω) (hWre ω)).symm
    rw [e]
    simp only [FinLaw.E, FinLaw.EC]
    push_cast
    rfl
  apply Complex.ofReal_injective
  rw [hcast _ (polyWalshWord_mem_unitary hq t) (polyWalshWord_real hq t),
    hcast _ (Walsh.walshWord_mem_unitary hq t) (Walsh.walshWord_real hq t),
    EM_tensPow_polyWalshWord_eq_walshWord hq (by omega), Walsh.basisMoment]

/-- **Exact equality of `trStat` averages** between `polyWalshWord` and `Walsh.walshWord`. -/
theorem polyWalsh_trStat_eq {q : ℕ} (hq : q ≠ 0) {n : ℕ} (hn0 : 0 < n)
    (S : Finset (Bits (Fin q))) {T : Matrix (Bits (Fin q)) (Bits (Fin q)) ℂ} (hTh : Tᴴ = T) :
    (bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)).E
        (fun ω => Walsh.trStat S T n (polyWalshWord q hq (2 * n) ω)) =
      (bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)).E
        (fun ω => Walsh.trStat S T n (Walsh.walshWord q hq (2 * n) ω)) := by
  set t := 2 * n
  set w := Walsh.testWc t S
  set v := Walsh.testV t (fun α β => T α β)
  have hcast : ∀ (W : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q)) → Op (Fin q)),
      (∀ ω a b, (W ω a b).im = 0) →
      (((bitsLaw (Walsh.seedLen (8 * t) (2 * t) q)).E
        (fun ω => Walsh.trStat S T n (W ω)) : ℝ) : ℂ) =
        w ⬝ᵥ ((bitsLaw (Walsh.seedLen (8 * t) (2 * t) q)).EM (fun ω => tensPow (2 * t) (W ω)) *ᵥ v) := by
    intro W hWre
    rw [← Walsh.EC_dot_mulVec]
    have e : (fun ω => w ⬝ᵥ (tensPow (2 * t) (W ω) *ᵥ v)) =
        fun ω => ((Walsh.trStat S T n (W ω) : ℝ) : ℂ) := funext fun ω =>
      (Walsh.trStat_eq_bilin S hTh (hWre ω) hn0).symm
    rw [e]
    simp only [FinLaw.E, FinLaw.EC]
    push_cast
    rfl
  apply Complex.ofReal_injective
  rw [hcast _ (polyWalshWord_real hq t), hcast _ (Walsh.walshWord_real hq t),
    EM_tensPow_polyWalshWord_eq_walshWord hq (by omega), Walsh.basisMoment]

/-- Vector-test failure bound for `polyWalshWord` (identical to `Walsh.vec_fail`). -/
theorem polyWalsh_vec_fail {X : Type} [Fintype X] [DecidableEq X] {q : ℕ} (hq : q ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (hz : (4 * ((2 * n : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q)
    (ρ : Bits (Fin q) ≃ X) (S : Finset X) (hS : (n : ℝ) ^ 5 ≤ S.card)
    {x : X → ℂ} (hx : ∑ j, ‖x j‖ ^ 2 = 1) :
    (bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)).P
        {ω | (1 + 1 / (n : ℝ)) * (S.card / Fintype.card X) <
          Sec3.vstat S x (Matrix.reindex ρ ρ (polyWalshWord q hq (2 * n) ω))} ≤
      2 * (12 / (n : ℝ) ^ 2) ^ n := by
  have hn0 : 0 < n := by omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set S' := S.map ρ.symm.toEmbedding with hS'
  have hcS : (S'.card : ℝ) = S.card := by rw [hS', Finset.card_map]
  have hx' : ∑ j, ‖(x ∘ ρ) j‖ ^ 2 = 1 := by
    rw [← hx]; exact Equiv.sum_comp ρ (fun j => ‖x j‖ ^ 2)
  have hZ : (Fintype.card X : ℝ) = (2 : ℝ) ^ q := Walsh.card_X_eq ρ
  have hZ' : (Fintype.card (Bits (Fin q)) : ℝ) = (2 : ℝ) ^ q := by simp
  set Z : ℝ := (2 : ℝ) ^ q with hZdef
  have hZ1 : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hZ0 : 0 < Z := by positivity
  set b : ℝ := (S.card : ℝ) with hb
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hS
  have h4n : 4 * n ≤ S'.card := by
    have : (4 * n : ℝ) ≤ S'.card := by
      rw [hcS]
      refine le_trans ?_ hS
      have h16 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hnr 4
      nlinarith [show (0 : ℝ) ≤ n by positivity]
    exact_mod_cast this
  set c : ℝ := 1 / (n : ℝ) * (b / Z) with hc
  have hc0 : 0 < c := by positivity
  set f : Bits (Fin (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)) → ℝ := fun ω =>
    (Sec3.vstat S' (x ∘ ρ) (polyWalshWord q hq (2 * n) ω) - b / Z) ^ (2 * n) with hf
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => by
    simp only [hf, pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have hsub : {ω | (1 + 1 / (n : ℝ)) * (S.card / Fintype.card X) <
      Sec3.vstat S x (Matrix.reindex ρ ρ (polyWalshWord q hq (2 * n) ω))} ⊆
      {ω | c ^ (2 * n) ≤ f ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [Walsh.vstat_reindex, hZ] at hω
    simp only [hf]
    apply pow_le_pow_left₀ hc0.le
    rw [hc]
    have : (1 + 1 / (n : ℝ)) * (b / Z) = b / Z + 1 / n * (b / Z) := by ring
    linarith
  refine (FinLaw.P_mono _ hsub).trans ((FinLaw.markov _ f hf0 (by positivity)).trans ?_)
  have hE : (bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)).E f ≤
      (12 * n * b / Z ^ 2) ^ n + Real.sqrt (Z ^ (2 * n)) * (Z ^ (2 * n))⁻¹ ^ 3 := by
    have h0 := polyWalsh_vstat_moment_eq hq hn0 S' hx'
    have h1 := Walsh.walsh_vstat_moment hq hn0 hz S' h4n hx'
    rw [hcS, hZ'] at h0 h1
    rw [hf, h0]
    exact h1
  have hcn : c ^ (2 * n) * (12 / (n : ℝ) ^ 2) ^ n = (12 * b ^ 2 / ((n : ℝ) ^ 4 * Z ^ 2)) ^ n := by
    rw [pow_mul, ← mul_pow, hc]; congr 1; field_simp
  have hA1 : (12 * n * b / Z ^ 2) ^ n ≤ c ^ (2 * n) * (12 / (n : ℝ) ^ 2) ^ n := by
    rw [hcn]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (n : ℝ) ^ 5 * b ≤ b * b := mul_le_mul_of_nonneg_right hS hb0.le
    nlinarith [show (0 : ℝ) < Z ^ 2 by positivity, show (0 : ℝ) ≤ n by positivity]
  have hA2 : Real.sqrt (Z ^ (2 * n)) * (Z ^ (2 * n))⁻¹ ^ 3 ≤
      c ^ (2 * n) * (12 / (n : ℝ) ^ 2) ^ n := by
    have e : Real.sqrt (Z ^ (2 * n)) * (Z ^ (2 * n))⁻¹ ^ 3 = ((Z ^ 5)⁻¹) ^ n := by
      rw [pow_mul, show (Z ^ 2) ^ n = (Z ^ n) ^ 2 by ring, Real.sqrt_sq (by positivity),
        inv_pow, inv_pow, show (Z ^ 5) ^ n = (Z ^ n) ^ 5 by ring]
      have hw : 0 < Z ^ n := by positivity
      generalize Z ^ n = w at hw ⊢
      field_simp
    rw [e, hcn]
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (n : ℝ) ^ 4 ≤ b ^ 2 := by
      have : (n : ℝ) ^ 2 ≤ b := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hS
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity]
    have h2 : Z ^ 2 ≤ Z ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
    calc 1 * ((n : ℝ) ^ 4 * Z ^ 2) ≤ b ^ 2 * Z ^ 2 := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ b ^ 2 * Z ^ 5 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 12 * b ^ 2 * Z ^ 5 := by nlinarith [show (0 : ℝ) ≤ b ^ 2 * Z ^ 5 by positivity]
  have hcpos : 0 < c ^ (2 * n) := by positivity
  rw [div_le_iff₀ hcpos]
  calc _ ≤ _ := hE
    _ ≤ c ^ (2 * n) * (12 / (n : ℝ) ^ 2) ^ n + c ^ (2 * n) * (12 / (n : ℝ) ^ 2) ^ n :=
        add_le_add hA1 hA2
    _ = 2 * (12 / (n : ℝ) ^ 2) ^ n * c ^ (2 * n) := by ring

/-- Subspace-test failure bound for `polyWalshWord` (identical to `Walsh.sub_fail`). -/
theorem polyWalsh_sub_fail {X : Type} [Fintype X] [DecidableEq X] {q : ℕ} (hq : q ≠ 0)
    {n : ℕ} (hn0 : 0 < n) (hz : (4 * ((2 * n : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q)
    (ρ : Bits (Fin q) ≃ X) (S : Finset X) (hS : 0 < S.card) (hnS : 2 * n ≤ 20 * S.card)
    {U : Matrix X X ℂ} (hU : U ∈ Matrix.unitaryGroup X ℂ) (E : Finset X) (hE : E.card ≤ S.card) :
    (bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)).P
        {ω | 16 * Real.sqrt (S.card / Fintype.card X) <
          ‖Sec3.dproj S * Matrix.reindex ρ ρ (polyWalshWord q hq (2 * n) ω) *
            (U * Sec3.dproj E * Uᴴ)‖} ≤
      2 * S.card * (Walsh.cSub / 256) ^ (2 * n) + (1 / 256) ^ (2 * n) := by
  obtain ⟨μ, hμ⟩ := Walsh.ohaar_exists (Bits (Fin q))
  set S' := S.map ρ.symm.toEmbedding with hS'
  set E' := E.map ρ.symm.toEmbedding with hE'
  obtain ⟨U', hU'⟩ : ∃ U', U' = Matrix.reindex ρ.symm ρ.symm U := ⟨_, rfl⟩
  have hU'm : U' ∈ Matrix.unitaryGroup (Bits (Fin q)) ℂ :=
    hU' ▸ Tr.reindex_mem_unitaryGroup ρ.symm hU
  have hcS : S'.card = S.card := Finset.card_map _
  have hcE : E'.card = E.card := Finset.card_map _
  obtain ⟨T, hTdef⟩ : ∃ T, T = U' * Sec3.dproj E' * U'ᴴ := ⟨_, rfl⟩
  have hT : T * T = T := hTdef ▸ Walsh.projT_mul_self hU'm E'
  have hTh : Tᴴ = T := hTdef ▸ Walsh.projT_conjTranspose U' E'
  have hZ : (Fintype.card X : ℝ) = (2 : ℝ) ^ q := Walsh.card_X_eq ρ
  have hZ' : (Fintype.card (Bits (Fin q)) : ℝ) = (2 : ℝ) ^ q := by simp
  set Z : ℝ := (2 : ℝ) ^ q with hZdef
  have hZ1 : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hZ0 : 0 < Z := by positivity
  set b : ℝ := (S.card : ℝ) with hb
  have hb0 : 0 < b := by rw [hb]; exact_mod_cast hS
  set μ0 : ℝ := b / Z with hμ0
  have hμ00 : 0 < μ0 := by positivity
  set τ : ℝ := (256 * μ0) ^ (2 * n) with hτ
  have hτ0 : 0 < τ := by positivity
  set f : Bits (Fin (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)) → ℝ := fun ω =>
    Walsh.trStat S' T n (polyWalshWord q hq (2 * n) ω) with hf
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => sq_nonneg _
  have hsub : {ω | 16 * Real.sqrt (S.card / Fintype.card X) <
      ‖Sec3.dproj S * Matrix.reindex ρ ρ (polyWalshWord q hq (2 * n) ω) *
        (U * Sec3.dproj E * Uᴴ)‖} ⊆ {ω | τ ≤ f ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [Walsh.norm_sub_reindex, hZ, ← hU', ← hTdef] at hω
    have h1 := Walsh.norm_pow_le_trStat S' hT hTh (polyWalshWord q hq (2 * n) ω) hn0
    have h2 : (16 * Real.sqrt μ0) ^ (4 * n) ≤
        ‖Sec3.dproj S' * polyWalshWord q hq (2 * n) ω * T‖ ^ (4 * n) :=
      pow_le_pow_left₀ (by positivity) hω.le _
    have h3 : (16 * Real.sqrt μ0) ^ (4 * n) = τ := by
      rw [hτ, show 4 * n = 2 * (2 * n) by ring, pow_mul, mul_pow, Real.sq_sqrt hμ00.le]
      norm_num
    simp only [hf]
    linarith
  refine (FinLaw.P_mono _ hsub).trans ((FinLaw.markov _ f hf0 hτ0).trans ?_)
  have htr : (bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)).E f ≤
      ∫ O, Walsh.trStat S' T n (Walsh.cplx O) ∂μ +
        Real.sqrt ((S'.card : ℝ) ^ (2 * n)) * (((2 : ℝ) ^ q) ^ (2 * n))⁻¹ ^ 3 *
          Real.sqrt ((fnorm T ^ 2) ^ (2 * n)) := by
    rw [hf, polyWalsh_trStat_eq hq hn0 S' hTh]
    exact Walsh.walsh_trStat_transfer hq hn0 hz S' hTh μ hμ
  have hhaar := Walsh.haar_trStat_le μ hμ S' (by rw [hcS]; exact hS) hU'm E'
    (by rw [hcS, hcE]; exact hE) hn0 (by rw [hcS]; exact hnS)
  rw [← hTdef, hcS, hZ'] at hhaar
  have hfn : fnorm T ^ 2 = E.card := by rw [hTdef, Walsh.fnorm_sq_projT hU'm E', hcE]
  have herr : Real.sqrt ((S'.card : ℝ) ^ (2 * n)) * (Z ^ (2 * n))⁻¹ ^ 3 *
      Real.sqrt ((fnorm T ^ 2) ^ (2 * n)) ≤ μ0 ^ (2 * n) := by
    have hsq : ∀ x : ℝ, 0 ≤ x → Real.sqrt (x ^ (2 * n)) = x ^ n := fun x hx => by
      rw [show 2 * n = n * 2 by ring, pow_mul, Real.sqrt_sq (pow_nonneg hx n)]
    rw [hcS, hfn, hsq _ (by positivity), hsq _ (by positivity)]
    have hE' : ((E.card : ℝ)) ^ n ≤ b ^ n := pow_le_pow_left₀ (by positivity)
      (by rw [hb]; exact_mod_cast hE) n
    have hZn : 1 ≤ Z ^ (2 * n) := one_le_pow₀ hZ1
    have hinv : (Z ^ (2 * n))⁻¹ ^ 3 ≤ (Z ^ (2 * n))⁻¹ := by
      have h0 : 0 ≤ (Z ^ (2 * n))⁻¹ := by positivity
      have h1 : (Z ^ (2 * n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZn
      calc (Z ^ (2 * n))⁻¹ ^ 3 = (Z ^ (2 * n))⁻¹ * ((Z ^ (2 * n))⁻¹ ^ 2) := by ring
        _ ≤ (Z ^ (2 * n))⁻¹ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) h0
        _ = _ := mul_one _
    calc b ^ n * (Z ^ (2 * n))⁻¹ ^ 3 * (E.card : ℝ) ^ n ≤ b ^ n * (Z ^ (2 * n))⁻¹ * b ^ n := by
          gcongr
      _ = μ0 ^ (2 * n) := by
          rw [hμ0, div_pow, pow_mul, pow_mul]
          field_simp
          ring
  have e1 : (Walsh.cSub / 256) ^ (2 * n) * (256 * μ0) ^ (2 * n) = (Walsh.cSub * μ0) ^ (2 * n) := by
    rw [← mul_pow]; congr 1; ring
  have e2 : (1 / 256 : ℝ) ^ (2 * n) * (256 * μ0) ^ (2 * n) = μ0 ^ (2 * n) := by
    rw [← mul_pow]; congr 1; ring
  rw [div_le_iff₀ hτ0]
  calc (bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)).E f
      ≤ ∫ O, Walsh.trStat S' T n (Walsh.cplx O) ∂μ + Real.sqrt ((S'.card : ℝ) ^ (2 * n)) *
          (Z ^ (2 * n))⁻¹ ^ 3 * Real.sqrt ((fnorm T ^ 2) ^ (2 * n)) := htr
    _ ≤ 2 * b * (Walsh.cSub * μ0) ^ (2 * n) + μ0 ^ (2 * n) := add_le_add hhaar herr
    _ = (2 * b * (Walsh.cSub / 256) ^ (2 * n) + (1 / 256) ^ (2 * n)) * τ := by
        rw [hτ, add_mul, mul_assoc (2 * b), e1, e2]

/-- The computable-field word on the wires `Fin u ⊕ Fin β` of Lemma 5.2. -/
noncomputable def polyWalshUB (u β : ℕ) (hq : u + β ≠ 0) (t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) (u + β)))) : Op (Fin u ⊕ Fin β) :=
  Matrix.reindex (Walsh.wireBits u β).symm (Walsh.wireBits u β).symm
    (polyWalshWord (u + β) hq t ω)

lemma polyWalshUB_mem_unitary {u β : ℕ} (hq : u + β ≠ 0) (t : ℕ) (ω) :
    polyWalshUB u β hq t ω ∈ Matrix.unitaryGroup (Bits (Fin u ⊕ Fin β)) ℂ := by
  have h := (Matrix.mem_unitaryGroup_iff).1 (polyWalshWord_mem_unitary hq t ω)
  rw [Matrix.star_eq_conjTranspose] at h
  rw [Matrix.mem_unitaryGroup_iff, polyWalshUB, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_reindex, ← Matrix.coe_reindexRingEquiv ℂ (Walsh.wireBits u β).symm,
    ← map_mul, h, map_one]

lemma polyWalshUB_real {u β : ℕ} (hq : u + β ≠ 0) (t : ℕ) (ω) (x y : Bits (Fin u ⊕ Fin β)) :
    (polyWalshUB u β hq t ω x y).im = 0 :=
  polyWalshWord_real hq t ω ((Walsh.wireBits u β) x) ((Walsh.wireBits u β) y)

lemma reindex_polyWalshUB {u β : ℕ} (hq : u + β ≠ 0) (t : ℕ) (ω) :
    Matrix.reindex (Walsh.sigUB u β) (Walsh.sigUB u β) (polyWalshUB u β hq t ω) =
      Matrix.reindex (Walsh.rhoUB u β) (Walsh.rhoUB u β) (polyWalshWord (u + β) hq t ω) := by
  ext a b; simp [polyWalshUB, Walsh.rhoUB, Matrix.reindex_apply]

theorem P_not_WTests_polyWalsh {D : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] {q : ℕ}
    (hq : q ≠ 0) {n : ℕ} (hn : 2 ≤ n) (hz : (4 * ((2 * n : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q)
    (ρ : Bits (Fin q) ≃ Fin D × Y) (hb : (n : ℝ) ^ 5 ≤ Fintype.card Y)
    (A : Matrix (Fin D × Y) (Fin D × Y) ℂ) :
    (bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)).P
        {ω | ¬ Sec3.WTests A (Matrix.reindex ρ ρ (polyWalshWord q hq (2 * n) ω)) (1 / n)} ≤
      ((Fintype.card (Fin D × Y) : ℝ) * D) * (2 * (12 / (n : ℝ) ^ 2) ^ n) := by
  have hsub : {ω | ¬ Sec3.WTests A (Matrix.reindex ρ ρ (polyWalshWord q hq (2 * n) ω)) (1 / n)} ⊆
      ⋃ p : (Fin D × Y) × Fin D, {ω | (1 + 1 / (n : ℝ)) *
        ((Sec3.bset (Y := Y) p.2).card / Fintype.card (Fin D × Y)) <
          Sec3.vstat (Sec3.bset p.2) (Sec3.eV (Sec3.herm_conjT_mul_self A) p.1)
            (Matrix.reindex ρ ρ (polyWalshWord q hq (2 * n) ω))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Sec3.WTests, not_forall, not_le] at hω
    obtain ⟨ν, l, h⟩ := hω
    refine Set.mem_iUnion.2 ⟨(ν, l), ?_⟩
    simp only [Set.mem_setOf_eq]
    rw [Sec3.card_bset, Walsh.card_prod_eq']
    exact h
  refine (FinLaw.P_mono _ hsub).trans ((FinLaw.P_union_le _ _).trans ?_)
  calc ∑ p : (Fin D × Y) × Fin D, (bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)).P
        {ω | (1 + 1 / (n : ℝ)) * ((Sec3.bset (Y := Y) p.2).card / Fintype.card (Fin D × Y)) <
          Sec3.vstat (Sec3.bset p.2) (Sec3.eV (Sec3.herm_conjT_mul_self A) p.1)
            (Matrix.reindex ρ ρ (polyWalshWord q hq (2 * n) ω))}
      ≤ ∑ _p : (Fin D × Y) × Fin D, 2 * (12 / (n : ℝ) ^ 2) ^ n :=
        Finset.sum_le_sum fun p _ => polyWalsh_vec_fail hq hn hz ρ (Sec3.bset p.2)
          (by rw [Sec3.card_bset]; exact hb) (Sec3.sumSq_eV _ _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod (Fin D × Y) (Fin D),
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem P_not_VTests_polyWalsh {D : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] {q : ℕ}
    (hq : q ≠ 0) {n : ℕ} (hn : 2 ≤ n) (hz : (4 * ((2 * n : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q)
    (ρ : Bits (Fin q) ≃ Fin D × Y) (hb : (n : ℝ) ^ 5 ≤ Fintype.card Y)
    (A W : Matrix (Fin D × Y) (Fin D × Y) ℂ) :
    (bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) q)).P
        {ω | ¬ Sec3.VTests A W (Matrix.reindex ρ ρ (polyWalshWord q hq (2 * n) ω)) (1 / n) 16} ≤
      ((D : ℝ) * Fintype.card (Fin D × Y) * D) * (2 * (12 / (n : ℝ) ^ 2) ^ n) +
        ((D : ℝ) * D) * (2 * Fintype.card Y * (Walsh.cSub / 256) ^ (2 * n) + (1 / 256) ^ (2 * n)) := by
  set Vω := fun ω => Matrix.reindex ρ ρ (polyWalshWord q hq (2 * n) ω)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hbpos : 0 < Fintype.card Y := by
    have : (0 : ℝ) < Fintype.card Y := lt_of_lt_of_le (by positivity) hb
    exact_mod_cast this
  have hnb : 2 * n ≤ 20 * Fintype.card Y := by
    have : (n : ℝ) ≤ Fintype.card Y := le_trans (le_self_pow₀ hn1 (by norm_num)) hb
    have : n ≤ Fintype.card Y := by exact_mod_cast this
    omega
  set s1 := ⋃ p : Fin D × (Fin D × Y) × Fin D, {ω | (1 + 1 / (n : ℝ)) *
        ((Sec3.bset (Y := Y) p.2.2).card / Fintype.card (Fin D × Y)) <
          Sec3.vstat (Sec3.bset p.2.2) (Sec3.eV (Sec3.herm_Acol A W p.1) p.2.1) (Vω ω)}
  set s2 := ⋃ p : Fin D × Fin D, {ω | 16 * Real.sqrt ((Sec3.bset (Y := Y) p.2).card /
        Fintype.card (Fin D × Y)) <
          ‖Sec3.dproj (Sec3.bset p.2) * Vω ω * (Sec3.eU (Sec3.herm_Acol A W p.1) *
            Sec3.dproj (Sec3.esupp (Sec3.herm_Acol A W p.1)) *
            (Sec3.eU (Sec3.herm_Acol A W p.1))ᴴ)‖}
  have hsub : {ω | ¬ Sec3.VTests A W (Vω ω) (1 / n) 16} ⊆ s1 ∪ s2 := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Sec3.VTests, not_forall, not_and_or, not_le] at hω
    obtain ⟨l, h | h⟩ := hω
    · obtain ⟨ν, i, h⟩ := h
      refine Or.inl (Set.mem_iUnion.2 ⟨(l, ν, i), ?_⟩)
      simp only [Set.mem_setOf_eq]
      rw [Sec3.card_bset, Walsh.card_prod_eq']
      exact h
    · obtain ⟨i, h⟩ := h
      refine Or.inr (Set.mem_iUnion.2 ⟨(l, i), ?_⟩)
      simp only [Set.mem_setOf_eq]
      rw [Sec3.card_bset, Walsh.card_prod_eq']
      exact h
  refine (FinLaw.P_mono _ hsub).trans ((FinLaw.P_union_two _ _ _).trans (add_le_add ?_ ?_))
  · refine (FinLaw.P_union_le _ _).trans ?_
    calc _ ≤ ∑ _p : Fin D × (Fin D × Y) × Fin D, 2 * (12 / (n : ℝ) ^ 2) ^ n :=
          Finset.sum_le_sum fun p _ => polyWalsh_vec_fail hq hn hz ρ (Sec3.bset p.2.2)
            (by rw [Sec3.card_bset]; exact hb) (Sec3.sumSq_eV _ _)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  · refine (FinLaw.P_union_le _ _).trans ?_
    calc _ ≤ ∑ _p : Fin D × Fin D,
          (2 * Fintype.card Y * (Walsh.cSub / 256) ^ (2 * n) + (1 / 256) ^ (2 * n)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hE : (Sec3.esupp (Sec3.herm_Acol A W p.1)).card ≤ (Sec3.bset (Y := Y) p.2).card := by
            refine (Sec3.card_esupp_le (Sec3.herm_Acol A W p.1) (B := Sec3.Acol A W p.1) rfl).trans ?_
            refine (Sec3.rank_mul_dproj_le (A * Wᴴ) (Sec3.bset p.1)).trans ?_
            rw [Sec3.card_bset, Sec3.card_bset]
          have h := polyWalsh_sub_fail hq (by omega) hz ρ (Sec3.bset p.2)
            (by rw [Sec3.card_bset]; exact hbpos) (by rw [Sec3.card_bset]; exact hnb)
            (Sec3.eU_mem (Sec3.herm_Acol A W p.1)) (Sec3.esupp (Sec3.herm_Acol A W p.1)) hE
          rw [Sec3.card_bset] at h
          rw [Sec3.card_bset]
          exact h
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring

lemma polyWalsh_cells_of_tests {u β : ℕ} (hq : u + β ≠ 0) {t n : ℕ} (hn : 1 ≤ n)
    (A : Op (Fin u ⊕ Fin β)) (ωV ωW : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) (u + β))))
    (hW : Sec3.WTests (Matrix.reindex (Walsh.sigUB u β) (Walsh.sigUB u β) A)
      (Matrix.reindex (Walsh.rhoUB u β) (Walsh.rhoUB u β) (polyWalshWord (u + β) hq t ωW)) (1 / n))
    (hV : Sec3.VTests (Matrix.reindex (Walsh.sigUB u β) (Walsh.sigUB u β) A)
      (Matrix.reindex (Walsh.rhoUB u β) (Walsh.rhoUB u β) (polyWalshWord (u + β) hq t ωW))
      (Matrix.reindex (Walsh.rhoUB u β) (Walsh.rhoUB u β) (polyWalshWord (u + β) hq t ωV)) (1 / n) 16)
    (i j : Bits (Fin u)) :
    ‖cell (polyWalshUB u β hq t ωV * A * (polyWalshUB u β hq t ωW)ᴴ) i j‖ ≤
        16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
      tauNorm (cell (polyWalshUB u β hq t ωV * A * (polyWalshUB u β hq t ωW)ᴴ) i j) ≤
        (1 + 1 / (n : ℝ)) / Real.sqrt (2 ^ u) * tauNorm A := by
  set σ := Walsh.sigUB u β
  set ρ := Walsh.rhoUB u β
  have hWu : Matrix.reindex ρ ρ (polyWalshWord (u + β) hq t ωW) ∈
      Matrix.unitaryGroup (Fin (2 ^ u) × Bits (Fin β)) ℂ :=
    Tr.reindex_mem_unitaryGroup ρ (polyWalshWord_mem_unitary hq t ωW)
  obtain ⟨h1, h2⟩ := Sec3.block_bounds _ _ _ (by positivity) hW hV hWu
    (Walsh.eBlk u i) (Walsh.eBlk u j)
  have hcell : cell (polyWalshUB u β hq t ωV * A * (polyWalshUB u β hq t ωW)ᴴ) i j =
      Sec3.cell (Matrix.reindex ρ ρ (polyWalshWord (u + β) hq t ωV) * Matrix.reindex σ σ A *
        (Matrix.reindex ρ ρ (polyWalshWord (u + β) hq t ωW))ᴴ)
        (Walsh.eBlk u i) (Walsh.eBlk u j) := by
    rw [Walsh.cell_eq_sec3, Walsh.reindex_prod_conj, reindex_polyWalshUB, reindex_polyWalshUB]
  rw [hcell]
  rw [Round.normB_reindex] at h1
  rw [Round.fnorm_reindex] at h2
  have hD : ((2 ^ u : ℕ) : ℝ) = (2 : ℝ) ^ u := by push_cast; ring
  have hD0 : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  have hb : (Fintype.card (Bits (Fin β)) : ℝ) = (2 : ℝ) ^ β := by simp
  have hb0 : (0 : ℝ) < (2 : ℝ) ^ β := by positivity
  have e1 : (Fintype.card (Bits (Fin β)) : ℝ) / (((2 ^ u : ℕ) : ℝ) * Fintype.card (Bits (Fin β))) =
      1 / (2 : ℝ) ^ u := by rw [hD, hb]; field_simp
  rw [e1] at h1 h2
  constructor
  · rw [Real.sqrt_div' 1 hD0.le, Real.sqrt_one] at h1
    calc _ ≤ _ := h1
      _ = 16 / Real.sqrt (2 ^ u) * ‖A‖ := by ring
  · have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (fnorm_nonneg _), ← mul_pow,
      Real.sqrt_sq (mul_nonneg (by positivity) (fnorm_nonneg A) :
        (0 : ℝ) ≤ (1 + 1 / (n : ℝ)) * (1 / (2 : ℝ) ^ u) * fnorm A)] at h3
    have hz : (Fintype.card (Bits (Fin u ⊕ Fin β)) : ℝ) = (2 : ℝ) ^ u * (2 : ℝ) ^ β := by
      simp [pow_add]
    unfold tauNorm
    rw [hb, hz, Real.sqrt_mul hD0.le]
    have hsD := Real.sqrt_pos.2 hD0
    have hsb := Real.sqrt_pos.2 hb0
    have hDD : Real.sqrt ((2 : ℝ) ^ u) * Real.sqrt ((2 : ℝ) ^ u) = (2 : ℝ) ^ u :=
      Real.mul_self_sqrt hD0.le
    rw [div_le_iff₀ hsb]
    calc _ ≤ (1 + 1 / (n : ℝ)) * (1 / (2 : ℝ) ^ u) * fnorm A := h3
      _ = (1 + 1 / (n : ℝ)) / Real.sqrt ((2 : ℝ) ^ u) *
            (fnorm A / (Real.sqrt ((2 : ℝ) ^ u) * Real.sqrt ((2 : ℝ) ^ β))) *
            Real.sqrt ((2 : ℝ) ^ β) := by
          conv_lhs => rw [← hDD]
          field_simp

/-- Under the hypotheses of `Graded.CompilerMath.polyWalshUB_cells_prob`, two independent seeds pass the Lemma 5.2 tests of Eqs. (92)–(93),
jointly over all cells, with probability at least `1/2`. -/
theorem polyWalshUB_cells_prob {u β : ℕ} (hq : u + β ≠ 0) {n : ℕ} (hn : 20 ≤ n)
    (hz : (4 * ((2 * n : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ (u + β))
    (hb : (n : ℝ) ^ 5 ≤ (2 : ℝ) ^ β) (hzn : u + β ≤ n) (A : Op (Fin u ⊕ Fin β)) :
    (1 / 2 : ℝ) ≤ ((bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))).prod
        (bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β)))).P
      {ω | ∀ i j : Bits (Fin u),
        ‖cell (polyWalshUB u β hq (2 * n) ω.1 * A * (polyWalshUB u β hq (2 * n) ω.2)ᴴ) i j‖ ≤
            16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
        tauNorm (cell (polyWalshUB u β hq (2 * n) ω.1 * A * (polyWalshUB u β hq (2 * n) ω.2)ᴴ) i j) ≤
            (1 + 1 / (n : ℝ)) / Real.sqrt (2 ^ u) * tauNorm A} := by
  set ν := bitsLaw (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))
  set A' := Matrix.reindex (Walsh.sigUB u β) (Walsh.sigUB u β) A
  set Wd := fun ω => Matrix.reindex (Walsh.rhoUB u β) (Walsh.rhoUB u β)
    (polyWalshWord (u + β) hq (2 * n) ω)
  have hbY : (n : ℝ) ^ 5 ≤ Fintype.card (Bits (Fin β)) := by simpa using hb
  set G := {ω : Bits (Fin (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) ×
      Bits (Fin (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) |
      Sec3.WTests A' (Wd ω.2) (1 / n) ∧ Sec3.VTests A' (Wd ω.2) (Wd ω.1) (1 / n) 16}
  have hsub : G ⊆ {ω | ∀ i j : Bits (Fin u),
      ‖cell (polyWalshUB u β hq (2 * n) ω.1 * A * (polyWalshUB u β hq (2 * n) ω.2)ᴴ) i j‖ ≤
          16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
      tauNorm (cell (polyWalshUB u β hq (2 * n) ω.1 * A * (polyWalshUB u β hq (2 * n) ω.2)ᴴ) i j) ≤
          (1 + 1 / (n : ℝ)) / Real.sqrt (2 ^ u) * tauNorm A} := fun ω hω i j =>
    polyWalsh_cells_of_tests hq (by omega) A ω.1 ω.2 hω.1 hω.2 i j
  have hfail_sub : {ω : Bits (Fin (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) ×
      Bits (Fin (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) |
      ¬ (Sec3.WTests A' (Wd ω.2) (1 / n) ∧ Sec3.VTests A' (Wd ω.2) (Wd ω.1) (1 / n) 16)} ⊆
      {ω | ¬ Sec3.WTests A' (Wd ω.2) (1 / n)} ∪
        {ω | ¬ Sec3.VTests A' (Wd ω.2) (Wd ω.1) (1 / n) 16} := by
    intro ω hω
    by_cases h1 : Sec3.WTests A' (Wd ω.2) (1 / n)
    · exact Or.inr fun h2 => hω ⟨h1, h2⟩
    · exact Or.inl h1
  have h1 := P_not_WTests_polyWalsh hq (by omega) hz (Walsh.rhoUB u β) hbY A'
  have h2 : (ν.prod ν).P {ω | ¬ Sec3.VTests A' (Wd ω.2) (Wd ω.1) (1 / n) 16} ≤
      (((2 ^ u : ℕ) : ℝ) * Fintype.card (Fin (2 ^ u) × Bits (Fin β)) * ((2 ^ u : ℕ) : ℝ)) *
          (2 * (12 / (n : ℝ) ^ 2) ^ n) +
        (((2 ^ u : ℕ) : ℝ) * ((2 ^ u : ℕ) : ℝ)) *
          (2 * Fintype.card (Bits (Fin β)) * (Walsh.cSub / 256) ^ (2 * n) + (1 / 256) ^ (2 * n)) :=
    Walsh.P_prod_le_of_snd ν ν _ fun b =>
      P_not_VTests_polyWalsh hq (by omega) hz (Walsh.rhoUB u β) hbY A' (Wd b)
  have h1' : (ν.prod ν).P {ω | ¬ Sec3.WTests A' (Wd ω.2) (1 / n)} ≤
      ((Fintype.card (Fin (2 ^ u) × Bits (Fin β)) : ℝ) * ((2 ^ u : ℕ) : ℝ)) *
        (2 * (12 / (n : ℝ) ^ 2) ^ n) := by
    rw [Walsh.P_prod_snd ν ν (fun b => ¬ Sec3.WTests A' (Wd b) (1 / n))]
    exact h1
  have hD1 : (1 : ℝ) ≤ ((2 ^ u : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hb1 : (1 : ℝ) ≤ (Fintype.card (Bits (Fin β)) : ℝ) := by
    have : 1 ≤ Fintype.card (Bits (Fin β)) := Fintype.card_pos
    exact_mod_cast this
  have hzD : ((2 ^ u : ℕ) : ℝ) * (Fintype.card (Bits (Fin β)) : ℝ) ≤ 2 ^ n := by
    have : 2 ^ u * Fintype.card (Bits (Fin β)) ≤ 2 ^ n := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) hzn
    exact_mod_cast this
  have hnum := Walsh.walsh_num hn hD1 hb1 hzD
  rw [Walsh.card_prod_eq'] at h1' h2
  have hfail : (ν.prod ν).P {ω : Bits (Fin (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) ×
      Bits (Fin (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) |
      ¬ (Sec3.WTests A' (Wd ω.2) (1 / n) ∧ Sec3.VTests A' (Wd ω.2) (Wd ω.1) (1 / n) 16)} ≤
        1 / 2 :=
    (FinLaw.P_mono _ hfail_sub).trans ((FinLaw.P_union_two _ _ _).trans (by linarith))
  have hcomp := FinLaw.P_compl_eq (ν.prod ν) (fun ω : Bits (Fin (Walsh.seedLen (8 * (2 * n))
      (2 * (2 * n)) (u + β))) × Bits (Fin (Walsh.seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) =>
      Sec3.WTests A' (Wd ω.2) (1 / n) ∧ Sec3.VTests A' (Wd ω.2) (Wd ω.1) (1 / n) 16)
  have hGP : 1 / 2 ≤ (ν.prod ν).P G := by linarith
  exact hGP.trans (FinLaw.P_mono _ hsub)

/-- The computable-field seed family at layout `l ≥ 4095`. -/
noncomputable def polyWalshFamily {l : ℕ} (hl : 4095 ≤ l) : Round.SeedFamily l where
  r h := Walsh.seedLen (8 * Round.tW l) (2 * Round.tW l) (Round.uB l h + Round.bB l h)
  V h s := if hh : h < Depth.kk l + 1 then
      liftOp (Round.eW hl hh.le)
        (polyWalshUB (Round.uB l h) (Round.bB l h) (Round.qW_ne_zero hl hh) (Round.tW l) s)
    else 1
  V_mem h s := by
    split_ifs with hh
    · exact liftOp_mem_unitaryGroup (Round.eW hl hh.le).injective (polyWalshUB_mem_unitary _ _ s)
    · exact Submonoid.one_mem _

/-- **The computable-field seed family at every layout `l`**. -/
noncomputable def polyWalshFam (l : ℕ) : Round.SeedFamily l :=
  if hl : 4095 ≤ l then polyWalshFamily hl else Round.unitFamily l

lemma polyWalshFam_eq {l : ℕ} (hl : 4095 ≤ l) : polyWalshFam l = polyWalshFamily hl := by
  rw [polyWalshFam, dif_pos hl]

/-- **`SeedProb` for `polyWalshFam`** at every `l ≥ 4095`. -/
theorem seedProb_polyWalshFam (l : ℕ) (hl : 4095 ≤ l) : Round.SeedProb (polyWalshFam l) hl := by
  rw [polyWalshFam_eq hl]
  intro h hh A
  simp only [Round.RelTests, polyWalshFamily, dif_pos hh]
  apply Round.relOK_prob hl hh.le (polyWalshUB (Round.uB l h) (Round.bB l h)
    (Round.qW_ne_zero hl hh) (Round.tW l))
  intro B
  have hc := Round.bal_conds hl hh
  have hb : ((l + 1 : ℕ) : ℝ) ^ 5 ≤ (2 : ℝ) ^ Round.bB l h := by exact_mod_cast hc.1
  have hP := polyWalshUB_cells_prob (u := Round.uB l h) (β := Round.bB l h)
    (Round.qW_ne_zero hl hh) (n := l + 1) (by omega) (Round.walsh_numeric hl hh) hb (by omega) B
  have e : (1 + 1 / ((l : ℝ) + 1)) = 1 + 1 / ((l + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  exact hP

/-- **`AbsSupply` for `polyWalshFam`** at every `l ≥ 4095`. -/
theorem absSupply_polyWalshFam (l : ℕ) (hl : 4095 ≤ l) : Round.AbsSupply (polyWalshFam l) hl :=
  Round.absSupply_of_rel _ hl (Round.relSupply_of_prob _ hl (seedProb_polyWalshFam l hl))

/-! ### Computable integer matrix `polyWalshIntMat` and tight entry bound -/

/-- Computable `x^k` in `𝔽₂[X] / (minIrredMask q)` on bitmasks. -/
def kfPowMask (q x : ℕ) : ℕ → ℕ
  | 0 => polyModMask 1 (minIrredMask q)
  | k + 1 => kfMulMask q (kfPowMask q x k) x

lemma kfPowMask_lt {q : ℕ} (hq : q ≠ 0) (x : ℕ) : ∀ k : ℕ, kfPowMask q x k < 2 ^ q
  | 0 => by
    simpa [kfPowMask, log_two_minIrredMask hq] using
      polyModMask_lt 1 (minIrredMask q) (minIrredMask_ne_zero hq)
  | k + 1 => kfMulMask_lt hq _ _

lemma kfPhi_powMask {q : ℕ} (hq : q ≠ 0) (x : Bits (Fin q)) :
    ∀ k : ℕ, kfPhi q hq (bitsOfMask q (kfPowMask q (maskOfBits x) k)) = (kfPhi q hq x) ^ k
  | 0 => by
    rw [kfPhi_bitsOfMask_eq_mk hq (kfPowMask_lt hq _ 0), kfPowMask,
      polyOfMask_modByMonic _ _ (minIrredMask_ne_zero hq), polyOfMask_one, pow_zero]
    conv_rhs => rw [← map_one (AdjoinRoot.mk (irredPoly q))]
    rw [AdjoinRoot.mk_eq_mk]
    have hdiv := Polynomial.modByMonic_add_div (1 : Polynomial (ZMod 2)) (irredPoly q)
    exact ⟨-(1 /ₘ irredPoly q), by linear_combination hdiv⟩
  | k + 1 => by
    rw [kfPowMask]
    have h1 := kfPhi_mul_bits hq (bitsOfMask q (kfPowMask q (maskOfBits x) k)) x
    rw [maskOfBits_bitsOfMask (kfPowMask_lt hq _ k)] at h1
    rw [h1, kfPhi_powMask hq x k, pow_succ]

/-- Computable polynomial evaluation `∑_{j < m} a_j x^j` in `𝔽₂[X] / (minIrredMask q)`. -/
def kfPolyEvalMask (q : ℕ) : (m : ℕ) → (Fin m → ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, a, x =>
    polyXorMask (kfPolyEvalMask q m (Fin.init a) x)
      (kfMulMask q (a (Fin.last m)) (kfPowMask q x m))

lemma kfPolyEvalMask_lt {q : ℕ} (hq : q ≠ 0) :
    ∀ (m : ℕ) (a : Fin m → ℕ) (x : ℕ), kfPolyEvalMask q m a x < 2 ^ q
  | 0, _, _ => by simp [kfPolyEvalMask]
  | m + 1, a, x => xor_lt_two_pow (kfPolyEvalMask_lt hq m _ x) (kfMulMask_lt hq _ _)

lemma kfPhi_polyEvalMask {q : ℕ} (hq : q ≠ 0) :
    haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
    letI : Fintype (KF q hq) := kfFintype hq
    letI : DecidableEq (KF q hq) := kfDecidableEq hq
    ∀ (m : ℕ) (a : Fin m → Bits (Fin q)) (x : Bits (Fin q)),
      kfPhi q hq (bitsOfMask q (kfPolyEvalMask q m (fun j => maskOfBits (a j)) (maskOfBits x))) =
        Walsh.polyEval (fun j => kfPhi q hq (a j)) (kfPhi q hq x)
  | 0, _, _ => by
    haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
    rw [kfPhi_bitsOfMask_eq_mk hq (kfPolyEvalMask_lt hq 0 _ _)]
    simp [kfPolyEvalMask, Walsh.polyEval]
  | m + 1, a, x => by
    haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
    letI : Fintype (KF q hq) := kfFintype hq
    letI : DecidableEq (KF q hq) := kfDecidableEq hq
    simp only [kfPolyEvalMask, Walsh.polyEval, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hxor := kfPhi_xor_bits hq
      (bitsOfMask q (kfPolyEvalMask q m (Fin.init fun j => maskOfBits (a j)) (maskOfBits x)))
      (bitsOfMask q (kfMulMask q (maskOfBits (a (Fin.last m))) (kfPowMask q (maskOfBits x) m)))
    rw [maskOfBits_bitsOfMask (kfPolyEvalMask_lt hq m _ _),
      maskOfBits_bitsOfMask (kfMulMask_lt hq _ _)] at hxor
    rw [hxor]
    have hmul := kfPhi_mul_bits hq (a (Fin.last m))
      (bitsOfMask q (kfPowMask q (maskOfBits x) m))
    rw [maskOfBits_bitsOfMask (kfPowMask_lt hq _ m)] at hmul
    rw [hmul, kfPhi_powMask hq x m]
    congr 1
    exact kfPhi_polyEvalMask hq m (Fin.init a) x

/-- Computable integer diagonal sign matrix for one layer. -/
def polySignIntMat (q : ℕ) {m : ℕ} (a : Fin m → Bits (Fin q)) :
    Matrix (Bits (Fin q)) (Bits (Fin q)) ℤ :=
  Matrix.diagonal fun x =>
    if (kfPolyEvalMask q m (fun j => maskOfBits (a j)) (maskOfBits x)).testBit 0 then -1 else 1

/-- Computable integer Walsh–Hadamard matrix `W_{xy} = (-1)^{x·y}`. -/
def walshWInt (q : ℕ) : Matrix (Bits (Fin q)) (Bits (Fin q)) ℤ :=
  Matrix.of fun x y => if zdot x y = 0 then 1 else -1

/-- Computable integer word matrix `V_W = S_N W S_{N-1} W ⋯ W S_0`. -/
def polyWordWInt (q : ℕ) {m : ℕ} :
    (N : ℕ) → (Fin (N + 1) → Fin m → Bits (Fin q)) → Matrix (Bits (Fin q)) (Bits (Fin q)) ℤ
  | 0, a => polySignIntMat q (a 0)
  | N + 1, a => polySignIntMat q (a (Fin.last (N + 1))) * walshWInt q * polyWordWInt q N (Fin.init a)

/-- Computable integer matrix representing `2^{4tq} · polyWalshWord q hq t ω`. -/
def polyWalshIntMat (q t : ℕ) (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) :
    Matrix (Bits (Fin q)) (Bits (Fin q)) ℤ :=
  polyWordWInt q (8 * t) (fun ℓ j b => ω (Walsh.seedIdx ℓ j b))

lemma polySignIntMat_map_cast {q : ℕ} (hq : q ≠ 0) {m : ℕ} (a : Fin m → Bits (Fin q)) :
    haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
    letI : Fintype (KF q hq) := kfFintype hq
    letI : DecidableEq (KF q hq) := kfDecidableEq hq
    (polySignIntMat q a).map (Int.cast : ℤ → ℂ) =
      Walsh.signMat (kfPhi q hq) (kfBit q hq) (fun j => kfPhi q hq (a j)) := by
  haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
  letI : Fintype (KF q hq) := kfFintype hq
  letI : DecidableEq (KF q hq) := kfDecidableEq hq
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [polySignIntMat, Walsh.signMat, Matrix.map_apply, Matrix.diagonal_apply_eq,
      Walsh.sgnL, Walsh.sgn_eq_intCast]
    have hbit := kfBit_kfPhi hq
      (bitsOfMask q (kfPolyEvalMask q m (fun j => maskOfBits (a j)) (maskOfBits x)))
    rw [kfPhi_polyEvalMask hq m a x] at hbit
    rw [hbit]
    clear hbit
    simp only [bitsOfMask]
    have hbool : ∀ b : Bool,
        (if b = true then (-1 : ℤ) else 1) = (if bv b = 0 then (1 : ℤ) else -1) := by
      intro b; cases b <;> decide
    exact congrArg (Int.cast : ℤ → ℂ) (hbool _)
  · simp [polySignIntMat, Walsh.signMat, Matrix.diagonal_apply_ne _ hxy]

lemma walshWInt_map_cast (q : ℕ) :
    (walshWInt q).map (Int.cast : ℤ → ℂ) = Walsh.walshW q := by
  ext x y
  simp only [walshWInt, Walsh.walshW, Matrix.map_apply, Matrix.of_apply, Walsh.sgn_eq_intCast]

lemma polyWordWInt_map_cast {q : ℕ} (hq : q ≠ 0) {m : ℕ} :
    haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
    letI : Fintype (KF q hq) := kfFintype hq
    letI : DecidableEq (KF q hq) := kfDecidableEq hq
    ∀ (N : ℕ) (a : Fin (N + 1) → Fin m → Bits (Fin q)),
      (polyWordWInt q N a).map (Int.cast : ℤ → ℂ) =
        Walsh.wordW (kfPhi q hq) (kfBit q hq) N (fun ℓ j => kfPhi q hq (a ℓ j))
  | 0, a => polySignIntMat_map_cast hq (a 0)
  | N + 1, a => by
    haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
    letI : Fintype (KF q hq) := kfFintype hq
    letI : DecidableEq (KF q hq) := kfDecidableEq hq
    simp only [polyWordWInt, Walsh.wordW]
    have hmul : ∀ A B : Matrix (Bits (Fin q)) (Bits (Fin q)) ℤ,
        (A * B).map (Int.cast : ℤ → ℂ) = A.map Int.cast * B.map Int.cast :=
      fun A B => Matrix.map_mul (f := Int.castRingHom ℂ)
    rw [hmul, hmul, polySignIntMat_map_cast hq, walshWInt_map_cast q, polyWordWInt_map_cast hq N]
    rfl

/-- **Exact dyadic scaling identity**: `polyWalshWord q hq t ω = 2^{-(4tq)} • polyWalshIntMat`. -/
theorem polyWalshWord_eq_smul_intMat {q : ℕ} (hq : q ≠ 0) (t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) :
    polyWalshWord q hq t ω =
      (((2 : ℂ) ^ (4 * t * q))⁻¹) • (polyWalshIntMat q t ω).map (Int.cast : ℤ → ℂ) := by
  haveI : Fact (Irreducible (irredPoly q)) := ⟨irredPoly_irreducible hq⟩
  letI : Fintype (KF q hq) := kfFintype hq
  letI : DecidableEq (KF q hq) := kfDecidableEq hq
  unfold polyWalshWord Walsh.seedWord
  rw [Walsh.word_eq_smul]
  have h2 : (0 : ℝ) ≤ 2 ^ q := by positivity
  have hpow : ((((Real.sqrt (2 ^ q))⁻¹ : ℝ) : ℂ) ^ (8 * t)) = ((2 : ℂ) ^ (4 * t * q))⁻¹ := by
    rw [show 8 * t = 2 * (4 * t) by ring, ← Complex.ofReal_pow, pow_mul, inv_pow, Real.sq_sqrt h2]
    push_cast
    rw [inv_pow, ← pow_mul, mul_comm q (4 * t)]
  rw [hpow, polyWalshIntMat, polyWordWInt_map_cast hq (8 * t)]
  rfl

/-- **Tight integer entry bound** via unitarity: `|polyWalshIntMat q t ω x y| ≤ 2 ^ (4 * t * q)`. -/
theorem polyWalshIntMat_abs_le {q : ℕ} (hq : q ≠ 0) (t : ℕ)
    (ω : Bits (Fin (Walsh.seedLen (8 * t) (2 * t) q))) (x y : Bits (Fin q)) :
    |polyWalshIntMat q t ω x y| ≤ (2 : ℤ) ^ (4 * t * q) := by
  have hu : ‖polyWalshWord q hq t ω x y‖ ≤ 1 := by
    have hmem := (Matrix.mem_unitaryGroup_iff).1 (polyWalshWord_mem_unitary hq t ω)
    have hdiag := congrFun (congrFun hmem x) x
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at hdiag
    have hsum : ∑ z : Bits (Fin q), ‖polyWalshWord q hq t ω x z‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hdiag
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hle : ‖polyWalshWord q hq t ω x y‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun z => ‖polyWalshWord q hq t ω x z‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
    nlinarith [norm_nonneg (polyWalshWord q hq t ω x y)]
  rw [polyWalshWord_eq_smul_intMat hq t ω, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, Complex.norm_intCast] at hu
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (4 * t * q) := by positivity
  have hreal : (|(polyWalshIntMat q t ω x y : ℝ)|) ≤ (2 : ℝ) ^ (4 * t * q) := by
    have := (inv_mul_le_iff₀ h2pos).1 hu
    simpa [mul_one] using this
  exact_mod_cast hreal

end CompilerMath

end Graded
