import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Binary arithmetic used by the microleaf decoder

* `bv n b` — the value `∑_{i<n} b_i 2^i` of the first `n` bits of `b`;
* `carryF` and `testBit_add_toNat` — the ripple-carry incrementer;
* `borrowF` and `testBit_sub_two_pow` — subtraction of `2^e` by a borrow chain started at the
  one-hot position `e`;
* `ltF` and `ltF_eq` — comparison with a constant, least significant bit first;
* `lt_two_pow_iff` — `r < 2^e` iff no bit at position `≥ e` is set.
-/

namespace Graded

namespace Micro

/-- The value of the first `n` bits of `b`. -/
def bv : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, b => 2 ^ n * (b n).toNat + bv n b

lemma bv_lt (n : ℕ) (b : ℕ → Bool) : bv n b < 2 ^ n := by
  induction n with
  | zero => simp [bv]
  | succ n ih =>
    simp only [bv, pow_succ]
    have : (b n).toNat ≤ 1 := Bool.toNat_le _
    nlinarith

lemma testBit_bv (n : ℕ) (b : ℕ → Bool) (i : ℕ) :
    (bv n b).testBit i = (decide (i < n) && b i) := by
  induction n with
  | zero => simp [bv]
  | succ n ih =>
    simp only [bv]
    rw [Nat.testBit_two_pow_mul_add _ (bv_lt n b)]
    by_cases hi : i < n
    · rw [if_pos hi, ih]
      simp [hi, show i < n + 1 by omega]
    · rw [if_neg hi]
      by_cases hin : i = n
      · subst hin
        cases b i <;> simp
      · have : i - n ≠ 0 := by omega
        have h2 : ¬ i < n + 1 := by omega
        cases hb : b n <;> simp [h2, Nat.testBit_zero, this, Nat.testBit_eq_false_of_lt,
          show (1 : ℕ) < 2 ^ (i - n) from Nat.one_lt_two_pow this]

lemma bv_congr {n : ℕ} {b b' : ℕ → Bool} (h : ∀ i < n, b i = b' i) : bv n b = bv n b' := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bv, testBit_bv]
  by_cases hi : i < n
  · simp [hi, h i hi]
  · simp [hi]

lemma bv_testBit {n r : ℕ} (hr : r < 2 ^ n) : bv n r.testBit = r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bv]
  by_cases hi : i < n
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hr
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

lemma bv_succ (n : ℕ) (b : ℕ → Bool) : bv (n + 1) b = bv n b + (b n).toNat * 2 ^ n := by
  simp only [bv]; ring

/-! ### Comparison with `2^e` -/

lemma lt_two_pow_iff {r e : ℕ} : r < 2 ^ e ↔ ∀ i, e ≤ i → r.testBit i = false := by
  constructor
  · intro h i hi
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hi))
  · intro h
    exact Nat.lt_pow_two_of_testBit r (fun i hi => h i hi)

lemma lt_two_pow_iff' {r e w : ℕ} (hr : r < 2 ^ w) :
    r < 2 ^ e ↔ ∀ i < w, e ≤ i → r.testBit i = false := by
  rw [lt_two_pow_iff]
  constructor
  · intro h i _ hi; exact h i hi
  · intro h i hi
    by_cases hiw : i < w
    · exact h i hiw hi
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num)
        (by omega)))

/-! ### The incrementer -/

/-- Ripple carry: `c₀ = c`, `c_{i+1} = b_i ∧ c_i`. -/
def carryF (c : Bool) (b : ℕ → Bool) : ℕ → Bool
  | 0 => c
  | i + 1 => b i && carryF c b i

lemma carryF_shift (c : Bool) (b : ℕ → Bool) (i : ℕ) :
    carryF (c && b 0) (fun j => b (j + 1)) i = carryF c b (i + 1) := by
  induction i with
  | zero => simp [carryF, Bool.and_comm]
  | succ i ih => simp only [carryF] at ih ⊢; rw [ih]

theorem testBit_add_toNat (p : ℕ) (c : Bool) (i : ℕ) :
    (p + c.toNat).testBit i = (p.testBit i ^^ carryF c p.testBit i) := by
  induction i generalizing p c with
  | zero =>
    simp only [carryF, Nat.testBit_zero]
    cases c <;> rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [h, Nat.add_mod]
  | succ i ih =>
    rw [Nat.testBit_add_one, Nat.testBit_add_one]
    have hdiv : (p + c.toNat) / 2 = p / 2 + (c && p.testBit 0).toNat := by
      cases c <;> rcases Nat.mod_two_eq_zero_or_one p with h | h <;>
        simp [h, Nat.testBit_zero] <;> omega
    rw [hdiv, ih, ← carryF_shift]
    congr 1
    have : (fun j => p.testBit (j + 1)) = (p / 2).testBit := by
      funext j; rw [Nat.testBit_add_one]
    rw [this]

lemma carryF_eq (c : Bool) (b : ℕ → Bool) (i : ℕ) :
    carryF c b i = (c && decide (∀ j < i, b j = true)) := by
  induction i with
  | zero => simp [carryF]
  | succ i ih =>
    simp only [carryF, ih]
    have key : (∀ j < i + 1, b j = true) ↔ (b i = true ∧ ∀ j < i, b j = true) := by
      constructor
      · intro h; exact ⟨h i (by omega), fun j hj => h j (by omega)⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h2 j hj
        · exact h1
    have e : decide (∀ j < i + 1, b j = true) = (b i && decide (∀ j < i, b j = true)) := by
      rw [Bool.eq_iff_iff]; simp [key]
    rw [e]
    cases b i <;> cases c <;> simp

/-! ### Subtraction of one and of `2^e` -/

theorem testBit_sub_one {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (m - 1).testBit j = (m.testBit j ^^ decide (∀ j' < j, m.testBit j' = false)) := by
  induction j generalizing m with
  | zero =>
    simp only [Nat.testBit_zero, Nat.not_lt_zero, false_imp_iff, implies_true, decide_true,
      Bool.xor_true]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have : (m - 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (m - 1) % 2 = 0 := by omega
      simp [h, this]
  | succ j ih =>
    rw [Nat.testBit_add_one, Nat.testBit_add_one]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · -- `m` even: borrow passes position `0`
      have hm2 : 1 ≤ m / 2 := by omega
      have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
      rw [hdiv, ih hm2]
      congr 1
      apply decide_eq_decide.2
      constructor
      · intro hall j' hj'
        cases j' with
        | zero => simpa [Nat.testBit_zero] using h
        | succ j' => rw [Nat.testBit_add_one]; exact hall j' (by omega)
      · intro hall j' hj'
        have := hall (j' + 1) (by omega)
        rwa [Nat.testBit_add_one] at this
    · -- `m` odd: no borrow beyond position `0`
      have hdiv : (m - 1) / 2 = m / 2 := by omega
      rw [hdiv]
      have : ¬ ∀ j' < j + 1, m.testBit j' = false := by
        intro hall
        have := hall 0 (by omega)
        simp [Nat.testBit_zero, h] at this
      simp [this]

/-- Borrow chain for subtracting `2^e`: `z₀ = [e = 0]`, `z_{i+1} = [e = i+1] ∨ (z_i ∧ ¬b_i)`. -/
def borrowF (e : ℕ) (b : ℕ → Bool) : ℕ → Bool
  | 0 => decide (e = 0)
  | i + 1 => (decide (e = i + 1) || (borrowF e b i && !b i))

lemma borrowF_eq (e : ℕ) (b : ℕ → Bool) (i : ℕ) :
    borrowF e b i = decide (e ≤ i ∧ ∀ j, e ≤ j → j < i → b j = false) := by
  induction i with
  | zero =>
    simp only [borrowF]
    apply decide_eq_decide.2
    constructor
    · rintro rfl; exact ⟨le_rfl, fun j h1 h2 => absurd h2 (by omega)⟩
    · rintro ⟨h, -⟩; omega
  | succ i ih =>
    simp only [borrowF, ih]
    by_cases he : e = i + 1
    · subst he
      simp only [decide_true, Bool.true_or]
      symm; apply decide_eq_true
      exact ⟨le_rfl, fun j h1 h2 => absurd h2 (by omega)⟩
    · simp only [he, decide_false, Bool.false_or]
      cases hb : b i
      · simp only [Bool.not_false, Bool.and_true]
        apply decide_eq_decide.2
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨by omega, fun j hj1 hj2 => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj2 with hj | rfl
          · exact h2 j hj1 hj
          · exact hb
        · rintro ⟨h1, h2⟩
          refine ⟨by omega, fun j hj1 hj2 => h2 j hj1 (by omega)⟩
      · simp only [Bool.not_true, Bool.and_false]
        symm; apply decide_eq_false
        rintro ⟨h1, h2⟩
        have := h2 i (by omega) (by omega)
        rw [hb] at this; exact absurd this (by decide)

theorem testBit_sub_two_pow {r e : ℕ} (h : 2 ^ e ≤ r) (i : ℕ) :
    (r - 2 ^ e).testBit i = (r.testBit i ^^ borrowF e r.testBit i) := by
  set A := r / 2 ^ e with hA
  set Bm := r % 2 ^ e with hB
  have hBlt : Bm < 2 ^ e := Nat.mod_lt _ (by positivity)
  have hr : r = 2 ^ e * A + Bm := (Nat.div_add_mod r (2 ^ e)).symm
  have hA1 : 1 ≤ A := by
    rw [hA]; exact (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using h)
  have hr' : r - 2 ^ e = 2 ^ e * (A - 1) + Bm := by
    rw [hr]
    have : 2 ^ e * A = 2 ^ e * (A - 1) + 2 ^ e := by
      rw [Nat.mul_sub_one, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hbits : ∀ j, r.testBit j = if j < e then Bm.testBit j else A.testBit (j - e) := by
    intro j; rw [hr, Nat.testBit_two_pow_mul_add _ hBlt]
  rw [hr', Nat.testBit_two_pow_mul_add _ hBlt, borrowF_eq, hbits i]
  by_cases hi : i < e
  · simp [hi, show ¬ e ≤ i by omega]
  · rw [if_neg hi, if_neg hi, testBit_sub_one hA1]
    congr 1
    apply decide_eq_decide.2
    constructor
    · intro hall
      refine ⟨by omega, fun j hj1 hj2 => ?_⟩
      rw [hbits j, if_neg (by omega)]
      exact hall (j - e) (by omega)
    · rintro ⟨-, hall⟩ j' hj'
      have := hall (j' + e) (by omega) (by omega)
      rw [hbits, if_neg (by omega)] at this
      simpa using this

/-! ### Comparison with a constant -/

/-- `ltF C b i = [bv i b < C mod 2^i]`, computed least significant bit first. -/
def ltF (C : ℕ) (b : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | i + 1 => if C.testBit i then (!b i || ltF C b i) else (!b i && ltF C b i)

theorem ltF_eq (C : ℕ) (b : ℕ → Bool) (i : ℕ) :
    ltF C b i = decide (bv i b < C % 2 ^ i) := by
  induction i with
  | zero => simp [ltF, bv, Nat.mod_one]
  | succ i ih =>
    simp only [ltF, ih]
    have hx := bv_lt i b
    have hy : C % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
    have hC : C % 2 ^ (i + 1) = C % 2 ^ i + 2 ^ i * (C.testBit i).toNat := by
      rw [Nat.mod_pow_succ]
      congr 2
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (C / 2 ^ i) with h | h <;> simp [h]
    rw [bv_succ, hC]
    cases hb : b i <;> cases hc : C.testBit i <;> simp <;> omega

end Micro

end Graded
