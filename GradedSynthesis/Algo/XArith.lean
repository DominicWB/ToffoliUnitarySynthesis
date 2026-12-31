import GradedSynthesis.Gen.Core
import GradedSynthesis.Algo.PsdSize

/-!
# Counted integer and rational arithmetic (Section 8)

The exact arithmetic of the compiler of Theorem 2.2 is executed in the counted monad `Exec.Cnt`:
every operation returns its value and is charged its bit cost.

* **Integers** (`addZ`, `subZ`, `mulZ`, `negZ`, `cmpZ0`, `eqZ`, `leZ`, `ltZ`, `shlZ`, `shrZ`):
  one operation on `a, b ∈ ℤ` is charged `Exec.cN |a| |b| = 4 (size|a| + size|b| + 1)²`, as the
  operation on natural numbers of `Gen/Core.lean`; a negation and a comparison with zero are
  charged `cN |a| 0`, a multiplication by `2^k` (a shift) and an exact division by `2^k` are
  charged `cN |a| 2^k`. Operands below `2^Z` cost at most `cB Z` (`cZ_le`, `cZ0_le`, `cZs_le`).
* **Rationals** (`addQ`, `subQ`, `mulQ`, `divQ`, `ltQ`, `leQ`, `eqQ`): one operation on
  `a, b ∈ ℚ` in lowest terms is charged `cQ (qsize a + qsize b)`, `cQ s = 16 (s + 1)³` (the cost
  model of Section 8, `Algo/PsdSize.lean`); the three-way comparison with zero `cmpQ0` (the sign
  of the numerator) and the test of equality with zero `zeroQ` are one operation on the single
  operand `a`, charged `cQ (qsize a)`.
* **Loops over `Fin n`**: `tabC` tabulates a counted function (one more operation per cell),
  `sumZC` sums counted integers (one counted addition per term), `allC` is a counted
  conjunction that stops at the first `false`.

The value lemmas identify every counted computation with its plain value; the cost lemmas give
the charges exactly (`tabC_cost`, `sumZC_cost_succ`) or bound them uniformly (`tabC_cost_le`,
`sumZC_cost_le`, `allC_cost_le`). Sums of `n` integers below `2^w` stay below `2^Z` when
`n 2^w ≤ 2^Z` (`abs_sum_lt`).
-/

open scoped BigOperators

namespace Graded

namespace Algo

namespace X

open Exec

/-! ### Integers -/

/-- A counted sum of integers. -/
def addZ (a b : ℤ) : Cnt ℤ := ⟨a + b, cN a.natAbs b.natAbs⟩
/-- A counted difference of integers. -/
def subZ (a b : ℤ) : Cnt ℤ := ⟨a - b, cN a.natAbs b.natAbs⟩
/-- A counted product of integers. -/
def mulZ (a b : ℤ) : Cnt ℤ := ⟨a * b, cN a.natAbs b.natAbs⟩
/-- A counted negation. -/
def negZ (a : ℤ) : Cnt ℤ := ⟨-a, cN a.natAbs 0⟩
/-- A counted three-way comparison with zero. -/
def cmpZ0 (a : ℤ) : Cnt Ordering :=
  ⟨if a < 0 then .lt else if a = 0 then .eq else .gt, cN a.natAbs 0⟩
/-- A counted equality test of integers. -/
def eqZ (a b : ℤ) : Cnt Bool := ⟨decide (a = b), cN a.natAbs b.natAbs⟩
/-- A counted comparison of integers. -/
def leZ (a b : ℤ) : Cnt Bool := ⟨decide (a ≤ b), cN a.natAbs b.natAbs⟩
/-- A counted strict comparison of integers. -/
def ltZ (a b : ℤ) : Cnt Bool := ⟨decide (a < b), cN a.natAbs b.natAbs⟩
/-- A counted multiplication by `2^k` (a shift by `k` places). -/
def shlZ (a : ℤ) (k : ℕ) : Cnt ℤ := ⟨a * 2 ^ k, cN a.natAbs (2 ^ k)⟩
/-- A counted division by `2^k` (exact when `2^k ∣ a`, `shrZ_exact`). -/
def shrZ (a : ℤ) (k : ℕ) : Cnt ℤ := ⟨a / 2 ^ k, cN a.natAbs (2 ^ k)⟩

@[simp] lemma addZ_val (a b : ℤ) : (addZ a b).val = a + b := rfl
@[simp] lemma subZ_val (a b : ℤ) : (subZ a b).val = a - b := rfl
@[simp] lemma mulZ_val (a b : ℤ) : (mulZ a b).val = a * b := rfl
@[simp] lemma negZ_val (a : ℤ) : (negZ a).val = -a := rfl
@[simp] lemma cmpZ0_val (a : ℤ) :
    (cmpZ0 a).val = if a < 0 then .lt else if a = 0 then .eq else .gt := rfl
@[simp] lemma eqZ_val (a b : ℤ) : (eqZ a b).val = decide (a = b) := rfl
@[simp] lemma leZ_val (a b : ℤ) : (leZ a b).val = decide (a ≤ b) := rfl
@[simp] lemma ltZ_val (a b : ℤ) : (ltZ a b).val = decide (a < b) := rfl
@[simp] lemma shlZ_val (a : ℤ) (k : ℕ) : (shlZ a k).val = a * 2 ^ k := rfl
@[simp] lemma shrZ_val (a : ℤ) (k : ℕ) : (shrZ a k).val = a / 2 ^ k := rfl

@[simp] lemma addZ_cost (a b : ℤ) : (addZ a b).cost = cN a.natAbs b.natAbs := rfl
@[simp] lemma subZ_cost (a b : ℤ) : (subZ a b).cost = cN a.natAbs b.natAbs := rfl
@[simp] lemma mulZ_cost (a b : ℤ) : (mulZ a b).cost = cN a.natAbs b.natAbs := rfl
@[simp] lemma negZ_cost (a : ℤ) : (negZ a).cost = cN a.natAbs 0 := rfl
@[simp] lemma cmpZ0_cost (a : ℤ) : (cmpZ0 a).cost = cN a.natAbs 0 := rfl
@[simp] lemma eqZ_cost (a b : ℤ) : (eqZ a b).cost = cN a.natAbs b.natAbs := rfl
@[simp] lemma leZ_cost (a b : ℤ) : (leZ a b).cost = cN a.natAbs b.natAbs := rfl
@[simp] lemma ltZ_cost (a b : ℤ) : (ltZ a b).cost = cN a.natAbs b.natAbs := rfl
@[simp] lemma shlZ_cost (a : ℤ) (k : ℕ) : (shlZ a k).cost = cN a.natAbs (2 ^ k) := rfl
@[simp] lemma shrZ_cost (a : ℤ) (k : ℕ) : (shrZ a k).cost = cN a.natAbs (2 ^ k) := rfl

/-- The division by `2^k` is exact on multiples of `2^k`. -/
lemma shrZ_exact {a : ℤ} {k : ℕ} (h : (2 : ℤ) ^ k ∣ a) : (shrZ a k).val * 2 ^ k = a :=
  Int.ediv_mul_cancel h

lemma natAbs_lt_two_pow {a : ℤ} {Z : ℕ} (h : |a| < 2 ^ Z) : a.natAbs < 2 ^ Z := by
  have : ((a.natAbs : ℕ) : ℤ) < ((2 ^ Z : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; push_cast; exact h
  exact_mod_cast this

/-- **An operation on two integers below `2^Z` costs at most `cB Z`.** -/
lemma cZ_le {a b : ℤ} {Z : ℕ} (ha : |a| < 2 ^ Z) (hb : |b| < 2 ^ Z) :
    cN a.natAbs b.natAbs ≤ cB Z :=
  cN_le_cB (natAbs_lt_two_pow ha) (natAbs_lt_two_pow hb)

/-- A negation or comparison with zero of an integer below `2^Z` costs at most `cB Z`. -/
lemma cZ0_le {a : ℤ} {Z : ℕ} (ha : |a| < 2 ^ Z) : cN a.natAbs 0 ≤ cB Z :=
  cN_le_cB (natAbs_lt_two_pow ha) (Nat.two_pow_pos Z)

/-- A shift by `k < Z` places of an integer below `2^Z` costs at most `cB Z`. -/
lemma cZs_le {a : ℤ} {k Z : ℕ} (ha : |a| < 2 ^ Z) (hk : k < Z) : cN a.natAbs (2 ^ k) ≤ cB Z :=
  cN_le_cB (natAbs_lt_two_pow ha) (Nat.pow_lt_pow_right (by norm_num) hk)

lemma one_le_cB (Z : ℕ) : 1 ≤ cB Z := Nat.one_le_iff_ne_zero.2 (by unfold cB; positivity)

/-! ### Rationals -/

/-- A counted sum of rationals. -/
def addQ (a b : ℚ) : Cnt ℚ := ⟨a + b, Psd.cQ (Psd.qsize a + Psd.qsize b)⟩
/-- A counted difference of rationals. -/
def subQ (a b : ℚ) : Cnt ℚ := ⟨a - b, Psd.cQ (Psd.qsize a + Psd.qsize b)⟩
/-- A counted product of rationals. -/
def mulQ (a b : ℚ) : Cnt ℚ := ⟨a * b, Psd.cQ (Psd.qsize a + Psd.qsize b)⟩
/-- A counted quotient of rationals. -/
def divQ (a b : ℚ) : Cnt ℚ := ⟨a / b, Psd.cQ (Psd.qsize a + Psd.qsize b)⟩
/-- A counted strict comparison of rationals. -/
def ltQ (a b : ℚ) : Cnt Bool := ⟨decide (a < b), Psd.cQ (Psd.qsize a + Psd.qsize b)⟩
/-- A counted comparison of rationals. -/
def leQ (a b : ℚ) : Cnt Bool := ⟨decide (a ≤ b), Psd.cQ (Psd.qsize a + Psd.qsize b)⟩
/-- A counted equality test of rationals. -/
def eqQ (a b : ℚ) : Cnt Bool := ⟨decide (a = b), Psd.cQ (Psd.qsize a + Psd.qsize b)⟩
/-- **A counted test of equality with zero**: one operation on the single operand `a`. -/
def zeroQ (a : ℚ) : Cnt Bool := ⟨decide (a = 0), Psd.cQ (Psd.qsize a)⟩
/-- **The counted three-way comparison with zero** (the sign of the numerator): one operation on
the single operand `a`. -/
def cmpQ0 (a : ℚ) : Cnt Ordering :=
  ⟨if a < 0 then .lt else if a = 0 then .eq else .gt, Psd.cQ (Psd.qsize a)⟩

@[simp] lemma addQ_val (a b : ℚ) : (addQ a b).val = a + b := rfl
@[simp] lemma subQ_val (a b : ℚ) : (subQ a b).val = a - b := rfl
@[simp] lemma mulQ_val (a b : ℚ) : (mulQ a b).val = a * b := rfl
@[simp] lemma divQ_val (a b : ℚ) : (divQ a b).val = a / b := rfl
@[simp] lemma ltQ_val (a b : ℚ) : (ltQ a b).val = decide (a < b) := rfl
@[simp] lemma leQ_val (a b : ℚ) : (leQ a b).val = decide (a ≤ b) := rfl
@[simp] lemma eqQ_val (a b : ℚ) : (eqQ a b).val = decide (a = b) := rfl
@[simp] lemma zeroQ_val (a : ℚ) : (zeroQ a).val = decide (a = 0) := rfl
@[simp] lemma cmpQ0_val (a : ℚ) :
    (cmpQ0 a).val = if a < 0 then .lt else if a = 0 then .eq else .gt := rfl

@[simp] lemma addQ_cost (a b : ℚ) : (addQ a b).cost = Psd.cQ (Psd.qsize a + Psd.qsize b) := rfl
@[simp] lemma subQ_cost (a b : ℚ) : (subQ a b).cost = Psd.cQ (Psd.qsize a + Psd.qsize b) := rfl
@[simp] lemma mulQ_cost (a b : ℚ) : (mulQ a b).cost = Psd.cQ (Psd.qsize a + Psd.qsize b) := rfl
@[simp] lemma divQ_cost (a b : ℚ) : (divQ a b).cost = Psd.cQ (Psd.qsize a + Psd.qsize b) := rfl
@[simp] lemma ltQ_cost (a b : ℚ) : (ltQ a b).cost = Psd.cQ (Psd.qsize a + Psd.qsize b) := rfl
@[simp] lemma leQ_cost (a b : ℚ) : (leQ a b).cost = Psd.cQ (Psd.qsize a + Psd.qsize b) := rfl
@[simp] lemma eqQ_cost (a b : ℚ) : (eqQ a b).cost = Psd.cQ (Psd.qsize a + Psd.qsize b) := rfl
@[simp] lemma zeroQ_cost (a : ℚ) : (zeroQ a).cost = Psd.cQ (Psd.qsize a) := rfl
@[simp] lemma cmpQ0_cost (a : ℚ) : (cmpQ0 a).cost = Psd.cQ (Psd.qsize a) := rfl

lemma cmpQ0_val_lt {a : ℚ} (h : a < 0) : (cmpQ0 a).val = .lt := by
  simp [cmpQ0, h]

lemma cmpQ0_val_eq {a : ℚ} (h : a = 0) : (cmpQ0 a).val = .eq := by
  simp [cmpQ0, h]

lemma cmpQ0_val_gt {a : ℚ} (h₁ : ¬a < 0) (h₂ : ¬a = 0) : (cmpQ0 a).val = .gt := by
  simp [cmpQ0, h₁, h₂]

/-! ### Loops over `Fin n` -/

variable {α : Type}

/-- **A counted tabulation**: the counted values at `0, 1, …, n − 1`, one more operation per
cell. -/
def tabC : (n : ℕ) → (Fin n → Cnt α) → Cnt (Fin n → α)
  | 0, _ => pure fun i => i.elim0
  | n + 1, f => do
    let a ← f 0
    let r ← tabC n fun i => f i.succ
    tick 1
    pure (Fin.cons a r)

/-- **A counted sum** of counted integers: one counted addition per term. -/
def sumZC : (n : ℕ) → (Fin n → Cnt ℤ) → Cnt ℤ
  | 0, _ => pure 0
  | n + 1, f => do
    let a ← f 0
    let s ← sumZC n fun i => f i.succ
    addZ a s

/-- **A counted conjunction** of counted tests, stopping at the first `false`. -/
def allC : (n : ℕ) → (Fin n → Cnt Bool) → Cnt Bool
  | 0, _ => pure true
  | n + 1, p => do
    let b ← p 0
    if b then allC n fun i => p i.succ else pure false

@[simp] lemma tabC_val : ∀ (n : ℕ) (f : Fin n → Cnt α), (tabC n f).val = fun i => (f i).val
  | 0, _ => funext fun i => i.elim0
  | n + 1, f => by
    funext i
    simp only [tabC, val_bind, val_pure, tabC_val n]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
    · rw [Fin.cons_succ]

lemma tabC_cost : ∀ (n : ℕ) (f : Fin n → Cnt α), (tabC n f).cost = ∑ i, (f i).cost + n
  | 0, _ => by simp [tabC]
  | n + 1, f => by
    simp only [tabC, cost_bind, cost_pure, cost_tick, tabC_cost n, Fin.sum_univ_succ]
    ring

/-- A uniform bound on a counted tabulation. -/
lemma tabC_cost_le {n B : ℕ} (f : Fin n → Cnt α) (h : ∀ i, (f i).cost ≤ B) :
    (tabC n f).cost ≤ n * (B + 1) := by
  rw [tabC_cost]
  have : ∑ i, (f i).cost ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => h i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [Nat.mul_succ]
  omega

@[simp] lemma sumZC_val : ∀ (n : ℕ) (f : Fin n → Cnt ℤ), (sumZC n f).val = ∑ i, (f i).val
  | 0, _ => by simp [sumZC]
  | n + 1, f => by
    simp only [sumZC, val_bind, addZ_val, sumZC_val n, Fin.sum_univ_succ]

/-- **Sums stay below `2^Z`**: `|ι|` integers below `2^w` with `|ι| 2^w ≤ 2^Z`. -/
lemma abs_sum_lt {ι : Type*} [Fintype ι] {w Z : ℕ} (g : ι → ℤ) (hg : ∀ i, |g i| < 2 ^ w)
    (hZ : Fintype.card ι * 2 ^ w ≤ 2 ^ Z) : |∑ i, g i| < 2 ^ Z := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have h1 : |∑ i, g i| ≤ ∑ i, |g i| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i, |g i| < ∑ _i : ι, (2 : ℤ) ^ w :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hg i
  have h3 : ∑ _i : ι, (2 : ℤ) ^ w = ((Fintype.card ι * 2 ^ w : ℕ) : ℤ) := by
    simp [Finset.sum_const, Finset.card_univ]
  have h4 : ((Fintype.card ι * 2 ^ w : ℕ) : ℤ) ≤ ((2 ^ Z : ℕ) : ℤ) := by exact_mod_cast hZ
  push_cast at h3 h4
  linarith

lemma sumZC_cost_succ (n : ℕ) (f : Fin (n + 1) → Cnt ℤ) :
    (sumZC (n + 1) f).cost = (f 0).cost + (sumZC n fun i => f i.succ).cost +
      cN (f 0).val.natAbs (∑ i : Fin n, (f i.succ).val).natAbs := by
  simp only [sumZC, cost_bind, addZ_cost, sumZC_val]
  ring

/-- **A uniform bound on a counted sum**: `n` terms below `2^w`, each costing at most `B`, with
`n 2^w ≤ 2^Z`: at most `n (B + cB Z)`. -/
lemma sumZC_cost_le {w Z B : ℕ} : ∀ (n : ℕ) (f : Fin n → Cnt ℤ), (∀ i, |(f i).val| < 2 ^ w) →
    (∀ i, (f i).cost ≤ B) → n * 2 ^ w ≤ 2 ^ Z → (sumZC n f).cost ≤ n * (B + cB Z)
  | 0, _, _, _, _ => by simp [sumZC]
  | n + 1, f, hv, hc, hZ => by
    have hZ' : n * 2 ^ w ≤ 2 ^ Z := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ n)) hZ
    have ih := sumZC_cost_le n (fun i => f i.succ) (fun i => hv i.succ) (fun i => hc i.succ) hZ'
    have hs : |∑ i : Fin n, (f i.succ).val| < 2 ^ Z :=
      abs_sum_lt _ (fun i => hv i.succ) (by rwa [Fintype.card_fin])
    have ha : |(f 0).val| < 2 ^ Z := by
      have h1 : (2 : ℤ) ^ w ≤ 2 ^ Z := by
        have : 2 ^ w ≤ 2 ^ Z := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)) hZ
        exact_mod_cast this
      exact lt_of_lt_of_le (hv 0) h1
    rw [sumZC_cost_succ]
    have h2 := cZ_le ha hs
    have h3 := hc 0
    rw [Nat.succ_mul]
    omega

/-- The sum of `n` integers below `2^w` is below `2^Z` when `n 2^w ≤ 2^Z`. -/
lemma abs_sumZC_lt {n w Z : ℕ} (f : Fin n → Cnt ℤ) (hv : ∀ i, |(f i).val| < 2 ^ w)
    (hZ : n * 2 ^ w ≤ 2 ^ Z) : |(sumZC n f).val| < 2 ^ Z := by
  rw [sumZC_val]; exact abs_sum_lt _ hv (by rwa [Fintype.card_fin])

@[simp] lemma allC_val : ∀ (n : ℕ) (p : Fin n → Cnt Bool),
    (allC n p).val = decide (∀ i, (p i).val = true)
  | 0, _ => by simp [allC]
  | n + 1, p => by
    simp only [allC, val_bind]
    by_cases h : (p 0).val = true
    · rw [if_pos h, allC_val n]
      simp only [Fin.forall_fin_succ, h, true_and]
    · rw [if_neg h]
      have h' : (p 0).val = false := by simpa using h
      simp only [val_pure, Fin.forall_fin_succ, h', Bool.false_eq_true, false_and, decide_false]

/-- The cost of a counted conjunction: at most the costs of all the tests. -/
lemma allC_cost_le : ∀ (n : ℕ) (p : Fin n → Cnt Bool), (allC n p).cost ≤ ∑ i, (p i).cost
  | 0, _ => by simp [allC]
  | n + 1, p => by
    simp only [allC, cost_bind, Fin.sum_univ_succ]
    by_cases h : (p 0).val = true
    · rw [if_pos h]
      have := allC_cost_le n fun i => p i.succ
      omega
    · rw [if_neg h, cost_pure]
      omega

end X

end Algo

end Graded
