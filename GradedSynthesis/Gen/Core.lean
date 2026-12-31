import GradedSynthesis.Exec.Cnt
import GradedSynthesis.Semantics.Enum

/-!
# Counted arithmetic and list combinators for the circuit generator

The generator of the circuit description (Theorem 2.2) is written in the counted monad
`Exec.Cnt`: a computation returns a value and the number of bit operations charged to it. The
discipline used throughout:

* every operation on natural numbers (sum, difference, product, quotient, remainder, comparison,
  bit test, power of two) is charged `Exec.cN a b = 4 (size a + size b + 1)²` on its operands
  (`addC`, `subC`, `mulC`, `divC`, `modC`, `eqC`, `ltC`, `testBitC`, `pow2C`);
* every list cell produced or traversed is charged at least one (`mapC`, `flatMapC`, `rangeC`,
  `appendC`, `filterC`), and so is every step of a recursion;
* building a value from constructors (a pair, a gate from wire numbers, a list cell) and matching
  on constructors is not charged beyond the cell charge.

Value lemmas (`*_val`) identify the counted computations with the plain functions; cost lemmas
bound the charges. A counted computation whose every operand stays below `2^Z` costs at most
`cB Z` per operation (`Exec.cN_le_cB`).
-/

namespace Graded

namespace Gen

open Exec

variable {α β : Type}

/-! ### Arithmetic on natural numbers -/

/-- A counted difference (truncated). -/
def subC (a b : ℕ) : Cnt ℕ := ⟨a - b, cN a b⟩
/-- A counted product. -/
def mulC (a b : ℕ) : Cnt ℕ := ⟨a * b, cN a b⟩
/-- A counted quotient. -/
def divC (a b : ℕ) : Cnt ℕ := ⟨a / b, cN a b⟩
/-- A counted remainder. -/
def modC (a b : ℕ) : Cnt ℕ := ⟨a % b, cN a b⟩
/-- A counted strict comparison. -/
def ltC (a b : ℕ) : Cnt Bool := ⟨decide (a < b), cN a b⟩
/-- A counted test of bit `i` of `a`. -/
def testBitC (a i : ℕ) : Cnt Bool := ⟨a.testBit i, cN a i⟩
/-- A counted power of two, by `k` doublings. -/
def pow2C : ℕ → Cnt ℕ
  | 0 => pure 1
  | k + 1 => do
    let p ← pow2C k
    addN p p

@[simp] lemma subC_val (a b : ℕ) : (subC a b).val = a - b := rfl
@[simp] lemma mulC_val (a b : ℕ) : (mulC a b).val = a * b := rfl
@[simp] lemma divC_val (a b : ℕ) : (divC a b).val = a / b := rfl
@[simp] lemma modC_val (a b : ℕ) : (modC a b).val = a % b := rfl
@[simp] lemma ltC_val (a b : ℕ) : (ltC a b).val = decide (a < b) := rfl
@[simp] lemma testBitC_val (a i : ℕ) : (testBitC a i).val = a.testBit i := rfl
@[simp] lemma eqN_val (a b : ℕ) : (eqN a b).val = decide (a = b) := rfl

@[simp] lemma subC_cost (a b : ℕ) : (subC a b).cost = cN a b := rfl
@[simp] lemma mulC_cost (a b : ℕ) : (mulC a b).cost = cN a b := rfl
@[simp] lemma divC_cost (a b : ℕ) : (divC a b).cost = cN a b := rfl
@[simp] lemma modC_cost (a b : ℕ) : (modC a b).cost = cN a b := rfl
@[simp] lemma ltC_cost (a b : ℕ) : (ltC a b).cost = cN a b := rfl
@[simp] lemma testBitC_cost (a i : ℕ) : (testBitC a i).cost = cN a i := rfl
@[simp] lemma eqN_cost (a b : ℕ) : (eqN a b).cost = cN a b := rfl

lemma pow2C_val : ∀ k, (pow2C k).val = 2 ^ k
  | 0 => rfl
  | k + 1 => by simp [pow2C, pow2C_val k, pow_succ, Nat.mul_two]

lemma cN_mono {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : cN a b ≤ cN a' b' := by
  unfold cN
  gcongr
  · exact Nat.size_le_size ha
  · exact Nat.size_le_size hb

lemma pow2C_cost_le (k : ℕ) : (pow2C k).cost ≤ k * cB (k + 1) := by
  induction k with
  | zero => simp [pow2C]
  | succ k ih =>
    simp only [pow2C, cost_bind, addN_cost, pow2C_val]
    have h1 : 2 ^ k < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2 : cN (2 ^ k) (2 ^ k) ≤ cB (k + 2) := cN_le_cB h1 h1
    have h3 : k * cB (k + 1) ≤ k * cB (k + 2) := Nat.mul_le_mul_left _ (cB_mono (by omega))
    calc (pow2C k).cost + cN (2 ^ k) (2 ^ k) ≤ k * cB (k + 2) + cB (k + 2) := by omega
      _ = (k + 1) * cB (k + 1 + 1) := by ring

/-! ### Lists -/

/-- **A counted map**: the counted function on every element, one more operation per cell. -/
def mapC (f : α → Cnt β) : List α → Cnt (List β)
  | [] => pure []
  | a :: l => do
    let b ← f a
    let bs ← mapC f l
    tick 1
    pure (b :: bs)

/-- **A counted concatenation**: one operation per cell of the first list, and one more. -/
def appendC (l₁ l₂ : List α) : Cnt (List α) := ⟨l₁ ++ l₂, l₁.length + 1⟩

/-- **A counted flat map**: the counted lists of the elements, concatenated. -/
def flatMapC (f : α → Cnt (List β)) : List α → Cnt (List β)
  | [] => pure []
  | a :: l => do
    let b ← f a
    let bs ← flatMapC f l
    appendC b bs

/-- **The counted list `0, 1, …, n − 1`.** -/
def rangeC (n : ℕ) : Cnt (List ℕ) := Exec.rangeC 0 n

/-- **A counted filter**: the counted test on every element, one more operation per cell. -/
def filterC (p : α → Cnt Bool) : List α → Cnt (List α)
  | [] => pure []
  | a :: l => do
    let b ← p a
    let rest ← filterC p l
    tick 1
    pure (if b then a :: rest else rest)

@[simp] lemma mapC_val (f : α → Cnt β) : ∀ l, (mapC f l).val = l.map fun a => (f a).val
  | [] => rfl
  | a :: l => by simp [mapC, mapC_val f l]

@[simp] lemma appendC_val (l₁ l₂ : List α) : (appendC l₁ l₂).val = l₁ ++ l₂ := rfl
@[simp] lemma appendC_cost (l₁ l₂ : List α) : (appendC l₁ l₂).cost = l₁.length + 1 := rfl

@[simp] lemma flatMapC_val (f : α → Cnt (List β)) :
    ∀ l, (flatMapC f l).val = l.flatMap fun a => (f a).val
  | [] => rfl
  | a :: l => by simp [flatMapC, flatMapC_val f l]

@[simp] lemma filterC_val (p : α → Cnt Bool) :
    ∀ l, (filterC p l).val = l.filter fun a => (p a).val
  | [] => rfl
  | a :: l => by
    simp only [filterC, val_bind, val_pure, filterC_val p l, tick, List.filter_cons]

lemma rangeC_val' (n : ℕ) : (Gen.rangeC n).val = List.range n := by
  simp [Gen.rangeC, Exec.rangeC_val, List.range_eq_range']

/-- The cost of a counted map: the costs of the elements and one per cell. -/
lemma mapC_cost (f : α → Cnt β) :
    ∀ l, (mapC f l).cost = (l.map fun a => (f a).cost).sum + l.length
  | [] => rfl
  | a :: l => by
    simp only [mapC, cost_bind, cost_tick, cost_pure, mapC_cost f l, List.map_cons,
      List.sum_cons, List.length_cons]
    ring

lemma mapC_cost_le (f : α → Cnt β) {B : ℕ} (l : List α) (h : ∀ a ∈ l, (f a).cost ≤ B) :
    (mapC f l).cost ≤ l.length * (B + 1) := by
  rw [mapC_cost]
  have : (l.map fun a => (f a).cost).sum ≤ l.length * B := by
    have := List.sum_le_card_nsmul (l.map fun a => (f a).cost) B
      (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact h a ha)
    simpa using this
  rw [Nat.mul_succ]
  omega

/-- The cost of a counted flat map: the costs of the elements, plus the lengths of the pieces and
one per piece for the concatenations. -/
lemma flatMapC_cost (f : α → Cnt (List β)) :
    ∀ l, (flatMapC f l).cost = (l.map fun a => (f a).cost + ((f a).val.length + 1)).sum
  | [] => rfl
  | a :: l => by
    simp only [flatMapC, cost_bind, appendC_cost, flatMapC_cost f l, List.map_cons,
      List.sum_cons]
    ring

lemma filterC_cost (p : α → Cnt Bool) :
    ∀ l, (filterC p l).cost = (l.map fun a => (p a).cost).sum + l.length
  | [] => rfl
  | a :: l => by
    simp only [filterC, cost_bind, cost_tick, cost_pure, filterC_cost p l, List.map_cons,
      List.sum_cons, List.length_cons]
    ring

lemma rangeC_cost_le' {n Z : ℕ} (h : n < 2 ^ Z) : (Gen.rangeC n).cost ≤ n * cB Z := by
  unfold Gen.rangeC
  exact Exec.rangeC_cost_le (by simpa using h)

/-- A uniform bound on a counted flat map: if every element costs at most `B` together with the
concatenation charge (its piece's length and one), the flat map costs at most `|l| B`. -/
lemma flatMapC_cost_le (f : α → Cnt (List β)) {B : ℕ} (l : List α)
    (h : ∀ a ∈ l, (f a).cost + ((f a).val.length + 1) ≤ B) : (flatMapC f l).cost ≤ l.length * B := by
  rw [flatMapC_cost]
  have := List.sum_le_card_nsmul (l.map fun a => (f a).cost + ((f a).val.length + 1)) B
    (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact h a ha)
  simpa using this

/-- A uniform bound on a counted filter. -/
lemma filterC_cost_le (p : α → Cnt Bool) {B : ℕ} (l : List α) (h : ∀ a ∈ l, (p a).cost ≤ B) :
    (filterC p l).cost ≤ l.length * (B + 1) := by
  rw [filterC_cost]
  have := List.sum_le_card_nsmul (l.map fun a => (p a).cost) B
    (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact h a ha)
  simp only [List.length_map, smul_eq_mul] at this
  rw [Nat.mul_succ]
  omega

/-- The length of a counted flat map. -/
lemma length_flatMapC_val (f : α → Cnt (List β)) (l : List α) :
    (flatMapC f l).val.length = (l.map fun a => (f a).val.length).sum := by
  rw [flatMapC_val, List.length_flatMap]

end Gen

end Graded
