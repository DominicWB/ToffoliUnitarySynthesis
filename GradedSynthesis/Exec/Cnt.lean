import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Counted computations

Each computation returns a value together with the number of bit operations charged to it.

* `Cnt α`: a value together with the bit cost of computing it; a monad (`pure` costs nothing,
  `bind` adds the costs), so counted programs are written with `do` (`val_bind`, `cost_bind`).
* `cN a b = 4 (size a + size b + 1)²`: the cost of one operation on two natural numbers;
  `cB Z = 4 (2Z + 1)²` bounds the cost of one operation on numbers below `2^Z` (`cN_le_cB`).
* `tick c`: charge `c` bit operations; `rangeC`, `lenC`: counted loops.

The value theorem of a counted computation recovers its specified result, and the cost
theorem bounds its charge. For the trie and the serialised description see `Exec/Lazy.lean`
and `Exec/Serial.lean`, respectively. The scope of the stage costs is described in
`Compile/LazyOneRun.lean`.
-/

namespace Graded

namespace Exec

universe u

/-- **A value together with the bit cost of computing it.** -/
structure Cnt (α : Type u) where
  val : α
  cost : ℕ

instance : Monad Cnt where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost⟩

@[simp] theorem val_pure {α : Type u} (a : α) : (pure a : Cnt α).val = a := rfl
@[simp] theorem cost_pure {α : Type u} (a : α) : (pure a : Cnt α).cost = 0 := rfl
@[simp] theorem val_bind {α β : Type u} (x : Cnt α) (f : α → Cnt β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] theorem cost_bind {α β : Type u} (x : Cnt α) (f : α → Cnt β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl
@[simp] theorem val_mk {α : Type u} (a : α) (c : ℕ) : (Cnt.mk a c).val = a := rfl
@[simp] theorem cost_mk {α : Type u} (a : α) (c : ℕ) : (Cnt.mk a c).cost = c := rfl

/-- Charge `c` bit operations. -/
def tick (c : ℕ) : Cnt PUnit := ⟨PUnit.unit, c⟩

@[simp] theorem cost_tick (c : ℕ) : (tick c).cost = c := rfl

/-- **The cost of one operation on two natural numbers** (sum, difference, product, quotient,
remainder, comparison): `4 (size a + size b + 1)²`. -/
def cN (a b : ℕ) : ℕ := 4 * (a.size + b.size + 1) ^ 2

/-- The cost of one operation on two numbers below `2^Z`. -/
def cB (Z : ℕ) : ℕ := 4 * (2 * Z + 1) ^ 2

theorem cB_mono {Z Z' : ℕ} (h : Z ≤ Z') : cB Z ≤ cB Z' := by unfold cB; gcongr

theorem cN_le_cB {a b Z : ℕ} (ha : a < 2 ^ Z) (hb : b < 2 ^ Z) : cN a b ≤ cB Z := by
  have h1 := Nat.size_le.2 ha
  have h2 := Nat.size_le.2 hb
  unfold cN cB
  gcongr
  omega

/-- A counted sum. -/
def addN (a b : ℕ) : Cnt ℕ := ⟨a + b, cN a b⟩
/-- A counted comparison. -/
def eqN (a b : ℕ) : Cnt Bool := ⟨decide (a = b), cN a b⟩

@[simp] theorem addN_val (a b : ℕ) : (addN a b).val = a + b := rfl
@[simp] theorem addN_cost (a b : ℕ) : (addN a b).cost = cN a b := rfl

/-- **The counted list `u, u + 1, …, u + m - 1`**: one increment per element. -/
def rangeC : ℕ → ℕ → Cnt (List ℕ)
  | _, 0 => pure []
  | u, m + 1 => do
    let u' ← addN u 1
    let rest ← rangeC u' m
    pure (u :: rest)

theorem rangeC_val : ∀ u m, (rangeC u m).val = List.range' u m
  | _, 0 => rfl
  | u, m + 1 => by
    simp only [rangeC, val_bind, addN_val, val_pure, rangeC_val (u + 1) m, List.range'_succ]

theorem rangeC_cost : ∀ u m, (rangeC u m).cost = ∑ i ∈ Finset.range m, cN (u + i) 1
  | _, 0 => rfl
  | u, m + 1 => by
    simp only [rangeC, cost_bind, addN_cost, cost_pure, addN_val, rangeC_cost (u + 1) m,
      Finset.sum_range_succ', add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show u + 1 + i = u + (i + 1) by ring]

theorem rangeC_cost_le {u m Z : ℕ} (h : u + m < 2 ^ Z) : (rangeC u m).cost ≤ m * cB Z := by
  rw [rangeC_cost]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 : (1 : ℕ) < 2 ^ Z := by omega
  calc ∑ i ∈ Finset.range m, cN (u + i) 1 ≤ ∑ _i ∈ Finset.range m, cB Z :=
        Finset.sum_le_sum fun i hi => cN_le_cB (by have := Finset.mem_range.1 hi; omega) h1
    _ = m * cB Z := by simp

/-- **The length of a list by counting its cells**: one increment per cell. -/
def lenC {α : Type u} (l : List α) : Cnt ℕ := ⟨l.length, ∑ i ∈ Finset.range l.length, cN i 1⟩

@[simp] theorem lenC_val {α : Type u} (l : List α) : (lenC l).val = l.length := rfl

theorem lenC_cost_le {α : Type u} {l : List α} {Z : ℕ} (h : l.length < 2 ^ Z) :
    (lenC l).cost ≤ l.length * cB Z := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hm
  · simp [lenC, h0]
  have h1 : (1 : ℕ) < 2 ^ Z := by omega
  show ∑ i ∈ Finset.range l.length, cN i 1 ≤ _
  calc ∑ i ∈ Finset.range l.length, cN i 1 ≤ ∑ _i ∈ Finset.range l.length, cB Z :=
        Finset.sum_le_sum fun i hi => cN_le_cB (by have := Finset.mem_range.1 hi; omega) h1
    _ = l.length * cB Z := by simp

end Exec

end Graded
