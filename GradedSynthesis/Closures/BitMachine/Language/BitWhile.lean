import Mathlib.Data.Nat.Size
import Mathlib.Data.Finset.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Operations
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `BitWhile`: concrete schoolbook bit-cost operational machine

Deep-embedded imperative machine with exact schoolbook bit-cost accounting and zero arbitrary
Lean-function escapes:

* `Val`: arbitrary-precision integers and finite arrays of values, with positive `Val.bitLen`.
* `Expr`: total arithmetic, bit-shift (clamped, never negative left-shift on `shiftR`), comparison,
  and array expressions, charging conservative schoolbook bit costs determined by the bit lengths of
  the operands and, for a left shift, by the size of the shift (`evalExpr_cost_pos`,
  `bitLen_evalExpr_le`).
* `Stmt r`: finite structured programs (`DetProg := Stmt false`, `RandomProg := Stmt true`).
* Small-step deterministic (`stepDet`, `Runs`, `Runs.bitLen_out_le`) and randomized (`FDist`,
  `stepRand`, `stepN`, `stepN_done_or_cost`, `haltProb`, `termProb`, `probCostGt`, `expectedCost`)
  operational semantics. Every non-halting transition increments `cost` by at least `1`, so
  `probCostGt P inp t` is exact at step `t + 1`, and a positive probability of divergence forces
  `expectedCost = ⊤`.
* Compositional Hoare + Cost + Frame Rules (`DetSpec`, `LVSpec`) and Wald's identity for retry
  loops (`lvSpec_while_wald`, `lvSpec_retry`).
-/

namespace Graded.BitWhile

/-! ### Values and positive bit length -/

/-- Concrete values held in machine registers: arbitrary-precision integers or finite arrays. -/
inductive Val : Type
  | int (z : ℤ)
  | arr (xs : List Val)
  deriving Repr

mutual
/-- Structural decidable equality on `Val`. -/
def Val.decEq : (a b : Val) → Decidable (a = b)
  | .int z₁, .int z₂ =>
      match inferInstanceAs (Decidable (z₁ = z₂)) with
      | isTrue h => isTrue (congrArg Val.int h)
      | isFalse h => isFalse fun heq => h (Val.int.inj heq)
  | .arr xs₁, .arr xs₂ =>
      match Val.listDecEq xs₁ xs₂ with
      | isTrue h => isTrue (congrArg Val.arr h)
      | isFalse h => isFalse fun heq => h (Val.arr.inj heq)
  | .int _, .arr _ => isFalse fun h => Val.noConfusion h
  | .arr _, .int _ => isFalse fun h => Val.noConfusion h

/-- Structural decidable equality on `List Val`. -/
def Val.listDecEq : (xs ys : List Val) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse fun h => List.cons_ne_nil _ _ h.symm
  | _ :: _, [] => isFalse fun h => List.cons_ne_nil _ _ h
  | x :: xs, y :: ys =>
      match Val.decEq x y, Val.listDecEq xs ys with
      | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
      | isFalse hx, _ => isFalse fun h => hx (List.cons.inj h).1
      | _, isFalse hxs => isFalse fun h => hxs (List.cons.inj h).2
end

instance : DecidableEq Val := Val.decEq

mutual
/-- The size of a value (`1 ≤ v.bitLen`): the bits of each integer and of its sign, plus a constant
for each integer and each array. It equals the length of a delimited binary encoding up to a
constant factor. -/
def Val.bitLen : Val → ℕ
  | .int z => z.natAbs.size + 2
  | .arr xs => 1 + Val.listBitLen xs

/-- Sum of `1 + x.bitLen` over a list of values. -/
def Val.listBitLen : List Val → ℕ
  | [] => 0
  | x :: xs => (1 + x.bitLen) + Val.listBitLen xs
end

lemma Val.listBitLen_eq (xs : List Val) :
    Val.listBitLen xs = (xs.map fun x => 1 + x.bitLen).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Val.listBitLen, ih]

@[simp] lemma Val.bitLen_int (z : ℤ) : (Val.int z).bitLen = z.natAbs.size + 2 := rfl

@[simp] lemma Val.bitLen_arr (xs : List Val) :
    (Val.arr xs).bitLen = 1 + (xs.map fun x => 1 + x.bitLen).sum := by
  simp [Val.bitLen, Val.listBitLen_eq]

lemma one_le_bitLen (v : Val) : 1 ≤ v.bitLen := by
  cases v with
  | int z => simp
  | arr xs => simp

lemma Val.bitLen_pos (v : Val) : 0 < v.bitLen :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_bitLen v)

/-- Truthiness of a runtime value (`0` and `[]` are false; nonzero integers and nonempty arrays are
true). -/
def Val.toBool : Val → Bool
  | .int z => decide (z ≠ 0)
  | .arr xs => !xs.isEmpty

@[simp] lemma Val.toBool_int (z : ℤ) : (Val.int z).toBool = decide (z ≠ 0) := rfl
@[simp] lemma Val.toBool_int_zero : (Val.int 0).toBool = false := rfl
@[simp] lemma Val.toBool_int_one : (Val.int 1).toBool = true := rfl

/-! ### Bit-length arithmetic bounds -/

private lemma nat_lt_two_pow_size (n : ℕ) : n < 2 ^ n.size :=
  Nat.size_le.mp le_rfl

private lemma nat_size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le.mpr (lt_of_le_of_lt h (nat_lt_two_pow_size b))

private lemma nat_size_le_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private lemma nat_size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  apply Nat.size_le.mpr
  have ha : a < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (nat_lt_two_pow_size a) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (nat_lt_two_pow_size b) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [pow_succ, mul_two]
  omega

private lemma nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (nat_lt_two_pow_size a) (nat_lt_two_pow_size b)

private lemma nat_size_mul_pow_two_le (a k : ℕ) : (a * 2 ^ k).size ≤ a.size + k := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right (nat_lt_two_pow_size a) (by positivity)

private lemma int_ediv_natAbs_le (z₁ z₂ : ℤ) : (z₁ / z₂).natAbs ≤ z₁.natAbs := by
  cases z₁ with
  | ofNat n =>
    cases z₂ with
    | ofNat m =>
      change (n / m) ≤ n
      exact Nat.div_le_self n m
    | negSucc m =>
      change (Int.negOfNat (n / (m + 1))).natAbs ≤ n
      simp only [Int.natAbs_negOfNat]
      exact Nat.div_le_self n (m + 1)
  | negSucc n =>
    cases z₂ with
    | ofNat m =>
      cases m with
      | zero =>
        change (Int.negSucc n / (0 : ℤ)).natAbs ≤ n + 1
        rw [Int.ediv_zero]
        exact Nat.zero_le _
      | succ m =>
        change (Int.negSucc (n / (m + 1))).natAbs ≤ n + 1
        simp only [Int.natAbs_negSucc]
        exact Nat.add_le_add_right (Nat.div_le_self n (m + 1)) 1
    | negSucc m =>
      change (Int.ofNat (n / (m + 1) + 1)).natAbs ≤ n + 1
      exact Nat.add_le_add_right (Nat.div_le_self n (m + 1)) 1

private lemma int_emod_natAbs_le (z₁ z₂ : ℤ) : (z₁ % z₂).natAbs ≤ max z₁.natAbs z₂.natAbs := by
  by_cases h₂ : z₂ = 0
  · subst h₂; simp
  · have hnn : 0 ≤ z₁ % z₂ := Int.emod_nonneg z₁ h₂
    have hlt : z₁ % z₂ < |z₂| := Int.emod_lt_abs z₁ h₂
    have h1 : ((z₁ % z₂).natAbs : ℤ) < (z₂.natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg hnn, Int.natCast_natAbs]
      exact hlt
    exact le_trans (Nat.le_of_lt (Int.ofNat_lt.mp h1)) (le_max_right _ _)

lemma Val.two_mul_length_add_one_le_bitLen (xs : List Val) :
    2 * xs.length + 1 ≤ (Val.arr xs).bitLen := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := one_le_bitLen x
    simp only [Val.bitLen_arr, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

lemma Val.bitLen_length_le (xs : List Val) :
    (Val.int xs.length).bitLen ≤ (Val.arr xs).bitLen + 1 := by
  have h1 : xs.length.size ≤ xs.length := nat_size_le_self xs.length
  have h2 := Val.two_mul_length_add_one_le_bitLen xs
  simp only [Val.bitLen_int, Int.natAbs_natCast]
  omega

lemma Val.bitLen_getD_le (xs : List Val) (i : ℕ) :
    (xs.getD i (.int 0)).bitLen ≤ (Val.arr xs).bitLen + 1 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, Val.bitLen_arr, List.map_cons, List.sum_cons]
      omega
    | succ j =>
      have h := ih j
      simp only [List.getD_cons_succ, Val.bitLen_arr, List.map_cons, List.sum_cons] at h ⊢
      have hx := one_le_bitLen x
      omega

lemma Val.bitLen_set_le (xs : List Val) (i : ℕ) (v : Val) :
    (Val.arr (xs.set i v)).bitLen ≤ (Val.arr xs).bitLen + v.bitLen := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      have hx := one_le_bitLen x
      simp only [List.set_cons_zero, Val.bitLen_arr, List.map_cons, List.sum_cons]
      omega
    | succ j =>
      have h := ih j
      simp only [List.set_cons_succ, Val.bitLen_arr, List.map_cons, List.sum_cons] at h ⊢
      omega

lemma Val.bitLen_push (xs : List Val) (v : Val) :
    (Val.arr (xs ++ [v])).bitLen = (Val.arr xs).bitLen + v.bitLen + 1 := by
  simp only [Val.bitLen_arr, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil]
  omega

/-! ### Primitive expressions and schoolbook bit cost -/

/-- Total primitive expressions (no arbitrary Lean-function escape). -/
inductive Expr : Type
  | const (z : ℤ)
  | emptyArr
  | var (r : ℕ)
  | add (e₁ e₂ : Expr)
  | sub (e₁ e₂ : Expr)
  | mul (e₁ e₂ : Expr)
  | div (e₁ e₂ : Expr)
  | mod (e₁ e₂ : Expr)
  | shiftL (e₁ e₂ : Expr)
  | shiftR (e₁ e₂ : Expr)
  | eq (e₁ e₂ : Expr)
  | le (e₁ e₂ : Expr)
  | get (a i : Expr)
  | set (a i v : Expr)
  | push (a v : Expr)
  | len (a : Expr)
  deriving DecidableEq, Repr

/-- Total expression evaluation returning `(value, bitCost)`. -/
def evalExpr (env : ℕ → Val) : Expr → Val × ℕ
  | .const z => (.int z, z.natAbs.size + 2)
  | .emptyArr => (.arr [], 1)
  | .var r => (env r, (env r).bitLen)
  | .add e₁ e₂ =>
      let (v₁, c₁) := evalExpr env e₁
      let (v₂, c₂) := evalExpr env e₂
      let cost := c₁ + c₂ + v₁.bitLen + v₂.bitLen
      match v₁, v₂ with
      | .int z₁, .int z₂ => (.int (z₁ + z₂), cost)
      | _, _ => (.int 0, cost)
  | .sub e₁ e₂ =>
      let (v₁, c₁) := evalExpr env e₁
      let (v₂, c₂) := evalExpr env e₂
      let cost := c₁ + c₂ + v₁.bitLen + v₂.bitLen
      match v₁, v₂ with
      | .int z₁, .int z₂ => (.int (z₁ - z₂), cost)
      | _, _ => (.int 0, cost)
  | .mul e₁ e₂ =>
      let (v₁, c₁) := evalExpr env e₁
      let (v₂, c₂) := evalExpr env e₂
      let cost := c₁ + c₂ + v₁.bitLen * v₂.bitLen
      match v₁, v₂ with
      | .int z₁, .int z₂ => (.int (z₁ * z₂), cost)
      | _, _ => (.int 0, cost)
  | .div e₁ e₂ =>
      let (v₁, c₁) := evalExpr env e₁
      let (v₂, c₂) := evalExpr env e₂
      let cost := c₁ + c₂ + v₁.bitLen * v₂.bitLen
      match v₁, v₂ with
      | .int z₁, .int z₂ => (.int (z₁ / z₂), cost)
      | _, _ => (.int 0, cost)
  | .mod e₁ e₂ =>
      let (v₁, c₁) := evalExpr env e₁
      let (v₂, c₂) := evalExpr env e₂
      let cost := c₁ + c₂ + v₁.bitLen * v₂.bitLen
      match v₁, v₂ with
      | .int z₁, .int z₂ => (.int (z₁ % z₂), cost)
      | _, _ => (.int 0, cost)
  | .shiftL e₁ e₂ =>
      let (v₁, c₁) := evalExpr env e₁
      let (v₂, c₂) := evalExpr env e₂
      match v₁, v₂ with
      | .int z₁, .int z₂ =>
          let k := z₂.toNat
          (.int (z₁ * ((2 : ℤ) ^ k)), c₁ + c₂ + v₁.bitLen + k + 1)
      | _, _ =>
          (.int 0, c₁ + c₂ + v₁.bitLen + v₂.bitLen + 1)
  | .shiftR e₁ e₂ =>
      let (v₁, c₁) := evalExpr env e₁
      let (v₂, c₂) := evalExpr env e₂
      let cost := c₁ + c₂ + v₁.bitLen + v₂.bitLen
      match v₁, v₂ with
      | .int z₁, .int z₂ =>
          let k := z₂.toNat
          (.int (z₁ / ((2 : ℤ) ^ k)), cost)
      | _, _ => (.int 0, cost)
  | .eq e₁ e₂ =>
      let (v₁, c₁) := evalExpr env e₁
      let (v₂, c₂) := evalExpr env e₂
      (if v₁ = v₂ then .int 1 else .int 0, c₁ + c₂ + v₁.bitLen + v₂.bitLen)
  | .le e₁ e₂ =>
      let (v₁, c₁) := evalExpr env e₁
      let (v₂, c₂) := evalExpr env e₂
      let cost := c₁ + c₂ + v₁.bitLen + v₂.bitLen
      match v₁, v₂ with
      | .int z₁, .int z₂ => (if z₁ ≤ z₂ then .int 1 else .int 0, cost)
      | _, _ => (.int 0, cost)
  | .get a i =>
      let (v₁, c₁) := evalExpr env a
      let (v₂, c₂) := evalExpr env i
      let cost := c₁ + c₂ + v₁.bitLen + v₂.bitLen
      match v₁, v₂ with
      | .arr xs, .int z₂ => (xs.getD z₂.toNat (.int 0), cost)
      | _, _ => (.int 0, cost)
  | .set a i v =>
      let (v₁, c₁) := evalExpr env a
      let (v₂, c₂) := evalExpr env i
      let (v₃, c₃) := evalExpr env v
      let cost := c₁ + c₂ + c₃ + v₁.bitLen + v₂.bitLen + v₃.bitLen
      match v₁, v₂ with
      | .arr xs, .int z₂ => (.arr (xs.set z₂.toNat v₃), cost)
      | _, _ => (v₁, cost)
  | .push a v =>
      let (v₁, c₁) := evalExpr env a
      let (v₂, c₂) := evalExpr env v
      let cost := c₁ + c₂ + v₁.bitLen + v₂.bitLen
      match v₁ with
      | .arr xs => (.arr (xs ++ [v₂]), cost)
      | _ => (.arr [v₂], cost)
  | .len a =>
      let (v₁, c₁) := evalExpr env a
      let cost := c₁ + v₁.bitLen
      match v₁ with
      | .arr xs => (.int xs.length, cost)
      | _ => (.int 0, cost)

lemma evalExpr_cost_pos (env : ℕ → Val) (e : Expr) : 1 ≤ (evalExpr env e).2 := by
  induction e with
  | const z => simp [evalExpr]
  | emptyArr => simp [evalExpr]
  | var r => exact one_le_bitLen (env r)
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr]
      cases h₁ : (evalExpr env e₁).1 <;> cases h₂ : (evalExpr env e₂).1 <;> dsimp <;> omega
  | sub e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr]
      cases h₁ : (evalExpr env e₁).1 <;> cases h₂ : (evalExpr env e₂).1 <;> dsimp <;> omega
  | mul e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr]
      cases h₁ : (evalExpr env e₁).1 <;> cases h₂ : (evalExpr env e₂).1 <;> dsimp <;> omega
  | div e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr]
      cases h₁ : (evalExpr env e₁).1 <;> cases h₂ : (evalExpr env e₂).1 <;> dsimp <;> omega
  | mod e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr]
      cases h₁ : (evalExpr env e₁).1 <;> cases h₂ : (evalExpr env e₂).1 <;> dsimp <;> omega
  | shiftL e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr]
      cases h₁ : (evalExpr env e₁).1 <;> cases h₂ : (evalExpr env e₂).1 <;> dsimp <;> omega
  | shiftR e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr]
      cases h₁ : (evalExpr env e₁).1 <;> cases h₂ : (evalExpr env e₂).1 <;> dsimp <;> omega
  | eq e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr]
      omega
  | le e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr]
      cases h₁ : (evalExpr env e₁).1 <;> cases h₂ : (evalExpr env e₂).1 <;> dsimp <;> omega
  | get a i ih₁ ih₂ =>
      simp only [evalExpr]
      cases h₁ : (evalExpr env a).1 <;> cases h₂ : (evalExpr env i).1 <;> dsimp <;> omega
  | set a i v ih₁ ih₂ ih₃ =>
      simp only [evalExpr]
      cases h₁ : (evalExpr env a).1 <;> cases h₂ : (evalExpr env i).1 <;> dsimp <;> omega
  | push a v ih₁ ih₂ =>
      simp only [evalExpr]
      cases h₁ : (evalExpr env a).1 <;> dsimp <;> omega
  | len a ih₁ =>
      simp only [evalExpr]
      cases h₁ : (evalExpr env a).1 <;> dsimp <;> omega

/-- Anti-blowup theorem for expressions: the bit length of every evaluated expression is bounded
above by its own bit cost. -/
theorem bitLen_evalExpr_le (env : ℕ → Val) (e : Expr) :
    (evalExpr env e).1.bitLen ≤ (evalExpr env e).2 := by
  cases e with
  | const z => simp [evalExpr]
  | emptyArr => simp [evalExpr]
  | var r => simp [evalExpr]
  | add e₁ e₂ =>
      have hc₁ := evalExpr_cost_pos env e₁
      have hc₂ := evalExpr_cost_pos env e₂
      simp only [evalExpr]
      rcases h₁ : evalExpr env e₁ with ⟨v₁, c₁⟩
      rcases h₂ : evalExpr env e₂ with ⟨v₂, c₂⟩
      rw [h₁] at hc₁; rw [h₂] at hc₂
      have hb₁ := one_le_bitLen v₁
      have hb₂ := one_le_bitLen v₂
      cases v₁ with
      | int z₁ =>
        cases v₂ with
        | int z₂ =>
          dsimp
          have h1 : (z₁ + z₂).natAbs.size ≤ max z₁.natAbs.size z₂.natAbs.size + 1 :=
            le_trans (nat_size_mono (Int.natAbs_add_le z₁ z₂))
              (nat_size_add_le z₁.natAbs z₂.natAbs)
          omega
        | arr xs₂ => dsimp; omega
      | arr xs₁ => dsimp; omega
  | sub e₁ e₂ =>
      have hc₁ := evalExpr_cost_pos env e₁
      have hc₂ := evalExpr_cost_pos env e₂
      simp only [evalExpr]
      rcases h₁ : evalExpr env e₁ with ⟨v₁, c₁⟩
      rcases h₂ : evalExpr env e₂ with ⟨v₂, c₂⟩
      rw [h₁] at hc₁; rw [h₂] at hc₂
      have hb₁ := one_le_bitLen v₁
      have hb₂ := one_le_bitLen v₂
      cases v₁ with
      | int z₁ =>
        cases v₂ with
        | int z₂ =>
          dsimp
          have hsub : (z₁ - z₂).natAbs ≤ z₁.natAbs + z₂.natAbs := by
            simpa [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le z₁ (-z₂)
          have h1 : (z₁ - z₂).natAbs.size ≤ max z₁.natAbs.size z₂.natAbs.size + 1 :=
            le_trans (nat_size_mono hsub) (nat_size_add_le z₁.natAbs z₂.natAbs)
          omega
        | arr xs₂ => dsimp; omega
      | arr xs₁ => dsimp; omega
  | mul e₁ e₂ =>
      have hc₁ := evalExpr_cost_pos env e₁
      have hc₂ := evalExpr_cost_pos env e₂
      simp only [evalExpr]
      rcases h₁ : evalExpr env e₁ with ⟨v₁, c₁⟩
      rcases h₂ : evalExpr env e₂ with ⟨v₂, c₂⟩
      rw [h₁] at hc₁; rw [h₂] at hc₂
      have hb₁ := one_le_bitLen v₁
      have hb₂ := one_le_bitLen v₂
      cases v₁ with
      | int z₁ =>
        cases v₂ with
        | int z₂ =>
          dsimp
          have h1 : (z₁ * z₂).natAbs.size ≤ z₁.natAbs.size + z₂.natAbs.size := by
            rw [Int.natAbs_mul]; exact nat_size_mul_le z₁.natAbs z₂.natAbs
          nlinarith
        | arr xs₂ => dsimp; nlinarith
      | arr xs₁ => dsimp; nlinarith
  | div e₁ e₂ =>
      have hc₁ := evalExpr_cost_pos env e₁
      have hc₂ := evalExpr_cost_pos env e₂
      simp only [evalExpr]
      rcases h₁ : evalExpr env e₁ with ⟨v₁, c₁⟩
      rcases h₂ : evalExpr env e₂ with ⟨v₂, c₂⟩
      rw [h₁] at hc₁; rw [h₂] at hc₂
      have hb₁ := one_le_bitLen v₁
      have hb₂ := one_le_bitLen v₂
      cases v₁ with
      | int z₁ =>
        cases v₂ with
        | int z₂ =>
          dsimp
          have h1 : (z₁ / z₂).natAbs.size ≤ z₁.natAbs.size :=
            nat_size_mono (int_ediv_natAbs_le z₁ z₂)
          nlinarith
        | arr xs₂ => dsimp; nlinarith
      | arr xs₁ => dsimp; nlinarith
  | mod e₁ e₂ =>
      have hc₁ := evalExpr_cost_pos env e₁
      have hc₂ := evalExpr_cost_pos env e₂
      simp only [evalExpr]
      rcases h₁ : evalExpr env e₁ with ⟨v₁, c₁⟩
      rcases h₂ : evalExpr env e₂ with ⟨v₂, c₂⟩
      rw [h₁] at hc₁; rw [h₂] at hc₂
      have hb₁ := one_le_bitLen v₁
      have hb₂ := one_le_bitLen v₂
      cases v₁ with
      | int z₁ =>
        cases v₂ with
        | int z₂ =>
          dsimp
          have h1 : (z₁ % z₂).natAbs.size ≤ max z₁.natAbs.size z₂.natAbs.size := by
            have hle := int_emod_natAbs_le z₁ z₂
            rcases le_max_iff.mp hle with h | h
            · exact le_trans (nat_size_mono h) (le_max_left _ _)
            · exact le_trans (nat_size_mono h) (le_max_right _ _)
          have hmax : max z₁.natAbs.size z₂.natAbs.size ≤ z₁.natAbs.size + z₂.natAbs.size := by
            omega
          nlinarith
        | arr xs₂ => dsimp; nlinarith
      | arr xs₁ => dsimp; nlinarith
  | shiftL e₁ e₂ =>
      have hc₁ := evalExpr_cost_pos env e₁
      have hc₂ := evalExpr_cost_pos env e₂
      simp only [evalExpr]
      rcases h₁ : evalExpr env e₁ with ⟨v₁, c₁⟩
      rcases h₂ : evalExpr env e₂ with ⟨v₂, c₂⟩
      rw [h₁] at hc₁; rw [h₂] at hc₂
      have hb₁ := one_le_bitLen v₁
      have hb₂ := one_le_bitLen v₂
      cases v₁ with
      | int z₁ =>
        cases v₂ with
        | int z₂ =>
          dsimp
          have hna : (z₁ * (2 : ℤ) ^ z₂.toNat).natAbs = z₁.natAbs * 2 ^ z₂.toNat := by
            rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
          have h1 : (z₁ * (2 : ℤ) ^ z₂.toNat).natAbs.size ≤ z₁.natAbs.size + z₂.toNat := by
            rw [hna]; exact nat_size_mul_pow_two_le z₁.natAbs z₂.toNat
          omega
        | arr xs₂ => dsimp; omega
      | arr xs₁ => dsimp; omega
  | shiftR e₁ e₂ =>
      have hc₁ := evalExpr_cost_pos env e₁
      have hc₂ := evalExpr_cost_pos env e₂
      simp only [evalExpr]
      rcases h₁ : evalExpr env e₁ with ⟨v₁, c₁⟩
      rcases h₂ : evalExpr env e₂ with ⟨v₂, c₂⟩
      rw [h₁] at hc₁; rw [h₂] at hc₂
      have hb₁ := one_le_bitLen v₁
      have hb₂ := one_le_bitLen v₂
      cases v₁ with
      | int z₁ =>
        cases v₂ with
        | int z₂ =>
          dsimp
          have h1 : (z₁ / (2 : ℤ) ^ z₂.toNat).natAbs.size ≤ z₁.natAbs.size :=
            nat_size_mono (int_ediv_natAbs_le z₁ ((2 : ℤ) ^ z₂.toNat))
          omega
        | arr xs₂ => dsimp; omega
      | arr xs₁ => dsimp; omega
  | eq e₁ e₂ =>
      have hc₁ := evalExpr_cost_pos env e₁
      have hc₂ := evalExpr_cost_pos env e₂
      simp only [evalExpr]
      rcases h₁ : evalExpr env e₁ with ⟨v₁, c₁⟩
      rcases h₂ : evalExpr env e₂ with ⟨v₂, c₂⟩
      rw [h₁] at hc₁; rw [h₂] at hc₂
      have hb₁ := one_le_bitLen v₁
      have hb₂ := one_le_bitLen v₂
      dsimp
      split_ifs
      · change (1 : ℕ).size + 2 ≤ _; have : (1 : ℕ).size = 1 := by decide
        omega
      · simp only [Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]; omega
  | le e₁ e₂ =>
      have hc₁ := evalExpr_cost_pos env e₁
      have hc₂ := evalExpr_cost_pos env e₂
      simp only [evalExpr]
      rcases h₁ : evalExpr env e₁ with ⟨v₁, c₁⟩
      rcases h₂ : evalExpr env e₂ with ⟨v₂, c₂⟩
      rw [h₁] at hc₁; rw [h₂] at hc₂
      have hb₁ := one_le_bitLen v₁
      have hb₂ := one_le_bitLen v₂
      cases v₁ with
      | int z₁ =>
        cases v₂ with
        | int z₂ =>
          dsimp
          split_ifs
          · change (1 : ℕ).size + 2 ≤ _; have : (1 : ℕ).size = 1 := by decide
            omega
          · simp only [Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]; omega
        | arr xs₂ => dsimp; omega
      | arr xs₁ => dsimp; omega
  | get a i =>
      have hc₁ := evalExpr_cost_pos env a
      have hc₂ := evalExpr_cost_pos env i
      simp only [evalExpr]
      rcases h₁ : evalExpr env a with ⟨v₁, c₁⟩
      rcases h₂ : evalExpr env i with ⟨v₂, c₂⟩
      rw [h₁] at hc₁; rw [h₂] at hc₂
      have hb₁ := one_le_bitLen v₁
      have hb₂ := one_le_bitLen v₂
      cases v₁ with
      | arr xs =>
        cases v₂ with
        | int z₂ =>
          dsimp
          have hget := Val.bitLen_getD_le xs z₂.toNat
          omega
        | arr xs₂ => dsimp; omega
      | int z₁ => dsimp; omega
  | set a i v =>
      have hc₁ := evalExpr_cost_pos env a
      have hc₂ := evalExpr_cost_pos env i
      have hc₃ := evalExpr_cost_pos env v
      simp only [evalExpr]
      rcases h₁ : evalExpr env a with ⟨v₁, c₁⟩
      rcases h₂ : evalExpr env i with ⟨v₂, c₂⟩
      rcases h₃ : evalExpr env v with ⟨v₃, c₃⟩
      rw [h₁] at hc₁; rw [h₂] at hc₂; rw [h₃] at hc₃
      cases v₁ with
      | arr xs =>
        cases v₂ with
        | int z₂ =>
          dsimp
          have hset := Val.bitLen_set_le xs z₂.toNat v₃
          omega
        | arr xs₂ => dsimp; omega
      | int z₁ => dsimp; omega
  | push a v =>
      have hc₁ := evalExpr_cost_pos env a
      have hc₂ := evalExpr_cost_pos env v
      simp only [evalExpr]
      rcases h₁ : evalExpr env a with ⟨v₁, c₁⟩
      rcases h₂ : evalExpr env v with ⟨v₂, c₂⟩
      rw [h₁] at hc₁; rw [h₂] at hc₂
      have hb₁ := one_le_bitLen v₁
      cases v₁ with
      | arr xs =>
        dsimp
        rw [Val.bitLen_push]
        omega
      | int z₁ =>
        dsimp
        simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
  | len a =>
      have hc₁ := evalExpr_cost_pos env a
      simp only [evalExpr]
      rcases h₁ : evalExpr env a with ⟨v₁, c₁⟩
      rw [h₁] at hc₁
      have hb₁ := one_le_bitLen v₁
      cases v₁ with
      | arr xs =>
        dsimp
        have hlen := Val.bitLen_length_le xs
        simp only [Val.bitLen_int, Int.natAbs_natCast] at hlen
        omega
      | int z₁ =>
        dsimp
        omega

/-! ### Statements, registers, and configurations -/

/-- Finite structured imperative programs. `r = false` is strictly deterministic; `r = true`
allows uniform fair coin flips (`coin dst`). -/
inductive Stmt : Bool → Type
  | skip {r : Bool} : Stmt r
  | assign {r : Bool} (dst : ℕ) (e : Expr) : Stmt r
  | seq {r : Bool} (s₁ s₂ : Stmt r) : Stmt r
  | ite {r : Bool} (cond : Expr) (t f : Stmt r) : Stmt r
  | while {r : Bool} (cond : Expr) (body : Stmt r) : Stmt r
  | coin {r : Bool} (dst : ℕ) (h : r = true) : Stmt r

/-- Strictly deterministic programs. -/
abbrev DetProg := Stmt false

/-- Randomized (Las Vegas) programs with fair coin flips. -/
abbrev RandomProg := Stmt true

/-- Lift a deterministic program to a randomized program. -/
def Stmt.lift : DetProg → RandomProg
  | .skip => .skip
  | .assign dst e => .assign dst e
  | .seq s₁ s₂ => .seq s₁.lift s₂.lift
  | .ite cond t f => .ite cond t.lift f.lift
  | .while cond body => .while cond body.lift
  | .coin _ h => nomatch h

/-- Finite set of all registers that a statement may write to. -/
def Stmt.mods {r : Bool} : Stmt r → Finset ℕ
  | .skip => ∅
  | .assign dst _ => {dst}
  | .seq s₁ s₂ => s₁.mods ∪ s₂.mods
  | .ite _ t f => t.mods ∪ f.mods
  | .while _ body => body.mods
  | .coin dst _ => {dst}

@[simp] lemma Stmt.mods_lift (P : DetProg) : P.lift.mods = P.mods := by
  induction P with
  | skip => rfl
  | assign _ _ => rfl
  | seq s₁ s₂ ih₁ ih₂ => simp [Stmt.lift, Stmt.mods, ih₁, ih₂]
  | ite _ t f iht ihf => simp [Stmt.lift, Stmt.mods, iht, ihf]
  | «while» _ b ih => simp [Stmt.lift, Stmt.mods, ih]
  | coin _ h => nomatch h

/-- Union of `Stmt.mods` across a continuation stack. -/
def listMods {r : Bool} : List (Stmt r) → Finset ℕ
  | [] => ∅
  | s :: rest => s.mods ∪ listMods rest

@[simp] lemma listMods_nil {r : Bool} : listMods ([] : List (Stmt r)) = ∅ := rfl
@[simp] lemma listMods_cons {r : Bool} (s : Stmt r) (rest : List (Stmt r)) :
    listMods (s :: rest) = s.mods ∪ listMods rest := rfl
@[simp] lemma listMods_singleton {r : Bool} (s : Stmt r) : listMods [s] = s.mods := by simp

/-- Register update at a single register index. -/
def envSet (env : ℕ → Val) (dst : ℕ) (v : Val) (r : ℕ) : Val :=
  if r = dst then v else env r

@[simp] lemma envSet_self (env : ℕ → Val) (dst : ℕ) (v : Val) :
    envSet env dst v dst = v := by simp [envSet]

@[simp] lemma envSet_ne (env : ℕ → Val) {dst r : ℕ} (h : r ≠ dst) (v : Val) :
    envSet env dst v r = env r := by simp [envSet, h]

/-- Small-step machine configuration. -/
structure Cfg (r : Bool) where
  env : ℕ → Val
  todo : List (Stmt r)
  cost : ℕ

/-- A configuration is halted iff its statement stack is empty. -/
def Cfg.done {r : Bool} (c : Cfg r) : Prop := c.todo = []

instance {r : Bool} (c : Cfg r) : Decidable c.done :=
  inferInstanceAs (Decidable (c.todo = []))

/-- Shift the accumulated cost of a configuration by `d`. -/
def Cfg.addCost {r : Bool} (d : ℕ) (c : Cfg r) : Cfg r :=
  ⟨c.env, c.todo, c.cost + d⟩

/-- Append a continuation stack `rest` below the current stack. -/
def Cfg.pushTodo {r : Bool} (rest : List (Stmt r)) (c : Cfg r) : Cfg r :=
  ⟨c.env, c.todo ++ rest, c.cost⟩

/-- Lift a deterministic configuration to a randomized configuration. -/
def Cfg.lift (c : Cfg false) : Cfg true :=
  ⟨c.env, c.todo.map Stmt.lift, c.cost⟩

/-- Initial register bank: register `0` holds the input `inp`, all other registers hold `0`. -/
def initEnv (inp : Val) (r : ℕ) : Val :=
  if r = 0 then inp else .int 0

/-- Initial machine configuration for running `P` on `inp`. -/
def initCfg {r : Bool} (P : Stmt r) (inp : Val) : Cfg r :=
  ⟨initEnv inp, [P], 0⟩

@[simp] lemma initCfg_lift (P : DetProg) (inp : Val) :
    (initCfg P inp).lift = initCfg P.lift inp := rfl

/-! ### Deterministic small-step semantics and `Runs` -/

/-- One deterministic small-step transition. Halted configurations are fixed points; every
non-halting transition increments `cost` by at least `1`. -/
def stepDet (c : Cfg false) : Cfg false :=
  match c.todo with
  | [] => c
  | .skip :: rest => ⟨c.env, rest, c.cost + 1⟩
  | .assign dst e :: rest =>
      let (v, ce) := evalExpr c.env e
      ⟨envSet c.env dst v, rest, c.cost + ce⟩
  | .seq s₁ s₂ :: rest => ⟨c.env, s₁ :: s₂ :: rest, c.cost + 1⟩
  | .ite cond t f :: rest =>
      let (v, ce) := evalExpr c.env cond
      ⟨c.env, (if v.toBool then t else f) :: rest, c.cost + ce⟩
  | .while cond body :: rest =>
      let (v, ce) := evalExpr c.env cond
      if v.toBool then
        ⟨c.env, body :: .while cond body :: rest, c.cost + ce⟩
      else
        ⟨c.env, rest, c.cost + ce⟩
  | .coin _ h :: _ => nomatch h

lemma stepDet_done {c : Cfg false} (hc : c.done) : stepDet c = c := by
  cases c with
  | mk env todo cost =>
    change todo = [] at hc
    subst hc
    rfl

lemma stepDet_iter_done (n : ℕ) {c : Cfg false} (hc : c.done) :
    stepDet^[n] c = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, stepDet_done hc]

lemma stepDet_cost_strict (c : Cfg false) (hc : ¬ c.done) :
    c.cost + 1 ≤ (stepDet c).cost := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil => exact absurd rfl hc
    | cons s rest =>
      cases s with
      | skip => simp [stepDet]
      | assign dst e =>
        simp only [stepDet]
        have := evalExpr_cost_pos env e
        omega
      | seq s₁ s₂ => simp [stepDet]
      | ite cond t f =>
        simp only [stepDet]
        have := evalExpr_cost_pos env cond
        omega
      | «while» cond body =>
        simp only [stepDet]
        have := evalExpr_cost_pos env cond
        split_ifs <;> dsimp <;> omega
      | coin _ h => nomatch h

lemma stepDet_cost_mono (c : Cfg false) : c.cost ≤ (stepDet c).cost := by
  by_cases hc : c.done
  · rw [stepDet_done hc]
  · exact le_trans (Nat.le_succ _) (stepDet_cost_strict c hc)

lemma stepDet_addCost (d : ℕ) (c : Cfg false) :
    stepDet (c.addCost d) = (stepDet c).addCost d := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil => rfl
    | cons s rest =>
      cases s with
      | skip => simp [stepDet, Cfg.addCost]; omega
      | assign dst e => simp [stepDet, Cfg.addCost]; omega
      | seq s₁ s₂ => simp [stepDet, Cfg.addCost]; omega
      | ite cond t f => simp [stepDet, Cfg.addCost]; omega
      | «while» cond body =>
        simp only [stepDet, Cfg.addCost]
        split_ifs <;> simp <;> omega
      | coin _ h => nomatch h

lemma stepDet_iter_addCost (n d : ℕ) (c : Cfg false) :
    stepDet^[n] (c.addCost d) = (stepDet^[n] c).addCost d := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepDet_addCost, ih]

lemma stepDet_pushTodo {c : Cfg false} (hc : ¬ c.done) (rest : List DetProg) :
    stepDet (c.pushTodo rest) = (stepDet c).pushTodo rest := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil => exact absurd rfl hc
    | cons s tail =>
      cases s with
      | skip => rfl
      | assign dst e => rfl
      | seq s₁ s₂ => rfl
      | ite cond t f => rfl
      | «while» cond body =>
        simp only [stepDet, Cfg.pushTodo, List.cons_append]
        split_ifs <;> rfl
      | coin _ h => nomatch h

/-- If `c` reaches a halted state in `n` steps, then pushing a continuation `rest` reaches
`⟨finalEnv, rest, finalCost⟩` in at most `n` steps. -/
lemma stepDet_iter_pushTodo {n : ℕ} {c : Cfg false} {rest : List DetProg}
    (hd : (stepDet^[n] c).done) :
    ∃ m ≤ n, stepDet^[m] (c.pushTodo rest) = (stepDet^[n] c).pushTodo rest := by
  induction n generalizing c with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    by_cases hc : c.done
    · rw [stepDet_iter_done (n + 1) hc]
      exact ⟨0, Nat.zero_le _, rfl⟩
    · rw [Function.iterate_succ_apply] at hd ⊢
      obtain ⟨m, hm, hstep⟩ := ih hd
      refine ⟨m + 1, Nat.add_le_add_right hm 1, ?_⟩
      rw [Function.iterate_succ_apply, stepDet_pushTodo hc, hstep]

lemma stepDet_mods_and_frame (c : Cfg false) :
    listMods (stepDet c).todo ⊆ listMods c.todo ∧
    ∀ r, r ∉ listMods c.todo → (stepDet c).env r = c.env r := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil => exact ⟨Finset.Subset.refl _, fun _ _ => rfl⟩
    | cons s rest =>
      cases s with
      | skip =>
        refine ⟨?_, fun _ _ => rfl⟩
        simp [stepDet, Stmt.mods]
      | assign dst e =>
        refine ⟨?_, ?_⟩
        · simp [stepDet, Stmt.mods]
        · intro r hr
          simp only [listMods_cons, Stmt.mods, Finset.mem_union, Finset.mem_singleton, not_or] at hr
          simp [stepDet, envSet_ne _ hr.1]
      | seq s₁ s₂ =>
        refine ⟨?_, fun _ _ => rfl⟩
        simp [stepDet, Stmt.mods, Finset.union_assoc]
      | ite cond t f =>
        refine ⟨?_, fun _ _ => rfl⟩
        simp only [stepDet, listMods_cons, Stmt.mods]
        split_ifs
        · intro x hx
          simp only [Finset.mem_union] at hx ⊢
          tauto
        · intro x hx
          simp only [Finset.mem_union] at hx ⊢
          tauto
      | «while» cond body =>
        refine ⟨?_, ?_⟩
        · simp only [stepDet, listMods_cons, Stmt.mods]
          split_ifs
          · intro x hx
            simp only [listMods_cons, Stmt.mods, Finset.mem_union] at hx ⊢
            tauto
          · intro x hx
            simp only [Finset.mem_union] at hx ⊢
            tauto
        · intro r _
          simp only [stepDet]
          split_ifs <;> rfl
      | coin _ h => nomatch h

lemma stepDet_iter_frame (n : ℕ) (c : Cfg false) :
    listMods (stepDet^[n] c).todo ⊆ listMods c.todo ∧
    ∀ r, r ∉ listMods c.todo → (stepDet^[n] c).env r = c.env r := by
  induction n with
  | zero => exact ⟨Finset.Subset.refl _, fun _ _ => rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := stepDet_mods_and_frame (stepDet^[n] c)
    refine ⟨Finset.Subset.trans hstep.1 ih.1, fun r hr => ?_⟩
    have hr' : r ∉ listMods (stepDet^[n] c).todo := fun h => hr (ih.1 h)
    rw [hstep.2 r hr', ih.2 r hr]

lemma stepDet_bitLen_invariant (M : ℕ) (c : Cfg false)
    (hinv : ∀ r, (c.env r).bitLen ≤ M + c.cost) :
    ∀ r, ((stepDet c).env r).bitLen ≤ M + (stepDet c).cost := by
  cases c with
  | mk env todo cost =>
    dsimp at hinv
    cases todo with
    | nil => exact hinv
    | cons s rest =>
      cases s with
      | skip =>
        intro r; simp only [stepDet]; exact le_trans (hinv r) (by omega)
      | assign dst e =>
        intro r
        simp only [stepDet]
        by_cases hr : r = dst
        · subst hr
          simp only [envSet_self]
          have he := bitLen_evalExpr_le env e
          omega
        · simp only [envSet_ne _ hr]
          exact le_trans (hinv r) (by omega)
      | seq s₁ s₂ =>
        intro r; simp only [stepDet]; exact le_trans (hinv r) (by omega)
      | ite cond t f =>
        intro r; simp only [stepDet]; exact le_trans (hinv r) (by omega)
      | «while» cond body =>
        intro r; simp only [stepDet]; split_ifs <;> (dsimp; exact le_trans (hinv r) (by omega))
      | coin _ h => nomatch h

lemma stepDet_iter_bitLen_invariant (n M : ℕ) (c : Cfg false)
    (hinv : ∀ r, (c.env r).bitLen ≤ M + c.cost) :
    ∀ r, ((stepDet^[n] c).env r).bitLen ≤ M + (stepDet^[n] c).cost := by
  induction n with
  | zero => exact hinv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact stepDet_bitLen_invariant M _ ih

/-- Deterministic execution relation: `P` on input `inp` halts with register `1` equal to `out`
in at most `B` bit operations. -/
def Runs (P : DetProg) (inp out : Val) (B : ℕ) : Prop :=
  ∃ n, let c := stepDet^[n] (initCfg P inp)
    c.done ∧ c.env 1 = out ∧ c.cost ≤ B

lemma Runs.mono {P : DetProg} {inp out : Val} {B B' : ℕ}
    (h : Runs P inp out B) (hB : B ≤ B') : Runs P inp out B' := by
  rcases h with ⟨n, hd, hout, hcost⟩
  exact ⟨n, hd, hout, le_trans hcost hB⟩

lemma Runs.cost_pos {P : DetProg} {inp out : Val} {B : ℕ} (h : Runs P inp out B) : 1 ≤ B := by
  rcases h with ⟨n, hd, _, hcost⟩
  cases n with
  | zero =>
    change [P] = [] at hd
    exact absurd hd (List.cons_ne_nil _ _)
  | succ n =>
    have h1 : 1 ≤ (stepDet (initCfg P inp)).cost :=
      stepDet_cost_strict (initCfg P inp) (by simp [Cfg.done, initCfg])
    have hmono : ∀ m (c : Cfg false), c.cost ≤ (stepDet^[m] c).cost := by
      intro m
      induction m with
      | zero => intro c; exact le_rfl
      | succ m ih =>
        intro c
        rw [Function.iterate_succ_apply']
        exact le_trans (ih c) (stepDet_cost_mono _)
    rw [Function.iterate_succ_apply] at hcost
    exact le_trans (le_trans h1 (hmono n _)) hcost

/-- Anti-blowup theorem for deterministic runs: output bit length is linearly bounded by input
bit length plus bit cost. -/
theorem Runs.bitLen_out_le_tight {P : DetProg} {inp out : Val} {B : ℕ}
    (h : Runs P inp out B) : out.bitLen ≤ inp.bitLen + 2 * B := by
  have hB : 1 ≤ B := h.cost_pos
  rcases h with ⟨n, _, hout, hcost⟩
  have hinit : ∀ r, ((initCfg P inp).env r).bitLen ≤ max inp.bitLen 2 + (initCfg P inp).cost := by
    intro r
    simp only [initCfg, initEnv]
    split_ifs
    · exact le_trans (le_max_left inp.bitLen 2) (by omega)
    · simp only [Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]
      exact le_trans (le_max_right inp.bitLen 2) (by omega)
  have hinv := stepDet_iter_bitLen_invariant n (max inp.bitLen 2) (initCfg P inp) hinit 1
  rw [hout] at hinv
  have hinp := one_le_bitLen inp
  omega

theorem Runs.bitLen_out_le {P : DetProg} {inp out : Val} {B : ℕ}
    (h : Runs P inp out B) : out.bitLen ≤ inp.bitLen + 4 * B :=
  le_trans h.bitLen_out_le_tight (by omega)

/-! ### Deterministic Hoare + Cost + Frame Rules (`DetSpec`) -/

/-- Deterministic Hoare + cost + register-frame specification. -/
def DetSpec (P : DetProg) (Pre : (ℕ → Val) → Prop)
    (Post : (ℕ → Val) → (ℕ → Val) → Prop) (B : (ℕ → Val) → ℕ) : Prop :=
  ∀ env, Pre env →
    ∃ n, let c := stepDet^[n] ⟨env, [P], 0⟩
      c.done ∧ Post env c.env ∧ (∀ r ∉ P.mods, c.env r = env r) ∧ c.cost ≤ B env

theorem detSpec_skip (Pre : (ℕ → Val) → Prop) :
    DetSpec .skip Pre (fun env env' => env' = env) (fun _ => 1) := by
  intro env _
  exact ⟨1, rfl, rfl, fun _ _ => rfl, le_rfl⟩

theorem detSpec_assign (dst : ℕ) (e : Expr) (Pre : (ℕ → Val) → Prop) :
    DetSpec (.assign dst e) Pre
      (fun env env' => env' = envSet env dst (evalExpr env e).1)
      (fun env => (evalExpr env e).2) := by
  intro env _
  refine ⟨1, ?_, ?_, ?_, ?_⟩
  · simp [stepDet, Cfg.done]
  · simp [stepDet]
  · intro r hr
    simp only [Stmt.mods, Finset.mem_singleton] at hr
    simp [stepDet, envSet_ne _ hr]
  · simp [stepDet]

theorem detSpec_weaken {P : DetProg}
    {Pre Pre' : (ℕ → Val) → Prop}
    {Post Post' : (ℕ → Val) → (ℕ → Val) → Prop}
    {B B' : (ℕ → Val) → ℕ}
    (h : DetSpec P Pre Post B)
    (hPre : ∀ env, Pre' env → Pre env)
    (hPost : ∀ env env', Pre' env → Post env env' → (∀ r ∉ P.mods, env' r = env r) →
      Post' env env')
    (hB : ∀ env, Pre' env → B env ≤ B' env) :
    DetSpec P Pre' Post' B' := by
  intro env hP'
  obtain ⟨n, hd, hpost, hfr, hcost⟩ := h env (hPre env hP')
  exact ⟨n, hd, hPost env _ hP' hpost hfr, hfr, le_trans hcost (hB env hP')⟩

theorem detSpec_frame {P : DetProg}
    {Pre : (ℕ → Val) → Prop} {Post : (ℕ → Val) → (ℕ → Val) → Prop} {B : (ℕ → Val) → ℕ}
    {F : (ℕ → Val) → Prop}
    (h : DetSpec P Pre Post B)
    (hF : ∀ env env', (∀ r ∉ P.mods, env' r = env r) → F env → F env') :
    DetSpec P (fun env => Pre env ∧ F env) (fun env env' => Post env env' ∧ F env') B :=
  detSpec_weaken h (fun _ hp => hp.1) (fun env env' hp hpost hfr => ⟨hpost, hF env env' hfr hp.2⟩)
    (fun _ _ => le_rfl)

theorem detSpec_seq {s₁ s₂ : DetProg}
    {Pre₁ Pre₂ : (ℕ → Val) → Prop}
    {Post₁ Post₂ Post : (ℕ → Val) → (ℕ → Val) → Prop}
    {B₁ B₂ B : (ℕ → Val) → ℕ}
    (h₁ : DetSpec s₁ Pre₁ Post₁ B₁)
    (h₂ : DetSpec s₂ Pre₂ Post₂ B₂)
    (hMid : ∀ env env₁, Pre₁ env → Post₁ env env₁ → (∀ r ∉ s₁.mods, env₁ r = env r) → Pre₂ env₁)
    (hPost : ∀ env env₁ env₂, Pre₁ env → Post₁ env env₁ → Post₂ env₁ env₂ →
      (∀ r ∉ s₁.mods, env₁ r = env r) → (∀ r ∉ s₂.mods, env₂ r = env₁ r) → Post env env₂)
    (hCost : ∀ env env₁, Pre₁ env → Post₁ env env₁ → (∀ r ∉ s₁.mods, env₁ r = env r) →
      1 + B₁ env + B₂ env₁ ≤ B env) :
    DetSpec (.seq s₁ s₂) Pre₁ Post B := by
  intro env hP₁
  obtain ⟨n₁, hd₁, hp₁, hfr₁, hc₁⟩ := h₁ env hP₁
  set c₁ := stepDet^[n₁] ⟨env, [s₁], 0⟩
  have hP₂ : Pre₂ c₁.env := hMid env c₁.env hP₁ hp₁ hfr₁
  obtain ⟨n₂, hd₂, hp₂, hfr₂, hc₂⟩ := h₂ c₁.env hP₂
  set c₂ := stepDet^[n₂] ⟨c₁.env, [s₂], 0⟩
  obtain ⟨m₁, _, hm₁⟩ := stepDet_iter_pushTodo (c := ⟨env, [s₁], 0⟩) (rest := [s₂]) hd₁
  have hstep0 : stepDet ⟨env, [.seq s₁ s₂], 0⟩ = (Cfg.pushTodo [s₂] ⟨env, [s₁], 0⟩).addCost 1 := rfl
  have hmidCfg : stepDet^[m₁ + 1] ⟨env, [.seq s₁ s₂], 0⟩ =
      (⟨c₁.env, [s₂], 0⟩ : Cfg false).addCost (c₁.cost + 1) := by
    rw [Function.iterate_succ_apply, hstep0, stepDet_iter_addCost, hm₁]
    change (c₁.pushTodo [s₂]).addCost 1 = _
    cases hc₁_eq : c₁ with
    | mk env₁ todo₁ cost₁ =>
      rw [hc₁_eq] at hd₁
      change todo₁ = [] at hd₁
      subst hd₁
      simp [Cfg.pushTodo, Cfg.addCost]
  refine ⟨n₂ + (m₁ + 1), ?_, ?_, ?_, ?_⟩
  · rw [Function.iterate_add_apply, hmidCfg, stepDet_iter_addCost]
    exact hd₂
  · rw [Function.iterate_add_apply, hmidCfg, stepDet_iter_addCost]
    exact hPost env c₁.env c₂.env hP₁ hp₁ hp₂ hfr₁ hfr₂
  · intro r hr
    have hfr := (stepDet_iter_frame (n₂ + (m₁ + 1)) ⟨env, [.seq s₁ s₂], 0⟩).2 r
    simp only [listMods_singleton] at hfr
    exact hfr hr
  · rw [Function.iterate_add_apply, hmidCfg, stepDet_iter_addCost]
    change c₂.cost + (c₁.cost + 1) ≤ B env
    have hb := hCost env c₁.env hP₁ hp₁ hfr₁
    omega

theorem detSpec_ite {cond : Expr} {t f : DetProg}
    {Pre : (ℕ → Val) → Prop} {Post : (ℕ → Val) → (ℕ → Val) → Prop}
    {Bt Bf : (ℕ → Val) → ℕ}
    (ht : DetSpec t (fun env => Pre env ∧ (evalExpr env cond).1.toBool = true) Post Bt)
    (hf : DetSpec f (fun env => Pre env ∧ (evalExpr env cond).1.toBool = false) Post Bf) :
    DetSpec (.ite cond t f) Pre Post
      (fun env => (evalExpr env cond).2 + if (evalExpr env cond).1.toBool then Bt env else Bf env) := by
  intro env hP
  cases hb : (evalExpr env cond).1.toBool
  · obtain ⟨n, hd, hp, _, hc⟩ := hf env ⟨hP, hb⟩
    refine ⟨n + 1, ?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      have hs : stepDet ⟨env, [.ite cond t f], 0⟩ =
          (⟨env, [f], 0⟩ : Cfg false).addCost (evalExpr env cond).2 := by
        simp [stepDet, hb, Cfg.addCost]
      rw [hs, stepDet_iter_addCost]
      exact hd
    · rw [Function.iterate_succ_apply]
      have hs : stepDet ⟨env, [.ite cond t f], 0⟩ =
          (⟨env, [f], 0⟩ : Cfg false).addCost (evalExpr env cond).2 := by
        simp [stepDet, hb, Cfg.addCost]
      rw [hs, stepDet_iter_addCost]
      exact hp
    · intro r hr
      have hfr := (stepDet_iter_frame (n + 1) ⟨env, [.ite cond t f], 0⟩).2 r
      simp only [listMods_singleton] at hfr
      exact hfr hr
    · rw [Function.iterate_succ_apply]
      have hs : stepDet ⟨env, [.ite cond t f], 0⟩ =
          (⟨env, [f], 0⟩ : Cfg false).addCost (evalExpr env cond).2 := by
        simp [stepDet, hb, Cfg.addCost]
      rw [hs, stepDet_iter_addCost]
      change (stepDet^[n] ⟨env, [f], 0⟩).cost + (evalExpr env cond).2 ≤ _
      dsimp only
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  · obtain ⟨n, hd, hp, _, hc⟩ := ht env ⟨hP, hb⟩
    refine ⟨n + 1, ?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      have hs : stepDet ⟨env, [.ite cond t f], 0⟩ =
          (⟨env, [t], 0⟩ : Cfg false).addCost (evalExpr env cond).2 := by
        simp [stepDet, hb, Cfg.addCost]
      rw [hs, stepDet_iter_addCost]
      exact hd
    · rw [Function.iterate_succ_apply]
      have hs : stepDet ⟨env, [.ite cond t f], 0⟩ =
          (⟨env, [t], 0⟩ : Cfg false).addCost (evalExpr env cond).2 := by
        simp [stepDet, hb, Cfg.addCost]
      rw [hs, stepDet_iter_addCost]
      exact hp
    · intro r hr
      have hfr := (stepDet_iter_frame (n + 1) ⟨env, [.ite cond t f], 0⟩).2 r
      simp only [listMods_singleton] at hfr
      exact hfr hr
    · rw [Function.iterate_succ_apply]
      have hs : stepDet ⟨env, [.ite cond t f], 0⟩ =
          (⟨env, [t], 0⟩ : Cfg false).addCost (evalExpr env cond).2 := by
        simp [stepDet, hb, Cfg.addCost]
      rw [hs, stepDet_iter_addCost]
      change (stepDet^[n] ⟨env, [t], 0⟩).cost + (evalExpr env cond).2 ≤ _
      dsimp only
      rw [hb]
      simp only [↓reduceIte]
      omega

/-- Deterministic `while` rule with variant `V` and potential cost bound `Φ`. -/
theorem detSpec_while (cond : Expr) (body : DetProg)
    (Inv : (ℕ → Val) → Prop) (V : (ℕ → Val) → ℕ)
    (B_body : (ℕ → Val) → ℕ) (Φ : (ℕ → Val) → ℕ)
    (hBody : DetSpec body (fun env => Inv env ∧ (evalExpr env cond).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env ∧
        (evalExpr env cond).2 + B_body env + Φ env' ≤ Φ env) B_body)
    (hExit : ∀ env, Inv env → (evalExpr env cond).1.toBool = false →
      (evalExpr env cond).2 ≤ Φ env) :
    DetSpec (.while cond body) Inv
      (fun _ env' => Inv env' ∧ (evalExpr env' cond).1.toBool = false) Φ := by
  suffices h : ∀ v env, Inv env → V env = v →
      ∃ n, let c := stepDet^[n] ⟨env, [.while cond body], 0⟩
        c.done ∧ (Inv c.env ∧ (evalExpr c.env cond).1.toBool = false) ∧
        (∀ r ∉ (Stmt.while cond body).mods, c.env r = env r) ∧ c.cost ≤ Φ env by
    intro env hI
    exact h (V env) env hI rfl
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro env hI hV
    cases hb : (evalExpr env cond).1.toBool
    · refine ⟨1, ?_, ?_, ?_, ?_⟩
      · simp [stepDet, hb, Cfg.done]
      · simp [stepDet, hb, hI]
      · intro r _; simp [stepDet, hb]
      · simp only [Function.iterate_one, stepDet, hb, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact hExit env hI hb
    · obtain ⟨n₁, hd₁, ⟨hI₁, hlt₁, hpot₁⟩, _, hc₁⟩ := hBody env ⟨hI, hb⟩
      set c₁ := stepDet^[n₁] ⟨env, [body], 0⟩
      have hlt' : V c₁.env < v := by rw [← hV]; exact hlt₁
      obtain ⟨n₂, hd₂, hp₂, _, hc₂⟩ := ih (V c₁.env) hlt' c₁.env hI₁ rfl
      obtain ⟨m₁, _, hm₁⟩ :=
        stepDet_iter_pushTodo (c := ⟨env, [body], 0⟩) (rest := [.while cond body]) hd₁
      have hstep0 : stepDet ⟨env, [.while cond body], 0⟩ =
          (Cfg.pushTodo [.while cond body] ⟨env, [body], 0⟩).addCost (evalExpr env cond).2 := by
        simp [stepDet, hb, Cfg.pushTodo, Cfg.addCost]
      have hmid : stepDet^[m₁ + 1] ⟨env, [.while cond body], 0⟩ =
          (⟨c₁.env, [.while cond body], 0⟩ : Cfg false).addCost
            (c₁.cost + (evalExpr env cond).2) := by
        rw [Function.iterate_succ_apply, hstep0, stepDet_iter_addCost, hm₁]
        change (c₁.pushTodo [.while cond body]).addCost (evalExpr env cond).2 = _
        cases hc₁_eq : c₁ with
        | mk env₁ todo₁ cost₁ =>
          rw [hc₁_eq] at hd₁
          change todo₁ = [] at hd₁
          subst hd₁
          simp [Cfg.pushTodo, Cfg.addCost]
      refine ⟨n₂ + (m₁ + 1), ?_, ?_, ?_, ?_⟩
      · rw [Function.iterate_add_apply, hmid, stepDet_iter_addCost]
        exact hd₂
      · rw [Function.iterate_add_apply, hmid, stepDet_iter_addCost]
        exact hp₂
      · intro r hr
        have hfr := (stepDet_iter_frame (n₂ + (m₁ + 1)) ⟨env, [.while cond body], 0⟩).2 r
        simp only [listMods_singleton] at hfr
        exact hfr hr
      · rw [Function.iterate_add_apply, hmid, stepDet_iter_addCost]
        change (stepDet^[n₂] ⟨c₁.env, [.while cond body], 0⟩).cost +
          (c₁.cost + (evalExpr env cond).2) ≤ Φ env
        omega

/-- Uniform per-iteration cost corollary of `detSpec_while`. -/
theorem detSpec_while_uniform (cond : Expr) (body : DetProg)
    (Inv : (ℕ → Val) → Prop) (V : (ℕ → Val) → ℕ)
    (B_body : (ℕ → Val) → ℕ) (stepBound exitBound : ℕ)
    (hBody : DetSpec body (fun env => Inv env ∧ (evalExpr env cond).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env) B_body)
    (hStep : ∀ env, Inv env → (evalExpr env cond).1.toBool = true →
      (evalExpr env cond).2 + B_body env ≤ stepBound)
    (hExit : ∀ env, Inv env → (evalExpr env cond).1.toBool = false →
      (evalExpr env cond).2 ≤ exitBound) :
    DetSpec (.while cond body) Inv
      (fun _ env' => Inv env' ∧ (evalExpr env' cond).1.toBool = false)
      (fun env => V env * stepBound + exitBound) := by
  refine detSpec_while cond body Inv V B_body (fun env => V env * stepBound + exitBound)
    (detSpec_weaken hBody (fun _ h => h) ?_ (fun _ _ => le_rfl))
    (fun env hI hf => le_trans (hExit env hI hf) (Nat.le_add_left _ _))
  intro env env' ⟨hI, ht⟩ ⟨hI', hlt⟩ _
  refine ⟨hI', hlt, ?_⟩
  have hs := hStep env hI ht
  have hmul : (V env' + 1) * stepBound ≤ V env * stepBound :=
    Nat.mul_le_mul_right stepBound hlt
  rw [Nat.add_mul, one_mul] at hmul
  omega

theorem detSpec_to_runs {P : DetProg} {Pre : (ℕ → Val) → Prop}
    {Post : (ℕ → Val) → (ℕ → Val) → Prop} {B : (ℕ → Val) → ℕ}
    {inp out : Val} {B₀ : ℕ}
    (h : DetSpec P Pre Post B)
    (hPre : Pre (initEnv inp))
    (hOut : ∀ env', Post (initEnv inp) env' → (∀ r ∉ P.mods, env' r = initEnv inp r) →
      env' 1 = out)
    (hB : B (initEnv inp) ≤ B₀) :
    Runs P inp out B₀ := by
  obtain ⟨n, hd, hp, hfr, hc⟩ := h (initEnv inp) hPre
  exact ⟨n, hd, hOut _ hp hfr, le_trans hc hB⟩

/-! ### Lightweight finite-support distributions `FDist` (zero `Fintype` needed) -/

/-- A finite-support discrete probability distribution on an arbitrary type `α`. -/
structure FDist (α : Type*) where
  entries : List (α × ℝ)
  nonneg : ∀ p ∈ entries, 0 ≤ p.2
  sum_one : (entries.map Prod.snd).sum = 1

namespace FDist

/-- Point mass at `a`. -/
def dirac {α : Type*} (a : α) : FDist α where
  entries := [(a, 1)]
  nonneg p hp := by
    simp only [List.mem_singleton] at hp
    rw [hp]; norm_num
  sum_one := by simp

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Fair coin between `a` and `b`. -/
noncomputable def coin {α : Type*} (a b : α) : FDist α where
  entries := [(a, 1 / 2), (b, 1 / 2)]
  nonneg p hp := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  sum_one := by norm_num

/-- Pushforward of a distribution along `f`. -/
def map {α β : Type*} (f : α → β) (μ : FDist α) : FDist β where
  entries := μ.entries.map fun p => (f p.1, p.2)
  nonneg p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact μ.nonneg q hq
  sum_one := by
    simpa [List.map_map, Function.comp_def] using μ.sum_one

/-- Monadic bind of a distribution with a kernel. -/
def bind {α β : Type*} (μ : FDist α) (κ : α → FDist β) : FDist β where
  entries := μ.entries.flatMap fun p => (κ p.1).entries.map fun q => (q.1, p.2 * q.2)
  nonneg r hr := by
    obtain ⟨p, hp, hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
    exact mul_nonneg (μ.nonneg p hp) ((κ p.1).nonneg q hq)
  sum_one := by
    rw [List.map_flatMap, list_sum_flatMap]
    have hinner : ∀ p ∈ μ.entries,
        (((κ p.1).entries.map fun q => (q.1, p.2 * q.2)).map Prod.snd).sum = p.2 := by
      intro p _
      rw [List.map_map]
      have hmul : (List.map (fun q : β × ℝ => p.2 * q.2) (κ p.1).entries).sum =
          p.2 * ((κ p.1).entries.map Prod.snd).sum := by
        induction (κ p.1).entries with
        | nil => simp
        | cons q qs ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, mul_add]
      simpa [Function.comp_def, (κ p.1).sum_one] using hmul
    have hmap : (μ.entries.map fun p =>
        (((κ p.1).entries.map fun q => (q.1, p.2 * q.2)).map Prod.snd).sum) =
        μ.entries.map Prod.snd :=
      List.map_congr_left hinner
    rw [hmap]
    exact μ.sum_one

/-- Support predicate: `a` occurs with strictly positive weight. -/
def inSupp {α : Type*} (μ : FDist α) (a : α) : Prop :=
  ∃ p ∈ μ.entries, p.1 = a ∧ 0 < p.2

/-- Real expectation under `μ`. -/
def E {α : Type*} (μ : FDist α) (f : α → ℝ) : ℝ :=
  (μ.entries.map fun p => p.2 * f p.1).sum

/-- Probability of an arbitrary predicate `P` under `μ`. -/
noncomputable def prob {α : Type*} (μ : FDist α) (P : α → Prop) : ℝ := by
  classical exact (μ.entries.map fun p => if P p.1 then p.2 else 0).sum

lemma prob_eq_sum {α : Type*} (μ : FDist α) (P : α → Prop) [DecidablePred P] :
    μ.prob P = (μ.entries.map fun p => if P p.1 then p.2 else 0).sum := by
  unfold prob
  congr 1
  refine List.map_congr_left fun p _ => ?_
  by_cases h : P p.1 <;> simp [h]

/-- Extended nonnegative real (`ENNReal`) expectation under `μ`. -/
noncomputable def E_enn {α : Type*} (μ : FDist α) (f : α → ENNReal) : ENNReal :=
  (μ.entries.map fun p => ENNReal.ofReal p.2 * f p.1).sum

lemma inSupp_dirac {α : Type*} (a b : α) : (dirac a).inSupp b ↔ b = a := by
  simp only [inSupp, dirac, List.mem_singleton]
  constructor
  · rintro ⟨p, rfl, h1, _⟩; exact h1.symm
  · intro h; subst h; exact ⟨(b, 1), rfl, rfl, by norm_num⟩

lemma inSupp_coin {α : Type*} (a b c : α) : (coin a b).inSupp c ↔ c = a ∨ c = b := by
  simp only [inSupp, coin, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨p, rfl | rfl, h1, _⟩
    · left; exact h1.symm
    · right; exact h1.symm
  · rintro (h | h) <;> subst h
    · exact ⟨(c, 1 / 2), Or.inl rfl, rfl, by norm_num⟩
    · exact ⟨(c, 1 / 2), Or.inr rfl, rfl, by norm_num⟩

lemma inSupp_map {α β : Type*} (f : α → β) (μ : FDist α) (b : β) :
    (μ.map f).inSupp b ↔ ∃ a, μ.inSupp a ∧ f a = b := by
  simp only [inSupp, map, List.mem_map]
  constructor
  · rintro ⟨p, ⟨q, hq, rfl⟩, h1, h2⟩
    exact ⟨q.1, ⟨q, hq, rfl, h2⟩, h1⟩
  · rintro ⟨a, ⟨q, hq, rfl, h2⟩, rfl⟩
    exact ⟨(f q.1, q.2), ⟨q, hq, rfl⟩, rfl, h2⟩

lemma inSupp_bind {α β : Type*} (μ : FDist α) (κ : α → FDist β) (b : β) :
    (μ.bind κ).inSupp b ↔ ∃ a, μ.inSupp a ∧ (κ a).inSupp b := by
  simp only [inSupp, bind, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨r, ⟨p, hp, q, hq, rfl⟩, h1, h2⟩
    have hp0 := μ.nonneg p hp
    have hq0 := (κ p.1).nonneg q hq
    have hppos : 0 < p.2 := by
      by_contra h
      have hpeq : p.2 = 0 := le_antisymm (not_lt.mp h) hp0
      rw [hpeq, zero_mul] at h2
      exact lt_irrefl 0 h2
    have hqpos : 0 < q.2 := by
      by_contra h
      have hqeq : q.2 = 0 := le_antisymm (not_lt.mp h) hq0
      rw [hqeq, mul_zero] at h2
      exact lt_irrefl 0 h2
    exact ⟨p.1, ⟨p, hp, rfl, hppos⟩, ⟨q, hq, h1, hqpos⟩⟩
  · rintro ⟨a, ⟨p, hp, rfl, hppos⟩, ⟨q, hq, h1, hqpos⟩⟩
    exact ⟨(q.1, p.2 * q.2), ⟨p, hp, q, hq, rfl⟩, h1, mul_pos hppos hqpos⟩

lemma prob_eq_E {α : Type*} (μ : FDist α) (P : α → Prop) :
    μ.prob P = by classical exact μ.E (fun a => if P a then 1 else 0) := by
  classical
  rw [prob_eq_sum]
  unfold E
  congr 1
  refine List.map_congr_left fun p _ => ?_
  by_cases h : P p.1 <;> simp [h]

lemma prob_nonneg {α : Type*} (μ : FDist α) (P : α → Prop) : 0 ≤ μ.prob P := by
  classical
  unfold prob
  exact List.sum_nonneg fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    split_ifs
    · exact μ.nonneg p hp
    · exact le_rfl

lemma prob_le_one {α : Type*} (μ : FDist α) (P : α → Prop) : μ.prob P ≤ 1 := by
  classical
  rw [← μ.sum_one]
  unfold prob
  have h : ∀ l : List (α × ℝ), (∀ p ∈ l, 0 ≤ p.2) →
      (l.map fun p => if P p.1 then p.2 else 0).sum ≤ (l.map Prod.snd).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp := hl p (List.mem_cons_self ..)
      have hps := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      split_ifs <;> linarith
  exact h μ.entries μ.nonneg

lemma prob_add_not {α : Type*} (μ : FDist α) (P : α → Prop) :
    μ.prob P + μ.prob (fun a => ¬ P a) = 1 := by
  classical
  rw [← μ.sum_one, prob_eq_sum, prob_eq_sum]
  have h : ∀ l : List (α × ℝ),
      (l.map fun p => if P p.1 then p.2 else 0).sum +
      (l.map fun p => if ¬ P p.1 then p.2 else 0).sum = (l.map Prod.snd).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons]
      by_cases hp : P p.1
      · rw [if_pos hp, if_neg (not_not.mpr hp)]; linarith
      · rw [if_neg hp, if_pos hp]; linarith
  exact h μ.entries

lemma prob_mono {α : Type*} (μ : FDist α) {P Q : α → Prop}
    (h : ∀ a, μ.inSupp a → P a → Q a) : μ.prob P ≤ μ.prob Q := by
  classical
  unfold prob
  have hlist : ∀ l : List (α × ℝ), (∀ p ∈ l, 0 ≤ p.2) →
      (∀ p ∈ l, 0 < p.2 → P p.1 → Q p.1) →
      (l.map fun p => if P p.1 then p.2 else 0).sum ≤
      (l.map fun p => if Q p.1 then p.2 else 0).sum := by
    intro l hnn himp
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp0 := hnn p (List.mem_cons_self ..)
      have hps := ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
        (fun q hq => himp q (List.mem_cons_of_mem _ hq))
      by_cases hP : P p.1
      · by_cases hppos : 0 < p.2
        · have hQ := himp p (List.mem_cons_self ..) hppos hP
          simp only [hP, hQ, ↓reduceIte]
          linarith
        · have hpeq : p.2 = 0 := le_antisymm (not_lt.mp hppos) hp0
          simp only [hpeq, ite_self]
          linarith
      · simp only [hP, ↓reduceIte]
        split_ifs <;> linarith
  exact hlist μ.entries μ.nonneg (fun p hp hpos => h p.1 ⟨p, hp, rfl, hpos⟩)

lemma prob_congr {α : Type*} (μ : FDist α) {P Q : α → Prop}
    (h : ∀ a, μ.inSupp a → (P a ↔ Q a)) : μ.prob P = μ.prob Q :=
  le_antisymm (μ.prob_mono fun a ha => (h a ha).mp) (μ.prob_mono fun a ha => (h a ha).mpr)

lemma prob_union_le {α : Type*} (μ : FDist α) (P Q : α → Prop) :
    μ.prob (fun a => P a ∨ Q a) ≤ μ.prob P + μ.prob Q := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum]
  have hlist : ∀ l : List (α × ℝ), (∀ p ∈ l, 0 ≤ p.2) →
      (l.map fun p => if P p.1 ∨ Q p.1 then p.2 else 0).sum ≤
      (l.map fun p => if P p.1 then p.2 else 0).sum +
      (l.map fun p => if Q p.1 then p.2 else 0).sum := by
    intro l hnn
    induction l with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons]
      have hp0 := hnn p (List.mem_cons_self ..)
      have hps := ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
      by_cases hP : P p.1 <;> by_cases hQ : Q p.1 <;> simp only [hP, hQ, or_true, true_or,
        or_false, false_or, ↓reduceIte] <;> linarith
  exact hlist μ.entries μ.nonneg

lemma prob_dirac {α : Type*} (a : α) (P : α → Prop) :
    (dirac a).prob P = by classical exact if P a then 1 else 0 := by
  classical
  rw [prob_eq_sum]
  simp [dirac]

lemma prob_bind {α β : Type*} (μ : FDist α) (κ : α → FDist β) (P : β → Prop) :
    (μ.bind κ).prob P = μ.E (fun a => (κ a).prob P) := by
  classical
  rw [prob_eq_sum]
  unfold E bind
  rw [List.map_flatMap, list_sum_flatMap]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  dsimp only
  rw [List.map_map, prob_eq_sum]
  have hmul : ∀ l : List (β × ℝ),
      (l.map fun q => if P q.1 then p.2 * q.2 else 0).sum =
      p.2 * (l.map fun q => if P q.1 then q.2 else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons q qs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
      split_ifs <;> ring
  simpa [Function.comp_def] using hmul (κ p.1).entries

lemma E_congr {α : Type*} (μ : FDist α) {f g : α → ℝ}
    (h : ∀ a, μ.inSupp a → f a = g a) : μ.E f = μ.E g := by
  unfold E
  have hlist : ∀ l : List (α × ℝ), (∀ p ∈ l, 0 ≤ p.2) →
      (∀ p ∈ l, 0 < p.2 → f p.1 = g p.1) →
      (l.map fun p => p.2 * f p.1).sum = (l.map fun p => p.2 * g p.1).sum := by
    intro l hnn hfg
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp0 := hnn p (List.mem_cons_self ..)
      have hps := ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
        (fun q hq => hfg q (List.mem_cons_of_mem _ hq))
      by_cases hppos : 0 < p.2
      · rw [hfg p (List.mem_cons_self ..) hppos, hps]
      · have hpeq : p.2 = 0 := le_antisymm (not_lt.mp hppos) hp0
        rw [hpeq, zero_mul, zero_mul, hps]
  exact hlist μ.entries μ.nonneg (fun p hp hpos => h p.1 ⟨p, hp, rfl, hpos⟩)

lemma E_mono {α : Type*} (μ : FDist α) {f g : α → ℝ}
    (h : ∀ a, μ.inSupp a → f a ≤ g a) : μ.E f ≤ μ.E g := by
  unfold E
  have hlist : ∀ l : List (α × ℝ), (∀ p ∈ l, 0 ≤ p.2) →
      (∀ p ∈ l, 0 < p.2 → f p.1 ≤ g p.1) →
      (l.map fun p => p.2 * f p.1).sum ≤ (l.map fun p => p.2 * g p.1).sum := by
    intro l hnn hfg
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp0 := hnn p (List.mem_cons_self ..)
      have hps := ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
        (fun q hq => hfg q (List.mem_cons_of_mem _ hq))
      by_cases hppos : 0 < p.2
      · have := mul_le_mul_of_nonneg_left (hfg p (List.mem_cons_self ..) hppos) hp0
        linarith
      · have hpeq : p.2 = 0 := le_antisymm (not_lt.mp hppos) hp0
        rw [hpeq, zero_mul, zero_mul]
        linarith
  exact hlist μ.entries μ.nonneg (fun p hp hpos => h p.1 ⟨p, hp, rfl, hpos⟩)

lemma E_enn_dirac {α : Type*} (a : α) (f : α → ENNReal) :
    (dirac a).E_enn f = f a := by
  simp [E_enn, dirac]

lemma E_enn_coin {α : Type*} (a b : α) (f : α → ENNReal) :
    (coin a b).E_enn f = ENNReal.ofReal (1 / 2) * f a + ENNReal.ofReal (1 / 2) * f b := by
  simp [E_enn, coin]

lemma E_enn_map {α β : Type*} (g : α → β) (μ : FDist α) (f : β → ENNReal) :
    (μ.map g).E_enn f = μ.E_enn (f ∘ g) := by
  simp [E_enn, map, List.map_map, Function.comp_def]

lemma E_enn_bind {α β : Type*} (μ : FDist α) (κ : α → FDist β) (f : β → ENNReal) :
    (μ.bind κ).E_enn f = μ.E_enn (fun a => (κ a).E_enn f) := by
  unfold E_enn bind
  rw [List.map_flatMap, list_sum_flatMap]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [List.map_map]
  have hp0 := μ.nonneg p hp
  have hmul : ∀ l : List (β × ℝ),
      (l.map fun q => ENNReal.ofReal (p.2 * q.2) * f q.1).sum =
      ENNReal.ofReal p.2 * (l.map fun q => ENNReal.ofReal q.2 * f q.1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons q qs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
        ENNReal.ofReal_mul hp0, mul_assoc, mul_add]
  simpa [Function.comp_def] using hmul (κ p.1).entries

lemma E_enn_const {α : Type*} (μ : FDist α) (c : ENNReal) :
    μ.E_enn (fun _ => c) = c := by
  unfold E_enn
  have hlist : ∀ l : List (α × ℝ), (∀ p ∈ l, 0 ≤ p.2) →
      (l.map fun p => ENNReal.ofReal p.2 * c).sum =
      ENNReal.ofReal (l.map Prod.snd).sum * c := by
    intro l hnn
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp0 := hnn p (List.mem_cons_self ..)
      have hps0 : 0 ≤ (ps.map Prod.snd).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          exact hnn q (List.mem_cons_of_mem _ hq)
      rw [ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq)),
        ENNReal.ofReal_add hp0 hps0, add_mul]
  rw [hlist μ.entries μ.nonneg, μ.sum_one, ENNReal.ofReal_one, one_mul]

lemma E_enn_add {α : Type*} (μ : FDist α) (f g : α → ENNReal) :
    μ.E_enn (fun a => f a + g a) = μ.E_enn f + μ.E_enn g := by
  unfold E_enn
  have hlist : ∀ l : List (α × ℝ),
      (l.map fun p => ENNReal.ofReal p.2 * (f p.1 + g p.1)).sum =
      (l.map fun p => ENNReal.ofReal p.2 * f p.1).sum +
      (l.map fun p => ENNReal.ofReal p.2 * g p.1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, ih, mul_add]
      ac_rfl
  exact hlist μ.entries

lemma E_enn_const_mul {α : Type*} (μ : FDist α) (c : ENNReal) (f : α → ENNReal) :
    μ.E_enn (fun a => c * f a) = c * μ.E_enn f := by
  unfold E_enn
  have hlist : ∀ l : List (α × ℝ),
      (l.map fun p => ENNReal.ofReal p.2 * (c * f p.1)).sum =
      c * (l.map fun p => ENNReal.ofReal p.2 * f p.1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, mul_add, mul_left_comm]
  exact hlist μ.entries

lemma E_enn_mono {α : Type*} (μ : FDist α) {f g : α → ENNReal}
    (h : ∀ a, μ.inSupp a → f a ≤ g a) : μ.E_enn f ≤ μ.E_enn g := by
  unfold E_enn
  have hlist : ∀ l : List (α × ℝ), (∀ p ∈ l, 0 ≤ p.2) →
      (∀ p ∈ l, 0 < p.2 → f p.1 ≤ g p.1) →
      (l.map fun p => ENNReal.ofReal p.2 * f p.1).sum ≤
      (l.map fun p => ENNReal.ofReal p.2 * g p.1).sum := by
    intro l hnn hfg
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp0 := hnn p (List.mem_cons_self ..)
      have hps := ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
        (fun q hq => hfg q (List.mem_cons_of_mem _ hq))
      by_cases hppos : 0 < p.2
      · exact add_le_add (mul_le_mul_left' (hfg p (List.mem_cons_self ..) hppos) _) hps
      · have hpeq : p.2 = 0 := le_antisymm (not_lt.mp hppos) hp0
        simp only [hpeq, ENNReal.ofReal_zero, zero_mul, zero_add]
        exact hps
  exact hlist μ.entries μ.nonneg (fun p hp hpos => h p.1 ⟨p, hp, rfl, hpos⟩)

lemma E_enn_congr {α : Type*} (μ : FDist α) {f g : α → ENNReal}
    (h : ∀ a, μ.inSupp a → f a = g a) : μ.E_enn f = μ.E_enn g :=
  le_antisymm (μ.E_enn_mono fun a ha => (h a ha).le) (μ.E_enn_mono fun a ha => (h a ha).ge)

lemma E_enn_indicator {α : Type*} (μ : FDist α) (P : α → Prop) :
    μ.E_enn (fun a => by classical exact if P a then 1 else 0) = ENNReal.ofReal (μ.prob P) := by
  classical
  unfold E_enn prob
  have hlist : ∀ l : List (α × ℝ), (∀ p ∈ l, 0 ≤ p.2) →
      (l.map fun p => ENNReal.ofReal p.2 * (if P p.1 then 1 else 0)).sum =
      ENNReal.ofReal (l.map fun p => if P p.1 then p.2 else 0).sum := by
    intro l hnn
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp0 := hnn p (List.mem_cons_self ..)
      have hps0 : 0 ≤ (ps.map fun q => if P q.1 then q.2 else 0).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          split_ifs
          · exact hnn q (List.mem_cons_of_mem _ hq)
          · exact le_rfl
      rw [ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))]
      by_cases hP : P p.1
      · simp only [hP, ↓reduceIte, mul_one, ENNReal.ofReal_add hp0 hps0]
      · simp only [hP, ↓reduceIte, mul_zero, zero_add]
  exact hlist μ.entries μ.nonneg

lemma E_enn_pos_iff {α : Type*} (μ : FDist α) (f : α → ENNReal) :
    0 < μ.E_enn f ↔ ∃ a, μ.inSupp a ∧ 0 < f a := by
  unfold E_enn inSupp
  have hlist : ∀ l : List (α × ℝ), (∀ p ∈ l, 0 ≤ p.2) →
      (0 < (l.map fun p => ENNReal.ofReal p.2 * f p.1).sum ↔
        ∃ p ∈ l, 0 < p.2 ∧ 0 < f p.1) := by
    intro l hnn
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      have hps := ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
      constructor
      · intro hpos
        by_cases hp : ENNReal.ofReal p.2 * f p.1 = 0
        · rw [hp, zero_add] at hpos
          obtain ⟨q, hq, hq1, hq2⟩ := hps.mp hpos
          exact ⟨q, Or.inr hq, hq1, hq2⟩
        · have h1 : ENNReal.ofReal p.2 ≠ 0 := left_ne_zero_of_mul hp
          have h2 : f p.1 ≠ 0 := right_ne_zero_of_mul hp
          exact ⟨p, Or.inl rfl, ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h1),
            pos_iff_ne_zero.mpr h2⟩
      · rintro ⟨q, rfl | hq, hq1, hq2⟩
        · exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hq1).ne' hq2.ne')
            le_self_add
        · exact lt_of_lt_of_le (hps.mpr ⟨q, hq, hq1, hq2⟩) le_add_self
  rw [hlist μ.entries μ.nonneg]
  constructor
  · rintro ⟨p, hp, h1, h2⟩; exact ⟨p.1, ⟨p, hp, rfl, h1⟩, h2⟩
  · rintro ⟨a, ⟨p, hp, rfl, h1⟩, h2⟩; exact ⟨p, hp, h1, h2⟩

end FDist

/-! ### `ENNReal` monotone `iSup` & `tsum` helpers -/

private lemma ennreal_iSup_add_of_mono {f g : ℕ → ENNReal}
    (hf : Monotone f) (hg : Monotone g) :
    (⨆ n, (f n + g n)) = (⨆ n, f n) + (⨆ n, g n) := by
  apply le_antisymm
  · exact iSup_le fun n => add_le_add (le_iSup f n) (le_iSup g n)
  · rw [ENNReal.iSup_add]
    refine iSup_le fun n => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun m => ?_
    exact le_trans (add_le_add (hf (le_max_left n m)) (hg (le_max_right n m)))
      (le_iSup (fun k => f k + g k) (max n m))

private lemma ennreal_iSup_finset_sum_of_mono {ι : Type*} (s : Finset ι)
    (f : ℕ → ι → ENNReal) (hf : ∀ i, Monotone (fun n => f n i)) :
    (⨆ n, ∑ i ∈ s, f n i) = ∑ i ∈ s, ⨆ n, f n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]
    exact ennreal_iSup_add_of_mono (hf a)
      (fun m n hmn => Finset.sum_le_sum fun i _ => hf i hmn)

private lemma ennreal_tsum_iSup_of_mono {ι : Type*} (f : ℕ → ι → ENNReal)
    (hf : ∀ i, Monotone (fun n => f n i)) :
    (∑' i, ⨆ n, f n i) = ⨆ n, ∑' i, f n i := by
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  rw [iSup_comm]
  refine iSup_congr fun s => ?_
  exact (ennreal_iSup_finset_sum_of_mono s f hf).symm

lemma FDist.E_enn_iSup_of_mono {α : Type*} (μ : FDist α) (f : ℕ → α → ENNReal)
    (hm : ∀ a, Monotone (fun n => f n a)) :
    μ.E_enn (fun a => ⨆ n, f n a) = ⨆ n, μ.E_enn (f n) := by
  unfold FDist.E_enn
  have hlist : ∀ l : List (α × ℝ),
      (l.map fun p => ENNReal.ofReal p.2 * ⨆ n, f n p.1).sum =
      ⨆ n, (l.map fun p => ENNReal.ofReal p.2 * f n p.1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, ih, ENNReal.mul_iSup]
      symm
      have hbody : (fun n => (List.map (fun q => ENNReal.ofReal q.2 * f n q.1) (p :: ps)).sum) =
          fun n => ENNReal.ofReal p.2 * f n p.1 +
            (List.map (fun q => ENNReal.ofReal q.2 * f n q.1) ps).sum := by
        funext n; rfl
      rw [hbody]
      refine ennreal_iSup_add_of_mono
        (fun m n hmn => mul_le_mul_left' (hm p.1 hmn) _)
        (fun m n hmn => ?_)
      clear ih hbody
      induction ps with
      | nil => simp
      | cons q qs ihqs =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        exact add_le_add (mul_le_mul_left' (hm q.1 hmn) _) ihqs
  exact hlist μ.entries

lemma FDist.E_enn_tsum {α ι : Type*} (μ : FDist α) (f : ι → α → ENNReal) :
    μ.E_enn (fun a => ∑' i, f i a) = ∑' i, μ.E_enn (f i) := by
  unfold FDist.E_enn
  have hlist : ∀ l : List (α × ℝ),
      (l.map fun p => ENNReal.ofReal p.2 * ∑' i, f i p.1).sum =
      ∑' i, (l.map fun p => ENNReal.ofReal p.2 * f i p.1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, ih, ENNReal.tsum_mul_left, ENNReal.tsum_add]
  exact hlist μ.entries

/-! ### Randomized small-step semantics, `stepN`, `haltProb`, `termProb`, `expectedCost` -/

/-- One randomized small-step transition. Halted configurations are fixed points; every
non-halting transition increments `cost` by at least `1`. -/
noncomputable def stepRand (c : Cfg true) : FDist (Cfg true) :=
  match c.todo with
  | [] => FDist.dirac c
  | .skip :: rest => FDist.dirac ⟨c.env, rest, c.cost + 1⟩
  | .assign dst e :: rest =>
      let (v, ce) := evalExpr c.env e
      FDist.dirac ⟨envSet c.env dst v, rest, c.cost + ce⟩
  | .seq s₁ s₂ :: rest => FDist.dirac ⟨c.env, s₁ :: s₂ :: rest, c.cost + 1⟩
  | .ite cond t f :: rest =>
      let (v, ce) := evalExpr c.env cond
      FDist.dirac ⟨c.env, (if v.toBool then t else f) :: rest, c.cost + ce⟩
  | .while cond body :: rest =>
      let (v, ce) := evalExpr c.env cond
      if v.toBool then
        FDist.dirac ⟨c.env, body :: .while cond body :: rest, c.cost + ce⟩
      else
        FDist.dirac ⟨c.env, rest, c.cost + ce⟩
  | .coin dst _ :: rest =>
      FDist.coin ⟨envSet c.env dst (.int 0), rest, c.cost + 1⟩
                 ⟨envSet c.env dst (.int 1), rest, c.cost + 1⟩

lemma stepRand_done {c : Cfg true} (hc : c.done) : stepRand c = FDist.dirac c := by
  cases c with
  | mk env todo cost =>
    change todo = [] at hc
    subst hc
    rfl

lemma stepRand_cost_strict {c d : Cfg true} (hc : ¬ c.done) (hd : (stepRand c).inSupp d) :
    c.cost + 1 ≤ d.cost := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil => exact absurd rfl hc
    | cons s rest =>
      cases s with
      | skip =>
        simp only [stepRand, FDist.inSupp_dirac] at hd; subst hd; simp
      | assign dst e =>
        simp only [stepRand, FDist.inSupp_dirac] at hd; subst hd
        have := evalExpr_cost_pos env e; dsimp; omega
      | seq s₁ s₂ =>
        simp only [stepRand, FDist.inSupp_dirac] at hd; subst hd; simp
      | ite cond t f =>
        simp only [stepRand, FDist.inSupp_dirac] at hd; subst hd
        have := evalExpr_cost_pos env cond; dsimp; omega
      | «while» cond body =>
        simp only [stepRand] at hd
        have := evalExpr_cost_pos env cond
        split_ifs at hd <;> rw [FDist.inSupp_dirac] at hd <;> subst hd <;> dsimp <;> omega
      | coin dst _ =>
        simp only [stepRand, FDist.inSupp_coin] at hd
        rcases hd with rfl | rfl <;> simp

lemma stepRand_cost_mono {c d : Cfg true} (hd : (stepRand c).inSupp d) :
    c.cost ≤ d.cost := by
  by_cases hc : c.done
  · rw [stepRand_done hc, FDist.inSupp_dirac] at hd; subst hd; exact le_rfl
  · exact le_trans (Nat.le_succ _) (stepRand_cost_strict hc hd)

lemma stepRand_addCost (d : ℕ) (c : Cfg true) :
    stepRand (c.addCost d) = (stepRand c).map (Cfg.addCost d) := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil => rfl
    | cons s rest =>
      cases s with
      | skip =>
        simp only [stepRand, Cfg.addCost, FDist.dirac, FDist.map, List.map_cons, List.map_nil]
        have h : cost + d + 1 = cost + 1 + d := by omega
        simp only [h]
      | assign dst e =>
        simp only [stepRand, Cfg.addCost, FDist.dirac, FDist.map, List.map_cons, List.map_nil]
        have h : cost + d + (evalExpr env e).2 = cost + (evalExpr env e).2 + d := by omega
        simp only [h]
      | seq s₁ s₂ =>
        simp only [stepRand, Cfg.addCost, FDist.dirac, FDist.map, List.map_cons, List.map_nil]
        have h : cost + d + 1 = cost + 1 + d := by omega
        simp only [h]
      | ite cond t f =>
        simp only [stepRand, Cfg.addCost, FDist.dirac, FDist.map, List.map_cons, List.map_nil]
        have h : cost + d + (evalExpr env cond).2 = cost + (evalExpr env cond).2 + d := by omega
        simp only [h]
        rfl
      | «while» cond body =>
        simp only [stepRand, Cfg.addCost, FDist.dirac, FDist.map]
        have h : cost + d + (evalExpr env cond).2 = cost + (evalExpr env cond).2 + d := by omega
        split_ifs <;> simp only [List.map_cons, List.map_nil, h]
      | coin dst _ =>
        simp only [stepRand, Cfg.addCost, FDist.coin, FDist.map, List.map_cons, List.map_nil]
        have h : cost + d + 1 = cost + 1 + d := by omega
        simp only [h]

lemma stepRand_pushTodo {c : Cfg true} (hc : ¬ c.done) (rest : List RandomProg) :
    stepRand (c.pushTodo rest) = (stepRand c).map (Cfg.pushTodo rest) := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil => exact absurd rfl hc
    | cons s tail =>
      cases s with
      | skip => rfl
      | assign dst e => rfl
      | seq s₁ s₂ => rfl
      | ite cond t f => rfl
      | «while» cond body =>
        simp only [stepRand, Cfg.pushTodo, List.cons_append, FDist.dirac, FDist.map]
        split_ifs <;> rfl
      | coin dst _ => rfl

lemma stepRand_mods_and_frame {c d : Cfg true} (hd : (stepRand c).inSupp d) :
    listMods d.todo ⊆ listMods c.todo ∧
    ∀ r, r ∉ listMods c.todo → d.env r = c.env r := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil =>
      rw [stepRand_done (c := ⟨env, [], cost⟩) rfl, FDist.inSupp_dirac] at hd; subst hd
      exact ⟨Finset.Subset.refl _, fun _ _ => rfl⟩
    | cons s rest =>
      cases s with
      | skip =>
        simp only [stepRand, FDist.inSupp_dirac] at hd; subst hd
        exact ⟨by simp [Stmt.mods], fun _ _ => rfl⟩
      | assign dst e =>
        simp only [stepRand, FDist.inSupp_dirac] at hd; subst hd
        refine ⟨by simp [Stmt.mods], fun r hr => ?_⟩
        simp only [listMods_cons, Stmt.mods, Finset.mem_union, Finset.mem_singleton, not_or] at hr
        exact envSet_ne _ hr.1 _
      | seq s₁ s₂ =>
        simp only [stepRand, FDist.inSupp_dirac] at hd; subst hd
        exact ⟨by simp [Stmt.mods, Finset.union_assoc], fun _ _ => rfl⟩
      | ite cond t f =>
        simp only [stepRand, FDist.inSupp_dirac] at hd; subst hd
        refine ⟨?_, fun _ _ => rfl⟩
        simp only [listMods_cons, Stmt.mods]
        split_ifs <;> intro x hx <;> simp only [Finset.mem_union] at hx ⊢ <;> tauto
      | «while» cond body =>
        simp only [stepRand] at hd
        split_ifs at hd
        · rw [FDist.inSupp_dirac] at hd; subst hd
          refine ⟨?_, fun _ _ => rfl⟩
          intro x hx
          simp only [listMods_cons, Stmt.mods, Finset.mem_union] at hx ⊢
          tauto
        · rw [FDist.inSupp_dirac] at hd; subst hd
          refine ⟨?_, fun _ _ => rfl⟩
          intro x hx
          simp only [listMods_cons, Stmt.mods, Finset.mem_union] at hx ⊢
          tauto
      | coin dst _ =>
        simp only [stepRand, FDist.inSupp_coin] at hd
        rcases hd with rfl | rfl <;>
        · refine ⟨by simp [Stmt.mods], fun r hr => ?_⟩
          simp only [listMods_cons, Stmt.mods, Finset.mem_union, Finset.mem_singleton, not_or] at hr
          exact envSet_ne _ hr.1 _

/-- Exact `n`-step distribution starting from configuration `c`. -/
noncomputable def runCfg : ℕ → Cfg true → FDist (Cfg true)
  | 0, c => FDist.dirac c
  | n + 1, c => (runCfg n c).bind stepRand

/-- Exact `n`-step distribution of randomized program `P` on input `inp`. -/
noncomputable def stepN (n : ℕ) (P : RandomProg) (inp : Val) : FDist (Cfg true) :=
  runCfg n (initCfg P inp)

/-- Exact `n`-step distribution of randomized program `P` starting from register state `env`. -/
noncomputable def stepN_env (n : ℕ) (P : RandomProg) (env : ℕ → Val) : FDist (Cfg true) :=
  runCfg n ⟨env, [P], 0⟩

lemma runCfg_E_enn_add (m n : ℕ) (c : Cfg true) (f : Cfg true → ENNReal) :
    (runCfg (m + n) c).E_enn f = (runCfg m c).E_enn (fun d => (runCfg n d).E_enn f) := by
  induction n generalizing f with
  | zero =>
    simp [runCfg, FDist.E_enn_dirac]
  | succ n ih =>
    rw [Nat.add_succ, runCfg, FDist.E_enn_bind, ih]
    refine (runCfg m c).E_enn_congr fun d _ => ?_
    rw [runCfg, FDist.E_enn_bind]

lemma runCfg_E_enn_succ_left (n : ℕ) (c : Cfg true) (f : Cfg true → ENNReal) :
    (runCfg (n + 1) c).E_enn f = (stepRand c).E_enn (fun d => (runCfg n d).E_enn f) := by
  have h := runCfg_E_enn_add 1 n c f
  rw [Nat.add_comm] at h
  rw [h]
  simp only [runCfg, FDist.E_enn_bind, FDist.E_enn_dirac]

lemma runCfg_E_enn_done (n : ℕ) {c : Cfg true} (hc : c.done) (f : Cfg true → ENNReal) :
    (runCfg n c).E_enn f = f c := by
  induction n with
  | zero => simp [runCfg, FDist.E_enn_dirac]
  | succ n ih =>
    rw [runCfg_E_enn_succ_left, stepRand_done hc, FDist.E_enn_dirac, ih]

lemma runCfg_E_enn_addCost (n d : ℕ) (c : Cfg true) (f : Cfg true → ENNReal) :
    (runCfg n (c.addCost d)).E_enn f = (runCfg n c).E_enn (f ∘ Cfg.addCost d) := by
  induction n generalizing c with
  | zero => simp [runCfg, FDist.E_enn_dirac]
  | succ n ih =>
    rw [runCfg_E_enn_succ_left, stepRand_addCost, FDist.E_enn_map, runCfg_E_enn_succ_left]
    refine (stepRand c).E_enn_congr fun x _ => ih x

lemma runCfg_done_or_cost (n : ℕ) (c d : Cfg true) (hd : (runCfg n c).inSupp d) :
    d.done ∨ c.cost + n ≤ d.cost := by
  induction n generalizing d with
  | zero =>
    rw [runCfg, FDist.inSupp_dirac] at hd
    subst hd
    right; omega
  | succ n ih =>
    rw [runCfg, FDist.inSupp_bind] at hd
    obtain ⟨x, hx, hxd⟩ := hd
    rcases ih x hx with hdone | hcost
    · rw [stepRand_done hdone, FDist.inSupp_dirac] at hxd
      subst hxd
      exact Or.inl hdone
    · by_cases hxdone : x.done
      · rw [stepRand_done hxdone, FDist.inSupp_dirac] at hxd
        subst hxd
        exact Or.inl hxdone
      · right
        have hstep := stepRand_cost_strict hxdone hxd
        omega

/-- Every configuration in the support of `stepN n P inp` is either halted or has already paid at
least `n` bit operations. -/
theorem stepN_done_or_cost (n : ℕ) (P : RandomProg) (inp : Val) (c : Cfg true)
    (hc : (stepN n P inp).inSupp c) : c.done ∨ n ≤ c.cost := by
  simpa [initCfg] using runCfg_done_or_cost n (initCfg P inp) c hc

lemma runCfg_frame (n : ℕ) (c d : Cfg true) (hd : (runCfg n c).inSupp d) :
    listMods d.todo ⊆ listMods c.todo ∧
    ∀ r, r ∉ listMods c.todo → d.env r = c.env r := by
  induction n generalizing d with
  | zero =>
    rw [runCfg, FDist.inSupp_dirac] at hd
    subst hd
    exact ⟨Finset.Subset.refl _, fun _ _ => rfl⟩
  | succ n ih =>
    rw [runCfg, FDist.inSupp_bind] at hd
    obtain ⟨x, hx, hxd⟩ := hd
    have h1 := ih x hx
    have h2 := stepRand_mods_and_frame hxd
    refine ⟨Finset.Subset.trans h2.1 h1.1, fun r hr => ?_⟩
    have hr' : r ∉ listMods x.todo := fun h => hr (h1.1 h)
    rw [h2.2 r hr', h1.2 r hr]

lemma stepRand_lift (c : Cfg false) :
    stepRand c.lift = FDist.dirac (stepDet c).lift := by
  cases c with
  | mk env todo cost =>
    cases todo with
    | nil => rfl
    | cons s rest =>
      cases s with
      | skip => rfl
      | assign dst e => rfl
      | seq s₁ s₂ => rfl
      | ite cond t f =>
        simp only [Cfg.lift, List.map_cons, Stmt.lift, stepRand, stepDet]
        split_ifs <;> rfl
      | «while» cond body =>
        simp only [Cfg.lift, List.map_cons, Stmt.lift, stepRand, stepDet]
        split_ifs <;> rfl
      | coin _ h => nomatch h

lemma runCfg_E_enn_lift (n : ℕ) (c : Cfg false) (f : Cfg true → ENNReal) :
    (runCfg n c.lift).E_enn f = f (stepDet^[n] c).lift := by
  induction n generalizing c with
  | zero => simp [runCfg, FDist.E_enn_dirac]
  | succ n ih =>
    rw [runCfg_E_enn_succ_left, stepRand_lift, FDist.E_enn_dirac, Function.iterate_succ_apply, ih]

/-- Probability of halting with output `out` within `n` steps. -/
noncomputable def haltProbLe (n : ℕ) (P : RandomProg) (inp out : Val) : ℝ :=
  (stepN n P inp).prob (fun c => c.done ∧ c.env 1 = out)

lemma haltProbLe_mono (P : RandomProg) (inp out : Val) :
    Monotone (fun n => haltProbLe n P inp out) := by
  refine monotone_nat_of_le_succ fun n => ?_
  classical
  unfold haltProbLe stepN
  rw [runCfg, FDist.prob_bind, FDist.prob_eq_E]
  refine (runCfg n (initCfg P inp)).E_mono fun c _ => ?_
  by_cases hc : c.done
  · rw [stepRand_done hc, FDist.prob_dirac]
  · simp only [hc, false_and, ↓reduceIte]
    exact (stepRand c).prob_nonneg _

/-- Exact halting probability on output `out`. -/
noncomputable def haltProb (P : RandomProg) (inp out : Val) : ENNReal :=
  ⨆ n, ENNReal.ofReal (haltProbLe n P inp out)

/-- Exact total halting probability of `P` on `inp`. -/
noncomputable def termProb (P : RandomProg) (inp : Val) : ENNReal :=
  ∑' out : Val, haltProb P inp out

/-- Exact probability that the bit cost exceeds `t` (counting non-halting traces as cost `∞`).
Exact at step `n = t + 1` because every non-halting step adds `≥ 1` to `cost`. -/
noncomputable def probCostGt (P : RandomProg) (inp : Val) (t : ℕ) : ENNReal :=
  ENNReal.ofReal ((stepN (t + 1) P inp).prob (fun c => ¬ c.done ∨ t < c.cost))

lemma runCfg_probCostGt_eq_of_ge (c : Cfg true) {t n : ℕ} (hn : t + 1 ≤ n) :
    (runCfg n c).prob (fun d => ¬ d.done ∨ t < d.cost) =
    (runCfg (t + 1) c).prob (fun d => ¬ d.done ∨ t < d.cost) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih, runCfg, FDist.prob_bind, FDist.prob_eq_E]
    refine (runCfg m c).E_congr fun d hd => ?_
    classical
    by_cases hdone : d.done
    · rw [stepRand_done hdone, FDist.prob_dirac]
    · have hgt : t < d.cost := by
        rcases runCfg_done_or_cost m c d hd with h | h
        · exact absurd h hdone
        · omega
      have h1 : (stepRand d).prob (fun x => ¬ x.done ∨ t < x.cost) = 1 := by
        have htrue : (stepRand d).prob (fun x => ¬ x.done ∨ t < x.cost) =
            (stepRand d).prob (fun _ => True) := by
          refine (stepRand d).prob_congr fun x hx => ?_
          have hcm := stepRand_cost_mono hx
          exact ⟨fun _ => trivial, fun _ => Or.inr (lt_of_lt_of_le hgt hcm)⟩
        rw [htrue]
        have h0 := (stepRand d).prob_add_not (fun _ => True)
        have hnot : (stepRand d).prob (fun _ => ¬ True) = 0 := by
          classical
          unfold FDist.prob
          simp
        linarith
      simp [hdone, h1]

theorem probCostGt_eq_of_ge (P : RandomProg) (inp : Val) {t n : ℕ} (hn : t + 1 ≤ n) :
    probCostGt P inp t = ENNReal.ofReal ((stepN n P inp).prob (fun c => ¬ c.done ∨ t < c.cost)) := by
  unfold probCostGt stepN
  rw [runCfg_probCostGt_eq_of_ge (initCfg P inp) hn]

/-- Exact divergence-safe expected bit cost of `P` on `inp` via tail-probability summation. -/
noncomputable def expectedCost (P : RandomProg) (inp : Val) : ENNReal :=
  ∑' t : ℕ, probCostGt P inp t

/-! ### Compositional halted-expectation functional `haltE` -/

/-- Halted expectation within `n` steps from configuration `c`. -/
noncomputable def haltE_le (n : ℕ) (c : Cfg true) (f : (ℕ → Val) → ℕ → ENNReal) : ENNReal :=
  (runCfg n c).E_enn (fun d => if d.done then f d.env d.cost else 0)

/-- Limit halted expectation from configuration `c`. -/
noncomputable def haltE (c : Cfg true) (f : (ℕ → Val) → ℕ → ENNReal) : ENNReal :=
  ⨆ n, haltE_le n c f

lemma haltE_le_mono (c : Cfg true) (f : (ℕ → Val) → ℕ → ENNReal) :
    Monotone (fun n => haltE_le n c f) := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold haltE_le
  rw [runCfg, FDist.E_enn_bind]
  refine (runCfg n c).E_enn_mono fun d _ => ?_
  by_cases hd : d.done
  · rw [stepRand_done hd, FDist.E_enn_dirac, if_pos hd]
  · simp [hd]

lemma haltE_le_done (n : ℕ) {c : Cfg true} (hc : c.done) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE_le n c f = f c.env c.cost := by
  unfold haltE_le
  rw [runCfg_E_enn_done n hc]
  simp [hc]

lemma haltE_done {c : Cfg true} (hc : c.done) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE c f = f c.env c.cost := by
  unfold haltE
  simp [haltE_le_done _ hc]

lemma haltE_le_step (n : ℕ) (c : Cfg true) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE_le (n + 1) c f = (stepRand c).E_enn (fun d => haltE_le n d f) :=
  runCfg_E_enn_succ_left n c _

lemma haltE_step (c : Cfg true) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE c f = (stepRand c).E_enn (fun d => haltE d f) := by
  have h1 : haltE c f = ⨆ n, haltE_le (n + 1) c f := by
    apply le_antisymm
    · refine iSup_le fun n =>
        le_trans (haltE_le_mono c f (Nat.le_succ n)) (le_iSup (fun m => haltE_le (m + 1) c f) n)
    · exact iSup_le fun n => le_iSup (fun m => haltE_le m c f) (n + 1)
  rw [h1]
  simp_rw [haltE_le_step]
  exact ((stepRand c).E_enn_iSup_of_mono (fun n d => haltE_le n d f)
    (fun d => haltE_le_mono d f)).symm

lemma haltE_le_addCost (n d : ℕ) (c : Cfg true) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE_le n (c.addCost d) f = haltE_le n c (fun env k => f env (k + d)) := by
  unfold haltE_le
  rw [runCfg_E_enn_addCost]
  rfl

lemma haltE_addCost (d : ℕ) (c : Cfg true) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE (c.addCost d) f = haltE c (fun env k => f env (k + d)) := by
  unfold haltE
  simp_rw [haltE_le_addCost]

lemma haltE_le_le_one (n : ℕ) (c : Cfg true) :
    haltE_le n c (fun _ _ => 1) ≤ 1 := by
  unfold haltE_le
  calc (runCfg n c).E_enn (fun d => if d.done then 1 else 0)
      ≤ (runCfg n c).E_enn (fun _ => 1) :=
        (runCfg n c).E_enn_mono fun d _ => by split_ifs <;> simp
    _ = 1 := (runCfg n c).E_enn_const 1

lemma haltE_one_le_one (c : Cfg true) : haltE c (fun _ _ => 1) ≤ 1 :=
  iSup_le fun n => haltE_le_le_one n c

lemma haltE_le_add (n : ℕ) (c : Cfg true) (f g : (ℕ → Val) → ℕ → ENNReal) :
    haltE_le n c (fun env k => f env k + g env k) = haltE_le n c f + haltE_le n c g := by
  unfold haltE_le
  rw [← (runCfg n c).E_enn_add]
  refine (runCfg n c).E_enn_congr fun d _ => ?_
  split_ifs <;> simp

lemma haltE_add (c : Cfg true) (f g : (ℕ → Val) → ℕ → ENNReal) :
    haltE c (fun env k => f env k + g env k) = haltE c f + haltE c g := by
  unfold haltE
  simp_rw [haltE_le_add]
  exact ennreal_iSup_add_of_mono (haltE_le_mono c f) (haltE_le_mono c g)

lemma haltE_le_const_mul (n : ℕ) (c : Cfg true) (a : ENNReal) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE_le n c (fun env k => a * f env k) = a * haltE_le n c f := by
  unfold haltE_le
  rw [← (runCfg n c).E_enn_const_mul]
  refine (runCfg n c).E_enn_congr fun d _ => ?_
  split_ifs <;> simp

lemma haltE_const_mul (c : Cfg true) (a : ENNReal) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE c (fun env k => a * f env k) = a * haltE c f := by
  unfold haltE
  simp_rw [haltE_le_const_mul, ← ENNReal.mul_iSup]

lemma haltE_le_mono_fn (n : ℕ) (c : Cfg true) {f g : (ℕ → Val) → ℕ → ENNReal}
    (h : ∀ env k, f env k ≤ g env k) : haltE_le n c f ≤ haltE_le n c g := by
  unfold haltE_le
  refine (runCfg n c).E_enn_mono fun d _ => ?_
  split_ifs
  · exact h d.env d.cost
  · exact le_rfl

lemma haltE_mono_fn (c : Cfg true) {f g : (ℕ → Val) → ℕ → ENNReal}
    (h : ∀ env k, f env k ≤ g env k) : haltE c f ≤ haltE c g :=
  iSup_le fun n => le_trans (haltE_le_mono_fn n c h) (le_iSup (fun m => haltE_le m c g) n)

lemma haltE_tsum {ι : Type*} (c : Cfg true) (f : ι → (ℕ → Val) → ℕ → ENNReal) :
    haltE c (fun env k => ∑' i, f i env k) = ∑' i, haltE c (f i) := by
  unfold haltE
  rw [ennreal_tsum_iSup_of_mono _ (fun i => haltE_le_mono c (f i))]
  refine iSup_congr fun n => ?_
  unfold haltE_le
  rw [← (runCfg n c).E_enn_tsum]
  refine (runCfg n c).E_enn_congr fun d _ => ?_
  split_ifs <;> simp

/-- Finite-step stack-composition upper bound (key ingredient for both `haltE_pushTodo` and
finite-`n` Wald induction). -/
lemma haltE_le_pushTodo_le (n : ℕ) (c : Cfg true) (rest : List RandomProg)
    (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE_le n (c.pushTodo rest) f ≤
      haltE_le n c (fun env k => haltE_le n ⟨env, rest, k⟩ f) := by
  induction n generalizing c with
  | zero =>
    by_cases hc : c.done
    · cases c with
      | mk env todo cost =>
        change todo = [] at hc; subst hc
        simp [haltE_le, runCfg, Cfg.pushTodo, FDist.E_enn_dirac, Cfg.done]
    · have hnd : ¬ (c.pushTodo rest).done := by
        cases c with
        | mk env todo cost =>
          change todo ≠ [] at hc
          simp [Cfg.pushTodo, Cfg.done, hc]
      simp [haltE_le, runCfg, FDist.E_enn_dirac, hnd]
  | succ n ih =>
    by_cases hc : c.done
    · cases c with
      | mk env todo cost =>
        change todo = [] at hc; subst hc
        rw [haltE_le_done (n + 1) (c := ⟨env, [], cost⟩) rfl]
        rfl
    · rw [haltE_le_step, stepRand_pushTodo hc, FDist.E_enn_map, haltE_le_step]
      refine (stepRand c).E_enn_mono fun d _ => ?_
      exact le_trans (ih d) (haltE_le_mono_fn n d fun env k =>
        haltE_le_mono ⟨env, rest, k⟩ f (Nat.le_succ n))

/-- Finite-step stack-composition lower bound. -/
lemma haltE_le_pushTodo_ge (m j : ℕ) (c : Cfg true) (rest : List RandomProg)
    (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE_le m c (fun env k => haltE_le j ⟨env, rest, k⟩ f) ≤
      haltE_le (m + j) (c.pushTodo rest) f := by
  induction m generalizing c with
  | zero =>
    by_cases hc : c.done
    · cases c with
      | mk env todo cost =>
        change todo = [] at hc; subst hc
        rw [haltE_le_done 0 (c := ⟨env, [], cost⟩) rfl]
        simp [Cfg.pushTodo]
    · simp [haltE_le, runCfg, FDist.E_enn_dirac, hc]
  | succ m ih =>
    by_cases hc : c.done
    · cases c with
      | mk env todo cost =>
        change todo = [] at hc; subst hc
        rw [haltE_le_done (m + 1) (c := ⟨env, [], cost⟩) rfl]
        exact haltE_le_mono ⟨env, rest, cost⟩ f (Nat.le_add_left j (m + 1))
    · have hadd : m + 1 + j = (m + j) + 1 := by omega
      rw [hadd, haltE_le_step, haltE_le_step, stepRand_pushTodo hc, FDist.E_enn_map]
      refine (stepRand c).E_enn_mono fun d _ => ih d

/-- **Exact stack composition theorem** for `haltE` (unconditional, no termination needed). -/
theorem haltE_pushTodo (c : Cfg true) (rest : List RandomProg)
    (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE (c.pushTodo rest) f = haltE c (fun env k => haltE ⟨env, rest, k⟩ f) := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    calc haltE_le n (c.pushTodo rest) f
        ≤ haltE_le n c (fun env k => haltE_le n ⟨env, rest, k⟩ f) :=
          haltE_le_pushTodo_le n c rest f
      _ ≤ haltE_le n c (fun env k => haltE ⟨env, rest, k⟩ f) :=
          haltE_le_mono_fn n c fun env k => le_iSup (fun m => haltE_le m ⟨env, rest, k⟩ f) n
      _ ≤ haltE c (fun env k => haltE ⟨env, rest, k⟩ f) :=
          le_iSup (fun m => haltE_le m c (fun env k => haltE ⟨env, rest, k⟩ f)) n
  · refine iSup_le fun m => ?_
    have hinner : haltE_le m c (fun env k => haltE ⟨env, rest, k⟩ f) =
        ⨆ j, haltE_le m c (fun env k => haltE_le j ⟨env, rest, k⟩ f) := by
      unfold haltE_le haltE
      rw [← (runCfg m c).E_enn_iSup_of_mono]
      · refine (runCfg m c).E_enn_congr fun d _ => ?_
        split_ifs
        · rfl
        · simp
      · intro d a b hab
        split_ifs
        · exact haltE_le_mono ⟨d.env, rest, d.cost⟩ f hab
        · exact le_rfl
    rw [hinner]
    refine iSup_le fun j => ?_
    exact le_trans (haltE_le_pushTodo_ge m j c rest f)
      (le_iSup (fun n => haltE_le n (c.pushTodo rest) f) (m + j))

/-! ### Exact bridges between `termProb`, `expectedCost`, and `haltE` -/

/-- Exact halting probability from an arbitrary initial register state `env`. -/
noncomputable def termProb_env (P : RandomProg) (env : ℕ → Val) : ENNReal :=
  haltE ⟨env, [P], 0⟩ (fun _ _ => 1)

/-- Exact divergence-safe expected bit cost from an arbitrary initial register state `env`. -/
noncomputable def expectedCost_env (P : RandomProg) (env : ℕ → Val) : ENNReal :=
  ∑' t : ℕ, ENNReal.ofReal ((stepN_env (t + 1) P env).prob (fun c => ¬ c.done ∨ t < c.cost))

/-- Reachable halted register states of `P` from `env`. -/
def ReachHalted (P : RandomProg) (env env' : ℕ → Val) : Prop :=
  ∃ n c, (stepN_env n P env).inSupp c ∧ c.done ∧ c.env = env'

/-- Exact probability that `P` halts from `env` in a state satisfying `Q`. -/
noncomputable def probEvent_env (P : RandomProg) (env : ℕ → Val) (Q : (ℕ → Val) → Prop) : ENNReal :=
  by classical exact haltE ⟨env, [P], 0⟩ (fun env' _ => if Q env' then 1 else 0)

lemma reachHalted_frame {P : RandomProg} {env env' : ℕ → Val}
    (h : ReachHalted P env env') : ∀ r ∉ P.mods, env' r = env r := by
  rcases h with ⟨n, c, hc, _, rfl⟩
  intro r hr
  have hfr := (runCfg_frame n ⟨env, [P], 0⟩ c hc).2 r
  simp only [listMods_singleton] at hfr
  exact hfr hr

lemma haltE_congr_reach {P : RandomProg} {env : ℕ → Val}
    {f g : (ℕ → Val) → ℕ → ENNReal}
    (h : ∀ env', ReachHalted P env env' → ∀ k, f env' k = g env' k) :
    haltE ⟨env, [P], 0⟩ f = haltE ⟨env, [P], 0⟩ g := by
  unfold haltE haltE_le
  refine iSup_congr fun n => ?_
  refine (runCfg n ⟨env, [P], 0⟩).E_enn_congr fun d hd => ?_
  split_ifs with hdone
  · exact h d.env ⟨n, d, hd, hdone, rfl⟩ d.cost
  · rfl

lemma haltE_mono_reach {P : RandomProg} {env : ℕ → Val}
    {f g : (ℕ → Val) → ℕ → ENNReal}
    (h : ∀ env', ReachHalted P env env' → ∀ k, f env' k ≤ g env' k) :
    haltE ⟨env, [P], 0⟩ f ≤ haltE ⟨env, [P], 0⟩ g := by
  unfold haltE haltE_le
  refine iSup_le fun n => le_trans ?_ (le_iSup _ n)
  refine (runCfg n ⟨env, [P], 0⟩).E_enn_mono fun d hd => ?_
  split_ifs with hdone
  · exact h d.env ⟨n, d, hd, hdone, rfl⟩ d.cost
  · exact le_rfl

lemma haltE_pos_iff_reach {P : RandomProg} {env : ℕ → Val} (f : (ℕ → Val) → ℕ → ENNReal) :
    0 < haltE ⟨env, [P], 0⟩ f ↔ ∃ n c, (stepN_env n P env).inSupp c ∧ c.done ∧ 0 < f c.env c.cost := by
  unfold haltE haltE_le stepN_env
  rw [lt_iSup_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨c, hc, hpos⟩ := (FDist.E_enn_pos_iff _ _).mp hn
    by_cases hd : c.done
    · rw [if_pos hd] at hpos
      exact ⟨n, c, hc, hd, hpos⟩
    · rw [if_neg hd] at hpos
      exact absurd hpos (lt_irrefl 0)
  · rintro ⟨n, c, hc, hd, hpos⟩
    refine ⟨n, (FDist.E_enn_pos_iff _ _).mpr ⟨c, hc, ?_⟩⟩
    rw [if_pos hd]
    exact hpos

lemma reachHalted_iff_haltE_pos (P : RandomProg) (env env' : ℕ → Val) :
    ReachHalted P env env' ↔
      0 < haltE ⟨env, [P], 0⟩ (fun e _ => by classical exact if e = env' then 1 else 0) := by
  classical
  rw [haltE_pos_iff_reach]
  constructor
  · rintro ⟨n, c, hc, hd, rfl⟩
    exact ⟨n, c, hc, hd, by simp⟩
  · rintro ⟨n, c, hc, hd, hpos⟩
    by_cases he : c.env = env'
    · exact ⟨n, c, hc, hd, he⟩
    · simp [he] at hpos

theorem termProb_eq_termProb_env (P : RandomProg) (inp : Val) :
    termProb P inp = termProb_env P (initEnv inp) := by
  classical
  unfold termProb haltProb termProb_env haltE
  have hmono : ∀ out : Val, Monotone (fun n => ENNReal.ofReal (haltProbLe n P inp out)) :=
    fun out _ _ h => ENNReal.ofReal_le_ofReal (haltProbLe_mono P inp out h)
  rw [ennreal_tsum_iSup_of_mono _ hmono]
  refine iSup_congr fun n => ?_
  unfold haltProbLe haltE_le stepN initCfg
  simp_rw [← FDist.E_enn_indicator]
  rw [← (runCfg n ⟨initEnv inp, [P], 0⟩).E_enn_tsum]
  refine (runCfg n ⟨initEnv inp, [P], 0⟩).E_enn_congr fun d _ => ?_
  by_cases hd : d.done
  · simp only [hd, true_and, ↓reduceIte]
    have heq : (fun out : Val => if d.env 1 = out then (1 : ENNReal) else 0) =
        (fun out : Val => if out = d.env 1 then (1 : ENNReal) else 0) := by
      funext out; simp [eq_comm]
    rw [heq, tsum_ite_eq]
  · simp [hd]

lemma expectedCost_eq_expectedCost_env (P : RandomProg) (inp : Val) :
    expectedCost P inp = expectedCost_env P (initEnv inp) := rfl

theorem haltProb_pos_iff (P : RandomProg) (inp out : Val) :
    0 < haltProb P inp out ↔ ∃ env', ReachHalted P (initEnv inp) env' ∧ env' 1 = out := by
  classical
  unfold haltProb haltProbLe stepN ReachHalted stepN_env initCfg
  rw [lt_iSup_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [← FDist.E_enn_indicator, FDist.E_enn_pos_iff] at hn
    obtain ⟨c, hc, hpos⟩ := hn
    by_cases h : c.done ∧ c.env 1 = out
    · exact ⟨c.env, ⟨n, c, hc, h.1, rfl⟩, h.2⟩
    · simp [h] at hpos
  · rintro ⟨env', ⟨n, c, hc, hd, rfl⟩, hout⟩
    refine ⟨n, ?_⟩
    rw [← FDist.E_enn_indicator, FDist.E_enn_pos_iff]
    exact ⟨c, hc, by simp [hd, hout]⟩

/-- When a program halts with probability `1`, its tail-sum expected cost equals its halted
expectation `haltE`. -/
theorem expectedCost_env_eq_haltE (P : RandomProg) (env : ℕ → Val)
    (ht : termProb_env P env = 1) :
    expectedCost_env P env = haltE ⟨env, [P], 0⟩ (fun _ k => (k : ENNReal)) := by
  classical
  set c₀ : Cfg true := ⟨env, [P], 0⟩
  have htail : ∀ t : ℕ,
      ENNReal.ofReal ((runCfg (t + 1) c₀).prob (fun d => ¬ d.done ∨ t < d.cost)) =
      haltE c₀ (fun _ k => if t < k then 1 else 0) := by
    intro t
    apply le_antisymm
    · have hle : ∀ n : ℕ,
          ENNReal.ofReal ((runCfg (t + 1) c₀).prob (fun d => ¬ d.done ∨ t < d.cost)) +
            haltE_le (n + t + 1) c₀ (fun _ _ => 1) ≤
          1 + haltE c₀ (fun _ k => if t < k then 1 else 0) := by
        intro n
        set m := n + t + 1
        have hm : t + 1 ≤ m := by omega
        rw [← runCfg_probCostGt_eq_of_ge c₀ hm]
        have hu := (runCfg m c₀).prob_union_le (fun d => ¬ d.done) (fun d => d.done ∧ t < d.cost)
        have hsub : (runCfg m c₀).prob (fun d => ¬ d.done ∨ t < d.cost) ≤
            (runCfg m c₀).prob (fun d => ¬ d.done) +
            (runCfg m c₀).prob (fun d => d.done ∧ t < d.cost) := by
          refine le_trans ((runCfg m c₀).prob_mono fun d _ h => ?_) hu
          by_cases hd : d.done
          · rcases h with h | h
            · exact absurd hd h
            · exact Or.inr ⟨hd, h⟩
          · exact Or.inl hd
        have hsum1 : (runCfg m c₀).prob (fun d => ¬ d.done) +
            (runCfg m c₀).prob (fun d => d.done) = 1 := by
          linarith [(runCfg m c₀).prob_add_not (fun d => d.done)]
        have hnn1 : 0 ≤ (runCfg m c₀).prob (fun d => ¬ d.done) := FDist.prob_nonneg _ _
        have hnn2 : 0 ≤ (runCfg m c₀).prob (fun d => d.done ∧ t < d.cost) := FDist.prob_nonneg _ _
        have hnn3 : 0 ≤ (runCfg m c₀).prob (fun d => d.done) := FDist.prob_nonneg _ _
        have hdone_eq : haltE_le m c₀ (fun _ _ => 1) =
            ENNReal.ofReal ((runCfg m c₀).prob (fun d => d.done)) := by
          unfold haltE_le
          rw [← FDist.E_enn_indicator]
          refine (runCfg m c₀).E_enn_congr fun d _ => ?_
          by_cases hd : d.done <;> simp [hd]
        have hgt_eq : haltE_le m c₀ (fun _ k => if t < k then 1 else 0) =
            ENNReal.ofReal ((runCfg m c₀).prob (fun d => d.done ∧ t < d.cost)) := by
          unfold haltE_le
          rw [← FDist.E_enn_indicator]
          refine (runCfg m c₀).E_enn_congr fun d _ => ?_
          by_cases hd : d.done <;> by_cases hlt : t < d.cost <;> simp [hd, hlt]
        calc ENNReal.ofReal ((runCfg m c₀).prob (fun d => ¬ d.done ∨ t < d.cost)) +
              haltE_le m c₀ (fun _ _ => 1)
            ≤ ENNReal.ofReal ((runCfg m c₀).prob (fun d => ¬ d.done) +
                (runCfg m c₀).prob (fun d => d.done ∧ t < d.cost)) +
              ENNReal.ofReal ((runCfg m c₀).prob (fun d => d.done)) := by
              rw [hdone_eq]
              exact add_le_add (ENNReal.ofReal_le_ofReal hsub) le_rfl
          _ = ENNReal.ofReal ((runCfg m c₀).prob (fun d => ¬ d.done) +
                (runCfg m c₀).prob (fun d => d.done)) +
              ENNReal.ofReal ((runCfg m c₀).prob (fun d => d.done ∧ t < d.cost)) := by
              rw [ENNReal.ofReal_add hnn1 hnn2, ENNReal.ofReal_add hnn1 hnn3]
              ac_rfl
          _ = 1 + haltE_le m c₀ (fun _ k => if t < k then 1 else 0) := by
              rw [hsum1, ENNReal.ofReal_one, hgt_eq]
          _ ≤ 1 + haltE c₀ (fun _ k => if t < k then 1 else 0) :=
              add_le_add le_rfl
                (le_iSup (fun k => haltE_le k c₀ (fun _ j => if t < j then 1 else 0)) m)
      have hsup : (⨆ n, haltE_le (n + t + 1) c₀ (fun _ _ => 1)) = 1 := by
        conv_rhs => rw [← ht]
        unfold termProb_env haltE
        apply le_antisymm
        · exact iSup_le fun n => le_iSup (fun m => haltE_le m c₀ (fun _ _ => 1)) (n + t + 1)
        · exact iSup_le fun m =>
            le_trans (haltE_le_mono c₀ _ (by omega : m ≤ m + t + 1))
              (le_iSup (fun n => haltE_le (n + t + 1) c₀ (fun _ _ => 1)) m)
      have hsum_le :
          ENNReal.ofReal ((runCfg (t + 1) c₀).prob (fun d => ¬ d.done ∨ t < d.cost)) + 1 ≤
          1 + haltE c₀ (fun _ k => if t < k then 1 else 0) := by
        conv_lhs => rw [← hsup]
        rw [ENNReal.add_iSup]
        exact iSup_le hle
      rw [add_comm (1 : ENNReal)] at hsum_le
      exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hsum_le
    · refine iSup_le fun m => ?_
      set n := max m (t + 1)
      have hmn : m ≤ n := le_max_left _ _
      have htn : t + 1 ≤ n := le_max_right _ _
      calc haltE_le m c₀ (fun _ k => if t < k then 1 else 0)
          ≤ haltE_le n c₀ (fun _ k => if t < k then 1 else 0) := haltE_le_mono c₀ _ hmn
        _ = ENNReal.ofReal ((runCfg n c₀).prob (fun d => d.done ∧ t < d.cost)) := by
            unfold haltE_le
            rw [← FDist.E_enn_indicator]
            refine (runCfg n c₀).E_enn_congr fun d _ => ?_
            by_cases hd : d.done <;> by_cases hlt : t < d.cost <;> simp [hd, hlt]
        _ ≤ ENNReal.ofReal ((runCfg n c₀).prob (fun d => ¬ d.done ∨ t < d.cost)) :=
            ENNReal.ofReal_le_ofReal ((runCfg n c₀).prob_mono fun d _ h => Or.inr h.2)
        _ = ENNReal.ofReal ((runCfg (t + 1) c₀).prob (fun d => ¬ d.done ∨ t < d.cost)) := by
            rw [runCfg_probCostGt_eq_of_ge c₀ htn]
  change (∑' t : ℕ, ENNReal.ofReal ((runCfg (t + 1) c₀).prob (fun d => ¬ d.done ∨ t < d.cost))) = _
  simp_rw [htail]
  rw [← haltE_tsum]
  refine congrArg (haltE c₀) ?_
  funext _ k
  rw [tsum_eq_sum (s := Finset.range k)]
  · have hsum : (∑ t ∈ Finset.range k, if t < k then (1 : ENNReal) else 0) =
        ∑ _t ∈ Finset.range k, (1 : ENNReal) :=
      Finset.sum_congr rfl fun t ht => if_pos (Finset.mem_range.mp ht)
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · intro t ht
    rw [Finset.mem_range] at ht
    exact if_neg ht

/-- Anti-vacuity divergence check: any program whose halting probability is strictly less than `1`
has infinite expected bit cost (`expectedCost = ⊤`). -/
theorem expectedCost_eq_top_of_termProb_lt_one (P : RandomProg) (inp : Val)
    (h : termProb P inp < 1) : expectedCost P inp = ⊤ := by
  have h1 : termProb_env P (initEnv inp) < 1 := by
    rwa [← termProb_eq_termProb_env]
  set δ : ENNReal := 1 - termProb_env P (initEnv inp)
  have hδpos : 0 < δ := tsub_pos_of_lt h1
  have hterm_le : ∀ t : ℕ, δ ≤ probCostGt P inp t := by
    intro t
    have hle1 : haltE_le (t + 1) (initCfg P inp) (fun _ _ => 1) ≤
        termProb_env P (initEnv inp) :=
      le_iSup (fun n => haltE_le n (initCfg P inp) (fun _ _ => 1)) (t + 1)
    have hsum1 : (stepN (t + 1) P inp).prob (fun c => c.done) +
        (stepN (t + 1) P inp).prob (fun c => ¬ c.done) = 1 :=
      (stepN (t + 1) P inp).prob_add_not (fun c => c.done)
    have hnn1 : 0 ≤ (stepN (t + 1) P inp).prob (fun c => c.done) := FDist.prob_nonneg _ _
    have hnn2 : 0 ≤ (stepN (t + 1) P inp).prob (fun c => ¬ c.done) := FDist.prob_nonneg _ _
    have hdone_eq : haltE_le (t + 1) (initCfg P inp) (fun _ _ => 1) =
        ENNReal.ofReal ((stepN (t + 1) P inp).prob (fun c => c.done)) := by
      unfold haltE_le stepN
      rw [← FDist.E_enn_indicator]
      refine (runCfg (t + 1) (initCfg P inp)).E_enn_congr fun c _ => ?_
      by_cases hc : c.done <;> simp [hc]
    have h1eq : ENNReal.ofReal ((stepN (t + 1) P inp).prob (fun c => c.done)) +
        ENNReal.ofReal ((stepN (t + 1) P inp).prob (fun c => ¬ c.done)) = 1 := by
      rw [← ENNReal.ofReal_add hnn1 hnn2, hsum1, ENNReal.ofReal_one]
    have hge : δ ≤ ENNReal.ofReal ((stepN (t + 1) P inp).prob (fun c => ¬ c.done)) := by
      rw [tsub_le_iff_left]
      calc (1 : ENNReal) = haltE_le (t + 1) (initCfg P inp) (fun _ _ => 1) +
            ENNReal.ofReal ((stepN (t + 1) P inp).prob (fun c => ¬ c.done)) := by
            rw [hdone_eq, h1eq]
        _ ≤ termProb_env P (initEnv inp) +
            ENNReal.ofReal ((stepN (t + 1) P inp).prob (fun c => ¬ c.done)) :=
            add_le_add hle1 le_rfl
    exact le_trans hge (ENNReal.ofReal_le_ofReal
      ((stepN (t + 1) P inp).prob_mono fun c _ hc => Or.inl hc))
  by_contra hfin
  have hδne : δ ≠ 0 := hδpos.ne'
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hδne hfin
  have hle_sum : (k : ENNReal) * δ ≤ expectedCost P inp := by
    calc (k : ENNReal) * δ = ∑ _t ∈ Finset.range k, δ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range k, probCostGt P inp t := Finset.sum_le_sum fun t _ => hterm_le t
      _ ≤ ∑' t : ℕ, probCostGt P inp t := ENNReal.sum_le_tsum (Finset.range k)
  exact not_lt.mpr hle_sum hk

/-! ### Las Vegas Hoare + Cost + Frame Rules (`LVSpec`) and Wald's Identity -/

/-- Las Vegas Hoare + expected-cost + register-frame specification. -/
def LVSpec (P : RandomProg) (Pre : (ℕ → Val) → Prop)
    (Post : (ℕ → Val) → (ℕ → Val) → Prop) (B : (ℕ → Val) → ENNReal) : Prop :=
  ∀ env, Pre env →
    termProb_env P env = 1 ∧
    (∀ env', ReachHalted P env env' → Post env env' ∧ ∀ r ∉ P.mods, env' r = env r) ∧
    expectedCost_env P env ≤ B env

theorem lvSpec_weaken {P : RandomProg}
    {Pre Pre' : (ℕ → Val) → Prop}
    {Post Post' : (ℕ → Val) → (ℕ → Val) → Prop}
    {B B' : (ℕ → Val) → ENNReal}
    (h : LVSpec P Pre Post B)
    (hPre : ∀ env, Pre' env → Pre env)
    (hPost : ∀ env env', Pre' env → Post env env' → (∀ r ∉ P.mods, env' r = env r) →
      Post' env env')
    (hB : ∀ env, Pre' env → B env ≤ B' env) :
    LVSpec P Pre' Post' B' := by
  intro env hP'
  obtain ⟨ht, hpost, hc⟩ := h env (hPre env hP')
  refine ⟨ht, fun env' hreach => ?_, le_trans hc (hB env hP')⟩
  obtain ⟨hp, hfr⟩ := hpost env' hreach
  exact ⟨hPost env env' hP' hp hfr, hfr⟩

theorem lvSpec_frame {P : RandomProg}
    {Pre : (ℕ → Val) → Prop} {Post : (ℕ → Val) → (ℕ → Val) → Prop}
    {B : (ℕ → Val) → ENNReal} {F : (ℕ → Val) → Prop}
    (h : LVSpec P Pre Post B)
    (hF : ∀ env env', (∀ r ∉ P.mods, env' r = env r) → F env → F env') :
    LVSpec P (fun env => Pre env ∧ F env) (fun env env' => Post env env' ∧ F env') B :=
  lvSpec_weaken h (fun _ hp => hp.1) (fun env env' hp hpost hfr => ⟨hpost, hF env env' hfr hp.2⟩)
    (fun _ _ => le_rfl)

theorem haltE_lift_of_done {P : DetProg} {env : ℕ → Val} {n : ℕ}
    (hd : (stepDet^[n] ⟨env, [P], 0⟩).done) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE ⟨env, [P.lift], 0⟩ f =
      f (stepDet^[n] ⟨env, [P], 0⟩).env (stepDet^[n] ⟨env, [P], 0⟩).cost := by
  set c₀ : Cfg false := ⟨env, [P], 0⟩
  have hlift : (⟨env, [P.lift], 0⟩ : Cfg true) = c₀.lift := rfl
  rw [hlift]
  have hle_eq : ∀ m, n ≤ m →
      haltE_le m c₀.lift f = f (stepDet^[n] c₀).env (stepDet^[n] c₀).cost := by
    intro m hnm
    unfold haltE_le
    rw [runCfg_E_enn_lift]
    have hst : stepDet^[m] c₀ = stepDet^[n] c₀ := by
      have : m = (m - n) + n := by omega
      rw [this, Function.iterate_add_apply, stepDet_iter_done (m - n) hd]
    rw [hst]
    have hdone_lift : (stepDet^[n] c₀).lift.done := by
      change (stepDet^[n] c₀).todo.map Stmt.lift = []
      rw [hd]; rfl
    rw [if_pos hdone_lift]
    rfl
  apply le_antisymm
  · refine iSup_le fun m => ?_
    calc haltE_le m c₀.lift f
        ≤ haltE_le (max m n) c₀.lift f := haltE_le_mono _ _ (le_max_left _ _)
      _ = f (stepDet^[n] c₀).env (stepDet^[n] c₀).cost := hle_eq _ (le_max_right _ _)
  · rw [← hle_eq n le_rfl]
    exact le_iSup (fun m => haltE_le m c₀.lift f) n

theorem lvSpec_of_det {P : DetProg} {Pre : (ℕ → Val) → Prop}
    {Post : (ℕ → Val) → (ℕ → Val) → Prop} {B : (ℕ → Val) → ℕ}
    (h : DetSpec P Pre Post B) :
    LVSpec P.lift Pre Post (fun env => (B env : ENNReal)) := by
  intro env hP
  obtain ⟨n, hd, hpost, hfr, hcost⟩ := h env hP
  have hterm : termProb_env P.lift env = 1 := by
    unfold termProb_env
    exact haltE_lift_of_done hd (fun _ _ => 1)
  refine ⟨hterm, ?_, ?_⟩
  · intro env' hreach
    rw [reachHalted_iff_haltE_pos, haltE_lift_of_done hd] at hreach
    have heq : (stepDet^[n] ⟨env, [P], 0⟩).env = env' := by
      by_contra hne
      simp [hne] at hreach
    subst heq
    exact ⟨hpost, fun r hr => hfr r (by simpa [Stmt.mods_lift] using hr)⟩
  · rw [expectedCost_env_eq_haltE P.lift env hterm, haltE_lift_of_done hd]
    exact Nat.cast_le.mpr hcost

lemma haltE_coin (dst : ℕ) (env : ℕ → Val) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE ⟨env, [.coin dst rfl], 0⟩ f =
      ENNReal.ofReal (1 / 2) * f (envSet env dst (.int 0)) 1 +
      ENNReal.ofReal (1 / 2) * f (envSet env dst (.int 1)) 1 := by
  rw [haltE_step]
  simp only [stepRand, FDist.E_enn_coin, zero_add]
  rw [haltE_done (c := ⟨envSet env dst (.int 0), [], 1⟩) rfl,
      haltE_done (c := ⟨envSet env dst (.int 1), [], 1⟩) rfl]

lemma probEvent_coin (dst : ℕ) (env : ℕ → Val) (Q : (ℕ → Val) → Prop) :
    probEvent_env (.coin dst rfl) env Q =
      by classical exact
        ENNReal.ofReal (1 / 2) * (if Q (envSet env dst (.int 0)) then 1 else 0) +
        ENNReal.ofReal (1 / 2) * (if Q (envSet env dst (.int 1)) then 1 else 0) := by
  classical
  unfold probEvent_env
  exact haltE_coin dst env _

theorem lvSpec_coin (dst : ℕ) (Pre : (ℕ → Val) → Prop) :
    LVSpec (.coin dst rfl) Pre
      (fun env env' => env' = envSet env dst (.int 0) ∨ env' = envSet env dst (.int 1))
      (fun _ => 1) := by
  intro env _
  have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hterm : termProb_env (.coin dst rfl) env = 1 := by
    unfold termProb_env
    rw [haltE_coin]
    simpa using hhalf
  refine ⟨hterm, ?_, ?_⟩
  · intro env' hreach
    refine ⟨?_, reachHalted_frame hreach⟩
    rw [reachHalted_iff_haltE_pos, haltE_coin] at hreach
    by_contra hnot
    push Not at hnot
    simp [hnot.1.symm, hnot.2.symm] at hreach
  · rw [expectedCost_env_eq_haltE _ env hterm, haltE_coin]
    simpa using hhalf.le

lemma haltE_seq (s₁ s₂ : RandomProg) (env : ℕ → Val) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE ⟨env, [.seq s₁ s₂], 0⟩ f =
      haltE ⟨env, [s₁], 0⟩ (fun env₁ k₁ =>
        haltE ⟨env₁, [s₂], 0⟩ (fun env₂ k₂ => f env₂ (k₂ + (k₁ + 1)))) := by
  rw [haltE_step]
  simp only [stepRand, FDist.E_enn_dirac]
  have hcfg1 : (⟨env, [s₁, s₂], 0 + 1⟩ : Cfg true) =
      ((⟨env, [s₁], 0⟩ : Cfg true).addCost 1).pushTodo [s₂] := by
    simp [Cfg.addCost, Cfg.pushTodo]
  rw [hcfg1, haltE_pushTodo, haltE_addCost]
  refine congrArg (haltE ⟨env, [s₁], 0⟩) ?_
  funext env₁ k₁
  have hcfg2 : (⟨env₁, [s₂], k₁ + 1⟩ : Cfg true) =
      (⟨env₁, [s₂], 0⟩ : Cfg true).addCost (k₁ + 1) := by
    simp [Cfg.addCost]
  rw [hcfg2, haltE_addCost]

lemma probEvent_seq (s₁ s₂ : RandomProg) (env : ℕ → Val) (Q : (ℕ → Val) → Prop) :
    probEvent_env (.seq s₁ s₂) env Q =
      haltE ⟨env, [s₁], 0⟩ (fun env₁ _ => probEvent_env s₂ env₁ Q) := by
  classical
  unfold probEvent_env
  exact haltE_seq s₁ s₂ env _

lemma probEvent_seq_det {s₁ : RandomProg} {s₂ : DetProg} {env : ℕ → Val}
    {f : (ℕ → Val) → (ℕ → Val)} {Q : (ℕ → Val) → Prop}
    (hs₂ : ∀ env₁, ReachHalted s₁ env env₁ →
      ∃ n, let c := stepDet^[n] ⟨env₁, [s₂], 0⟩; c.done ∧ c.env = f env₁) :
    probEvent_env (.seq s₁ s₂.lift) env Q =
      probEvent_env s₁ env (fun env₁ => Q (f env₁)) := by
  classical
  rw [probEvent_seq]
  unfold probEvent_env
  refine haltE_congr_reach fun env₁ hreach _ => ?_
  obtain ⟨n, hd, henv⟩ := hs₂ env₁ hreach
  rw [haltE_lift_of_done hd, henv]

theorem lvSpec_seq {s₁ s₂ : RandomProg}
    {Pre₁ Pre₂ : (ℕ → Val) → Prop}
    {Post₁ Post₂ Post : (ℕ → Val) → (ℕ → Val) → Prop}
    {B₁ B₂ B : (ℕ → Val) → ENNReal}
    (h₁ : LVSpec s₁ Pre₁ Post₁ B₁)
    (h₂ : LVSpec s₂ Pre₂ Post₂ B₂)
    (hMid : ∀ env env₁, Pre₁ env → Post₁ env env₁ → (∀ r ∉ s₁.mods, env₁ r = env r) → Pre₂ env₁)
    (hPost : ∀ env env₁ env₂, Pre₁ env → Post₁ env env₁ → Post₂ env₁ env₂ →
      (∀ r ∉ s₁.mods, env₁ r = env r) → (∀ r ∉ s₂.mods, env₂ r = env₁ r) → Post env env₂)
    (hCost : ∀ env, Pre₁ env →
      1 + B₁ env + haltE ⟨env, [s₁], 0⟩ (fun env₁ _ => B₂ env₁) ≤ B env) :
    LVSpec (.seq s₁ s₂) Pre₁ Post B := by
  intro env hP₁
  obtain ⟨ht₁, hpost₁, hc₁⟩ := h₁ env hP₁
  have hterm : termProb_env (.seq s₁ s₂) env = 1 := by
    unfold termProb_env
    rw [haltE_seq]
    calc haltE ⟨env, [s₁], 0⟩ (fun env₁ _ => haltE ⟨env₁, [s₂], 0⟩ (fun _ _ => 1))
        = haltE ⟨env, [s₁], 0⟩ (fun _ _ => 1) := by
          refine haltE_congr_reach fun env₁ hr₁ _ => ?_
          obtain ⟨hp₁, hfr₁⟩ := hpost₁ env₁ hr₁
          exact (h₂ env₁ (hMid env env₁ hP₁ hp₁ hfr₁)).1
      _ = 1 := ht₁
  refine ⟨hterm, ?_, ?_⟩
  · intro env₂ hreach
    refine ⟨?_, reachHalted_frame hreach⟩
    rw [reachHalted_iff_haltE_pos, haltE_seq, haltE_pos_iff_reach] at hreach
    obtain ⟨n₁, c₁, hc₁supp, hd₁, hpos₂⟩ := hreach
    have hr₁ : ReachHalted s₁ env c₁.env := ⟨n₁, c₁, hc₁supp, hd₁, rfl⟩
    have hr₂ : ReachHalted s₂ c₁.env env₂ := (reachHalted_iff_haltE_pos s₂ c₁.env env₂).mpr hpos₂
    obtain ⟨hp₁, hfr₁⟩ := hpost₁ c₁.env hr₁
    obtain ⟨hp₂, hfr₂⟩ := (h₂ c₁.env (hMid env c₁.env hP₁ hp₁ hfr₁)).2.1 env₂ hr₂
    exact hPost env c₁.env env₂ hP₁ hp₁ hp₂ hfr₁ hfr₂
  · rw [expectedCost_env_eq_haltE _ env hterm, haltE_seq]
    have hstep1 : haltE ⟨env, [s₁], 0⟩ (fun env₁ k₁ =>
          haltE ⟨env₁, [s₂], 0⟩ (fun _ k₂ => ((k₂ + (k₁ + 1) : ℕ) : ENNReal))) ≤
        haltE ⟨env, [s₁], 0⟩ (fun env₁ k₁ => B₂ env₁ + ((k₁ : ENNReal) + 1)) := by
      refine haltE_mono_reach fun env₁ hr₁ k₁ => ?_
      obtain ⟨hp₁, hfr₁⟩ := hpost₁ env₁ hr₁
      obtain ⟨ht₂, _, hc₂⟩ := h₂ env₁ (hMid env env₁ hP₁ hp₁ hfr₁)
      have hcast : ∀ k₂ : ℕ, ((k₂ + (k₁ + 1) : ℕ) : ENNReal) = (k₂ : ENNReal) + ((k₁ : ENNReal) + 1) := by
        intro k₂; push_cast; rfl
      simp_rw [hcast]
      have h1 : haltE ⟨env₁, [s₂], 0⟩ (fun _ _ => ((k₁ : ENNReal) + 1)) =
          ((k₁ : ENNReal) + 1) * haltE ⟨env₁, [s₂], 0⟩ (fun _ _ => 1) := by
        simpa using (haltE_const_mul ⟨env₁, [s₂], 0⟩ ((k₁ : ENNReal) + 1) (fun _ _ => 1))
      rw [haltE_add, h1, ← expectedCost_env_eq_haltE s₂ env₁ ht₂]
      have ht2' : haltE ⟨env₁, [s₂], 0⟩ (fun _ _ => 1) = 1 := ht₂
      rw [ht2', mul_one]
      exact add_le_add hc₂ le_rfl
    calc haltE ⟨env, [s₁], 0⟩ (fun env₁ k₁ =>
            haltE ⟨env₁, [s₂], 0⟩ (fun _ k₂ => ((k₂ + (k₁ + 1) : ℕ) : ENNReal)))
        ≤ haltE ⟨env, [s₁], 0⟩ (fun env₁ k₁ => B₂ env₁ + ((k₁ : ENNReal) + 1)) := hstep1
      _ = haltE ⟨env, [s₁], 0⟩ (fun env₁ _ => B₂ env₁) +
          haltE ⟨env, [s₁], 0⟩ (fun _ k₁ => (k₁ : ENNReal)) +
          haltE ⟨env, [s₁], 0⟩ (fun _ _ => 1) := by
          rw [haltE_add, haltE_add, ← add_assoc]
      _ = 1 + expectedCost_env s₁ env + haltE ⟨env, [s₁], 0⟩ (fun env₁ _ => B₂ env₁) := by
          rw [← expectedCost_env_eq_haltE s₁ env ht₁]
          have ht1' : haltE ⟨env, [s₁], 0⟩ (fun _ _ => 1) = 1 := ht₁
          rw [ht1']
          ac_rfl
      _ ≤ 1 + B₁ env + haltE ⟨env, [s₁], 0⟩ (fun env₁ _ => B₂ env₁) := by
          exact add_le_add (add_le_add le_rfl hc₁) le_rfl
      _ ≤ B env := hCost env hP₁

/-- Non-dependent sequential composition corollary when `B₂` has a uniform bound `B₂' env`. -/
theorem lvSpec_seq_const {s₁ s₂ : RandomProg}
    {Pre₁ Pre₂ : (ℕ → Val) → Prop}
    {Post₁ Post₂ Post : (ℕ → Val) → (ℕ → Val) → Prop}
    {B₁ B₂ B₂' : (ℕ → Val) → ENNReal}
    (h₁ : LVSpec s₁ Pre₁ Post₁ B₁)
    (h₂ : LVSpec s₂ Pre₂ Post₂ B₂)
    (hMid : ∀ env env₁, Pre₁ env → Post₁ env env₁ → (∀ r ∉ s₁.mods, env₁ r = env r) → Pre₂ env₁)
    (hPost : ∀ env env₁ env₂, Pre₁ env → Post₁ env env₁ → Post₂ env₁ env₂ →
      (∀ r ∉ s₁.mods, env₁ r = env r) → (∀ r ∉ s₂.mods, env₂ r = env₁ r) → Post env env₂)
    (hB₂ : ∀ env env₁, Pre₁ env → Post₁ env env₁ → (∀ r ∉ s₁.mods, env₁ r = env r) →
      B₂ env₁ ≤ B₂' env) :
    LVSpec (.seq s₁ s₂) Pre₁ Post (fun env => 1 + B₁ env + B₂' env) := by
  refine lvSpec_seq h₁ h₂ hMid hPost fun env hP₁ => ?_
  obtain ⟨ht₁, hpost₁, _⟩ := h₁ env hP₁
  have hle : haltE ⟨env, [s₁], 0⟩ (fun env₁ _ => B₂ env₁) ≤ B₂' env := by
    calc haltE ⟨env, [s₁], 0⟩ (fun env₁ _ => B₂ env₁)
        ≤ haltE ⟨env, [s₁], 0⟩ (fun _ _ => B₂' env) := by
          refine haltE_mono_reach fun env₁ hr₁ _ => ?_
          obtain ⟨hp₁, hfr₁⟩ := hpost₁ env₁ hr₁
          exact hB₂ env env₁ hP₁ hp₁ hfr₁
      _ = B₂' env * haltE ⟨env, [s₁], 0⟩ (fun _ _ => 1) := by
          simpa using haltE_const_mul ⟨env, [s₁], 0⟩ (B₂' env) (fun _ _ => 1)
      _ = B₂' env := by
          have ht1' : haltE ⟨env, [s₁], 0⟩ (fun _ _ => 1) = 1 := ht₁
          rw [ht1', mul_one]
  exact add_le_add le_rfl hle

theorem lvSpec_ite {cond : Expr} {t f : RandomProg}
    {Pre : (ℕ → Val) → Prop} {Post : (ℕ → Val) → (ℕ → Val) → Prop}
    {Bt Bf : (ℕ → Val) → ENNReal}
    (ht : LVSpec t (fun env => Pre env ∧ (evalExpr env cond).1.toBool = true) Post Bt)
    (hf : LVSpec f (fun env => Pre env ∧ (evalExpr env cond).1.toBool = false) Post Bf) :
    LVSpec (.ite cond t f) Pre Post
      (fun env => ((evalExpr env cond).2 : ENNReal) +
        if (evalExpr env cond).1.toBool then Bt env else Bf env) := by
  intro env hP
  have hstep : ∀ g : (ℕ → Val) → ℕ → ENNReal,
      haltE ⟨env, [.ite cond t f], 0⟩ g =
      haltE ⟨env, [if (evalExpr env cond).1.toBool then t else f], 0⟩
        (fun env' k => g env' (k + (evalExpr env cond).2)) := by
    intro g
    rw [haltE_step]
    simp only [stepRand, FDist.E_enn_dirac]
    have hcfg : (⟨env, [if (evalExpr env cond).1.toBool then t else f], 0 + (evalExpr env cond).2⟩ :
        Cfg true) =
        (⟨env, [if (evalExpr env cond).1.toBool then t else f], 0⟩ : Cfg true).addCost
          (evalExpr env cond).2 := by
      simp [Cfg.addCost]
    rw [hcfg, haltE_addCost]
  cases hb : (evalExpr env cond).1.toBool
  · obtain ⟨htf, hpf, hcf⟩ := hf env ⟨hP, hb⟩
    have hterm : termProb_env (.ite cond t f) env = 1 := by
      unfold termProb_env
      rw [hstep, hb]
      exact htf
    refine ⟨hterm, ?_, ?_⟩
    · intro env' hreach
      refine ⟨?_, reachHalted_frame hreach⟩
      rw [reachHalted_iff_haltE_pos, hstep, hb] at hreach
      exact (hpf env' ((reachHalted_iff_haltE_pos f env env').mpr hreach)).1
    · rw [expectedCost_env_eq_haltE _ env hterm, hstep, hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcast : ∀ k : ℕ, ((k + (evalExpr env cond).2 : ℕ) : ENNReal) =
          (k : ENNReal) + ((evalExpr env cond).2 : ENNReal) := fun k => by push_cast; rfl
      simp_rw [hcast]
      rw [haltE_add]
      have hconst : haltE ⟨env, [f], 0⟩ (fun _ _ => ((evalExpr env cond).2 : ENNReal)) =
          ((evalExpr env cond).2 : ENNReal) := by
        have h1 : haltE ⟨env, [f], 0⟩ (fun _ _ => ((evalExpr env cond).2 : ENNReal) * 1) =
            ((evalExpr env cond).2 : ENNReal) * haltE ⟨env, [f], 0⟩ (fun _ _ => 1) :=
          haltE_const_mul _ _ _
        have htf' : haltE ⟨env, [f], 0⟩ (fun _ _ => 1) = 1 := htf
        simpa [htf'] using h1
      rw [hconst, ← expectedCost_env_eq_haltE f env htf, add_comm]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact add_le_add le_rfl hcf
  · obtain ⟨htt, hpt, hct⟩ := ht env ⟨hP, hb⟩
    have hterm : termProb_env (.ite cond t f) env = 1 := by
      unfold termProb_env
      rw [hstep, hb]
      exact htt
    refine ⟨hterm, ?_, ?_⟩
    · intro env' hreach
      refine ⟨?_, reachHalted_frame hreach⟩
      rw [reachHalted_iff_haltE_pos, hstep, hb] at hreach
      exact (hpt env' ((reachHalted_iff_haltE_pos t env env').mpr hreach)).1
    · rw [expectedCost_env_eq_haltE _ env hterm, hstep, hb]
      simp only [↓reduceIte]
      have hcast : ∀ k : ℕ, ((k + (evalExpr env cond).2 : ℕ) : ENNReal) =
          (k : ENNReal) + ((evalExpr env cond).2 : ENNReal) := fun k => by push_cast; rfl
      simp_rw [hcast]
      rw [haltE_add]
      have hconst : haltE ⟨env, [t], 0⟩ (fun _ _ => ((evalExpr env cond).2 : ENNReal)) =
          ((evalExpr env cond).2 : ENNReal) := by
        have h1 : haltE ⟨env, [t], 0⟩ (fun _ _ => ((evalExpr env cond).2 : ENNReal) * 1) =
            ((evalExpr env cond).2 : ENNReal) * haltE ⟨env, [t], 0⟩ (fun _ _ => 1) :=
          haltE_const_mul _ _ _
        have htt' : haltE ⟨env, [t], 0⟩ (fun _ _ => 1) = 1 := htt
        simpa [htt'] using h1
      rw [hconst, ← expectedCost_env_eq_haltE t env htt, add_comm]
      rw [hb]
      simp only [↓reduceIte]
      exact add_le_add le_rfl hct

/-- **General Wald's Identity** for randomized `while cond body`: when `body` halts with
probability `1` on `Inv ∧ cond`, preserves `Inv`, exits the guard with probability at least
`p ∈ (0, 1]`, and has uniform expected cost `≤ B`, the loop halts with probability `1`, satisfies
`Inv ∧ ¬ cond`, and has expected cost `≤ C_exit + (B + C_enter) / p`. -/
theorem lvSpec_while_wald (cond : Expr) (body : RandomProg)
    (Inv : (ℕ → Val) → Prop) (B : ENNReal) (p : ℝ) (C_enter C_exit : ℕ)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hBody : LVSpec body (fun env => Inv env ∧ (evalExpr env cond).1.toBool = true)
      (fun _ env' => Inv env') (fun _ => B))
    (hSucc : ∀ env, Inv env → (evalExpr env cond).1.toBool = true →
      ENNReal.ofReal p ≤ probEvent_env body env (fun env' => (evalExpr env' cond).1.toBool = false))
    (hEnter : ∀ env, Inv env → (evalExpr env cond).1.toBool = true →
      (evalExpr env cond).2 ≤ C_enter)
    (hExit : ∀ env, Inv env → (evalExpr env cond).1.toBool = false →
      (evalExpr env cond).2 ≤ C_exit) :
    LVSpec (.while cond body) Inv
      (fun _ env' => Inv env' ∧ (evalExpr env' cond).1.toBool = false)
      (fun _ => (C_exit : ENNReal) + (B + (C_enter : ENNReal)) / ENNReal.ofReal p) := by
  classical
  set L : RandomProg := .while cond body
  set isCont : (ℕ → Val) → Prop := fun env => (evalExpr env cond).1.toBool = true
  have hcont_prob : ∀ env, Inv env → isCont env →
      probEvent_env body env isCont ≤ ENNReal.ofReal (1 - p) := by
    intro env hI hct
    obtain ⟨htb, _, _⟩ := hBody env ⟨hI, hct⟩
    have hsplit : probEvent_env body env isCont +
        probEvent_env body env (fun env' => (evalExpr env' cond).1.toBool = false) = 1 := by
      unfold probEvent_env
      rw [← haltE_add]
      refine Eq.trans (congrArg (haltE ⟨env, [body], 0⟩) ?_) htb
      funext env' _
      dsimp only [isCont]
      by_cases h : (evalExpr env' cond).1.toBool = true
      · simp [h]
      · have hf : (evalExpr env' cond).1.toBool = false := Bool.eq_false_iff.mpr h
        simp [h, hf]
    have hsp := hSucc env hI hct
    have hsum_one : ENNReal.ofReal (1 - p) + ENNReal.ofReal p = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hp0.le]
      simp
    have hle : probEvent_env body env isCont + ENNReal.ofReal p ≤
        ENNReal.ofReal (1 - p) + ENNReal.ofReal p := by
      calc probEvent_env body env isCont + ENNReal.ofReal p
          ≤ probEvent_env body env isCont +
              probEvent_env body env (fun env' => (evalExpr env' cond).1.toBool = false) :=
            add_le_add le_rfl hsp
        _ = 1 := hsplit
        _ = ENNReal.ofReal (1 - p) + ENNReal.ofReal p := hsum_one.symm
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle
  -- Step 1: Almost-sure termination via contraction of `D = ⨆_{Inv e} (1 - termProb_env L e)`.
  have hterm_all : ∀ env, Inv env → termProb_env L env = 1 := by
    set D : ENNReal := ⨆ e : {e // Inv e}, (1 - termProb_env L e.1)
    have hD_le_one : D ≤ 1 := iSup_le fun _ => tsub_le_self
    have hD_ne_top : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hD_le_one
    have hD_contr : D ≤ ENNReal.ofReal (1 - p) * D := by
      refine iSup_le fun ⟨env, hI⟩ => ?_
      cases hb : (evalExpr env cond).1.toBool
      · have ht1 : termProb_env L env = 1 := by
          unfold termProb_env
          rw [haltE_step]
          simp only [L, stepRand, hb, Bool.false_eq_true, ↓reduceIte, FDist.E_enn_dirac]
          exact haltE_done (c := ⟨env, [], 0 + (evalExpr env cond).2⟩) rfl (fun _ _ => 1)
        rw [ht1, tsub_self]
        exact bot_le
      · obtain ⟨htb, hpb, _⟩ := hBody env ⟨hI, hb⟩
        have hstepL : termProb_env L env =
            haltE ⟨env, [body], 0⟩ (fun env' _ => termProb_env L env') := by
          unfold termProb_env
          rw [haltE_step]
          simp only [L, stepRand, hb, ↓reduceIte, FDist.E_enn_dirac]
          have hcfg1 : (⟨env, [body, L], 0 + (evalExpr env cond).2⟩ : Cfg true) =
              ((⟨env, [body], 0⟩ : Cfg true).addCost (evalExpr env cond).2).pushTodo [L] := by
            simp [Cfg.addCost, Cfg.pushTodo]
          rw [hcfg1, haltE_pushTodo, haltE_addCost]
          refine congrArg (haltE ⟨env, [body], 0⟩) ?_
          funext env' k
          have hcfg2 : (⟨env', [L], k + (evalExpr env cond).2⟩ : Cfg true) =
              (⟨env', [L], 0⟩ : Cfg true).addCost (k + (evalExpr env cond).2) := by
            simp [Cfg.addCost]
          rw [hcfg2, haltE_addCost]
        have hdef_le : ∀ env', Inv env' → 1 - D ≤ termProb_env L env' := by
          intro env' hI'
          have hleD : 1 - termProb_env L env' ≤ D :=
            le_iSup (fun e : {e // Inv e} => 1 - termProb_env L e.1) ⟨env', hI'⟩
          have h1 : 1 - D ≤ 1 - (1 - termProb_env L env') := tsub_le_tsub_left hleD 1
          have h2 : 1 - (1 - termProb_env L env') = termProb_env L env' :=
            ENNReal.sub_sub_cancel ENNReal.one_ne_top (haltE_one_le_one _)
          rwa [h2] at h1
        have hlow : haltE ⟨env, [body], 0⟩
            (fun env' _ => if isCont env' then 1 - D else 1) ≤ termProb_env L env := by
          rw [hstepL]
          refine haltE_mono_reach fun env' hr _ => ?_
          have hI' := (hpb env' hr).1
          by_cases hct : isCont env'
          · rw [if_pos hct]; exact hdef_le env' hI'
          · rw [if_neg hct]
            have hbf : (evalExpr env' cond).1.toBool = false := by
              cases h : (evalExpr env' cond).1.toBool
              · rfl
              · exact absurd h hct
            have ht1 : termProb_env L env' = 1 := by
              unfold termProb_env
              rw [haltE_step]
              simp only [L, stepRand, hbf, Bool.false_eq_true, ↓reduceIte, FDist.E_enn_dirac]
              exact haltE_done (c := ⟨env', [], 0 + (evalExpr env' cond).2⟩) rfl (fun _ _ => 1)
            rw [ht1]
        have hadd_eq : haltE ⟨env, [body], 0⟩ (fun env' _ => if isCont env' then 1 - D else 1) +
            D * probEvent_env body env isCont = 1 := by
          unfold probEvent_env
          rw [← haltE_const_mul, ← haltE_add]
          refine Eq.trans (congrArg (haltE ⟨env, [body], 0⟩) ?_) htb
          funext env' _
          by_cases hct : isCont env'
          · simp only [hct, ↓reduceIte, mul_one]
            exact tsub_add_cancel_of_le hD_le_one
          · simp [hct]
        have hle_sum : 1 ≤ termProb_env L env + ENNReal.ofReal (1 - p) * D := by
          calc (1 : ENNReal)
              = haltE ⟨env, [body], 0⟩ (fun env' _ => if isCont env' then 1 - D else 1) +
                D * probEvent_env body env isCont := hadd_eq.symm
            _ ≤ termProb_env L env + D * ENNReal.ofReal (1 - p) :=
                add_le_add hlow (mul_le_mul_left' (hcont_prob env hI hb) D)
            _ = termProb_env L env + ENNReal.ofReal (1 - p) * D := by rw [mul_comm D]
        exact tsub_le_iff_left.mpr hle_sum
    have hD_zero : D = 0 := by
      have hreal : D.toReal ≤ (1 - p) * D.toReal := by
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_ne_top) hD_contr
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h1
        exact h1
      have hD0 : D.toReal = 0 := by
        have hnn : 0 ≤ D.toReal := ENNReal.toReal_nonneg
        nlinarith
      exact (ENNReal.toReal_eq_zero_iff D).mp hD0 |>.resolve_right hD_ne_top
    intro env hI
    have hle0 : 1 - termProb_env L env ≤ 0 := by
      rw [← hD_zero]
      exact le_iSup (fun e : {e // Inv e} => 1 - termProb_env L e.1) ⟨env, hI⟩
    have hge1 : 1 ≤ termProb_env L env := tsub_eq_zero_iff_le.mp (le_antisymm hle0 bot_le)
    exact le_antisymm (haltE_one_le_one _) hge1
  -- Step 2: Reachable halted postcondition by induction on `n` for `haltE_le n`.
  have hbad_zero : ∀ n env, Inv env →
      haltE_le n ⟨env, [L], 0⟩
        (fun env' _ => if Inv env' ∧ (evalExpr env' cond).1.toBool = false then 0 else 1) = 0 := by
    intro n
    induction n with
    | zero =>
      intro env _
      simp [haltE_le, runCfg, FDist.E_enn_dirac, Cfg.done]
    | succ n ih =>
      intro env hI
      cases hb : (evalExpr env cond).1.toBool
      · rw [haltE_le_step]
        simp only [L, stepRand, hb, Bool.false_eq_true, ↓reduceIte, FDist.E_enn_dirac]
        rw [haltE_le_done n (c := ⟨env, [], 0 + (evalExpr env cond).2⟩) rfl]
        simp [hI, hb]
      · rw [haltE_le_step]
        simp only [L, stepRand, hb, ↓reduceIte, FDist.E_enn_dirac]
        have hcfg : (⟨env, [body, L], 0 + (evalExpr env cond).2⟩ : Cfg true) =
            ((⟨env, [body], 0⟩ : Cfg true).addCost (evalExpr env cond).2).pushTodo [L] := by
          simp [Cfg.addCost, Cfg.pushTodo]
        rw [hcfg]
        have hle := haltE_le_pushTodo_le n
          ((⟨env, [body], 0⟩ : Cfg true).addCost (evalExpr env cond).2) [L]
          (fun env' _ => if Inv env' ∧ (evalExpr env' cond).1.toBool = false then 0 else 1)
        refine le_antisymm (le_trans hle ?_) bot_le
        rw [haltE_le_addCost]
        unfold haltE_le
        calc (runCfg n ⟨env, [body], 0⟩).E_enn (fun d =>
              if d.done then
                haltE_le n ⟨d.env, [L], d.cost + (evalExpr env cond).2⟩
                  (fun env' _ => if Inv env' ∧ (evalExpr env' cond).1.toBool = false then 0 else 1)
              else 0)
            ≤ (runCfg n ⟨env, [body], 0⟩).E_enn (fun _ => 0) := by
              refine (runCfg n ⟨env, [body], 0⟩).E_enn_mono fun d hd => ?_
              split_ifs with hdone
              · have hI' : Inv d.env := ((hBody env ⟨hI, hb⟩).2.1 d.env ⟨n, d, hd, hdone, rfl⟩).1
                have hadd : haltE_le n ⟨d.env, [L], d.cost + (evalExpr env cond).2⟩
                    (fun env' _ => if Inv env' ∧ (evalExpr env' cond).1.toBool = false then 0 else 1) =
                    haltE_le n ⟨d.env, [L], 0⟩
                    (fun env' _ => if Inv env' ∧ (evalExpr env' cond).1.toBool = false then 0 else 1) := by
                  have h1 := haltE_le_addCost n (d.cost + (evalExpr env cond).2)
                    ⟨d.env, [L], 0⟩
                    (fun env' _ => if Inv env' ∧ (evalExpr env' cond).1.toBool = false then 0 else 1)
                  simpa [Cfg.addCost] using h1
                rw [hadd, ih d.env hI']
              · exact le_rfl
          _ = 0 := (runCfg n ⟨env, [body], 0⟩).E_enn_const 0
  -- Step 3: Non-circular finite-`n` induction for Wald's expected cost bound!
  set X : ENNReal := (B + (C_enter : ENNReal)) / ENNReal.ofReal p
  set U : ENNReal := (C_exit : ENNReal) + X
  have hwald_le : ∀ n env, Inv env →
      haltE_le n ⟨env, [L], 0⟩ (fun _ k => (k : ENNReal)) ≤
      if isCont env then U else (C_exit : ENNReal) := by
    intro n
    induction n with
    | zero =>
      intro env _
      simp [haltE_le, runCfg, FDist.E_enn_dirac, Cfg.done]
    | succ n ih =>
      intro env hI
      dsimp only [isCont]
      cases hb : (evalExpr env cond).1.toBool
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [haltE_le_step]
        simp only [L, stepRand, hb, Bool.false_eq_true, ↓reduceIte, FDist.E_enn_dirac, zero_add]
        rw [haltE_le_done n (c := ⟨env, [], (evalExpr env cond).2⟩) rfl]
        exact Nat.cast_le.mpr (hExit env hI hb)
      · simp only [↓reduceIte]
        obtain ⟨htb, hpb, hcb⟩ := hBody env ⟨hI, hb⟩
        rw [haltE_le_step]
        simp only [L, stepRand, hb, ↓reduceIte, FDist.E_enn_dirac]
        have hcg : ((evalExpr env cond).2 : ENNReal) ≤ (C_enter : ENNReal) :=
          Nat.cast_le.mpr (hEnter env hI hb)
        have hcfg : (⟨env, [body, L], 0 + (evalExpr env cond).2⟩ : Cfg true) =
            ((⟨env, [body], 0⟩ : Cfg true).addCost (evalExpr env cond).2).pushTodo [L] := by
          simp [Cfg.addCost, Cfg.pushTodo]
        rw [hcfg]
        have hstep1 : haltE_le n (((⟨env, [body], 0⟩ : Cfg true).addCost (evalExpr env cond).2).pushTodo [L])
              (fun _ k => (k : ENNReal)) ≤
            haltE_le n ⟨env, [body], 0⟩ (fun env' k' =>
              (if isCont env' then U else (C_exit : ENNReal)) +
                ((k' : ENNReal) + ((evalExpr env cond).2 : ENNReal))) := by
          have hp := haltE_le_pushTodo_le n
            ((⟨env, [body], 0⟩ : Cfg true).addCost (evalExpr env cond).2) [L]
            (fun _ k => (k : ENNReal))
          refine le_trans hp ?_
          rw [haltE_le_addCost]
          change (runCfg n ⟨env, [body], 0⟩).E_enn
              (fun d => if d.done then
                haltE_le n ⟨d.env, [L], d.cost + (evalExpr env cond).2⟩ (fun _ k => (k : ENNReal))
              else 0) ≤
            (runCfg n ⟨env, [body], 0⟩).E_enn
              (fun d => if d.done then
                (if isCont d.env then U else (C_exit : ENNReal)) +
                  ((d.cost : ENNReal) + ((evalExpr env cond).2 : ENNReal))
              else 0)
          refine (runCfg n ⟨env, [body], 0⟩).E_enn_mono fun d hd => ?_
          by_cases hdone : d.done
          · simp only [hdone, ↓reduceIte]
            have hI' : Inv d.env := (hpb d.env ⟨n, d, hd, hdone, rfl⟩).1
            have hadd : haltE_le n ⟨d.env, [L], d.cost + (evalExpr env cond).2⟩
                (fun _ k => (k : ENNReal)) =
                haltE_le n ⟨d.env, [L], 0⟩ (fun _ k =>
                  (k : ENNReal) + ((d.cost : ENNReal) + ((evalExpr env cond).2 : ENNReal))) := by
              have h1 := haltE_le_addCost n (d.cost + (evalExpr env cond).2)
                ⟨d.env, [L], 0⟩ (fun _ k => (k : ENNReal))
              simpa [Cfg.addCost, Nat.cast_add, add_assoc] using h1
            rw [hadd, haltE_le_add]
            have hconst : haltE_le n ⟨d.env, [L], 0⟩
                (fun _ _ => (d.cost : ENNReal) + ((evalExpr env cond).2 : ENNReal)) ≤
                (d.cost : ENNReal) + ((evalExpr env cond).2 : ENNReal) := by
              have hmul := haltE_le_const_mul n ⟨d.env, [L], 0⟩
                ((d.cost : ENNReal) + ((evalExpr env cond).2 : ENNReal)) (fun _ _ => 1)
              simp only [mul_one] at hmul
              rw [hmul]
              calc ((d.cost : ENNReal) + ((evalExpr env cond).2 : ENNReal)) *
                      haltE_le n ⟨d.env, [L], 0⟩ (fun _ _ => 1)
                  ≤ ((d.cost : ENNReal) + ((evalExpr env cond).2 : ENNReal)) * 1 :=
                    mul_le_mul_left' (haltE_le_le_one n _) _
                _ = (d.cost : ENNReal) + ((evalExpr env cond).2 : ENNReal) := mul_one _
            exact add_le_add (ih d.env hI') hconst
          · simp only [hdone, ↓reduceIte, le_rfl]
        have hstep2 : haltE_le n ⟨env, [body], 0⟩ (fun env' k' =>
              (if isCont env' then U else (C_exit : ENNReal)) +
                ((k' : ENNReal) + ((evalExpr env cond).2 : ENNReal))) ≤
            haltE ⟨env, [body], 0⟩ (fun env' k' =>
              (if isCont env' then U else (C_exit : ENNReal)) +
                ((k' : ENNReal) + ((evalExpr env cond).2 : ENNReal))) :=
          le_iSup (fun m => haltE_le m ⟨env, [body], 0⟩ _) n
        refine le_trans (le_trans hstep1 hstep2) ?_
        rw [haltE_add, haltE_add]
        have hU_split : haltE ⟨env, [body], 0⟩
            (fun env' _ => if isCont env' then U else (C_exit : ENNReal)) =
            (C_exit : ENNReal) + X * probEvent_env body env isCont := by
          unfold probEvent_env
          rw [← haltE_const_mul]
          have hC : (C_exit : ENNReal) = haltE ⟨env, [body], 0⟩ (fun _ _ => (C_exit : ENNReal)) := by
            have h1 := haltE_const_mul ⟨env, [body], 0⟩ (C_exit : ENNReal) (fun _ _ => 1)
            have htb' : haltE ⟨env, [body], 0⟩ (fun _ _ => 1) = 1 := htb
            simpa [htb'] using h1.symm
          conv_rhs => rw [hC]
          rw [← haltE_add]
          refine congrArg (haltE ⟨env, [body], 0⟩) ?_
          funext env' _
          by_cases hct : isCont env' <;> simp only [hct, ↓reduceIte, mul_one, mul_zero, add_zero, U]
        have hcg_term : haltE ⟨env, [body], 0⟩ (fun _ _ => ((evalExpr env cond).2 : ENNReal)) =
            ((evalExpr env cond).2 : ENNReal) := by
          have h1 := haltE_const_mul ⟨env, [body], 0⟩ ((evalExpr env cond).2 : ENNReal) (fun _ _ => 1)
          have htb' : haltE ⟨env, [body], 0⟩ (fun _ _ => 1) = 1 := htb
          simpa [htb'] using h1
        rw [hU_split, hcg_term, ← expectedCost_env_eq_haltE body env htb]
        have hprob := hcont_prob env hI hb
        have hfrac : X * ENNReal.ofReal (1 - p) + (B + (C_enter : ENNReal)) = X := by
          have hp_pos_enn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
          have hp_top_enn : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
          have hsum_one : ENNReal.ofReal (1 - p) + ENNReal.ofReal p = 1 := by
            rw [← ENNReal.ofReal_add (by linarith) hp0.le]; simp
          calc X * ENNReal.ofReal (1 - p) + (B + (C_enter : ENNReal))
              = (B + (C_enter : ENNReal)) * (ENNReal.ofReal (1 - p) / ENNReal.ofReal p) +
                (B + (C_enter : ENNReal)) * (ENNReal.ofReal p / ENNReal.ofReal p) := by
                simp only [X, div_eq_mul_inv, ENNReal.mul_inv_cancel hp_pos_enn hp_top_enn, mul_one]
                ring
            _ = (B + (C_enter : ENNReal)) *
                ((ENNReal.ofReal (1 - p) + ENNReal.ofReal p) / ENNReal.ofReal p) := by
                rw [← mul_add, ENNReal.add_div]
            _ = X := by rw [hsum_one, div_eq_mul_inv, one_mul]; rfl
        calc (C_exit : ENNReal) + X * probEvent_env body env isCont +
              (expectedCost_env body env + ((evalExpr env cond).2 : ENNReal))
            ≤ (C_exit : ENNReal) + X * ENNReal.ofReal (1 - p) + (B + (C_enter : ENNReal)) :=
              add_le_add (add_le_add le_rfl (mul_le_mul_left' hprob X)) (add_le_add hcb hcg)
          _ = (C_exit : ENNReal) + (X * ENNReal.ofReal (1 - p) + (B + (C_enter : ENNReal))) := by
              rw [add_assoc]
          _ = U := by rw [hfrac]
  -- Combine Steps 1, 2, 3 into `LVSpec`.
  intro env hI
  have hterm := hterm_all env hI
  refine ⟨hterm, ?_, ?_⟩
  · intro env' hreach
    refine ⟨?_, reachHalted_frame hreach⟩
    by_contra hbad
    have hpos : 0 < haltE ⟨env, [L], 0⟩
        (fun e _ => if Inv e ∧ (evalExpr e cond).1.toBool = false then 0 else 1) := by
      rw [haltE_pos_iff_reach]
      rcases hreach with ⟨n, c, hc, hd, rfl⟩
      exact ⟨n, c, hc, hd, by simp [hbad]⟩
    have hzero : haltE ⟨env, [L], 0⟩
        (fun e _ => if Inv e ∧ (evalExpr e cond).1.toBool = false then 0 else 1) = 0 := by
      unfold haltE
      simp [hbad_zero _ env hI]
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  · rw [expectedCost_env_eq_haltE L env hterm]
    refine iSup_le fun n => le_trans (hwald_le n env hI) ?_
    split_ifs
    · exact le_rfl
    · exact le_self_add

/-- Guard cost constant for the standard retry loop `while (eq (var flag) (const 0)) body`
when `flag ∈ {0, 1}`: entry guard costs `8`, exit guard costs `10`, and `10 + 2 * (B + 8) = 2 * (B + 13)`. -/
def retryGuardCost : ℕ := 13

/-- **Wald's identity for the standard Las Vegas retry loop**
`while (eq (var flag) (const 0)) body`: when `body` halts with probability `1`, preserves `Inv`
and keeps `flag ∈ {0, 1}`, sets `flag = 1` with probability at least `1/2`, and has expected cost
at most `B` uniformly on `Inv ∧ flag = 0`, the retry loop halts with probability `1`, satisfies
`Inv ∧ flag = 1`, and has expected cost at most `2 * (B + retryGuardCost)`. -/
theorem lvSpec_retry (flag : ℕ) (body : RandomProg)
    (Inv : (ℕ → Val) → Prop) (B : ENNReal)
    (hBody : LVSpec body (fun env => Inv env ∧ env flag = .int 0)
      (fun _ env' => Inv env' ∧ (env' flag = .int 0 ∨ env' flag = .int 1))
      (fun _ => B))
    (hSucc : ∀ env, Inv env → env flag = .int 0 →
      ENNReal.ofReal (1 / 2) ≤ probEvent_env body env (fun env' => env' flag = .int 1)) :
    LVSpec (.while (.eq (.var flag) (.const 0)) body)
      (fun env => Inv env ∧ (env flag = .int 0 ∨ env flag = .int 1))
      (fun _ env' => Inv env' ∧ env' flag = .int 1)
      (fun _ => 2 * (B + (retryGuardCost : ENNReal))) := by
  set cond : Expr := .eq (.var flag) (.const 0)
  have hcond_zero : ∀ env, env flag = .int 0 →
      (evalExpr env cond).1.toBool = true ∧ (evalExpr env cond).2 = 8 := by
    intro env h0
    simp only [cond, evalExpr, h0, ↓reduceIte, Val.toBool_int_one, Val.bitLen_int,
      Int.natAbs_zero, Nat.size_zero]
    exact ⟨trivial, trivial⟩
  have hcond_one : ∀ env, env flag = .int 1 →
      (evalExpr env cond).1.toBool = false ∧ (evalExpr env cond).2 = 10 := by
    intro env h1
    have hne : Val.int 1 ≠ Val.int 0 := by intro h; injection h with h; omega
    have hs1 : (1 : ℕ).size = 1 := by decide
    simp only [cond, evalExpr, h1, hne, ↓reduceIte, Val.toBool_int_zero, Val.bitLen_int,
      Int.natAbs_one, Int.natAbs_zero, Nat.size_zero, hs1]
    exact ⟨trivial, trivial⟩
  have hwald := lvSpec_while_wald cond body
    (fun env => Inv env ∧ (env flag = .int 0 ∨ env flag = .int 1))
    B (1 / 2) 8 10 (by norm_num) (by norm_num)
    (lvSpec_weaken hBody
      (fun env ⟨⟨hI, h01⟩, hct⟩ => by
        rcases h01 with h0 | h1
        · exact ⟨hI, h0⟩
        · rw [(hcond_one env h1).1] at hct; exact absurd hct (by decide))
      (fun _ _ _ hp _ => hp)
      (fun _ _ => le_rfl))
    (fun env ⟨hI, h01⟩ hct => by
      have h0 : env flag = .int 0 := by
        rcases h01 with h0 | h1
        · exact h0
        · rw [(hcond_one env h1).1] at hct; exact absurd hct (by decide)
      refine le_trans (hSucc env hI h0) ?_
      unfold probEvent_env
      refine haltE_mono_fn _ fun env' _ => ?_
      by_cases h1 : env' flag = .int 1
      · simp [h1, (hcond_one env' h1).1]
      · simp [h1])
    (fun env ⟨_, h01⟩ hct => by
      rcases h01 with h0 | h1
      · exact (hcond_zero env h0).2.le
      · rw [(hcond_one env h1).1] at hct; exact absurd hct (by decide))
    (fun env ⟨_, h01⟩ hcf => by
      rcases h01 with h0 | h1
      · rw [(hcond_zero env h0).1] at hcf; exact absurd hcf (by decide)
      · exact (hcond_one env h1).2.le)
  refine lvSpec_weaken hwald (fun _ h => h) ?_ ?_
  · intro _ env' _ ⟨⟨hI', h01'⟩, hcf⟩ _
    rcases h01' with h0 | h1
    · rw [(hcond_zero env' h0).1] at hcf; exact absurd hcf (by decide)
    · exact ⟨hI', h1⟩
  · intro _ _
    have hdiv : ∀ x : ENNReal, x / ENNReal.ofReal (1 / 2) = 2 * x := by
      intro x
      have h2 : ENNReal.ofReal (1 / 2) = (2 : ENNReal)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      rw [h2, div_eq_mul_inv, inv_inv, mul_comm]
    rw [hdiv]
    unfold retryGuardCost
    have hnum : (10 : ENNReal) + 2 * (B + 8) = 2 * (B + 13) := by
      have h16 : (2 : ENNReal) * 8 = 16 := by norm_cast
      have h26 : (2 : ENNReal) * 13 = 26 := by norm_cast
      have h1016 : (10 : ENNReal) + 16 = 26 := by norm_cast
      rw [mul_add, mul_add, h16, h26, ← h1016]
      ac_rfl
    exact hnum.le

/-- Convert an `LVSpec` proof into the endpoint Las Vegas theorem format (`termProb = 1`,
`expectedCost ≤ B₀`, and positive-probability output correctness). -/
theorem lvSpec_to_endpoint {P : RandomProg} {Pre : (ℕ → Val) → Prop}
    {Post : (ℕ → Val) → (ℕ → Val) → Prop} {B : (ℕ → Val) → ENNReal}
    {inp : Val} {B₀ : ENNReal}
    (h : LVSpec P Pre Post B)
    (hPre : Pre (initEnv inp))
    (hB : B (initEnv inp) ≤ B₀) :
    termProb P inp = 1 ∧
    expectedCost P inp ≤ B₀ ∧
    ∀ y : Val, 0 < haltProb P inp y →
      ∃ env', Post (initEnv inp) env' ∧ (∀ r ∉ P.mods, env' r = initEnv inp r) ∧ env' 1 = y := by
  obtain ⟨ht, hpost, hc⟩ := h (initEnv inp) hPre
  refine ⟨?_, ?_, ?_⟩
  · rw [termProb_eq_termProb_env]; exact ht
  · rw [expectedCost_eq_expectedCost_env]; exact le_trans hc hB
  · intro y hy
    obtain ⟨env', hreach, hout⟩ := (haltProb_pos_iff P inp y).mp hy
    obtain ⟨hp, hfr⟩ := hpost env' hreach
    exact ⟨env', hp, hfr, hout⟩

end Graded.BitWhile
