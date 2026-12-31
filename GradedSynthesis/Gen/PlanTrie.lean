import GradedSynthesis.Gen.PlanList
import GradedSynthesis.Exec.Lazy

/-!
# Tables of the public data as binary tries (Theorem 2.2)

The generators read the tables of the public data of the recursion (the banks and the routers of
the supplies, Lemma 6.2) once per gate. A list is read in one step per cell before the entry; a
table stored as a binary trie (`Exec.Trie`, `Exec/Lazy.lean`) keyed by the `B` low bits of the
index is read in `O(B)` operations on numbers below `2^Z`.

* `key B i`, `keyC B i`: the `B` low bits of `i`, least significant first (`keyC_val`); distinct
  indices below `2^B` have distinct keys (`key_inj`);
* `trieOf B t i L`, `trieOfC B t i L`: the trie `t` with the entries of `L` inserted at the keys
  of `i, i + 1, …`;
* `getTC B d t i`: the entry at the key of `i` (default `d`); **`getTC_trieOf`**: the trie of a
  list `L` of length at most `2^B` returns `L.getD i d` at every index `i < 2^B`;
* costs: `keyC_cost_le`, `getTC_cost_le` (at most `(B + 1)(2 cB Z + 2)`), `trieOfC_cost_le`
  (at most `(B + 2)(2 cB Z + 2)` per entry).
-/

namespace Graded

namespace Gen

namespace Plan

open Exec

/-! ### Keys -/

/-- The key of the index `i`: its `B` low bits, least significant first. -/
def key (B i : ℕ) : List Bool := (List.range B).map i.testBit

/-- **The counted key** of the index `i`. -/
def keyC (B i : ℕ) : Cnt (List Bool) := do
  let js ← Gen.rangeC B
  mapC (fun j => testBitC i j) js

@[simp] lemma keyC_val (B i : ℕ) : (keyC B i).val = key B i := by
  simp [keyC, rangeC_val', key]

@[simp] lemma length_key (B i : ℕ) : (key B i).length = B := by simp [key]

/-- Distinct indices below `2^B` have distinct keys. -/
lemma key_inj {B i j : ℕ} (hi : i < 2 ^ B) (hj : j < 2 ^ B) (h : key B i = key B j) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < B
  · have e := congrArg (fun L => L.getD k false) h
    simpa [key, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk] using e
  · have hB : 2 ^ B ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hi hB),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hj hB)]

/-! ### Tries of lists -/

/-- The trie `t` with the entries of `L` inserted at the keys of `i, i + 1, …`. -/
def trieOf {V : Type} (B : ℕ) : Trie V → ℕ → List V → Trie V
  | t, _, [] => t
  | t, i, v :: vs => trieOf B (t.insert (key B i) v) (i + 1) vs

/-- **The counted trie of a list**: the entries of `L` inserted into `t` at the keys of
`i, i + 1, …`, one key and one insertion per entry. -/
def trieOfC {V : Type} (B : ℕ) : Trie V → ℕ → List V → Cnt (Trie V)
  | t, _, [] => pure t
  | t, i, v :: vs => do
    let k ← keyC B i
    let t' ← t.insertC k v
    let i' ← addN i 1
    trieOfC B t' i' vs

@[simp] lemma trieOfC_val {V : Type} (B : ℕ) :
    ∀ (t : Trie V) (i : ℕ) (L : List V), (trieOfC B t i L).val = trieOf B t i L
  | t, i, [] => rfl
  | t, i, v :: vs => by
    simp only [trieOfC, trieOf, val_bind, keyC_val, Trie.insertC_val, addN_val]
    exact trieOfC_val B _ _ vs

/-- The entries of the trie of a list: at an index `j ≥ i` the entry `j − i` of the list if there
is one, the entry of `t` otherwise. -/
lemma find?_trieOf {V : Type} {B : ℕ} :
    ∀ (t : Trie V) (i : ℕ) (L : List V) (j : ℕ), i + L.length ≤ 2 ^ B → j < 2 ^ B →
      (trieOf B t i L).find? (key B j) =
        if i ≤ j then (L[j - i]?).or (t.find? (key B j)) else t.find? (key B j)
  | t, i, [], j, _, _ => by
    simp only [trieOf, List.getElem?_nil, Option.none_or, ite_self]
  | t, i, v :: vs, j, hL, hj => by
    simp only [List.length_cons] at hL
    have hi : i < 2 ^ B := by omega
    have ih := find?_trieOf (t.insert (key B i) v) (i + 1) vs j (by omega) hj
    simp only [trieOf]
    rw [ih]
    rcases lt_trichotomy j i with hji | rfl | hji
    · have hne : key B i ≠ key B j := fun e => by have := key_inj hi hj e; omega
      rw [if_neg (by omega), if_neg (by omega), Trie.find?_insert_ne _ _ _ _ hne]
    · rw [if_neg (by omega), if_pos le_rfl, Trie.find?_insert_self, Nat.sub_self]
      rfl
    · have hne : key B i ≠ key B j := fun e => by have := key_inj hi hj e; omega
      rw [if_pos (by omega), if_pos (by omega), Trie.find?_insert_ne _ _ _ _ hne]
      have e : j - i = (j - (i + 1)) + 1 := by omega
      rw [e, List.getElem?_cons_succ]

/-- **The trie of a list** returns the entries of the list. -/
lemma find?_trieOf_leaf {V : Type} {B : ℕ} {L : List V} (hL : L.length ≤ 2 ^ B) {j : ℕ}
    (hj : j < 2 ^ B) : (trieOf B (Trie.leaf : Trie V) 0 L).find? (key B j) = L[j]? := by
  rw [find?_trieOf _ _ _ _ (by omega) hj, if_pos (Nat.zero_le _), Trie.find?_leaf,
    Option.or_none, Nat.sub_zero]

/-- **The counted entry of a trie** at the key of `i` (default `d`). -/
def getTC {V : Type} (B : ℕ) (d : V) (t : Trie V) (i : ℕ) : Cnt V := do
  let k ← keyC B i
  let r ← t.findC k
  pure (r.getD d)

/-- **The entries of the trie of a list** are those of the list at every index below `2^B`. -/
theorem getTC_trieOf {V : Type} {B : ℕ} (d : V) {L : List V} (hL : L.length ≤ 2 ^ B) {i : ℕ}
    (hi : i < 2 ^ B) : (getTC B d (trieOf B Trie.leaf 0 L) i).val = L.getD i d := by
  simp only [getTC, val_bind, keyC_val, Trie.findC_val, val_pure]
  rw [find?_trieOf_leaf hL hi, List.getD_eq_getElem?_getD]

/-! ### Costs -/

lemma keyC_cost_le {Z : ℕ} (B i : ℕ) (hB : B < 2 ^ Z) (hi : i < 2 ^ Z) :
    (keyC B i).cost ≤ B * (2 * cB Z + 1) := by
  simp only [keyC, cost_bind, rangeC_val']
  have h1 : (Gen.rangeC B).cost ≤ B * cB Z := rangeC_cost_le' hB
  have h2 := mapC_cost_le (fun j => testBitC i j) (List.range B) (B := cB Z) fun j hj => by
    rw [List.mem_range] at hj
    exact cN_le_cB hi (by omega)
  rw [List.length_range] at h2
  have e : B * (2 * cB Z + 1) = B * cB Z + B * (cB Z + 1) := by ring
  omega

/-- A read of a trie costs at most `(B + 1)(2 cB Z + 2)`. -/
theorem getTC_cost_le {V : Type} {Z : ℕ} (B : ℕ) (d : V) (t : Trie V) (i : ℕ) (hB : B < 2 ^ Z)
    (hi : i < 2 ^ Z) : (getTC B d t i).cost ≤ (B + 1) * (2 * cB Z + 2) := by
  simp only [getTC, cost_bind, keyC_val, cost_pure]
  have h1 := keyC_cost_le B i hB hi
  have h2 : (t.findC (key B i)).cost = B + 1 := by
    show (key B i).length + 1 = B + 1
    rw [length_key]
  have e : (B + 1) * (2 * cB Z + 2) = B * (2 * cB Z + 1) + (B + 1) + (2 * cB Z + 1) := by ring
  omega

/-- Building the trie of a list costs at most `(B + 2)(2 cB Z + 2)` per entry. -/
theorem trieOfC_cost_le {V : Type} {Z : ℕ} (B : ℕ) (hB : B < 2 ^ Z) :
    ∀ (t : Trie V) (i : ℕ) (L : List V), i + L.length < 2 ^ Z →
      (trieOfC B t i L).cost ≤ L.length * ((B + 2) * (2 * cB Z + 2))
  | t, i, [], _ => by simp [trieOfC]
  | t, i, v :: vs, hL => by
    simp only [List.length_cons] at hL
    simp only [trieOfC, cost_bind, keyC_val, Trie.insertC_val, addN_val]
    have h1 := keyC_cost_le B i hB (by omega)
    have h2 : (t.insertC (key B i) v).cost = B + 1 := by
      show (key B i).length + 1 = B + 1
      rw [length_key]
    have h3 : (addN i 1).cost ≤ cB Z := cN_le_cB (by omega) (by
      have : 1 ≤ 2 ^ Z := Nat.one_le_two_pow
      omega)
    have h4 := trieOfC_cost_le B hB (t.insert (key B i) v) (i + 1) vs (by omega)
    simp only [List.length_cons]
    have e : (vs.length + 1) * ((B + 2) * (2 * cB Z + 2)) =
        vs.length * ((B + 2) * (2 * cB Z + 2)) + B * (2 * cB Z + 1) + (B + 1) + cB Z +
          (3 * cB Z + 3) := by ring
    omega

end Plan

end Gen

end Graded
