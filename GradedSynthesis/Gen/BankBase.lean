import GradedSynthesis.Gen.Reg

/-!
# Counted lookups, scans and tables for the routing banks (Section 6.4)

The generators of the routing banks (Lemma 6.2 and Section 6.4) read tables (switch settings, link
choices, partial matchings) and search lists. This file gives the counted versions of these
list operations, in the discipline of `Gen/Core.lean`: one operation per list cell traversed or
produced, matches on list and number constructors free.

* `nthC d l i`: the entry `i` of `l` (default `d`), at most `i + 1` operations (`nthC_val`).
* `findC p l`: the first element satisfying the counted test `p` (`List.find?`).
* `anyC p l`, `parityC p l`: disjunction and parity of a counted test over a list; the parity is
  the sum in `𝔽₂` (`bv_parityC`).
* `revC l`: the reversed list.
* `tabE α g`: **the table of a function on a ranked type**, its values in increasing rank
  (`getD_tabE`: entry `rk a` is `g a`; `tabE_sum`: on a sum, the left part first;
  `tabE_eq_map_list`: on a type whose enumeration is in rank order, the values along the
  enumeration). Tables are the representation of data families computed in one pass (switch
  settings, permutations, matchings).
-/

namespace Graded

namespace Gen

namespace Bank

open Exec

variable {α β γ : Type}

/-! ### Lookups -/

/-- **A counted lookup**: entry `i` of `l` (default `d`), one operation per cell visited. -/
def nthC (d : α) : List α → ℕ → Cnt α
  | [], _ => do tick 1; pure d
  | a :: _, 0 => do tick 1; pure a
  | _ :: l, i + 1 => do tick 1; nthC d l i

@[simp] lemma nthC_val (d : α) : ∀ (l : List α) (i : ℕ), (nthC d l i).val = l.getD i d
  | [], _ => by simp [nthC]
  | a :: _, 0 => by simp [nthC]
  | _ :: l, i + 1 => by simp [nthC, nthC_val d l i]

lemma nthC_cost_le (d : α) : ∀ (l : List α) (i : ℕ), (nthC d l i).cost ≤ i + 1
  | [], _ => by simp [nthC]
  | a :: _, 0 => by simp [nthC]
  | _ :: l, i + 1 => by
    have := nthC_cost_le d l i
    simp only [nthC, cost_bind, cost_tick]
    omega

/-! ### Scans -/

/-- **A counted search**: the first element passing the counted test, one more operation per
element tested. -/
def findC (p : α → Cnt Bool) : List α → Cnt (Option α)
  | [] => pure none
  | a :: l => do
    let b ← p a
    tick 1
    if b then pure (some a) else findC p l

@[simp] lemma findC_val (p : α → Cnt Bool) :
    ∀ l : List α, (findC p l).val = l.find? fun a => (p a).val
  | [] => rfl
  | a :: l => by
    simp only [findC, val_bind, List.find?_cons]
    cases (p a).val
    · simp [findC_val p l]
    · simp

lemma findC_cost_le (p : α → Cnt Bool) {B : ℕ} :
    ∀ l : List α, (∀ a ∈ l, (p a).cost ≤ B) → (findC p l).cost ≤ l.length * (B + 1)
  | [], _ => by simp [findC]
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := findC_cost_le p l fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [findC, cost_bind, cost_tick, List.length_cons]
    split
    · simp only [cost_pure]; nlinarith
    · nlinarith

/-- **A counted disjunction** of a counted test over a list (stops at the first success). -/
def anyC (p : α → Cnt Bool) : List α → Cnt Bool
  | [] => pure false
  | a :: l => do
    let b ← p a
    tick 1
    if b then pure true else anyC p l

@[simp] lemma anyC_val (p : α → Cnt Bool) : ∀ l : List α, (anyC p l).val = l.any fun a => (p a).val
  | [] => rfl
  | a :: l => by
    simp only [anyC, val_bind, List.any_cons]
    cases (p a).val
    · simp [anyC_val p l]
    · simp

lemma anyC_cost_le (p : α → Cnt Bool) {B : ℕ} :
    ∀ l : List α, (∀ a ∈ l, (p a).cost ≤ B) → (anyC p l).cost ≤ l.length * (B + 1)
  | [], _ => by simp [anyC]
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := anyC_cost_le p l fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [anyC, cost_bind, cost_tick, List.length_cons]
    split
    · simp only [cost_pure]; nlinarith
    · nlinarith

/-- **A counted parity** of a counted test over a list. -/
def parityC (p : α → Cnt Bool) : List α → Cnt Bool
  | [] => pure false
  | a :: l => do
    let b ← p a
    let r ← parityC p l
    tick 1
    pure (xor b r)

/-- The parity is the sum in `𝔽₂`. -/
lemma bv_parityC (p : α → Cnt Bool) :
    ∀ l : List α, bv (parityC p l).val = (l.map fun a => bv (p a).val).sum
  | [] => rfl
  | a :: l => by
    simp only [parityC, val_bind, val_pure, List.map_cons, List.sum_cons, bv_xor,
      bv_parityC p l]

lemma parityC_cost_le (p : α → Cnt Bool) {B : ℕ} :
    ∀ l : List α, (∀ a ∈ l, (p a).cost ≤ B) → (parityC p l).cost ≤ l.length * (B + 1)
  | [], _ => by simp [parityC]
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := parityC_cost_le p l fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [parityC, cost_bind, cost_tick, cost_pure, List.length_cons]
    nlinarith

/-! ### Reversal and constant lists -/

/-- Reversal onto an accumulator, one operation per cell. -/
def revAuxC : List α → List α → Cnt (List α)
  | [], acc => pure acc
  | a :: l, acc => do tick 1; revAuxC l (a :: acc)

/-- **A counted reversal.** -/
def revC (l : List α) : Cnt (List α) := do
  tick 1
  revAuxC l []

lemma revAuxC_val : ∀ (l acc : List α), (revAuxC l acc).val = l.reverse ++ acc
  | [], _ => rfl
  | a :: l, acc => by simp [revAuxC, revAuxC_val l]

lemma revAuxC_cost : ∀ (l acc : List α), (revAuxC l acc).cost = l.length
  | [], _ => rfl
  | a :: l, acc => by
    simp only [revAuxC, cost_bind, cost_tick, revAuxC_cost l, List.length_cons]
    ring

@[simp] lemma revC_val (l : List α) : (revC l).val = l.reverse := by
  simp [revC, revAuxC_val]

@[simp] lemma revC_cost (l : List α) : (revC l).cost = l.length + 1 := by
  simp only [revC, cost_bind, cost_tick, revAuxC_cost]
  ring

/-- **A counted constant list** of length `n` (one operation per cell, and the counter). -/
def replC (n : ℕ) (b : α) : Cnt (List α) := do
  let rs ← Gen.rangeC n
  mapC (fun _ => pure b) rs

@[simp] lemma replC_val (n : ℕ) (b : α) : (replC n b).val = List.replicate n b := by
  simp only [replC, val_bind, mapC_val, val_pure, rangeC_val', List.map_const', List.length_range]

lemma replC_cost_le {n Z : ℕ} (b : α) (h : n < 2 ^ Z) : (replC n b).cost ≤ n * (cB Z + 1) := by
  simp only [replC, cost_bind]
  have h1 := rangeC_cost_le' h
  have h2 := mapC_cost_le (fun _ => (pure b : Cnt α)) (Gen.rangeC n).val (B := 0)
    (fun _ _ => le_refl _)
  rw [rangeC_val', List.length_range] at h2
  rw [rangeC_val']
  nlinarith

/-! ### Tables on ranked types -/

/-- **The table of a function on a ranked type**: its values in increasing rank. -/
def tabE (α : Type) [Rk α] (g : α → β) : List β :=
  List.ofFn fun i : Fin (Rk.card α) => g (Rk.unrk i)

@[simp] lemma length_tabE [Rk α] (g : α → β) : (tabE α g).length = Rk.card α :=
  List.length_ofFn

/-- Entry `rk a` of the table of `g` is `g a`. -/
lemma getD_tabE [Rk α] (g : α → β) (a : α) (d : β) : (tabE α g).getD (Rk.rk a) d = g a := by
  rw [List.getD_eq_getElem?_getD, tabE, List.getElem?_ofFn]
  simp [Rk.unrk_rk]

lemma getElem_tabE [Rk α] (g : α → β) (i : ℕ) (hi : i < (tabE α g).length) :
    (tabE α g)[i] = g (Rk.unrk ⟨i, by simpa using hi⟩) := by
  simp [tabE]

lemma tabE_map [Rk α] (g : α → β) (φ : β → γ) : (tabE α g).map φ = tabE α (φ ∘ g) := by
  simp [tabE, List.map_ofFn, Function.comp_def]

lemma tabE_congr [Rk α] {g g' : α → β} (h : ∀ a, g a = g' a) : tabE α g = tabE α g' := by
  rw [show g = g' from funext h]

/-- **The table on a sum**: the left part, then the right part. -/
lemma tabE_sum {α' β' : Type} [Rk α'] [Rk β'] (g : α' ⊕ β' → γ) :
    tabE (α' ⊕ β') g = tabE α' (g ∘ Sum.inl) ++ tabE β' (g ∘ Sum.inr) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [getElem_tabE]
  by_cases hi : i < Rk.card α'
  · rw [List.getElem_append_left (by simpa using hi), getElem_tabE]
    show g (Fin.addCases _ _ (⟨i, _⟩ : Fin (Rk.card α' + Rk.card β'))) = _
    rw [show (⟨i, by simpa using h1⟩ : Fin (Rk.card α' + Rk.card β')) =
      Fin.castAdd (Rk.card β') ⟨i, hi⟩ from rfl, Fin.addCases_left]
    rfl
  · have hi' : Rk.card α' ≤ i := by omega
    rw [List.getElem_append_right (by simpa using hi'), getElem_tabE]
    show g (Fin.addCases _ _ (⟨i, _⟩ : Fin (Rk.card α' + Rk.card β'))) = _
    have e : (⟨i, by simpa using h1⟩ : Fin (Rk.card α' + Rk.card β')) =
        Fin.natAdd (Rk.card α') ⟨i - Rk.card α', by simp at h1; omega⟩ := by
      ext; simp; omega
    rw [e, Fin.addCases_right]
    simp

/-- **The table of a function on an enumerated type in rank order** is the list of its values
along the enumeration. -/
lemma tabE_eq_map_list [Rk α] [Enum α] [RkOrd α] (g : α → β) :
    tabE α g = (Enum.list : List α).map g := by
  have hlen : (Enum.list : List α).length = Rk.card α := by
    rw [← List.length_map (f := fun a => (Rk.rk a : ℕ)), RkOrd.ranks, List.length_range]
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  have hi : i < (Enum.list : List α).length := by simpa using h2
  rw [getElem_tabE, List.getElem_map]
  have hr : (Rk.rk ((Enum.list : List α)[i]'hi) : ℕ) = i := by
    have e := congrArg (fun l : List ℕ => l[i]?) (RkOrd.ranks (α := α))
    simp only [List.getElem?_map, List.getElem?_range (by simpa using h1)] at e
    rw [List.getElem?_eq_getElem hi] at e
    simpa using e
  have e : (⟨i, by simpa using h1⟩ : Fin (Rk.card α)) = Rk.rk ((Enum.list : List α)[i]'hi) :=
    Fin.ext hr.symm
  rw [e, Rk.unrk_rk]

/-- The table of a function on `Fin n`. -/
lemma tabE_fin (n : ℕ) (g : Fin n → β) : tabE (Fin n) g = (List.finRange n).map g := by
  rw [tabE, List.ofFn_eq_map]
  rfl

/-- The ranks of `Fin n` in increasing order are `0, …, n − 1`. -/
lemma map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  RkOrd.map_val_finRange n

/-- Lists over `List.range n` are lists over `Fin n`. -/
lemma map_range_eq (n : ℕ) (g : ℕ → β) :
    (List.range n).map g = (List.finRange n).map fun i : Fin n => g i := by
  rw [← map_val_finRange, List.map_map]
  rfl

lemma getD_map_finRange {n : ℕ} (g : Fin n → β) (i : Fin n) (d : β) :
    ((List.finRange n).map g).getD i d = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  simp

end Bank

end Gen

end Graded
