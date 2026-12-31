import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring

/-!
# Explicit enumerations and rankings of finite types

The wires of the circuits are elements of finite types built from `Fin n`, sums, products, bit
strings and a few inductive types. A circuit description written for a classical controller
needs the wires as numbers, and lists of wires in a fixed order. This file gives both by explicit
formulas, never through an arbitrary choice of order.

* `Rk α`: an **explicit ranking**, an equivalence `α ≃ Fin (Rk.card α)` whose forward and inverse
  maps are given by explicit arithmetic: the identity on `Fin n`; `false, true ↦ 0, 1`; on a sum,
  the left part first (`rk (inr b) = |α| + rk b`); on a product, row-major order
  (`rk (a, b) = rk a · |β| + rk b`); on functions `Fin n → α`, base `|α|` digits with the
  least significant digit first (`rk f = ∑ᵢ rk (f i) |α|^i`, so a bit string `b` has rank
  `∑ᵢ bᵢ 2^i`); on `Option α`, `none` first.
* `Enum α`: an **explicit enumeration**, a list of all elements, each once. Every ranking gives
  the enumeration in increasing rank (`Enum.list`); a subtype of an enumerated type is enumerated
  by filtering, in the same order.

Rank formulas: `Rk.rk_inl`, `Rk.rk_inr`, `Rk.rk_pair`, `Rk.rk_fun`, `Rk.rk_bool`; enumerations:
`Rk.list_sum`, `Rk.list_prod`, `Enum.mem_list`, `Enum.nodup_list`, `Enum.length_list`.
-/

namespace Graded

universe u v

/-- **An explicit ranking** of a finite type: an equivalence with `Fin card`. -/
class Rk (α : Type u) where
  /-- The number of elements. -/
  card : ℕ
  /-- The rank of an element. -/
  rk : α → Fin card
  /-- The element of a rank. -/
  unrk : Fin card → α
  unrk_rk : ∀ a, unrk (rk a) = a
  rk_unrk : ∀ i, rk (unrk i) = i

namespace Rk

variable {α : Type u} {β : Type v}

/-- The ranking as an equivalence. -/
def eqv (α : Type u) [Rk α] : α ≃ Fin (card α) where
  toFun := rk
  invFun := unrk
  left_inv := unrk_rk
  right_inv := rk_unrk

lemma rk_injective [Rk α] : Function.Injective (rk : α → Fin (card α)) :=
  (eqv α).injective

@[simp] lemma rk_inj [Rk α] {a b : α} : rk a = rk b ↔ a = b := rk_injective.eq_iff

/-- A ranking transported along an equivalence. -/
@[reducible] def ofEquiv [Rk β] (e : α ≃ β) : Rk α where
  card := card β
  rk a := rk (e a)
  unrk i := e.symm (unrk i)
  unrk_rk a := by simp [unrk_rk]
  rk_unrk i := by simp [rk_unrk]

lemma card_eq_fintypeCard [Rk α] [Fintype α] : card α = Fintype.card α := by
  rw [Fintype.card_congr (eqv α), Fintype.card_fin]

/-- **The explicit numbering of a type with `n` elements** by its ranks. -/
def eqvOfCard {n : ℕ} [Rk α] (h : card α = n) : α ≃ Fin n := (eqv α).trans (finCongr h)

@[simp] lemma eqvOfCard_apply {n : ℕ} [Rk α] (h : card α = n) (a : α) :
    ((eqvOfCard h a : Fin n) : ℕ) = rk a := rfl

/-! ### Instances -/

instance instFin (n : ℕ) : Rk (Fin n) where
  card := n
  rk := id
  unrk := id
  unrk_rk _ := rfl
  rk_unrk _ := rfl

@[simp] lemma card_fin (n : ℕ) : card (Fin n) = n := rfl
@[simp] lemma rk_fin {n : ℕ} (i : Fin n) : rk i = i := rfl

instance instBool : Rk Bool where
  card := 2
  rk b := if b then 1 else 0
  unrk i := decide ((i : ℕ) = 1)
  unrk_rk b := by cases b <;> rfl
  rk_unrk i := by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

@[simp] lemma card_bool : card Bool = 2 := rfl
lemma rk_bool (b : Bool) : ((rk b : Fin 2) : ℕ) = if b then 1 else 0 := by
  cases b <;> rfl

instance instUnit : Rk Unit where
  card := 1
  rk _ := 0
  unrk _ := ()
  unrk_rk _ := rfl
  rk_unrk i := (Fin.fin_one_eq_zero i).symm

@[simp] lemma card_unit : card Unit = 1 := rfl
@[simp] lemma rk_unit (a : Unit) : ((rk a : Fin 1) : ℕ) = 0 := rfl

instance instEmpty : Rk Empty where
  card := 0
  rk a := a.elim
  unrk i := i.elim0
  unrk_rk a := a.elim
  rk_unrk i := i.elim0

instance instSum [Rk α] [Rk β] : Rk (α ⊕ β) where
  card := card α + card β
  rk := Sum.elim (fun a => Fin.castAdd (card β) (rk a)) (fun b => Fin.natAdd (card α) (rk b))
  unrk := Fin.addCases (fun i => Sum.inl (unrk i)) (fun j => Sum.inr (unrk j))
  unrk_rk x := by rcases x with a | b <;> simp [unrk_rk]
  rk_unrk i := by
    induction i using Fin.addCases with
    | left i => simp [rk_unrk]
    | right j => simp [rk_unrk]

@[simp] lemma card_sum [Rk α] [Rk β] : card (α ⊕ β) = card α + card β := rfl
@[simp] lemma rk_inl [Rk α] [Rk β] (a : α) :
    ((rk (Sum.inl a : α ⊕ β) : Fin (card (α ⊕ β))) : ℕ) = rk a := rfl
@[simp] lemma rk_inr [Rk α] [Rk β] (b : β) :
    ((rk (Sum.inr b : α ⊕ β) : Fin (card (α ⊕ β))) : ℕ) = card α + rk b := rfl

instance instProd [Rk α] [Rk β] : Rk (α × β) where
  card := card α * card β
  rk p := finProdFinEquiv (rk p.1, rk p.2)
  unrk i := (unrk (finProdFinEquiv.symm i).1, unrk (finProdFinEquiv.symm i).2)
  unrk_rk p := by simp [unrk_rk]
  rk_unrk i := by
    simp only [rk_unrk]
    exact finProdFinEquiv.apply_symm_apply i

@[simp] lemma card_prod [Rk α] [Rk β] : card (α × β) = card α * card β := rfl
@[simp] lemma rk_pair [Rk α] [Rk β] (a : α) (b : β) :
    ((rk ((a, b) : α × β) : Fin (card (α × β))) : ℕ) = rk b + card β * rk a := by
  show ((finProdFinEquiv (rk a, rk b) : Fin _) : ℕ) = _
  rw [finProdFinEquiv_apply_val]

/-- Functions `Fin n → α` in base `|α|`, least significant digit first. -/
instance instFun (n : ℕ) [Rk α] : Rk (Fin n → α) where
  card := card α ^ n
  rk f := finFunctionFinEquiv fun i => rk (f i)
  unrk k i := unrk (finFunctionFinEquiv.symm k i)
  unrk_rk f := by funext i; simp [unrk_rk]
  rk_unrk k := by simp [rk_unrk]

@[simp] lemma card_fun (n : ℕ) [Rk α] : card (Fin n → α) = card α ^ n := rfl
lemma rk_fun {n : ℕ} [Rk α] (f : Fin n → α) :
    ((rk f : Fin (card (Fin n → α))) : ℕ) = ∑ i : Fin n, (rk (f i) : ℕ) * card α ^ (i : ℕ) := by
  show ((finFunctionFinEquiv fun i => rk (f i) : Fin _) : ℕ) = _
  rw [finFunctionFinEquiv_apply]

/-- Functions on a ranked type, through the ranking of the domain (`rk f = ∑ᵢ rk (f (unrk i))
|α|^i`). For `Fin n` the instance `instFun` applies directly. -/
instance (priority := 50) instPi {ι : Type v} [Rk ι] [Rk α] : Rk (ι → α) :=
  ofEquiv (Equiv.arrowCongr (eqv ι) (Equiv.refl α))

instance instOption [Rk α] : Rk (Option α) where
  card := card α + 1
  rk := fun o => match o with
    | none => 0
    | some a => (rk a).succ
  unrk := Fin.cases none fun i => some (unrk i)
  unrk_rk o := by cases o <;> simp [unrk_rk]
  rk_unrk i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => simp [rk_unrk]

@[simp] lemma card_option [Rk α] : card (Option α) = card α + 1 := rfl

end Rk

/-- **An explicit enumeration**: a list of all elements, each once. -/
class Enum (α : Type u) where
  /-- The list. -/
  list : List α
  nodup : list.Nodup
  complete : ∀ a, a ∈ list

namespace Enum

variable {α : Type u} {β : Type v}

lemma mem_list [Enum α] (a : α) : a ∈ (Enum.list : List α) := Enum.complete a

lemma nodup_list [Enum α] : (Enum.list : List α).Nodup := Enum.nodup

lemma length_list [Enum α] [Fintype α] : (Enum.list : List α).length = Fintype.card α := by
  classical
  rw [← List.toFinset_card_of_nodup Enum.nodup]
  congr 1
  ext a
  simp [Enum.complete a]

/-- A sum over the enumeration is the sum over the type. -/
lemma sum_map_list [Enum α] [Fintype α] {M : Type*} [AddCommMonoid M] (f : α → M) :
    ((Enum.list : List α).map f).sum = ∑ a, f a := by
  classical
  rw [← List.sum_toFinset f Enum.nodup]
  congr 1
  ext a
  simp [Enum.complete a]

/-- **The enumeration as an opaque list**: the same list as `Enum.list`, irreducible, so that
definitions built from it are not evaluated during unification. Its properties are
`mem_elems`, `nodup_elems`, `length_elems` and `sum_map_elems`; `elems_eq` unfolds it. -/
def elems [Enum α] : List α := Enum.list

lemma elems_eq [Enum α] : (Enum.elems : List α) = Enum.list := rfl

attribute [irreducible] elems

lemma mem_elems [Enum α] (a : α) : a ∈ (Enum.elems : List α) := by
  rw [elems_eq]; exact Enum.complete a

lemma nodup_elems [Enum α] : (Enum.elems : List α).Nodup := by
  rw [elems_eq]; exact Enum.nodup

lemma length_elems [Enum α] [Fintype α] : (Enum.elems : List α).length = Fintype.card α := by
  rw [elems_eq]; exact length_list

lemma sum_map_elems [Enum α] [Fintype α] {M : Type*} [AddCommMonoid M] (f : α → M) :
    ((Enum.elems : List α).map f).sum = ∑ a, f a := by
  rw [elems_eq]; exact sum_map_list f

instance instFin (n : ℕ) : Enum (Fin n) where
  list := List.finRange n
  nodup := List.nodup_finRange n
  complete := List.mem_finRange

lemma list_fin (n : ℕ) : (Enum.list : List (Fin n)) = List.finRange n := rfl

instance instBool : Enum Bool where
  list := [false, true]
  nodup := by decide
  complete b := by cases b <;> decide

lemma list_bool : (Enum.list : List Bool) = [false, true] := rfl

instance instUnit : Enum Unit where
  list := [()]
  nodup := List.nodup_singleton _
  complete _ := List.mem_singleton_self _

instance instEmpty : Enum Empty where
  list := []
  nodup := List.nodup_nil
  complete a := a.elim

instance instSum [Enum α] [Enum β] : Enum (α ⊕ β) where
  list := (Enum.list : List α).map Sum.inl ++ (Enum.list : List β).map Sum.inr
  nodup := by
    refine List.nodup_append.2 ⟨Enum.nodup.map Sum.inl_injective,
      Enum.nodup.map Sum.inr_injective, ?_⟩
    intro a ha b hb hab
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
    cases hab
  complete x := by
    rcases x with a | b
    · exact List.mem_append_left _ (List.mem_map.2 ⟨a, Enum.complete a, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨b, Enum.complete b, rfl⟩)

/-- **The enumeration of a sum**: the left part, then the right part. -/
lemma list_sum [Enum α] [Enum β] : (Enum.list : List (α ⊕ β)) =
    (Enum.list : List α).map Sum.inl ++ (Enum.list : List β).map Sum.inr := rfl

instance instProd [Enum α] [Enum β] : Enum (α × β) where
  list := (Enum.list : List α).flatMap fun a => (Enum.list : List β).map fun b => (a, b)
  nodup := by
    refine List.nodup_flatMap.2 ⟨fun a _ => Enum.nodup.map fun b b' h => (Prod.ext_iff.1 h).2,
      ?_⟩
    refine Enum.nodup.pairwise_of_forall_ne fun a _ a' _ hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro p hp hp'
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨b', -, h⟩ := List.mem_map.1 hp'
    exact hne (Prod.ext_iff.1 h).1.symm
  complete p := List.mem_flatMap.2 ⟨p.1, Enum.complete _, List.mem_map.2 ⟨p.2, Enum.complete _, rfl⟩⟩

/-- **The enumeration of a product**, row-major: for each first coordinate, all second
coordinates. -/
lemma list_prod [Enum α] [Enum β] : (Enum.list : List (α × β)) =
    (Enum.list : List α).flatMap fun a => (Enum.list : List β).map fun b => (a, b) := rfl

/-- The functions `Fin n → α`, least significant coordinate innermost. -/
def funList (α : Type u) [Enum α] : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n + 1 => (funList α n).flatMap fun g => (Enum.list : List α).map fun x => Fin.cons x g

lemma mem_funList [Enum α] : ∀ (n : ℕ) (f : Fin n → α), f ∈ funList α n
  | 0, f => by
    rw [funList, List.mem_singleton]
    funext i
    exact i.elim0
  | n + 1, f => by
    rw [funList]
    refine List.mem_flatMap.2 ⟨Fin.tail f, mem_funList n _, List.mem_map.2 ⟨f 0,
      Enum.complete _, ?_⟩⟩
    exact Fin.cons_self_tail f

lemma nodup_funList [Enum α] : ∀ n : ℕ, (funList α n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
    rw [funList]
    refine List.nodup_flatMap.2 ⟨fun g _ => Enum.nodup.map fun x x' h => ?_, ?_⟩
    · have := congrFun h 0
      simpa using this
    · refine (nodup_funList n).pairwise_of_forall_ne fun g _ g' _ hne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro f hf hf'
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hf
      obtain ⟨x', -, h⟩ := List.mem_map.1 hf'
      apply hne
      have := congrArg Fin.tail h
      simpa using this.symm

instance instFun (n : ℕ) [Enum α] : Enum (Fin n → α) where
  list := funList α n
  nodup := nodup_funList n
  complete := mem_funList n

lemma list_fun (n : ℕ) [Enum α] : (Enum.list : List (Fin n → α)) = funList α n := rfl

/-- An enumeration transported along an equivalence. -/
@[reducible] def ofEquiv [Enum β] (e : α ≃ β) : Enum α where
  list := (Enum.list : List β).map e.symm
  nodup := Enum.nodup.map e.symm.injective
  complete a := List.mem_map.2 ⟨e a, Enum.complete _, e.symm_apply_apply a⟩

/-- A dependent sum over an enumerated type, the first coordinate outermost. -/
instance instSigma {γ : α → Type v} [Enum α] [∀ a, Enum (γ a)] : Enum (Σ a, γ a) where
  list := (Enum.list : List α).flatMap fun a => (Enum.list : List (γ a)).map (Sigma.mk a)
  nodup := by
    refine List.nodup_flatMap.2 ⟨fun a _ => Enum.nodup.map sigma_mk_injective, ?_⟩
    refine Enum.nodup.pairwise_of_forall_ne fun a _ a' _ hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro p hp hp'
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨b', -, h⟩ := List.mem_map.1 hp'
    exact hne (congrArg Sigma.fst h).symm
  complete p := List.mem_flatMap.2 ⟨p.1, Enum.complete _,
    List.mem_map.2 ⟨p.2, Enum.complete _, rfl⟩⟩

/-- Functions on a ranked domain, through the ranking of the domain. For `Fin n` the instance
`instFun` applies directly. -/
instance (priority := 50) instPi {ι : Type v} [Rk ι] [Enum α] : Enum (ι → α) :=
  ofEquiv (Equiv.arrowCongr (Rk.eqv ι) (Equiv.refl α))

/-- A subtype of an enumerated type, in the same order. -/
instance instSubtype [Enum α] (p : α → Prop) [DecidablePred p] : Enum {a // p a} where
  list := (Enum.list : List α).attach.filterMap fun a =>
    if h : p a.1 then some ⟨a.1, h⟩ else none
  nodup := by
    refine List.Nodup.filterMap ?_ (Enum.nodup.attach)
    intro a a' b hb hb'
    by_cases h1 : p a.1
    · by_cases h2 : p a'.1
      · rw [dif_pos h1, Option.mem_def, Option.some.injEq] at hb
        rw [dif_pos h2, Option.mem_def, Option.some.injEq] at hb'
        apply Subtype.ext
        have := congrArg Subtype.val (hb.trans hb'.symm)
        exact this
      · rw [dif_neg h2] at hb'
        cases hb'
    · rw [dif_neg h1] at hb
      cases hb
  complete := by
    rintro ⟨a, ha⟩
    refine List.mem_filterMap.2 ⟨⟨a, Enum.complete a⟩, List.mem_attach _ _, ?_⟩
    simp [ha]

end Enum

/-! ### Ranks along the enumerations -/

/-- **The enumeration lists the elements in increasing rank**: the `k`-th element has rank `k`. -/
class RkOrd (α : Type u) [Rk α] [Enum α] : Prop where
  ranks : (Enum.list : List α).map (fun a => (Rk.rk a : ℕ)) = List.range (Rk.card α)

namespace RkOrd

variable {α : Type u} {β : Type v}

lemma map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp

instance instFin (n : ℕ) : RkOrd (Fin n) where
  ranks := map_val_finRange n

instance instBool : RkOrd Bool where
  ranks := rfl

instance instUnit : RkOrd Unit where
  ranks := rfl

lemma map_add_range (a n : ℕ) : (List.range n).map (fun j => a + j) = List.range' a n :=
  List.range'_eq_map_range.symm

/-- A list of blocks of length `n` whose indices run through `m, m + 1, …` fills `n` times as
many consecutive numbers. -/
lemma flatMap_blocks {γ : Type*} (n : ℕ) (f : γ → ℕ) : ∀ (l : List γ) (m : ℕ),
    l.map f = List.range' m l.length →
    (l.flatMap fun a => (List.range n).map fun j => j + n * f a) =
      List.range' (n * m) (n * l.length)
  | [], _, _ => by simp
  | a :: l, m, hm => by
    rw [List.map_cons, List.length_cons, List.range'_succ] at hm
    obtain ⟨h1, h2⟩ := List.cons.inj hm
    rw [List.flatMap_cons, flatMap_blocks n f l (m + 1) h2, h1, List.length_cons]
    have e : (List.range n).map (fun j => j + n * m) = List.range' (n * m) n := by
      rw [← map_add_range]
      exact List.map_congr_left fun j _ => Nat.add_comm _ _
    rw [e, show n * (m + 1) = n * m + n by ring, List.range'_append_1]
    congr 1
    ring

instance instSum [Rk α] [Enum α] [RkOrd α] [Rk β] [Enum β] [RkOrd β] : RkOrd (α ⊕ β) where
  ranks := by
    change _ = List.range (Rk.card α + Rk.card β)
    rw [Enum.list_sum, List.map_append, List.map_map, List.map_map]
    have h1 : ((fun x => (Rk.rk x : ℕ)) ∘ (Sum.inl : α → α ⊕ β)) =
        fun a : α => (Rk.rk a : ℕ) := rfl
    have h2 : ((fun x => (Rk.rk x : ℕ)) ∘ (Sum.inr : β → α ⊕ β)) =
        (fun j => Rk.card α + j) ∘ fun b : β => (Rk.rk b : ℕ) := rfl
    rw [h1, h2, ← List.map_map, RkOrd.ranks, RkOrd.ranks, map_add_range,
      List.range_eq_range', List.range_eq_range' (n := Rk.card α + Rk.card β),
      ← List.range'_append_1, Nat.zero_add]

instance instProd [Rk α] [Enum α] [RkOrd α] [Rk β] [Enum β] [RkOrd β] : RkOrd (α × β) where
  ranks := by
    change _ = List.range (Rk.card α * Rk.card β)
    rw [Enum.list_prod, List.map_flatMap]
    have e : ∀ a : α, ((Enum.list : List β).map fun b => (a, b)).map
        (fun p => (Rk.rk p : ℕ)) = (List.range (Rk.card β)).map
          (fun j => j + Rk.card β * (Rk.rk a : ℕ)) := by
      intro a
      rw [List.map_map, ← RkOrd.ranks (α := β), List.map_map]
      rfl
    simp only [e]
    have hA : (Enum.list : List α).map (fun a => (Rk.rk a : ℕ)) =
        List.range' 0 (Enum.list : List α).length := by
      rw [RkOrd.ranks, List.range_eq_range']
      congr 1
      rw [← List.length_map (f := fun a => (Rk.rk a : ℕ)), RkOrd.ranks, List.length_range]
    have hlen : (Enum.list : List α).length = Rk.card α := by
      rw [← List.length_map (f := fun a => (Rk.rk a : ℕ)), RkOrd.ranks, List.length_range]
    rw [flatMap_blocks (Rk.card β) (fun a => (Rk.rk a : ℕ)) _ 0 hA, List.range_eq_range', hlen,
      Nat.mul_zero, Nat.mul_comm]

lemma rk_cons {n : ℕ} [Rk α] (x : α) (g : Fin n → α) :
    ((Rk.rk (Fin.cons x g : Fin (n + 1) → α) : Fin (Rk.card (Fin (n + 1) → α))) : ℕ) =
      (Rk.rk x : ℕ) + Rk.card α * (Rk.rk g : ℕ) := by
  rw [Rk.rk_fun, Rk.rk_fun, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

instance instFun (n : ℕ) [Rk α] [Enum α] [RkOrd α] : RkOrd (Fin n → α) where
  ranks := by
    change _ = List.range (Rk.card α ^ n)
    induction n with
    | zero =>
      show ([Fin.elim0] : List (Fin 0 → α)).map _ = _
      simp only [List.map_cons, List.map_nil, pow_zero]
      rw [Rk.rk_fun]
      simp
    | succ n ih =>
      show (Enum.funList α (n + 1)).map _ = _
      rw [Enum.funList, List.map_flatMap]
      have e : ∀ g : Fin n → α, ((Enum.list : List α).map fun x => Fin.cons x g).map
          (fun f => ((Rk.rk f : Fin (Rk.card (Fin (n + 1) → α))) : ℕ)) =
          (List.range (Rk.card α)).map (fun j => j + Rk.card α * (Rk.rk g : ℕ)) := by
        intro g
        rw [List.map_map, ← RkOrd.ranks (α := α), List.map_map]
        refine List.map_congr_left fun x _ => ?_
        simp only [Function.comp_apply]
        rw [rk_cons]
      simp only [e]
      have hlen : (Enum.funList α n).length = Rk.card α ^ n := by
        rw [← List.length_map (f := fun g : Fin n → α => (Rk.rk g : ℕ))]
        exact (congrArg List.length ih).trans (List.length_range)
      have hA : (Enum.funList α n).map (fun g => (Rk.rk g : ℕ)) =
          List.range' 0 (Enum.funList α n).length := by
        rw [hlen, ← List.range_eq_range']
        exact ih
      rw [RkOrd.flatMap_blocks (Rk.card α) (fun g => (Rk.rk g : ℕ)) _ 0 hA,
        List.range_eq_range', hlen, Nat.mul_zero, pow_succ, Nat.mul_comm]

end RkOrd

end Graded
