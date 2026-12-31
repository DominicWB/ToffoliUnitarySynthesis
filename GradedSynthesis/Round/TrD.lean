import GradedSynthesis.Round.Seeds
import GradedSynthesis.Semantics.Enum

/-!
# Explicit program descriptions (Theorem 2.2)

A finite program description `FDesc F h` (Section 5) is a tree with a pair of seeds at every
internal node, one subtree for every cell of the node, and a leaf string at every leaf. In Lean the
subtrees are given by a function on the cells. The compiler of Theorem 2.2 stores and emits such
descriptions as finite data:

* `TrD`: **explicit description trees** — a leaf holds its string as a list of bits, a node its
  two seeds as lists of bits and its subtrees as a list, in the rank order of the cells (`Rk`);
* `TrD.toTr F h`: the description denoted by an explicit tree (missing bits read as `false`,
  missing subtrees as the default description);
* `TrD.ofTr F h`: the explicit tree of a description; **`TrD.toTr_ofTr`**: decoding inverts it;
* `TrD.size`: the number of bits and nodes of a tree; `TrD.size_ofTr`: the size of the explicit
  tree of a description at height `h` is determined by the layout (`TrD.sizeH`).

`RkOrd.getD_list` is the lemma behind the round trip: in a ranked enumeration the element of rank
`r` sits at position `r`.
-/

namespace Graded

namespace RkOrd

variable {α : Type*} [Rk α] [Enum α] [RkOrd α]

/-- In a ranked enumeration the element of rank `r` is at position `r`. -/
lemma getElem?_list (a : α) :
    (Enum.list : List α)[((Rk.rk a : Fin (Rk.card α)) : ℕ)]? = some a := by
  have hr := RkOrd.ranks (α := α)
  have hlen : (Enum.list : List α).length = Rk.card α := by
    rw [← List.length_map (f := fun x => ((Rk.rk x : Fin (Rk.card α)) : ℕ)), hr, List.length_range]
  have hlt : ((Rk.rk a : Fin (Rk.card α)) : ℕ) < (Enum.list : List α).length := by
    rw [hlen]; exact (Rk.rk a).isLt
  rw [List.getElem?_eq_getElem hlt]
  congr 1
  apply Rk.rk_injective
  apply Fin.ext
  have h1 : ((Enum.list : List α).map fun x => ((Rk.rk x : Fin (Rk.card α)) : ℕ))[
      ((Rk.rk a : Fin (Rk.card α)) : ℕ)]'(by rw [List.length_map]; exact hlt) =
      ((Rk.rk a : Fin (Rk.card α)) : ℕ) := by
    simp only [hr, List.getElem_range]
  rw [List.getElem_map] at h1
  exact h1

lemma getD_list (a d : α) : (Enum.list : List α).getD ((Rk.rk a : Fin (Rk.card α)) : ℕ) d = a := by
  rw [List.getD_eq_getElem?_getD, getElem?_list, Option.getD_some]

lemma getD_map_list {β : Type*} (f : α → β) (a : α) (d : β) :
    ((Enum.list : List α).map f).getD ((Rk.rk a : Fin (Rk.card α)) : ℕ) d = f a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, getElem?_list, Option.map_some,
    Option.getD_some]

end RkOrd

namespace Round

open Prog Logical Sec5 Depth

/-- **An explicit description tree**: a leaf string, or a pair of seeds and the subtrees in the
rank order of the cells. -/
inductive TrD : Type
  | leaf (b : List Bool)
  | node (s₀ s₁ : List Bool) (ch : List TrD)
  deriving Inhabited

namespace TrD

variable {l : ℕ} (F : SeedFamily l)

/-- A list of bits read as a bit string (missing bits are `false`). -/
def bitsOf (n : ℕ) (b : List Bool) : Bits (Fin n) := fun i => b.getD i false

/-- The bits of a bit string, as a list. -/
def listOf {n : ℕ} (x : Bits (Fin n)) : List Bool := List.ofFn x

lemma bitsOf_listOf {n : ℕ} (x : Bits (Fin n)) : bitsOf n (listOf x) = x := by
  funext i
  simp [bitsOf, listOf, List.getD_eq_getElem?_getD]

lemma length_listOf {n : ℕ} (x : Bits (Fin n)) : (listOf x).length = n := by
  simp [listOf]

/-- The default description: all seeds and leaf strings zero. -/
def dflt : (h : ℕ) → FDesc F h
  | 0 => fun _ => false
  | h + 1 => ((fun _ => false, fun _ => false), fun _ => dflt h)

/-- **The description denoted by an explicit tree** at height `h`. -/
def toTr : (h : ℕ) → TrD → FDesc F h
  | 0, leaf b => bitsOf (KL l) b
  | 0, node _ _ _ => fun _ => false
  | h + 1, node s₀ s₁ ch =>
    ((bitsOf (F.r h) s₀, bitsOf (F.r h) s₁), fun c =>
      toTr h (ch.getD ((Rk.rk c : Fin (Rk.card (Cell (shp l) h))) : ℕ) (leaf [])))
  | h + 1, leaf _ => dflt F (h + 1)

/-- **The explicit tree of a description** at height `h`. -/
def ofTr : (h : ℕ) → FDesc F h → TrD
  | 0, x => leaf (listOf x)
  | h + 1, x => node (listOf x.1.1) (listOf x.1.2)
      ((Enum.list : List (Cell (shp l) h)).map fun c => ofTr h (x.2 c))

/-- **Decoding inverts the explicit tree.** -/
theorem toTr_ofTr : ∀ (h : ℕ) (x : FDesc F h), toTr F h (ofTr F h x) = x
  | 0, x => by simp only [ofTr, toTr, bitsOf_listOf]
  | h + 1, x => by
    simp only [ofTr, toTr, bitsOf_listOf]
    refine Prod.ext rfl (funext fun c => ?_)
    show toTr F h (((Enum.list : List (Cell (shp l) h)).map fun c => ofTr F h (x.2 c)).getD
      ((Rk.rk c : Fin (Rk.card (Cell (shp l) h))) : ℕ) (leaf [])) = x.2 c
    rw [RkOrd.getD_map_list, toTr_ofTr h]

/-- The number of nodes and bits of an explicit tree. -/
def size : TrD → ℕ
  | leaf b => b.length + 1
  | node s₀ s₁ ch => s₀.length + s₁.length + (ch.map size).sum + 1

/-- The size of the explicit tree of a description at height `h`. -/
def sizeH : ℕ → ℕ
  | 0 => KL l + 1
  | h + 1 => 2 * F.r h + Fintype.card (Cell (shp l) h) * sizeH h + 1

lemma size_ofTr : ∀ (h : ℕ) (x : FDesc F h), (ofTr F h x).size = sizeH F h
  | 0, x => by simp [ofTr, size, sizeH, length_listOf]
  | h + 1, x => by
    simp only [ofTr, size, sizeH, length_listOf, List.map_map]
    have : ((Enum.list : List (Cell (shp l) h)).map (size ∘ fun c => ofTr F h (x.2 c))).sum =
        Fintype.card (Cell (shp l) h) * sizeH F h := by
      rw [show (size ∘ fun c => ofTr F h (x.2 c)) = fun _ => sizeH F h from
        funext fun c => size_ofTr h (x.2 c)]
      rw [List.map_const', List.sum_replicate, Enum.length_list, smul_eq_mul]
    rw [this]
    ring

end TrD

end Round

end Graded
