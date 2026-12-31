import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# List scans of the deterministic bank construction

Explicit scans on lists used by the deterministic bank construction of Lemma 6.2:

* `mex s`: the least natural number not in the list `s`, found by scanning `0, …, #s`
  (`mex_spec`);
* `gcolL conf l` and `greedyColour conf l`: the **greedy colouring** of a list for a conflict
  test `conf`, built from the last element to the first, each element receiving the least colour
  not used by the later elements in conflict with it. `greedyColour_proper`: for a symmetric test
  the colouring of a duplicate-free list is proper; `greedyColour_le`: if every element is in
  conflict with at most `D` other elements of the list, every colour is at most `D`, so at most
  `D + 1` colours are used;
* `argmaxL f l`: the first maximiser of `f` on `l`, by a scan (`argmaxL_spec`);
* `groupBy f L`: the elements of `L` grouped by the value of `f`, one list for each value in order
  of first occurrence (`perm_flatten_groupBy`, `pairwise_groupBy`, `length_groupBy_le`);
* `chunksF h L`: the consecutive groups of `h` entries of `L`, the incomplete remainder dropped
  (`pairwise_chunksF`, `sum_length_le`).
-/

namespace Graded

namespace BankD

open Finset

/-! ### The least excluded number -/

/-- **The least natural number not in `s`**, found by scanning `0, 1, …, #s`. -/
def mex (s : List ℕ) : ℕ :=
  ((List.range (s.length + 1)).filter fun n => decide (n ∉ s)).headD 0

/-- **`mex s` is not in `s` and is at most `#s`.** -/
theorem mex_spec (s : List ℕ) : mex s ∉ s ∧ mex s ≤ s.length := by
  have hne : ((List.range (s.length + 1)).filter fun n => decide (n ∉ s)) ≠ [] := by
    intro h0
    have hsub : Finset.range (s.length + 1) ⊆ s.toFinset := by
      intro n hn
      rw [Finset.mem_range] at hn
      rw [List.mem_toFinset]
      by_contra hns
      have hmem : n ∈ ((List.range (s.length + 1)).filter fun n => decide (n ∉ s)) :=
        List.mem_filter.2 ⟨List.mem_range.2 hn, decide_eq_true hns⟩
      rw [h0] at hmem
      simp at hmem
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 := List.toFinset_card_le s
    omega
  obtain ⟨a, F, hF⟩ := List.exists_cons_of_ne_nil hne
  have ha : a ∈ ((List.range (s.length + 1)).filter fun n => decide (n ∉ s)) := by
    rw [hF]; exact List.mem_cons_self
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
  unfold mex
  rw [hF, List.headD_cons]
  exact ⟨ha.2, by omega⟩

/-! ### Greedy colouring -/

section Colour

variable {α : Type*} [DecidableEq α]

/-- **The greedy colouring of a list**, built from its last element to its first: an element gets
the least colour (`mex`) not used by the later elements in conflict with it. The result lists the
elements of `l` with their colours (the colouring of the tail is computed once). -/
def gcolL (conf : α → α → Bool) : List α → List (α × ℕ)
  | [] => []
  | x :: l =>
    let A := gcolL conf l
    (x, mex ((A.filter fun p => conf x p.1).map Prod.snd)) :: A

/-- The colour of `x` in a list of coloured elements: that of its first entry (`0` if none). -/
def colOf : List (α × ℕ) → α → ℕ
  | [], _ => 0
  | p :: A, x => if p.1 = x then p.2 else colOf A x

/-- **The greedy colour** of `x` for the list `l` and the conflict test `conf`. -/
def greedyColour (conf : α → α → Bool) (l : List α) (x : α) : ℕ := colOf (gcolL conf l) x

omit [DecidableEq α] in
theorem map_fst_gcolL (conf : α → α → Bool) : ∀ l : List α, (gcolL conf l).map Prod.fst = l
  | [] => rfl
  | x :: l => by simp [gcolL, map_fst_gcolL conf l]

theorem greedyColour_cons_self (conf : α → α → Bool) (x : α) (l : List α) :
    greedyColour conf (x :: l) x =
      mex (((gcolL conf l).filter fun p => conf x p.1).map Prod.snd) := by
  simp [greedyColour, gcolL, colOf]

theorem greedyColour_cons_of_ne (conf : α → α → Bool) {x y : α} (l : List α) (h : y ≠ x) :
    greedyColour conf (x :: l) y = greedyColour conf l y := by
  simp [greedyColour, gcolL, colOf, Ne.symm h]

theorem mem_gcolL (conf : α → α → Bool) : ∀ {l : List α} {y : α}, y ∈ l →
    (y, greedyColour conf l y) ∈ gcolL conf l
  | x :: l, y, hy => by
    by_cases hxy : y = x
    · subst hxy
      rw [greedyColour_cons_self]
      simp [gcolL]
    · rw [greedyColour_cons_of_ne conf l hxy]
      have hy' : y ∈ l := by
        rcases List.mem_cons.1 hy with h | h
        · exact absurd h hxy
        · exact h
      exact List.mem_cons_of_mem _ (mem_gcolL conf hy')

/-- **The greedy colouring is proper**: for a symmetric conflict test and a duplicate-free list,
two distinct elements in conflict get distinct colours. -/
theorem greedyColour_proper (conf : α → α → Bool) (hsymm : ∀ x y, conf x y = conf y x) :
    ∀ {l : List α}, l.Nodup → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → conf x y = true →
      greedyColour conf l x ≠ greedyColour conf l y
  | [], _ => by simp
  | z :: l, hl => by
    intro x hx y hy hxy hc
    have hz : z ∉ l := (List.nodup_cons.1 hl).1
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    have key : ∀ w ∈ l, conf z w = true →
        greedyColour conf (z :: l) z ≠ greedyColour conf l w := by
      intro w hw hcw heq
      rw [greedyColour_cons_self] at heq
      apply (mex_spec (((gcolL conf l).filter fun p => conf z p.1).map Prod.snd)).1
      rw [heq]
      exact List.mem_map.2 ⟨(w, greedyColour conf l w),
        List.mem_filter.2 ⟨mem_gcolL conf hw, hcw⟩, rfl⟩
    have hne : ∀ w ∈ l, w ≠ z := fun w hw h => hz (h ▸ hw)
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact absurd rfl hxy
    · rw [greedyColour_cons_of_ne conf l (hne y hy')]
      exact key y hy' hc
    · rw [greedyColour_cons_of_ne conf l (hne x hx')]
      exact (key x hx' (by rw [hsymm]; exact hc)).symm
    · rw [greedyColour_cons_of_ne conf l (hne x hx'), greedyColour_cons_of_ne conf l (hne y hy')]
      exact greedyColour_proper conf hsymm hl' x hx' y hy' hxy hc

/-- **The colour bound**: if every element of a duplicate-free list is in conflict with at most
`D` other elements of the list, every greedy colour is at most `D`. -/
theorem greedyColour_le (conf : α → α → Bool) (D : ℕ) : ∀ {l : List α}, l.Nodup →
    (∀ x ∈ l, (l.filter fun y => decide (y ≠ x) && conf x y).length ≤ D) →
    ∀ x, greedyColour conf l x ≤ D
  | [], _, _, x => by simp [greedyColour, gcolL, colOf]
  | z :: l, hl, hdeg, x => by
    have hz : z ∉ l := (List.nodup_cons.1 hl).1
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    by_cases hxz : x = z
    · subst hxz
      rw [greedyColour_cons_self]
      refine le_trans (mex_spec _).2 ?_
      rw [List.length_map]
      have e1 : ((gcolL conf l).filter fun p => conf x p.1).length =
          (l.filter (conf x)).length := by
        conv_rhs => rw [← map_fst_gcolL conf l]
        rw [List.filter_map, List.length_map]
        rfl
      have e2 : l.filter (conf x) = l.filter fun y => decide (y ≠ x) && conf x y := by
        apply List.filter_congr
        intro y hy
        have : y ≠ x := fun h => hz (h ▸ hy)
        simp [this]
      have e3 : (x :: l).filter (fun y => decide (y ≠ x) && conf x y) =
          l.filter fun y => decide (y ≠ x) && conf x y :=
        List.filter_cons_of_neg (by simp)
      rw [e1, e2, ← e3]
      exact hdeg x List.mem_cons_self
    · rw [greedyColour_cons_of_ne conf l hxz]
      refine greedyColour_le conf D hl' (fun y hy => ?_) x
      exact le_trans (List.Sublist.length_le (List.Sublist.filter _ (List.sublist_cons_self z l)))
        (hdeg y (List.mem_cons_of_mem z hy))

end Colour

/-! ### The first maximiser -/

/-- **The first maximiser of `f` on a list**, by a scan. -/
def argmaxL {β : Type*} (f : β → ℕ) : List β → Option β
  | [] => none
  | a :: l =>
    match argmaxL f l with
    | none => some a
    | some b => if f b ≤ f a then some a else some b

/-- **The scanned element is an element of the list and a maximiser over the list.** -/
theorem argmaxL_spec {β : Type*} (f : β → ℕ) : ∀ (l : List β), l ≠ [] →
    ∃ b, argmaxL f l = some b ∧ b ∈ l ∧ ∀ a ∈ l, f a ≤ f b
  | [], h => absurd rfl h
  | u :: us, _ => by
    rcases hus : us with _ | ⟨v₀, vs⟩
    · refine ⟨u, by simp [argmaxL], List.mem_singleton_self u, ?_⟩
      intro w hw
      rw [List.mem_singleton.1 hw]
    · obtain ⟨v, hv, hvm, hmax⟩ := argmaxL_spec f us (by rw [hus]; exact List.cons_ne_nil _ _)
      rw [← hus]
      by_cases hle : f v ≤ f u
      · refine ⟨u, by simp [argmaxL, hv, hle], List.mem_cons_self, ?_⟩
        intro w hw
        rcases List.mem_cons.1 hw with h | h
        · rw [h]
        · exact (hmax w h).trans hle
      · refine ⟨v, by simp [argmaxL, hv, hle], List.mem_cons_of_mem _ hvm, ?_⟩
        intro w hw
        rcases List.mem_cons.1 hw with h | h
        · rw [h]; omega
        · exact hmax w h

/-! ### Grouping by a key -/

section Group

variable {β γ : Type*} [DecidableEq γ]

/-- **Grouping by a key**: for each value of `f` on `L`, in order of first occurrence, the list of
the elements of `L` with that value, in list order. -/
def groupBy (f : β → γ) (L : List β) : List (List β) :=
  (L.map f).dedup.map fun c => L.filter fun e => decide (f e = c)

theorem mem_groupBy {f : β → γ} {L C : List β} :
    C ∈ groupBy f L ↔ ∃ e ∈ L, C = L.filter fun e' => decide (f e' = f e) := by
  simp only [groupBy, List.mem_map, List.mem_dedup]
  constructor
  · rintro ⟨c, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨f e, ⟨e, he, rfl⟩, rfl⟩

theorem sublist_of_mem_groupBy {f : β → γ} {L C : List β} (hC : C ∈ groupBy f L) :
    List.Sublist C L := by
  obtain ⟨e, -, rfl⟩ := mem_groupBy.1 hC
  exact List.filter_sublist

theorem key_of_mem_groupBy {f : β → γ} {L C : List β} (hC : C ∈ groupBy f L) {e e' : β}
    (he : e ∈ C) (he' : e' ∈ C) : f e = f e' := by
  obtain ⟨e₀, -, rfl⟩ := mem_groupBy.1 hC
  rw [List.mem_filter, decide_eq_true_eq] at he he'
  rw [he.2, he'.2]

theorem mem_groupBy_of_mem {f : β → γ} {L : List β} {e : β} (he : e ∈ L) :
    ∃ C ∈ groupBy f L, e ∈ C :=
  ⟨L.filter fun e' => decide (f e' = f e), mem_groupBy.2 ⟨e, he, rfl⟩,
    List.mem_filter.2 ⟨he, by simp⟩⟩

/-- **The groups are pairwise disjoint.** -/
theorem pairwise_groupBy (f : β → γ) (L : List β) : (groupBy f L).Pairwise List.Disjoint := by
  unfold groupBy
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ (List.nodup_dedup (L.map f))
  intro c c' hcc'
  rw [List.disjoint_left]
  intro e he he'
  rw [List.mem_filter, decide_eq_true_eq] at he he'
  exact hcc' (he.2.symm.trans he'.2)

/-- **The groups of a duplicate-free list partition it**: their concatenation is a permutation
of the list. -/
theorem perm_flatten_groupBy (f : β → γ) {L : List β} (hL : L.Nodup) :
    (groupBy f L).flatten.Perm L := by
  have hn : (groupBy f L).flatten.Nodup := by
    rw [List.nodup_flatten]
    exact ⟨fun C hC => hL.sublist (sublist_of_mem_groupBy hC), pairwise_groupBy f L⟩
  refine (List.perm_ext_iff_of_nodup hn hL).2 fun e => ?_
  rw [List.mem_flatten]
  constructor
  · rintro ⟨C, hC, he⟩
    exact (sublist_of_mem_groupBy hC).subset he
  · intro he
    exact mem_groupBy_of_mem he

theorem sum_length_groupBy (f : β → γ) {L : List β} (hL : L.Nodup) :
    ((groupBy f L).map List.length).sum = L.length := by
  rw [← List.length_flatten, (perm_flatten_groupBy f hL).length_eq]

/-- **The number of groups** is at most the size of any set containing the keys. -/
theorem length_groupBy_le (f : β → γ) (L : List β) (K : Finset γ) (hK : ∀ e ∈ L, f e ∈ K) :
    (groupBy f L).length ≤ #K := by
  rw [groupBy, List.length_map, ← List.card_toFinset]
  apply Finset.card_le_card
  intro c hc
  rw [List.mem_toFinset, List.mem_map] at hc
  obtain ⟨e, he, rfl⟩ := hc
  exact hK e he

end Group

/-! ### Consecutive groups of `h` entries -/

section Chunks

variable {β : Type*}

theorem chunk_lt {n h j k : ℕ} (hj : j < n / h) (hk : k < h) : j * h + k < n := by
  have h1 : (j + 1) * h ≤ n / h * h := Nat.mul_le_mul_right _ hj
  have h2 : n / h * h ≤ n := Nat.div_mul_le_self n h
  nlinarith

/-- **Cutting a list into consecutive groups of `h` entries**, the incomplete remainder dropped:
group `j` has the entries `j h, …, j h + h − 1`. -/
def chunksF (h : ℕ) (L : List β) : List (Fin h → β) :=
  List.ofFn fun j : Fin (L.length / h) => fun k : Fin h => L[j.1 * h + k.1]'(chunk_lt j.2 k.2)

theorem length_chunksF (h : ℕ) (L : List β) : (chunksF h L).length = L.length / h :=
  List.length_ofFn

theorem mem_chunksF {h : ℕ} {L : List β} {g : Fin h → β} (hg : g ∈ chunksF h L) :
    ∃ j, ∃ hj : j < L.length / h, ∀ k : Fin h, g k = L[j * h + k.1]'(chunk_lt hj k.2) := by
  rw [chunksF, List.mem_ofFn] at hg
  obtain ⟨j, rfl⟩ := hg
  exact ⟨j.1, j.2, fun k => rfl⟩

theorem mem_of_mem_chunksF {h : ℕ} {L : List β} {g : Fin h → β} (hg : g ∈ chunksF h L)
    (k : Fin h) : g k ∈ L := by
  obtain ⟨j, hj, hgk⟩ := mem_chunksF hg
  rw [hgk k]
  exact List.getElem_mem _

theorem injective_of_mem_chunksF {h : ℕ} {L : List β} (hL : L.Nodup) {g : Fin h → β}
    (hg : g ∈ chunksF h L) : Function.Injective g := by
  obtain ⟨j, hj, hgk⟩ := mem_chunksF hg
  intro k k' hkk'
  rw [hgk k, hgk k', hL.getElem_inj_iff] at hkk'
  exact Fin.ext (by omega)

/-- **Different groups of a duplicate-free list have no common entry.** -/
theorem pairwise_chunksF {h : ℕ} {L : List β} (hL : L.Nodup) :
    (chunksF h L).Pairwise fun g g' => ∀ k k', g k ≠ g' k' := by
  rw [chunksF, List.pairwise_ofFn]
  intro j j' hjj' k k' heq
  rw [hL.getElem_inj_iff] at heq
  have hj : (j : ℕ) < j' := hjj'
  have h1 : ((j : ℕ) + 1) * h ≤ j' * h := Nat.mul_le_mul_right _ hj
  have hk := k.2
  nlinarith

/-- **The groups cover all but fewer than `h` entries of each list**: summed over a list of
lists, the lengths are at most `h` times the number of groups plus `h` per list. -/
theorem sum_length_le {h : ℕ} (hh : 0 < h) : ∀ LL : List (List β),
    (LL.map List.length).sum ≤ (LL.flatMap (chunksF h)).length * h + LL.length * h
  | [] => by simp
  | L :: LL => by
    have ih := sum_length_le hh LL
    have hL : L.length < L.length / h * h + h := Nat.lt_div_mul_add hh
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
      length_chunksF, List.length_cons]
    nlinarith

end Chunks

theorem length_flatMap_le {δ ε : Type*} (g : δ → List ε) (B : ℕ) :
    ∀ LL : List δ, (∀ L ∈ LL, (g L).length ≤ B) → (LL.flatMap g).length ≤ LL.length * B
  | [], _ => by simp
  | L :: LL, hB => by
    have ih := length_flatMap_le g B LL (fun L' hL' => hB L' (List.mem_cons_of_mem L hL'))
    have h1 := hB L List.mem_cons_self
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    nlinarith

end BankD

end Graded
