import GradedSynthesis.Bank.Combinatorics

/-!
# The deletion scan of the bank construction

`exists_subset_odBad` chooses an `R`-subset of a finite set `V` with few bad ordered pairs by
repeatedly deleting a vertex whose deletion leaves at most the average number of bad pairs; the
vertex is chosen by an existence statement (`exists_le_of_sum_le`). Here the choice is a **scan**:

* `scanMin V l`: the first vertex of the list `l` minimising `#odBad (V.erase u)`;
  `scanMin_spec`: it is a vertex of `l` and a minimiser over `l`;
* `greedy R k l`: `k` deletions of the scanned vertex from the list `l` (a duplicate-free list of
  the vertices); **`greedy_spec`**: for `#l = R + k` the result is an `R`-subset of `l` with
  `#odBad S · #V (#V − 1) ≤ #odBad V · R (R − 1)` — the bound of `exists_subset_odBad`, for an
  explicit subset;
* **`greedyOps`**: the number of pair tests of the scans (each scan tests the ordered pairs of
  `V.erase u` for every vertex `u` of the current list); `greedyOps_le`: at most `k · #l³ ≤ #l⁴`.
-/

namespace Graded.Bank

open Finset

variable {α : Type*} [DecidableEq α] (bad : α → α → Prop) [DecidableRel bad]

/-- **The scan**: the first vertex of `l` minimising the bad pairs after its deletion from `V`. -/
def scanMin (V : Finset α) : List α → Option α
  | [] => none
  | u :: us =>
    match scanMin V us with
    | none => some u
    | some v => if #(odBad bad (V.erase u)) ≤ #(odBad bad (V.erase v)) then some u else some v

/-- **The scanned vertex is a vertex of the list and a minimiser over the list.** -/
theorem scanMin_spec (V : Finset α) : ∀ (l : List α), l ≠ [] →
    ∃ u, scanMin bad V l = some u ∧ u ∈ l ∧
      ∀ w ∈ l, #(odBad bad (V.erase u)) ≤ #(odBad bad (V.erase w))
  | [], h => absurd rfl h
  | u :: us, _ => by
    rcases hus : us with _ | ⟨v₀, vs⟩
    · refine ⟨u, by simp [scanMin], List.mem_singleton_self u, ?_⟩
      intro w hw
      rw [List.mem_singleton.1 hw]
    · obtain ⟨v, hv, hvm, hmin⟩ := scanMin_spec V us (by rw [hus]; exact List.cons_ne_nil _ _)
      rw [← hus]
      by_cases hle : #(odBad bad (V.erase u)) ≤ #(odBad bad (V.erase v))
      · refine ⟨u, by simp [scanMin, hv, hle], List.mem_cons_self, ?_⟩
        intro w hw
        rcases List.mem_cons.1 hw with h | h
        · rw [h]
        · exact hle.trans (hmin w h)
      · refine ⟨v, by simp [scanMin, hv, hle], List.mem_cons_of_mem _ hvm, ?_⟩
        intro w hw
        rcases List.mem_cons.1 hw with h | h
        · rw [h]; omega
        · exact hmin w h

/-- **The greedy deletion**: `k` deletions of the scanned vertex. -/
def greedy : ℕ → List α → List α
  | 0, l => l
  | k + 1, l =>
    match scanMin bad l.toFinset l with
    | none => l
    | some u => greedy k (l.erase u)

/-- **The number of pair tests of the scans**: a scan of the list `l` computes `#odBad (V.erase u)`
for every vertex `u` of `l`, at most `#l²` pair tests each. -/
def greedyOps : ℕ → List α → ℕ
  | 0, _ => 0
  | k + 1, l =>
    l.length * l.length ^ 2 +
      match scanMin bad l.toFinset l with
      | none => 0
      | some u => greedyOps k (l.erase u)

theorem greedyOps_le : ∀ (k : ℕ) (l : List α), greedyOps bad k l ≤ k * l.length ^ 3
  | 0, _ => by simp [greedyOps]
  | k + 1, l => by
    simp only [greedyOps]
    split
    · have : l.length * l.length ^ 2 = l.length ^ 3 := by ring
      rw [this]
      nlinarith [Nat.zero_le (l.length ^ 3)]
    · rename_i u _
      have ih := greedyOps_le k (l.erase u)
      have hlen : (l.erase u).length ≤ l.length := List.length_erase_le
      have h3 : (l.erase u).length ^ 3 ≤ l.length ^ 3 := Nat.pow_le_pow_left hlen 3
      have : l.length * l.length ^ 2 = l.length ^ 3 := by ring
      rw [this]
      nlinarith

/-- **The scans test at most `#l⁴` pairs.** -/
theorem greedyOps_le_pow {k : ℕ} {l : List α} (hk : k ≤ l.length) :
    greedyOps bad k l ≤ l.length ^ 4 := by
  refine (greedyOps_le bad k l).trans ?_
  calc k * l.length ^ 3 ≤ l.length * l.length ^ 3 := Nat.mul_le_mul_right _ hk
    _ = l.length ^ 4 := by ring

/-- **The greedy deletion chooses an `R`-subset with few bad pairs** (the conclusion of
`exists_subset_odBad`, for the subset found by the scans). -/
theorem greedy_spec (R : ℕ) : ∀ (k : ℕ) (l : List α), l.Nodup → l.length = R + k →
    (greedy bad k l).toFinset ⊆ l.toFinset ∧ #(greedy bad k l).toFinset = R ∧
      #(odBad bad (greedy bad k l).toFinset) * (#l.toFinset * (#l.toFinset - 1)) ≤
        #(odBad bad l.toFinset) * (R * (R - 1))
  | 0, l, hl, hlen => by
    refine ⟨subset_refl _, ?_, ?_⟩
    · simp only [greedy]; rw [List.toFinset_card_of_nodup hl]; omega
    · simp only [greedy]
      rw [List.toFinset_card_of_nodup hl, hlen, Nat.add_zero, mul_comm]
  | k + 1, l, hl, hlen => by
    have hV : #l.toFinset = R + (k + 1) := by rw [List.toFinset_card_of_nodup hl, hlen]
    have hne : l ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    obtain ⟨u, hu, hul, hmin⟩ := scanMin_spec bad l.toFinset l hne
    have hgr : greedy bad (k + 1) l = greedy bad k (l.erase u) := by
      simp only [greedy, hu]
    rw [hgr]
    have hl' : (l.erase u).Nodup := hl.erase u
    have hlen' : (l.erase u).length = R + k := by
      rw [List.length_erase_of_mem hul]; omega
    have hfin : (l.erase u).toFinset = l.toFinset.erase u := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_erase, hl.mem_erase_iff]
    obtain ⟨hsub, hcard, hbound⟩ := greedy_spec R k (l.erase u) hl' hlen'
    rw [hfin] at hsub hbound
    refine ⟨subset_trans hsub (erase_subset u _), hcard, ?_⟩
    by_cases hR1 : R ≤ 1
    · have hS0 : odBad bad (greedy bad k (l.erase u)).toFinset = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        simp only [odBad, mem_filter, mem_product] at hp
        have : 1 < #(greedy bad k (l.erase u)).toFinset :=
          one_lt_card.mpr ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2.1⟩
        omega
      simp [hS0]
    · push Not at hR1
      -- the scanned vertex is at most the average
      have hle : #(odBad bad (l.toFinset.erase u)) * #l.toFinset ≤
          #(odBad bad l.toFinset) * (#l.toFinset - 2) := by
        rw [← sum_card_odBad_erase]
        have : ∑ w ∈ l.toFinset, #(odBad bad (l.toFinset.erase u)) ≤
            ∑ w ∈ l.toFinset, #(odBad bad (l.toFinset.erase w)) :=
          sum_le_sum fun w hw => hmin w (List.mem_toFinset.1 hw)
        rw [sum_const, smul_eq_mul] at this
        rw [mul_comm]
        exact this
      have hcard' : #(l.toFinset.erase u) = R + k := by
        rw [card_erase_of_mem (List.mem_toFinset.2 hul)]; omega
      rw [hcard'] at hbound
      rw [hV] at hle ⊢
      obtain ⟨s, hs⟩ : ∃ s, R + k = s + 1 := ⟨R + k - 1, by omega⟩
      have e1 : R + (k + 1) - 1 = s + 1 := by omega
      have e2 : R + (k + 1) - 2 = s := by omega
      have e3 : R + k - 1 = s := by omega
      have e4 : R + (k + 1) = s + 2 := by omega
      rw [e2, e4] at hle
      rw [e3, hs] at hbound
      rw [e1, e4]
      have hspos : 0 < s := by omega
      set a := #(odBad bad (greedy bad k (l.erase u)).toFinset)
      set b := #(odBad bad (l.toFinset.erase u))
      set c := #(odBad bad l.toFinset)
      set ρ := R * (R - 1)
      apply Nat.le_of_mul_le_mul_right _ hspos
      calc a * ((s + 2) * (s + 1)) * s
          = (s + 2) * (a * ((s + 1) * s)) := by ring
        _ ≤ (s + 2) * (b * ρ) := Nat.mul_le_mul_left _ hbound
        _ = (b * (s + 2)) * ρ := by ring
        _ ≤ (c * s) * ρ := Nat.mul_le_mul_right _ hle
        _ = c * ρ * s := by ring

end Graded.Bank
