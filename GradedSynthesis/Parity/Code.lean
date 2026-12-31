import GradedSynthesis.Semantics.Pauli

/-!
# The square parity code (Section 6.3, Eq. (170): combinatorics)

For `q × q` values `g (i, j)` in an abelian group of exponent two, the *encoded values* are the
members `g (i, j)`, the row sums `R_i = Σ_j g (i, j)` and the column sums
`C_j = Σ_i g (i, j)`, indexed by `Enc q = (Fin q × Fin q) ⊕ (Fin q ⊕ Fin q)`
(`q² + 2q` resources).

For a selected `s = (i, j)` the three recovery sets
`{F_ij}`, `{R_i} ∪ {F_ik : k ≠ j}`, `{C_j} ∪ {F_kj : k ≠ i}` are pairwise disjoint; `dest s k`
names the recovery set (destination `0`, `1`, `2`) that uses the encoded resource `k`, or `none`.
`recover`: every recovery set sums to `g s`.

Also: the block matrix `blockQ M` whose quadratic form on `(a, b)` is `aᵀ M b`, and linearity
of the binary bilinear form `zbil` in the matrix.
-/

open Matrix

namespace Graded

namespace Parity

/-- Index set of the encoded resources of one square group: the `q²` members, the `q` row sums
and the `q` column sums. -/
abbrev Enc (q : ℕ) := (Fin q × Fin q) ⊕ (Fin q ⊕ Fin q)

variable {q : ℕ}

/-- The encoded values: members, row sums, column sums. -/
def encVal {M : Type*} [AddCommMonoid M] (g : Fin q × Fin q → M) : Enc q → M
  | .inl p => g p
  | .inr (.inl i) => ∑ j, g (i, j)
  | .inr (.inr j) => ∑ i, g (i, j)

/-- The destination (recovery set) that consumes the encoded resource `k` when `s` is selected:
`0` for `F_s`, `1` for the row set, `2` for the column set, `none` if unused. -/
def dest (s : Fin q × Fin q) : Enc q → Option (Fin 3)
  | .inl p => if p = s then some 0 else if p.1 = s.1 then some 1 else if p.2 = s.2 then some 2
      else none
  | .inr (.inl i) => if i = s.1 then some 1 else none
  | .inr (.inr j) => if j = s.2 then some 2 else none

lemma dest_inl_eq (s p : Fin q × Fin q) : dest s (.inl p) =
    if p = s then some 0 else if p.1 = s.1 then some 1 else if p.2 = s.2 then some 2
      else none := rfl

lemma dest_row_eq (s : Fin q × Fin q) (i : Fin q) :
    dest s (.inr (.inl i)) = if i = s.1 then some 1 else none := rfl

lemma dest_col_eq (s : Fin q × Fin q) (j : Fin q) :
    dest s (.inr (.inr j)) = if j = s.2 then some 2 else none := rfl

lemma dest_inl_zero (s p : Fin q × Fin q) : dest s (.inl p) = some 0 ↔ p = s := by
  rw [dest_inl_eq]
  split_ifs <;> simp_all

lemma dest_inl_one (s p : Fin q × Fin q) :
    dest s (.inl p) = some 1 ↔ p.1 = s.1 ∧ p.2 ≠ s.2 := by
  rw [dest_inl_eq]
  by_cases h1 : p = s
  · subst h1; simp
  · rw [if_neg h1]
    by_cases h2 : p.1 = s.1
    · rw [if_pos h2]
      refine ⟨fun _ => ⟨h2, fun h3 => h1 (Prod.ext h2 h3)⟩, fun _ => rfl⟩
    · rw [if_neg h2]
      split_ifs <;> simp [h2]

lemma dest_inl_two (s p : Fin q × Fin q) :
    dest s (.inl p) = some 2 ↔ p.2 = s.2 ∧ p.1 ≠ s.1 := by
  rw [dest_inl_eq]
  by_cases h1 : p = s
  · subst h1; simp
  · rw [if_neg h1]
    by_cases h2 : p.1 = s.1
    · rw [if_pos h2]
      simp only [Option.some.injEq]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨h3, h4⟩; exact absurd h2 h4
    · rw [if_neg h2]
      split_ifs with h3 <;> simp [h2, h3]

lemma dest_row (s : Fin q × Fin q) (i : Fin q) (d : Fin 3) :
    dest s (.inr (.inl i)) = some d ↔ d = 1 ∧ i = s.1 := by
  rw [dest_row_eq]
  split_ifs with h <;> simp [h, eq_comm]

lemma dest_col (s : Fin q × Fin q) (j : Fin q) (d : Fin 3) :
    dest s (.inr (.inr j)) = some d ↔ d = 2 ∧ j = s.2 := by
  rw [dest_col_eq]
  split_ifs with h <;> simp [h, eq_comm]

/-- At most one destination per resource (the recovery sets are disjoint). -/
lemma dest_unique (s : Fin q × Fin q) (k : Enc q) (d d' : Fin 3) (h : dest s k = some d)
    (h' : dest s k = some d') : d = d' := by
  rw [h] at h'; exact Option.some.inj h'

section Recover

variable {M : Type*} [AddCommMonoid M]

lemma sum_row_split (g : Fin q × Fin q → M) (s : Fin q × Fin q) :
    ∑ j, g (s.1, j) = g s + ∑ j, if j ≠ s.2 then g (s.1, j) else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s.2)]
  congr 1
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp [Finset.mem_erase, and_comm]

lemma sum_col_split (g : Fin q × Fin q → M) (s : Fin q × Fin q) :
    ∑ i, g (i, s.2) = g s + ∑ i, if i ≠ s.1 then g (i, s.2) else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s.1)]
  congr 1
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp [Finset.mem_erase, and_comm]

lemma sumA0 (g : Fin q × Fin q → M) (s : Fin q × Fin q) :
    ∑ p : Fin q × Fin q, (if dest s (.inl p) = some 0 then g p else 0) = g s := by
  simp only [dest_inl_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma sumA1 (g : Fin q × Fin q → M) (s : Fin q × Fin q) :
    ∑ p : Fin q × Fin q, (if dest s (.inl p) = some 1 then g p else 0) =
      ∑ j, if j ≠ s.2 then g (s.1, j) else 0 := by
  simp only [dest_inl_one]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s.1]
  · apply Finset.sum_congr rfl; intro j _; simp
  · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi]
  · simp

lemma sumA2 (g : Fin q × Fin q → M) (s : Fin q × Fin q) :
    ∑ p : Fin q × Fin q, (if dest s (.inl p) = some 2 then g p else 0) =
      ∑ i, if i ≠ s.1 then g (i, s.2) else 0 := by
  simp only [dest_inl_two]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single s.2]
  · apply Finset.sum_congr rfl; intro i _; simp
  · intro j _ hj; apply Finset.sum_eq_zero; intro i _; simp [hj]
  · simp

lemma sumB (g : Fin q × Fin q → M) (s : Fin q × Fin q) (d : Fin 3) :
    ∑ i : Fin q, (if dest s (.inr (.inl i)) = some d then ∑ j, g (i, j) else 0) =
      if d = 1 then ∑ j, g (s.1, j) else 0 := by
  simp only [dest_row]
  by_cases hd : d = 1
  · simp only [hd, true_and, if_true]
    rw [Finset.sum_ite_eq']; simp
  · simp [hd]

lemma sumC (g : Fin q × Fin q → M) (s : Fin q × Fin q) (d : Fin 3) :
    ∑ j : Fin q, (if dest s (.inr (.inr j)) = some d then ∑ i, g (i, j) else 0) =
      if d = 2 then ∑ i, g (i, s.2) else 0 := by
  simp only [dest_col]
  by_cases hd : d = 2
  · simp only [hd, true_and, if_true]
    rw [Finset.sum_ite_eq']; simp
  · simp [hd]

lemma recover_split (g : Fin q × Fin q → M) (s : Fin q × Fin q) (d : Fin 3) :
    ∑ k : Enc q, (if dest s k = some d then encVal g k else 0) =
      ∑ p : Fin q × Fin q, (if dest s (.inl p) = some d then g p else 0) +
        ((if d = 1 then ∑ j, g (s.1, j) else 0) + (if d = 2 then ∑ i, g (i, s.2) else 0)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← sumB g s d, ← sumC g s d]
  rfl

lemma recover0 (g : Fin q × Fin q → M) (s : Fin q × Fin q) :
    ∑ k : Enc q, (if dest s k = some 0 then encVal g k else 0) = g s := by
  rw [recover_split, sumA0, if_neg (by decide), if_neg (by decide), add_zero, add_zero]

lemma recover1 (h2 : ∀ x : M, x + x = 0) (g : Fin q × Fin q → M) (s : Fin q × Fin q) :
    ∑ k : Enc q, (if dest s k = some 1 then encVal g k else 0) = g s := by
  rw [recover_split, sumA1, if_pos rfl, if_neg (by decide), add_zero, sum_row_split g s,
    ← add_assoc, add_comm _ (g s), add_assoc, h2, add_zero]

lemma recover2 (h2 : ∀ x : M, x + x = 0) (g : Fin q × Fin q → M) (s : Fin q × Fin q) :
    ∑ k : Enc q, (if dest s k = some 2 then encVal g k else 0) = g s := by
  rw [recover_split, sumA2, if_neg (by decide), if_pos rfl, zero_add, sum_col_split g s,
    ← add_assoc, add_comm _ (g s), add_assoc, h2, add_zero]

/-- **The three recoveries.** Each recovery set sums to the selected value. -/
theorem recover (h2 : ∀ x : M, x + x = 0) (g : Fin q × Fin q → M) (s : Fin q × Fin q)
    (d : Fin 3) : ∑ k : Enc q, (if dest s k = some d then encVal g k else 0) = g s := by
  fin_cases d
  · exact recover0 g s
  · exact recover1 h2 g s
  · exact recover2 h2 g s

end Recover

/-! ### Enumerating the encoded resources -/

/-- The encoded resources in a fixed order: members (row-major), row sums, column sums. -/
def encList (q : ℕ) : List (Enc q) :=
  ((List.finRange q).flatMap fun i => (List.finRange q).map fun j => .inl (i, j)) ++
    ((List.finRange q).map fun i => .inr (.inl i)) ++
    ((List.finRange q).map fun j => .inr (.inr j))

lemma mem_encList (k : Enc q) : k ∈ encList q := by
  rcases k with ⟨i, j⟩ | i | j <;> simp [encList]

lemma nodup_encList (q : ℕ) : (encList q).Nodup := by
  unfold encList
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_finRange q).map fun a b h => by simpa using h, ?_⟩
    exact (List.nodup_finRange q).pairwise_of_forall_ne fun a _ b _ hab => by
      rw [Function.onFun, List.disjoint_left]
      intro x hx hx'
      simp only [List.mem_map, List.mem_finRange, true_and] at hx hx'
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨j', h⟩ := hx'
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact hab h.1.symm
  · exact (List.nodup_finRange q).map fun a b h => by simpa using h
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨i, j, rfl⟩ := hx
    obtain ⟨i', h⟩ := hy
    simp at h
  · exact (List.nodup_finRange q).map fun a b h => by simpa using h
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and] at hx hy
    obtain ⟨j', h⟩ := hy
    rcases hx with ⟨i, j, rfl⟩ | ⟨i, rfl⟩ <;> simp at h

lemma length_encList (q : ℕ) : (encList q).length = q * q + 2 * q := by
  simp only [encList, List.length_append, List.length_flatMap, List.length_map,
    List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- A sum over a duplicate-free exhaustive list is the sum over the type. -/
lemma sum_list_eq_univ {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (l : List α) (hnd : l.Nodup) (hall : ∀ a, a ∈ l) (f : α → M) :
    (l.map f).sum = ∑ a, f a := by
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext a; simp [hall a]

lemma sum_encList {M : Type*} [AddCommMonoid M] (f : Enc q → M) :
    ((encList q).map f).sum = ∑ k, f k :=
  sum_list_eq_univ _ (nodup_encList q) mem_encList f

/-! ### The binary bilinear form and the block matrix -/

section Bil

variable {m m' : ℕ}

lemma zbil_add (F G : Matrix (Fin m) (Fin m') (ZMod 2)) (x : Bits (Fin m)) (y : Bits (Fin m')) :
    Circ.zbil (F + G) x y = Circ.zbil F x y + Circ.zbil G x y := by
  unfold Circ.zbil
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  simp only [Matrix.add_apply]; ring

lemma zbil_zero (x : Bits (Fin m)) (y : Bits (Fin m')) :
    Circ.zbil (0 : Matrix (Fin m) (Fin m') (ZMod 2)) x y = 0 := by
  simp [Circ.zbil]

lemma zbil_sum {α : Type*} (s : Finset α) (F : α → Matrix (Fin m) (Fin m') (ZMod 2))
    (x : Bits (Fin m)) (y : Bits (Fin m')) :
    Circ.zbil (∑ a ∈ s, F a) x y = ∑ a ∈ s, Circ.zbil (F a) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zbil_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, zbil_add, ih]

lemma zbil_encVal (g : Fin q × Fin q → Matrix (Fin m) (Fin m') (ZMod 2)) (k : Enc q)
    (x : Bits (Fin m)) (y : Bits (Fin m')) :
    Circ.zbil (encVal g k) x y = encVal (fun p => Circ.zbil (g p) x y) k := by
  rcases k with p | i | j
  · rfl
  · simp only [encVal]; exact zbil_sum _ _ x y
  · simp only [encVal]; exact zbil_sum _ _ x y

/-- The block matrix `[[0, M], [0, 0]]` on the two ports `(a, b)`. -/
def blockQ {w : ℕ} (M : Matrix (Fin w) (Fin w) (ZMod 2)) :
    Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2) :=
  Matrix.of fun i j => Fin.addCases (motive := fun _ => ZMod 2)
    (fun a => Fin.addCases (motive := fun _ => ZMod 2) (fun _ => 0) (fun b => M a b) j)
    (fun _ => 0) i

lemma zquad_blockQ {w : ℕ} (M : Matrix (Fin w) (Fin w) (ZMod 2)) (x : Bits (Fin (w + w))) :
    zquad (blockQ M) x = Circ.zbil M (x ∘ Fin.castAdd w) (x ∘ Fin.natAdd w) := by
  unfold zquad Circ.zbil
  simp only [Fin.sum_univ_add, blockQ, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, Function.comp_apply]

end Bil

/-- Values in `ZMod 2` have exponent two. -/
lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := ZModModule.add_self x

end Parity

end Graded
