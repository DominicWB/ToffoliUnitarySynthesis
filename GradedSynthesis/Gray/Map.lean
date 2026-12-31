import GradedSynthesis.Gray.Chunk

/-!
# The rectangular binary linear map circuit

For a binary matrix `B : Fin b → Fin a → Bool`, input wires `x : Fin a → ι`, output wires
`y : Fin b → ι` and one clean auxiliary wire `c`, the CNOT circuit `Gray.xorMap r B x y c` maps
each basis state `z` to `z` with `B (z ∘ x)` XORed into the output register; all other wires,
including the auxiliary wire, are unchanged. The columns are split into consecutive blocks of
`r ≥ 1` columns (the last block possibly shorter) and the chunk circuits of the blocks
(`Gray.tree`, `Gray.chunk`) are concatenated. Each block uses at most `2 (2 ^ r - 1) + b` CNOTs
and returns the auxiliary wire clean.

* `Gray.blocks`: splitting a list into consecutive blocks of a given length.
* `Gray.xorMap`; `Gray.xorMap_eq_flatMap_chunk`: it is the concatenation of the chunk circuits of
  the column blocks of `B`.
* `Gray.listFn_xorMap`: the semantics on basis states (`listFn_xorMap_comp_output`,
  `listFn_xorMap_apply_of_ne`: the outputs receive `B (z ∘ x)`, every other wire is unchanged).
* `Gray.length_xorMap_le`: at most `⌈a / r⌉ (2 (2 ^ r - 1) + b)` gates.
* `Gray.cnot_of_mem_xorMap`, `Gray.elem_xorMap`, `Gray.tofCount_xorMap`,
  `Gray.opCount_xorMap_le`, `Gray.listOp_xorMap`: every gate is a CNOT on two distinct wires, so
  the circuit is elementary and Toffoli-free, and its matrix is the permutation matrix of its
  basis map.
-/

namespace Graded

namespace Gray

variable {ι : Type*} {a b r : ℕ}

/-! ### Blocks of a list -/

/-- Split a list into consecutive blocks of length `r` (the last one possibly shorter), producing
at most `n` blocks. -/
def blocks {α : Type*} (r : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, j :: l => (j :: l).take r :: blocks r n ((j :: l).drop r)

section Blocks

variable {α : Type*}

/-- With `r ≥ 1` and enough blocks allowed, the blocks concatenate to the list. -/
lemma flatten_blocks (hr : 0 < r) (n : ℕ) (l : List α) (hl : l.length ≤ n) :
    (blocks r n l).flatten = l := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons j l => simp at hl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons j l =>
      rw [blocks, List.flatten_cons, ih _ (by simp at hl ⊢; omega), List.take_append_drop]

/-- Every block has at most `r` entries. -/
lemma length_le_of_mem_blocks (n : ℕ) (l : List α) : ∀ js ∈ blocks r n l, js.length ≤ r := by
  induction n generalizing l with
  | zero => simp [blocks]
  | succ n ih =>
    cases l with
    | nil => simp [blocks]
    | cons j l =>
      intro js hjs
      rw [blocks, List.mem_cons] at hjs
      rcases hjs with rfl | hjs
      · exact List.length_take_le _ _
      · exact ih _ js hjs

lemma length_blocks_mul_le (hr : 0 < r) (n : ℕ) (l : List α) :
    (blocks r n l).length * r ≤ l.length + r - 1 := by
  induction n generalizing l with
  | zero => simp [blocks]
  | succ n ih =>
    cases l with
    | nil => simp [blocks]
    | cons j l =>
      have h := ih ((j :: l).drop r)
      simp only [List.length_drop, List.length_cons] at h
      simp only [blocks, List.length_cons, Nat.add_mul, Nat.one_mul]
      rcases Nat.eq_zero_or_pos (blocks r n ((j :: l).drop r)).length with h0 | h0
      · rw [h0, Nat.zero_mul]
        omega
      · have := Nat.le_mul_of_pos_left r h0
        omega

/-- There are at most `⌈len / r⌉` blocks. -/
lemma length_blocks_le (hr : 0 < r) (n : ℕ) (l : List α) :
    (blocks r n l).length ≤ (l.length + r - 1) / r :=
  (Nat.le_div_iff_mul_le hr).2 (length_blocks_mul_le hr n l)

end Blocks

/-! ### Relabelling the columns of a parity tree -/

/-- A parity tree on the columns `ks.map f` is the parity tree of the column-relabelled matrix
on the columns `ks`. -/
lemma tree_map {n : ℕ} (B : Fin b → Fin a → Bool) (x : Fin a → ι) (y : Fin b → ι) (c : ι)
    (f : Fin n → Fin a) (ks : List (Fin n)) (L : List (Fin b)) :
    tree B x y c (ks.map f) L = tree (fun i k => B i (f k)) (x ∘ f) y c ks L := by
  induction ks generalizing L with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, tree_cons, tree_cons, ih, ih]
    rfl

/-- The parity tree of a block `js` of columns on all outputs is the chunk circuit of the
corresponding column block of `B`. -/
lemma tree_eq_chunk (B : Fin b → Fin a → Bool) (x : Fin a → ι) (y : Fin b → ι) (c : ι)
    (js : List (Fin a)) :
    tree B x y c js (List.finRange b) =
      chunk (fun i k => B i (js.get k)) (fun k => x (js.get k)) y c := by
  conv_lhs => rw [← List.ofFn_get js, List.ofFn_eq_map, tree_map]
  rfl

/-! ### The linear map circuit -/

section Map

variable (r) (B : Fin b → Fin a → Bool) (x : Fin a → ι) (y : Fin b → ι) (c : ι)

/-- The rectangular binary linear map circuit: the columns of `B` are split into consecutive
blocks of `r` columns (the last one possibly shorter), and the parity trees of the blocks, on
all outputs, are concatenated. -/
def xorMap : List (Gate ι) :=
  (blocks r a (List.finRange a)).flatMap fun js => tree B x y c js (List.finRange b)

/-- The linear map circuit is the concatenation of the chunk circuits of the column blocks
`js` of `B`, with inputs `x ∘ js`. -/
lemma xorMap_eq_flatMap_chunk :
    xorMap r B x y c = (blocks r a (List.finRange a)).flatMap fun js =>
      chunk (fun i k => B i (js.get k)) (fun k => x (js.get k)) y c := by
  unfold xorMap
  congr 1
  funext js
  exact tree_eq_chunk B x y c js

/-- The gates of the linear map circuit: toggles `x j → c` and CNOTs `c → y i`. -/
lemma mem_xorMap :
    ∀ g ∈ xorMap r B x y c, (∃ j, g = Gate.cnot (x j) c) ∨ ∃ i, g = Gate.cnot c (y i) := by
  intro g hg
  rw [xorMap, List.mem_flatMap] at hg
  obtain ⟨js, _, hg⟩ := hg
  exact mem_tree B x y c js _ g hg

/-- Every gate of the linear map circuit is a classical gate (a CNOT). -/
theorem classical_of_mem_xorMap : ∀ g ∈ xorMap r B x y c, Circ.Classical g := by
  intro g hg
  rcases mem_xorMap r B x y c g hg with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;> trivial

/-- Every gate of the linear map circuit is a CNOT on two distinct wires, provided the auxiliary
wire is neither an input nor an output wire. -/
theorem cnot_of_mem_xorMap (hxc : ∀ j, x j ≠ c) (hyc : ∀ i, y i ≠ c) :
    ∀ g ∈ xorMap r B x y c, ∃ u v, u ≠ v ∧ g = Gate.cnot u v := by
  intro g hg
  rcases mem_xorMap r B x y c g hg with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨x j, c, hxc j, rfl⟩
  · exact ⟨c, y i, (hyc i).symm, rfl⟩

/-- Every gate of the linear map circuit is classical, elementary and Toffoli-free. -/
theorem elem_of_mem_xorMap (hxc : ∀ j, x j ≠ c) (hyc : ∀ i, y i ≠ c) :
    ∀ g ∈ xorMap r B x y c, Circ.Classical g ∧ g.Elem ∧ g.tof = 0 := by
  intro g hg
  obtain ⟨u, v, huv, rfl⟩ := cnot_of_mem_xorMap r B x y c hxc hyc g hg
  exact ⟨trivial, huv, rfl⟩

/-- The linear map circuit is elementary. -/
theorem elem_xorMap (hxc : ∀ j, x j ≠ c) (hyc : ∀ i, y i ≠ c) :
    (Circ.ofList (xorMap r B x y c)).Elem :=
  Circ.elem_ofList fun g hg => (elem_of_mem_xorMap r B x y c hxc hyc g hg).2.1

/-- The linear map circuit has no Toffoli gate. -/
theorem tofCount_xorMap : (Circ.ofList (xorMap r B x y c)).tofCount = 0 := by
  rw [Circ.tofCount_ofList]
  apply List.sum_eq_zero
  intro n hn
  rw [List.mem_map] at hn
  obtain ⟨g, hg, rfl⟩ := hn
  rcases mem_xorMap r B x y c g hg with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;> rfl

/-- **The rectangular binary linear map circuit.** If the outputs are distinct wires, the
input, output and auxiliary wires are pairwise disjoint, the block length is positive and the
auxiliary wire is clean, the circuit XORs `B (z ∘ x)` into the output register and leaves every
other wire unchanged; in particular the auxiliary wire is returned clean. -/
theorem listFn_xorMap [DecidableEq ι] {r : ℕ} {B : Fin b → Fin a → Bool} {x : Fin a → ι}
    {y : Fin b → ι} {c : ι} (hr : 0 < r) (hy : Function.Injective y) (hxy : ∀ i j, x j ≠ y i)
    (hxc : ∀ j, x j ≠ c) (hyc : ∀ i, y i ≠ c) (z : Bits ι) (hz : z c = false) :
    Circ.listFn (xorMap r B x y c) z = regSet y (bxor (z ∘ y) (matVec B (z ∘ x))) z := by
  have key : ∀ (jss : List (List (Fin a))) (z : Bits ι), z c = false →
      (∀ i, Circ.listFn (jss.flatMap fun js => tree B x y c js (List.finRange b)) z (y i) =
        xor (z (y i)) (listDot jss.flatten (B i) (z ∘ x))) ∧
      (∀ v, (∀ i, y i ≠ v) →
        Circ.listFn (jss.flatMap fun js => tree B x y c js (List.finRange b)) z v = z v) := by
    intro jss
    induction jss with
    | nil => exact fun z _ => ⟨fun i => by simp [listFn_nil_apply], fun v _ => rfl⟩
    | cons js jss ih =>
      intro z hz
      rw [List.flatMap_cons, List.flatten_cons]
      obtain ⟨h₁, h₂⟩ := tree_spec hy hxy hxc hyc js _ (List.nodup_finRange b) z
      simp only [listFn_append_apply]
      generalize Circ.listFn (tree B x y c js (List.finRange b)) z = z' at h₁ h₂ ⊢
      have hz'c : z' c = false := by rw [h₂ c fun i _ => hyc i, hz]
      have hz'x : z' ∘ x = z ∘ x := funext fun k => h₂ _ fun i _ => (hxy i k).symm
      obtain ⟨g₁, g₂⟩ := ih z' hz'c
      rw [hz'x] at g₁
      refine ⟨fun i => ?_, fun v hv => ?_⟩
      · rw [g₁ i, h₁ i (List.mem_finRange i), hz, Bool.false_xor, listDot_append,
          Bool.xor_assoc]
      · rw [g₂ v hv, h₂ v fun i _ => hv i]
  obtain ⟨h₁, h₂⟩ := key (blocks r a (List.finRange a)) z hz
  rw [flatten_blocks hr _ _ (by simp)] at h₁
  exact eq_regSet_bxor hy h₁ h₂

/-- Under the hypotheses of `listFn_xorMap`, the output register ends in `z ∘ y ⊕ B (z ∘ x)`. -/
theorem listFn_xorMap_comp_output [DecidableEq ι] {r : ℕ} {B : Fin b → Fin a → Bool}
    {x : Fin a → ι} {y : Fin b → ι} {c : ι} (hr : 0 < r) (hy : Function.Injective y)
    (hxy : ∀ i j, x j ≠ y i) (hxc : ∀ j, x j ≠ c) (hyc : ∀ i, y i ≠ c) (z : Bits ι)
    (hz : z c = false) :
    Circ.listFn (xorMap r B x y c) z ∘ y = bxor (z ∘ y) (matVec B (z ∘ x)) := by
  rw [listFn_xorMap hr hy hxy hxc hyc z hz]
  funext i
  exact regSet_apply_image' hy _ _ i

/-- Under the hypotheses of `listFn_xorMap`, every wire that is not an output keeps its value; in
particular the auxiliary wire is returned clean and the inputs are unchanged. -/
theorem listFn_xorMap_apply_of_ne [DecidableEq ι] {r : ℕ} {B : Fin b → Fin a → Bool}
    {x : Fin a → ι} {y : Fin b → ι} {c : ι} (hr : 0 < r) (hy : Function.Injective y)
    (hxy : ∀ i j, x j ≠ y i) (hxc : ∀ j, x j ≠ c) (hyc : ∀ i, y i ≠ c) (z : Bits ι)
    (hz : z c = false) (v : ι) (hv : ∀ i, y i ≠ v) : Circ.listFn (xorMap r B x y c) z v = z v := by
  rw [listFn_xorMap hr hy hxy hxc hyc z hz]
  exact regSet_apply_of_not_mem' _ _ _ fun ⟨i, h⟩ => hv i h

/-- **Gate count of the linear map circuit:** at most `⌈a / r⌉ (2 (2 ^ r - 1) + b)` CNOT
gates. -/
theorem length_xorMap_le (hr : 0 < r) :
    (xorMap r B x y c).length ≤ (a + r - 1) / r * (2 * (2 ^ r - 1) + b) := by
  have hsum : ∀ (jss : List (List (Fin a))), (∀ js ∈ jss, js.length ≤ r) →
      (jss.flatMap fun js => tree B x y c js (List.finRange b)).length ≤
        jss.length * (2 * (2 ^ r - 1) + b) := by
    intro jss
    induction jss with
    | nil => simp
    | cons js jss ih =>
      intro hjs
      have h₁ := length_tree_le B x y c js (List.finRange b)
      have h₂ := ih fun js' hjs' => hjs js' (List.mem_cons_of_mem _ hjs')
      have h₃ : 2 ^ js.length ≤ 2 ^ r :=
        Nat.pow_le_pow_right (by norm_num) (hjs js List.mem_cons_self)
      rw [List.length_finRange] at h₁
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hlen := length_blocks_le hr a (List.finRange a)
  rw [List.length_finRange] at hlen
  exact (hsum _ (length_le_of_mem_blocks a _)).trans (Nat.mul_le_mul_right _ hlen)

/-- The number of operations of the linear map circuit is its number of gates, at most
`⌈a / r⌉ (2 (2 ^ r - 1) + b)`. -/
theorem opCount_xorMap_le (hr : 0 < r) :
    (Circ.ofList (xorMap r B x y c)).opCount ≤ (a + r - 1) / r * (2 * (2 ^ r - 1) + b) := by
  rw [Circ.opCount_ofList]
  exact length_xorMap_le r B x y c hr

/-- The matrix of the linear map circuit is the permutation matrix of its basis map. -/
theorem listOp_xorMap [Fintype ι] [DecidableEq ι] :
    Circ.listOp (xorMap r B x y c) = mono (Circ.listFn (xorMap r B x y c)) fun _ => 1 :=
  Circ.listOp_classical _ (classical_of_mem_xorMap r B x y c)

end Map

end Gray

end Graded
