import GradedSynthesis.Semantics.RegGates
import GradedSynthesis.Semantics.Elementary

/-!
# Parity trees: XOR-ing a block of a binary matrix into an output register

Let `B : Fin b → Fin a → Bool` be a binary matrix, `x : Fin a → ι` input wires, `y : Fin b → ι`
output wires and `c` an auxiliary wire. For a list `js` of columns and a list `L` of outputs, the
CNOT circuit `Gray.tree B x y c js L` XORs into each output `y i`, `i ∈ L`, the parity
`⊕_{j ∈ js} (B i j ∧ x_j)` (together with the initial value of `c`), and returns `c` to its
initial value.

The circuit partitions the outputs recursively by the next matrix bit. At a column `j` it first
treats the outputs with `B i j = 0`, then toggles `x_j` into the parity wire `c` with a CNOT,
treats the outputs with `B i j = 1`, and toggles `x_j` out again. When all columns are decided,
`c` holds the parity common to the remaining outputs, and one CNOT per output XORs `c` into it.
Subtrees without outputs are omitted.

* `Gray.listDot`, `Gray.dot`, `Gray.matVec`: binary inner products and matrix–vector products
  over `Bool`, with XOR as addition; `Gray.bv_dot` identifies `dot` with `zdot` in `ZMod 2`.
* `Gray.tree`, and `Gray.chunk B x y c`, the tree on all columns of `B : Fin b → Fin r → Bool`
  and all outputs.
* `Gray.tree_spec`, `Gray.listFn_tree`, `Gray.listFn_chunk`: exact semantics on basis states.
  With `c` clean, the chunk maps `z` to `z` with `B (z ∘ x)` XORed into the output register.
* `Gray.mem_tree`, `Gray.cnot_of_mem_tree`, `Gray.elem_of_mem_chunk`: every gate is a toggle
  `x_j → c` or a CNOT `c → y_i`, hence a CNOT on two distinct wires.
* `Gray.length_tree_le`, `Gray.length_chunk_le`: at most `2 (2 ^ r - 1) + b` gates, namely two
  toggles for each internal node of the complete binary tree of depth `r` and one CNOT per output.
-/

namespace Graded

namespace Gray

variable {ι : Type*} {a b r : ℕ}

/-! ### Binary inner products -/

/-- The parity of `u j ∧ v j` over the entries `j` of the list `js`. -/
def listDot (js : List (Fin a)) (u v : Fin a → Bool) : Bool :=
  js.foldr (fun j acc => xor (u j && v j) acc) false

/-- The binary inner product `⊕_j (u j ∧ v j)`. -/
def dot (u v : Fin a → Bool) : Bool := listDot (List.finRange a) u v

/-- The binary matrix–vector product: entry `i` is the inner product of row `i` of `B` with
`u`. -/
def matVec (B : Fin b → Fin a → Bool) (u : Fin a → Bool) : Fin b → Bool := fun i => dot (B i) u

@[simp] lemma listDot_nil (u v : Fin a → Bool) : listDot [] u v = false := rfl

@[simp] lemma listDot_cons (j : Fin a) (js : List (Fin a)) (u v : Fin a → Bool) :
    listDot (j :: js) u v = xor (u j && v j) (listDot js u v) := rfl

lemma listDot_append (js ks : List (Fin a)) (u v : Fin a → Bool) :
    listDot (js ++ ks) u v = xor (listDot js u v) (listDot ks u v) := by
  induction js with
  | nil => simp
  | cons j js ih => simp [ih]

lemma bv_listDot (js : List (Fin a)) (u v : Fin a → Bool) :
    bv (listDot js u v) = (js.map fun j => bv (u j) * bv (v j)).sum := by
  induction js with
  | nil => simp
  | cons j js ih => simp [bv_xor, bv_and, ih]

/-- Read in `ZMod 2`, the binary inner product `dot` is `zdot`. -/
lemma bv_dot (u v : Fin a → Bool) : bv (dot u v) = zdot u v := by
  rw [dot, bv_listDot, zdot, Fin.sum_univ_def]

/-! ### Basis-state semantics of gate lists

The register lemmas and the pointwise forms of the defining equations of `Circ.listFn` below
need no finiteness assumption on the wires. -/

/-- Reading an injective register after writing `u` into it gives `u`. -/
lemma regSet_apply_image' {m : ℕ} {y : Fin m → ι} (hy : Function.Injective y)
    (u : Bits (Fin m)) (z : Bits ι) (i : Fin m) : regSet y u z (y i) = u i :=
  hy.extend_apply u z i

/-- Writing a register leaves the wires outside it unchanged. -/
lemma regSet_apply_of_not_mem' {m : ℕ} {y : Fin m → ι} (u : Bits (Fin m)) (z : Bits ι) (v : ι)
    (hv : ¬∃ i, y i = v) : regSet y u z v = z v :=
  Function.extend_apply' _ _ _ hv

/-- A state that differs from `z` only on the injective register `y`, where it is `z` XOR `u`, is
`regSet y (bxor (z ∘ y) u) z`. -/
lemma eq_regSet_bxor {m : ℕ} {y : Fin m → ι} (hy : Function.Injective y) {z w : Bits ι}
    {u : Bits (Fin m)} (h₁ : ∀ i, w (y i) = xor (z (y i)) (u i))
    (h₂ : ∀ v, (∀ i, y i ≠ v) → w v = z v) : w = regSet y (bxor (z ∘ y) u) z := by
  funext v
  by_cases hv : ∃ i, y i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [regSet_apply_image' hy, h₁ i]
    rfl
  · rw [regSet_apply_of_not_mem' _ _ _ hv, h₂ v fun i h => hv ⟨i, h⟩]

section Semantics

variable [DecidableEq ι]

lemma listFn_nil_apply (z : Bits ι) : Circ.listFn ([] : List (Gate ι)) z = z := rfl

lemma listFn_cons_apply (g : Gate ι) (gs : List (Gate ι)) (z : Bits ι) :
    Circ.listFn (g :: gs) z = Circ.listFn gs (g.fn z) := rfl

lemma listFn_append_apply (gs hs : List (Gate ι)) (z : Bits ι) :
    Circ.listFn (gs ++ hs) z = Circ.listFn hs (Circ.listFn gs z) := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih => exact ih (g.fn z)

/-- The basis map of a CNOT on two distinct wires. -/
lemma cnot_fn {u v : ι} (h : u ≠ v) (z : Bits ι) :
    (Gate.cnot u v).fn z = Function.update z v (xor (z v) (z u)) := by
  simp [Gate.fn, cnotFun, h]

end Semantics

/-! ### The parity tree -/

section Tree

variable (B : Fin b → Fin a → Bool) (x : Fin a → ι) (y : Fin b → ι) (c : ι)

/-- The parity tree on the column list `js` for the outputs `L`. At a leaf (`js = []`) the
parity wire `c` is XORed into every output of `L`. At a column `j` the outputs with `B i j = 0`
are treated first, then `x j` is toggled into `c`, the outputs with `B i j = 1` are treated, and
`x j` is toggled out of `c` again. A node without outputs is empty. -/
def tree : List (Fin a) → List (Fin b) → List (Gate ι)
  | [], L => L.map fun i => Gate.cnot c (y i)
  | j :: js, L =>
    if L = [] then []
    else tree js (L.filter fun i => !B i j) ++
      Gate.cnot (x j) c :: (tree js (L.filter fun i => B i j) ++ [Gate.cnot (x j) c])

@[simp] lemma tree_nil (L : List (Fin b)) :
    tree B x y c [] L = L.map fun i => Gate.cnot c (y i) := rfl

lemma tree_cons (j : Fin a) (js : List (Fin a)) (L : List (Fin b)) :
    tree B x y c (j :: js) L =
      if L = [] then []
      else tree B x y c js (L.filter fun i => !B i j) ++
        Gate.cnot (x j) c :: (tree B x y c js (L.filter fun i => B i j) ++
          [Gate.cnot (x j) c]) := rfl

@[simp] lemma tree_nil_right (js : List (Fin a)) : tree B x y c js [] = [] := by
  cases js with
  | nil => rfl
  | cons j js => simp [tree_cons]

/-- The gates of the parity tree: toggles `x j → c` and leaf CNOTs `c → y i`. -/
theorem mem_tree (js : List (Fin a)) (L : List (Fin b)) :
    ∀ g ∈ tree B x y c js L, (∃ j, g = Gate.cnot (x j) c) ∨ ∃ i, g = Gate.cnot c (y i) := by
  induction js generalizing L with
  | nil =>
    intro g hg
    rw [tree_nil, List.mem_map] at hg
    obtain ⟨i, _, rfl⟩ := hg
    exact Or.inr ⟨i, rfl⟩
  | cons j js ih =>
    intro g hg
    rw [tree_cons] at hg
    split_ifs at hg
    · simp at hg
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with hg | rfl | hg | rfl
      · exact ih _ g hg
      · exact Or.inl ⟨j, rfl⟩
      · exact ih _ g hg
      · exact Or.inl ⟨j, rfl⟩

/-- Every gate of the parity tree is a CNOT on two distinct wires, provided the parity wire is
neither an input nor an output wire. -/
theorem cnot_of_mem_tree (hxc : ∀ j, x j ≠ c) (hyc : ∀ i, y i ≠ c) (js : List (Fin a))
    (L : List (Fin b)) : ∀ g ∈ tree B x y c js L, ∃ u v, u ≠ v ∧ g = Gate.cnot u v := by
  intro g hg
  rcases mem_tree B x y c js L g hg with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨x j, c, hxc j, rfl⟩
  · exact ⟨c, y i, (hyc i).symm, rfl⟩

/-- Every gate of the parity tree is classical, elementary and Toffoli-free. -/
theorem elem_of_mem_tree (hxc : ∀ j, x j ≠ c) (hyc : ∀ i, y i ≠ c) (js : List (Fin a))
    (L : List (Fin b)) : ∀ g ∈ tree B x y c js L, Circ.Classical g ∧ g.Elem ∧ g.tof = 0 := by
  intro g hg
  obtain ⟨u, v, huv, rfl⟩ := cnot_of_mem_tree B x y c hxc hyc js L g hg
  exact ⟨trivial, huv, rfl⟩

/-- Every gate of the parity tree is classical (a CNOT), whatever the wires. -/
theorem classical_of_mem_tree (js : List (Fin a)) (L : List (Fin b)) :
    ∀ g ∈ tree B x y c js L, Circ.Classical g := by
  intro g hg
  rcases mem_tree B x y c js L g hg with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;> trivial

/-- **Gate count of the parity tree.** At most two toggles for each internal node of the
complete binary tree on the columns `js`, and one CNOT per output. -/
theorem length_tree_le (js : List (Fin a)) (L : List (Fin b)) :
    (tree B x y c js L).length ≤ 2 * (2 ^ js.length - 1) + L.length := by
  induction js generalizing L with
  | nil => simp
  | cons j js ih =>
    rw [tree_cons]
    split_ifs with hL
    · simp
    · have h₀ := ih (L.filter fun i => !B i j)
      have h₁ := ih (L.filter fun i => B i j)
      have hsplit : L.length =
          (L.filter fun i => B i j).length + (L.filter fun i => !B i j).length :=
        List.length_eq_length_filter_add _
      have hp : 1 ≤ 2 ^ js.length := Nat.one_le_two_pow
      simp only [List.length_append, List.length_cons, List.length_nil, pow_succ]
      omega

end Tree

section Spec

variable [DecidableEq ι] {B : Fin b → Fin a → Bool} {x : Fin a → ι} {y : Fin b → ι} {c : ι}

/-- The leaf layer XORs the parity wire into each listed output. -/
lemma leaf_spec (hy : Function.Injective y) (hyc : ∀ i, y i ≠ c) (L : List (Fin b))
    (hL : L.Nodup) (z : Bits ι) :
    (∀ i ∈ L, Circ.listFn (L.map fun i => Gate.cnot c (y i)) z (y i) = xor (z (y i)) (z c)) ∧
    (∀ v, (∀ i ∈ L, y i ≠ v) → Circ.listFn (L.map fun i => Gate.cnot c (y i)) z v = z v) := by
  induction L generalizing z with
  | nil => exact ⟨fun i hi => by simp at hi, fun v _ => rfl⟩
  | cons i₀ L ih =>
    obtain ⟨hi₀, hnd⟩ := List.nodup_cons.1 hL
    rw [List.map_cons, listFn_cons_apply, cnot_fn (hyc i₀).symm]
    obtain ⟨h₁, h₂⟩ := ih hnd (Function.update z (y i₀) (xor (z (y i₀)) (z c)))
    have hne : ∀ i ∈ L, y i ≠ y i₀ := fun i hi h => hi₀ (by rwa [← hy h])
    refine ⟨fun i hi => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · rw [h₂ _ hne, Function.update_self]
      · rw [h₁ i hi, Function.update_of_ne (hne i hi), Function.update_of_ne (hyc i₀).symm]
    · rw [h₂ v fun i hi => hv i (List.mem_cons_of_mem _ hi),
        Function.update_of_ne (Ne.symm (hv i₀ List.mem_cons_self))]

/-- **Semantics of the parity tree.** If the outputs of `L` are distinct, each output `y i` with
`i ∈ L` is XORed with the value of `c` and the parity of row `i` of `B` on the columns `js`;
every other wire, in particular `c` and the inputs, is unchanged. -/
theorem tree_spec (hy : Function.Injective y) (hxy : ∀ i j, x j ≠ y i) (hxc : ∀ j, x j ≠ c)
    (hyc : ∀ i, y i ≠ c) (js : List (Fin a)) (L : List (Fin b)) (hL : L.Nodup) (z : Bits ι) :
    (∀ i ∈ L, Circ.listFn (tree B x y c js L) z (y i) =
      xor (z (y i)) (xor (z c) (listDot js (B i) (z ∘ x)))) ∧
    (∀ v, (∀ i ∈ L, y i ≠ v) → Circ.listFn (tree B x y c js L) z v = z v) := by
  induction js generalizing L z with
  | nil =>
    obtain ⟨h₁, h₂⟩ := leaf_spec hy hyc L hL z
    exact ⟨fun i hi => by rw [tree_nil, h₁ i hi, listDot_nil, Bool.xor_false], h₂⟩
  | cons j js ih =>
    by_cases hL0 : L = []
    · subst hL0
      exact ⟨fun i hi => by simp at hi, fun v _ => by rw [tree_nil_right, listFn_nil_apply]⟩
    rw [tree_cons, if_neg hL0, listFn_append_apply, listFn_cons_apply, listFn_append_apply,
      listFn_cons_apply, listFn_nil_apply, cnot_fn (hxc j), cnot_fn (hxc j)]
    obtain ⟨h₀₁, h₀₂⟩ := ih (L.filter fun i => !B i j) (hL.filter _) z
    generalize Circ.listFn (tree B x y c js (L.filter fun i => !B i j)) z = z₁ at h₀₁ h₀₂ ⊢
    have hz₁c : z₁ c = z c := h₀₂ c fun i _ => hyc i
    have hz₁x : ∀ k, z₁ (x k) = z (x k) := fun k => h₀₂ _ fun i _ => (hxy i k).symm
    have hz₂c : Function.update z₁ c (xor (z₁ c) (z₁ (x j))) c = xor (z c) (z (x j)) := by
      rw [Function.update_self, hz₁c, hz₁x]
    have hz₂x : Function.update z₁ c (xor (z₁ c) (z₁ (x j))) ∘ x = z ∘ x := by
      funext k
      rw [Function.comp_apply, Function.update_of_ne (hxc k), hz₁x, Function.comp_apply]
    obtain ⟨h₁₁, h₁₂⟩ := ih (L.filter fun i => B i j) (hL.filter _)
      (Function.update z₁ c (xor (z₁ c) (z₁ (x j))))
    rw [hz₂c, hz₂x] at h₁₁
    generalize Circ.listFn (tree B x y c js (L.filter fun i => B i j))
      (Function.update z₁ c (xor (z₁ c) (z₁ (x j)))) = z₃ at h₁₁ h₁₂ ⊢
    have hz₃ : xor (z₃ c) (z₃ (x j)) = z c := by
      rw [h₁₂ c fun i _ => hyc i, hz₂c, h₁₂ _ fun i _ => (hxy i j).symm,
        Function.update_of_ne (hxc j), hz₁x, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rw [hz₃]
    refine ⟨fun i hi => ?_, fun v hv => ?_⟩
    · rw [Function.update_of_ne (hyc i)]
      cases hB : B i j
      · have hi₀ : i ∈ L.filter fun i => !B i j := List.mem_filter.2 ⟨hi, by simp [hB]⟩
        have hn₁ : ∀ i' ∈ L.filter (fun i => B i j), y i' ≠ y i := by
          intro i' hi' h
          rw [hy h] at hi'
          simp [hB] at hi'
        rw [h₁₂ _ hn₁, Function.update_of_ne (hyc i), h₀₁ i hi₀]
        simp [hB]
      · have hi₁ : i ∈ L.filter fun i => B i j := List.mem_filter.2 ⟨hi, hB⟩
        have hn₀ : ∀ i' ∈ L.filter (fun i => !B i j), y i' ≠ y i := by
          intro i' hi' h
          rw [hy h] at hi'
          simp [hB] at hi'
        rw [h₁₁ i hi₁, Function.update_of_ne (hyc i), h₀₂ _ hn₀]
        simp [hB]
    · by_cases hvc : v = c
      · rw [hvc, Function.update_self]
      · rw [Function.update_of_ne hvc, h₁₂ v fun i hi => hv i (List.mem_filter.1 hi).1,
          Function.update_of_ne hvc, h₀₂ v fun i hi => hv i (List.mem_filter.1 hi).1]

/-- **Semantics of the parity tree on all outputs.** With the parity wire `c` clean, the tree on
the columns `js` XORs into each output `y i` the parity of row `i` of `B` on those columns, and
leaves every other wire unchanged. -/
theorem listFn_tree (hy : Function.Injective y) (hxy : ∀ i j, x j ≠ y i) (hxc : ∀ j, x j ≠ c)
    (hyc : ∀ i, y i ≠ c) (js : List (Fin a)) (z : Bits ι) (hz : z c = false) :
    Circ.listFn (tree B x y c js (List.finRange b)) z =
      regSet y (bxor (z ∘ y) fun i => listDot js (B i) (z ∘ x)) z := by
  obtain ⟨h₁, h₂⟩ := tree_spec hy hxy hxc hyc js _ (List.nodup_finRange b) z
  exact eq_regSet_bxor hy (fun i => by rw [h₁ i (List.mem_finRange i), hz, Bool.false_xor])
    fun v hv => h₂ v fun i _ => hv i

end Spec

/-! ### The chunk circuit -/

/-- The chunk circuit of a block `B : Fin b → Fin r → Bool` with input wires `x`, output wires
`y` and parity wire `c`: the parity tree on all `r` columns and all `b` outputs. -/
def chunk (B : Fin b → Fin r → Bool) (x : Fin r → ι) (y : Fin b → ι) (c : ι) :
    List (Gate ι) :=
  tree B x y c (List.finRange r) (List.finRange b)

/-- **Semantics of the chunk circuit.** If the outputs are distinct wires, the input, output and
parity wires are pairwise disjoint, and the parity wire is clean, the chunk circuit XORs
`B (z ∘ x)` into the output register and leaves every other wire unchanged; in particular the
parity wire is returned clean. -/
theorem listFn_chunk [DecidableEq ι] {B : Fin b → Fin r → Bool} {x : Fin r → ι}
    {y : Fin b → ι} {c : ι} (hy : Function.Injective y) (hxy : ∀ i j, x j ≠ y i)
    (hxc : ∀ j, x j ≠ c) (hyc : ∀ i, y i ≠ c) (z : Bits ι) (hz : z c = false) :
    Circ.listFn (chunk B x y c) z = regSet y (bxor (z ∘ y) (matVec B (z ∘ x))) z :=
  listFn_tree hy hxy hxc hyc _ z hz

/-- Every gate of the chunk circuit is a CNOT on two distinct wires. -/
theorem cnot_of_mem_chunk {B : Fin b → Fin r → Bool} {x : Fin r → ι} {y : Fin b → ι} {c : ι}
    (hxc : ∀ j, x j ≠ c) (hyc : ∀ i, y i ≠ c) :
    ∀ g ∈ chunk B x y c, ∃ u v, u ≠ v ∧ g = Gate.cnot u v :=
  cnot_of_mem_tree B x y c hxc hyc _ _

/-- Every gate of the chunk circuit is an elementary CNOT: classical, elementary and
Toffoli-free. -/
theorem elem_of_mem_chunk {B : Fin b → Fin r → Bool} {x : Fin r → ι} {y : Fin b → ι} {c : ι}
    (hxc : ∀ j, x j ≠ c) (hyc : ∀ i, y i ≠ c) :
    ∀ g ∈ chunk B x y c, Circ.Classical g ∧ g.Elem ∧ g.tof = 0 :=
  elem_of_mem_tree B x y c hxc hyc _ _

/-- **Gate count of the chunk circuit:** at most `2 (2 ^ r - 1) + b` CNOT gates. -/
theorem length_chunk_le (B : Fin b → Fin r → Bool) (x : Fin r → ι) (y : Fin b → ι) (c : ι) :
    (chunk B x y c).length ≤ 2 * (2 ^ r - 1) + b := by
  have h := length_tree_le B x y c (List.finRange r) (List.finRange b)
  rwa [List.length_finRange, List.length_finRange] at h

end Gray

end Graded
