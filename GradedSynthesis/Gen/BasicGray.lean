import GradedSynthesis.Gen.BasicReg
import GradedSynthesis.Gray.Map

/-!
# Counted generation of the parity trees and the linear map circuit (Theorem 2.2)

Generators on wire numbers (`Gen/Reg.lean`) for the CNOT circuits of `Gray/Chunk.lean` and
`Gray/Map.lean`. The gates depend on the bits of the binary matrix `B : Fin b → Fin a → Bool`,
which the generators read through a counted data family `BR : ℕ → ℕ → Cnt Bool`
(`(BR i j).val = B i j`); the input, output and parity wires are counted wire families.

* `takeC`, `dropC`: counted `List.take`, `List.drop` (one operation per cell);
* `Gray.blocksR`: the splitting `Gray.blocks` of a list into consecutive blocks;
* `Gray.treeR`: the parity tree `Gray.tree`, mirroring its recursion: at a column the outputs are
  split by two counted filters, the two subtrees are generated and the toggles of the input wire
  are put around the second one;
* `Gray.chunkR`, `Gray.xorMapR`: the chunk circuit `Gray.chunk` and the rectangular linear map
  circuit `Gray.xorMap` (the parity trees of the column blocks).

The cost of a parity tree on `n` columns and `ℓ` outputs is at most
`ℓ (n (2 cb + 3) + cy + 1) + 2^{n+1} (cx + 4) + n 2^{n+2}` (`Gray.treeR_cost_le`). The
generators are in the namespace `Gen.Gray`.
-/

namespace Graded

namespace Gen

open Exec

/-! ### Counted `take`, `drop` and blocks -/

section Blocks

variable {α : Type}

/-- **A counted `take`**: one operation per cell taken. -/
def takeC : ℕ → List α → Cnt (List α)
  | 0, _ => pure []
  | _ + 1, [] => pure []
  | n + 1, a :: l => do
    let rest ← takeC n l
    tick 1
    pure (a :: rest)

/-- **A counted `drop`**: one operation per cell dropped. -/
def dropC : ℕ → List α → Cnt (List α)
  | 0, l => pure l
  | _ + 1, [] => pure []
  | n + 1, _ :: l => do
    tick 1
    dropC n l

@[simp] lemma takeC_val : ∀ (n : ℕ) (l : List α), (takeC n l).val = l.take n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, a :: l => by simp [takeC, takeC_val n l]

@[simp] lemma dropC_val : ∀ (n : ℕ) (l : List α), (dropC n l).val = l.drop n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, a :: l => by simp [dropC, dropC_val n l]

lemma takeC_cost_le : ∀ (n : ℕ) (l : List α), (takeC n l).cost ≤ n
  | 0, _ => le_rfl
  | _ + 1, [] => Nat.zero_le _
  | n + 1, a :: l => by
    have := takeC_cost_le n l
    simp only [takeC, cost_bind, cost_tick, cost_pure]
    omega

lemma dropC_cost_le : ∀ (n : ℕ) (l : List α), (dropC n l).cost ≤ n
  | 0, _ => le_rfl
  | _ + 1, [] => Nat.zero_le _
  | n + 1, a :: l => by
    have := dropC_cost_le n l
    simp only [dropC, cost_bind, cost_tick]
    omega

end Blocks

namespace Gray

section Blocks

variable {α : Type}

/-- **The counted blocks** (`Gray.blocks r n l`): at most `n` consecutive blocks of length
`r`. -/
def blocksR (r : ℕ) : ℕ → List α → Cnt (List (List α))
  | 0, _ => pure []
  | _ + 1, [] => pure []
  | n + 1, j :: l => do
    let t ← takeC r (j :: l)
    let d ← dropC r (j :: l)
    let rest ← blocksR r n d
    tick 1
    pure (t :: rest)

lemma blocksR_val (r : ℕ) : ∀ (n : ℕ) (l : List α), (blocksR r n l).val = Gray.blocks r n l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, j :: l => by
    simp only [blocksR, val_bind, takeC_val, dropC_val, val_pure, blocksR_val r n, Gray.blocks]

/-- The blocks commute with relabelling the entries. -/
lemma blocks_map {β γ : Type*} (g : β → γ) (r : ℕ) :
    ∀ (n : ℕ) (l : List β), Gray.blocks r n (l.map g) = (Gray.blocks r n l).map (List.map g)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, j :: l => by
    have e1 : (j :: l).map g = g j :: l.map g := rfl
    have e2 : Gray.blocks r (n + 1) (g j :: l.map g) =
        (g j :: l.map g).take r :: Gray.blocks r n ((g j :: l.map g).drop r) := rfl
    have e3 : Gray.blocks r (n + 1) (j :: l) =
        (j :: l).take r :: Gray.blocks r n ((j :: l).drop r) := rfl
    rw [e1, e2, e3, ← e1, ← List.map_drop, blocks_map g r n, ← List.map_take, List.map_cons]

/-- The counted blocks of a relabelled list are the relabelled blocks. -/
lemma blocksR_map_val {β : Type*} (g : β → α) (r n : ℕ) (l : List β) :
    (blocksR r n (l.map g)).val = (Gray.blocks r n l).map (List.map g) := by
  rw [blocksR_val, blocks_map]

/-- There are at most `n` blocks. -/
lemma length_blocks_le_bound {β : Type*} (r : ℕ) :
    ∀ (n : ℕ) (l : List β), (Gray.blocks r n l).length ≤ n
  | 0, _ => le_rfl
  | _ + 1, [] => Nat.zero_le _
  | n + 1, j :: l => by
    rw [Gray.blocks, List.length_cons]
    exact Nat.succ_le_succ (length_blocks_le_bound r n _)

/-- The entries of the blocks are entries of the list. -/
lemma mem_of_mem_blocks {β : Type*} (r : ℕ) :
    ∀ (n : ℕ) (l : List β) (js : List β), js ∈ Gray.blocks r n l → ∀ j ∈ js, j ∈ l
  | 0, _, _, h => by simp [Gray.blocks] at h
  | _ + 1, [], _, h => by simp [Gray.blocks] at h
  | n + 1, a :: l, js, h => by
    rw [Gray.blocks, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun j hj => List.mem_of_mem_take hj
    · exact fun j hj => List.mem_of_mem_drop (mem_of_mem_blocks r n _ js h j hj)

/-- The counted blocks cost at most `2r + 1` per block. -/
lemma blocksR_cost_le (r : ℕ) : ∀ (n : ℕ) (l : List α), (blocksR r n l).cost ≤ n * (2 * r + 1)
  | 0, _ => by simp [blocksR]
  | _ + 1, [] => Nat.zero_le _
  | n + 1, j :: l => by
    have h1 := takeC_cost_le r (j :: l)
    have h2 := dropC_cost_le r (j :: l)
    have h3 := blocksR_cost_le r n ((dropC r (j :: l)).val)
    simp only [blocksR, cost_bind, cost_tick, cost_pure]
    calc _ ≤ r + (r + (n * (2 * r + 1) + 1)) := by omega
      _ = (n + 1) * (2 * r + 1) := by ring

end Blocks

/-! ### The parity tree -/

section Tree

variable {ι : Type*}

/-- **The counted parity tree** (`Gray.tree`): matrix bits `BR i j`, input wires `xR`, output
wires `yR` and the parity wire `c`, on the column numbers `js` and the output numbers `L`. -/
def treeR (BR : ℕ → ℕ → Cnt Bool) (xR yR : ℕ → Cnt ℕ) (c : ℕ) :
    List ℕ → List ℕ → Cnt (List (Gate ℕ))
  | [], L => do
    tick 1
    mapC (fun i => do let w ← yR i; pure (Gate.cnot c w)) L
  | j :: js, L =>
    match L with
    | [] => do
      tick 1
      pure []
    | i :: L' => do
      tick 1
      let L₀ ← filterC (fun i => do let e ← BR i j; pure !e) (i :: L')
      let L₁ ← filterC (fun i => BR i j) (i :: L')
      let t₀ ← treeR BR xR yR c js L₀
      let t₁ ← treeR BR xR yR c js L₁
      let xj ← xR j
      let s₁ ← appendC t₁ [Gate.cnot xj c]
      tick 1
      appendC t₀ (Gate.cnot xj c :: s₁)

/-- A filter of the output numbers by counted matrix bits is the filter of the outputs. -/
lemma filter_map_val {a b : ℕ} (B : Fin b → Fin a → Bool) (BR : ℕ → ℕ → Cnt Bool)
    (hB : ∀ (i : Fin b) (j : Fin a), (BR i j).val = B i j) (j : Fin a) (L : List (Fin b))
    (q : Bool → Bool) :
    (L.map Fin.val).filter (fun i => q (BR i j).val) =
      (L.filter fun i => q (B i j)).map Fin.val := by
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun i _ => by simp [hB i j]

/-- **The parity tree relabelled by `f`.** -/
theorem treeR_val (f : ι → ℕ) {a b : ℕ} (B : Fin b → Fin a → Bool) (x : Fin a → ι)
    (y : Fin b → ι) (c : ι) (BR : ℕ → ℕ → Cnt Bool) (xR yR : ℕ → Cnt ℕ)
    (hB : ∀ (i : Fin b) (j : Fin a), (BR i j).val = B i j)
    (hx : ∀ j : Fin a, (xR j).val = f (x j)) (hy : ∀ i : Fin b, (yR i).val = f (y i)) :
    ∀ (js : List (Fin a)) (L : List (Fin b)),
      (treeR BR xR yR (f c) (js.map Fin.val) (L.map Fin.val)).val =
        (Gray.tree B x y c js L).map (Gate.map f)
  | [], L => by
    simp only [List.map_nil, treeR, val_bind, mapC_val, val_pure, Gray.tree_nil, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp [hy i, Gate.map]
  | j :: js, [] => by
    simp [treeR]
  | j :: js, i :: L' => by
    have e₀ := filter_map_val B BR hB j (i :: L') (fun e => !e)
    have e₁ := filter_map_val B BR hB j (i :: L') id
    simp only [id] at e₁
    beta_reduce at e₀
    simp only [List.map_cons, treeR, val_bind, val_pure, filterC_val, appendC_val]
    rw [← List.map_cons, e₀, e₁, treeR_val f B x y c BR xR yR hB hx hy js,
      treeR_val f B x y c BR xR yR hB hx hy js, hx j, Gray.tree_cons,
      if_neg (List.cons_ne_nil i L')]
    simp [Gate.map]

/-- The number of gates of the counted parity tree, as in `Gray.length_tree_le`. -/
lemma length_treeR_le (BR : ℕ → ℕ → Cnt Bool) (xR yR : ℕ → Cnt ℕ) (c : ℕ) :
    ∀ (js L : List ℕ), (treeR BR xR yR c js L).val.length + 2 ≤ 2 * 2 ^ js.length + L.length
  | [], L => by
    simp only [treeR, val_bind, mapC_val, List.length_map, List.length_nil, pow_zero]
    omega
  | j :: js, [] => by
    simp only [treeR, val_bind, val_pure, List.length_nil, List.length_cons, pow_succ]
    have : 1 ≤ 2 ^ js.length := Nat.one_le_two_pow
    omega
  | j :: js, i :: L' => by
    have h₀ := length_treeR_le BR xR yR c js
      ((i :: L').filter fun i => (do let e ← BR i j; pure !e : Cnt Bool).val)
    have h₁ := length_treeR_le BR xR yR c js ((i :: L').filter fun i => (BR i j).val)
    have hs := List.length_eq_length_filter_add (l := i :: L') fun i => (BR i j).val
    simp only [val_bind, val_pure] at h₀
    simp only [treeR, val_bind, val_pure, filterC_val, appendC_val, List.length_append,
      List.length_cons, List.length_nil, pow_succ] at h₀ h₁ hs ⊢
    omega

/-- **The cost of the counted parity tree** on `n` columns below `a` and `ℓ` outputs below `b`,
for matrix bits of cost at most `cb` and wire families of costs at most `cx`, `cy`: the bound
plus `cx + 4` is at most `ℓ (n (2 cb + 3) + cy + 1) + 2^{n+1} (cx + 4) + n 2^{n+2}`. -/
theorem treeR_cost_add_le (BR : ℕ → ℕ → Cnt Bool) (xR yR : ℕ → Cnt ℕ) (c : ℕ)
    {a b cb cx cy : ℕ} (hB : ∀ i j, i < b → j < a → (BR i j).cost ≤ cb)
    (hx : ∀ j, j < a → (xR j).cost ≤ cx) (hy : ∀ i, i < b → (yR i).cost ≤ cy) :
    ∀ (js L : List ℕ), (∀ j ∈ js, j < a) → (∀ i ∈ L, i < b) →
      (treeR BR xR yR c js L).cost + (cx + 4) ≤
        L.length * (js.length * (2 * cb + 3) + cy + 1) + 2 ^ (js.length + 1) * (cx + 4) +
          js.length * 2 ^ (js.length + 2)
  | [], L, _, hL => by
    have h := mapC_cost_le (fun i => do let w ← yR i; pure (Gate.cnot c w)) L (B := cy)
      fun i hi => by simpa using hy i (hL i hi)
    simp only [treeR, cost_bind, cost_tick, List.length_nil, zero_mul, zero_add, pow_one]
    nlinarith
  | j :: js, [], _, _ => by
    simp only [treeR, cost_bind, cost_tick, cost_pure, List.length_nil, List.length_cons,
      zero_mul, zero_add]
    have : 2 ≤ 2 ^ (js.length + 1 + 1) := by
      have := Nat.one_le_two_pow (n := js.length)
      rw [pow_succ, pow_succ]
      omega
    nlinarith [Nat.zero_le ((js.length + 1) * 2 ^ (js.length + 1 + 2))]
  | j :: js, i :: L', hjs, hL => by
    have hj : j < a := hjs j List.mem_cons_self
    have hjs' : ∀ j ∈ js, j < a := fun j' h => hjs j' (List.mem_cons_of_mem _ h)
    set L₀ := (i :: L').filter fun i => !(BR i j).val with hL₀
    set L₁ := (i :: L').filter fun i => (BR i j).val with hL₁
    have hL₀' : ∀ i ∈ L₀, i < b := fun i h => hL i (List.mem_of_mem_filter h)
    have hL₁' : ∀ i ∈ L₁, i < b := fun i h => hL i (List.mem_of_mem_filter h)
    have ih₀ := treeR_cost_add_le BR xR yR c hB hx hy js L₀ hjs' hL₀'
    have ih₁ := treeR_cost_add_le BR xR yR c hB hx hy js L₁ hjs' hL₁'
    have hf₀ := filterC_cost_le (fun i => do let e ← BR i j; pure !e) (i :: L') (B := cb)
      fun i hi => by simpa using hB i j (hL i hi) hj
    have hf₁ := filterC_cost_le (fun i => BR i j) (i :: L') (B := cb)
      fun i hi => hB i j (hL i hi) hj
    have hl₀ := length_treeR_le BR xR yR c js L₀
    have hl₁ := length_treeR_le BR xR yR c js L₁
    have hs : (i :: L').length = L₀.length + L₁.length := by
      have := List.length_eq_length_filter_add (l := i :: L') fun i => (BR i j).val
      simp only [hL₀, hL₁]
      omega
    have hxj := hx j hj
    simp only [treeR, cost_bind, cost_tick, filterC_val, appendC_cost, val_bind,
      val_pure, appendC_val, List.length_cons]
    rw [← hL₀, ← hL₁]
    simp only [List.length_cons] at hs hf₀ hf₁ ⊢
    rw [hs] at hf₀ hf₁ ⊢
    have e2 : 2 ^ (js.length + 1 + 1) = 2 * 2 ^ (js.length + 1) := by ring
    have e3 : 2 ^ (js.length + 1 + 2) = 2 * 2 ^ (js.length + 2) := by ring
    have e4 : 2 ^ (js.length + 2) = 2 * 2 ^ (js.length + 1) := by ring
    have e5 : 2 ^ (js.length + 1) = 2 * 2 ^ js.length := by ring
    rw [e2, e3]
    rw [e4, e5] at ih₀ ih₁ ⊢
    generalize 2 ^ js.length = P at *
    generalize js.length = n at *
    generalize L₀.length = l₀ at *
    generalize L₁.length = l₁ at *
    linarith

/-- **The cost of the counted parity tree** (see `treeR_cost_add_le`). -/
theorem treeR_cost_le (BR : ℕ → ℕ → Cnt Bool) (xR yR : ℕ → Cnt ℕ) (c : ℕ)
    {a b cb cx cy : ℕ} (hB : ∀ i j, i < b → j < a → (BR i j).cost ≤ cb)
    (hx : ∀ j, j < a → (xR j).cost ≤ cx) (hy : ∀ i, i < b → (yR i).cost ≤ cy)
    (js L : List ℕ) (hjs : ∀ j ∈ js, j < a) (hL : ∀ i ∈ L, i < b) :
    (treeR BR xR yR c js L).cost ≤
      L.length * (js.length * (2 * cb + 3) + cy + 1) + 2 ^ (js.length + 1) * (cx + 4) +
        js.length * 2 ^ (js.length + 2) := by
  have := treeR_cost_add_le BR xR yR c hB hx hy js L hjs hL
  omega

/-- **The counted chunk circuit** (`Gray.chunk`): the parity tree on the columns `0, …, r − 1`
and the outputs `0, …, b − 1`. -/
def chunkR (r b : ℕ) (BR : ℕ → ℕ → Cnt Bool) (xR yR : ℕ → Cnt ℕ) (c : ℕ) :
    Cnt (List (Gate ℕ)) := do
  let cols ← Gen.rangeC r
  let outs ← Gen.rangeC b
  treeR BR xR yR c cols outs

/-- The chunk circuit relabelled by `f`. -/
theorem chunkR_val (f : ι → ℕ) {r b : ℕ} (B : Fin b → Fin r → Bool) (x : Fin r → ι)
    (y : Fin b → ι) (c : ι) (BR : ℕ → ℕ → Cnt Bool) (xR yR : ℕ → Cnt ℕ)
    (hB : ∀ (i : Fin b) (j : Fin r), (BR i j).val = B i j)
    (hx : ∀ j : Fin r, (xR j).val = f (x j)) (hy : ∀ i : Fin b, (yR i).val = f (y i)) :
    (chunkR r b BR xR yR (f c)).val = (Gray.chunk B x y c).map (Gate.map f) := by
  simp only [chunkR, val_bind, rangeC_val']
  rw [← RkOrd.map_val_finRange, ← RkOrd.map_val_finRange,
    treeR_val f B x y c BR xR yR hB hx hy, Gray.chunk]

/-- The cost of the counted chunk circuit. -/
theorem chunkR_cost_le {Z : ℕ} (r b : ℕ) (BR : ℕ → ℕ → Cnt Bool) (xR yR : ℕ → Cnt ℕ) (c : ℕ)
    {cb cx cy : ℕ} (hr : r < 2 ^ Z) (hb : b < 2 ^ Z)
    (hB : ∀ i j, i < b → j < r → (BR i j).cost ≤ cb)
    (hx : ∀ j, j < r → (xR j).cost ≤ cx) (hy : ∀ i, i < b → (yR i).cost ≤ cy) :
    (chunkR r b BR xR yR c).cost ≤ (r + b) * cB Z +
      (b * (r * (2 * cb + 3) + cy + 1) + 2 ^ (r + 1) * (cx + 4) + r * 2 ^ (r + 2)) := by
  have h1 := rangeC_cost_le' hr
  have h2 := rangeC_cost_le' hb
  have h3 := treeR_cost_le BR xR yR c hB hx hy (Gen.rangeC r).val (Gen.rangeC b).val
    (fun j hj => by rw [rangeC_val'] at hj; exact List.mem_range.1 hj)
    (fun i hi => by rw [rangeC_val'] at hi; exact List.mem_range.1 hi)
  simp only [rangeC_val', List.length_range] at h3
  simp only [chunkR, cost_bind, rangeC_val'] at h3 ⊢
  nlinarith

end Tree

/-! ### The linear map circuit -/

section Map

variable {ι : Type*}

/-- **The counted linear map circuit** (`Gray.xorMap r B x y c`): the columns `0, …, a − 1` are
split into blocks of `r` (`blocksR`), and the parity trees of the blocks on the outputs
`0, …, b − 1` are concatenated. -/
def xorMapR (r a b : ℕ) (BR : ℕ → ℕ → Cnt Bool) (xR yR : ℕ → Cnt ℕ) (c : ℕ) :
    Cnt (List (Gate ℕ)) := do
  let cols ← Gen.rangeC a
  let bl ← blocksR r a cols
  let outs ← Gen.rangeC b
  flatMapC (fun js => treeR BR xR yR c js outs) bl

/-- **The linear map circuit relabelled by `f`.** -/
theorem xorMapR_val (f : ι → ℕ) (r : ℕ) {a b : ℕ} (B : Fin b → Fin a → Bool) (x : Fin a → ι)
    (y : Fin b → ι) (c : ι) (BR : ℕ → ℕ → Cnt Bool) (xR yR : ℕ → Cnt ℕ)
    (hB : ∀ (i : Fin b) (j : Fin a), (BR i j).val = B i j)
    (hx : ∀ j : Fin a, (xR j).val = f (x j)) (hy : ∀ i : Fin b, (yR i).val = f (y i)) :
    (xorMapR r a b BR xR yR (f c)).val = (Gray.xorMap r B x y c).map (Gate.map f) := by
  simp only [xorMapR, val_bind, rangeC_val', blocksR_val, flatMapC_val]
  rw [← RkOrd.map_val_finRange, ← RkOrd.map_val_finRange, blocks_map, List.flatMap_map,
    Gray.xorMap, List.map_flatMap]
  exact List.flatMap_congr fun js _ => treeR_val f B x y c BR xR yR hB hx hy js _

/-- **The cost of the counted linear map circuit**: the column and output counters, the blocks,
and at most `a` parity trees on at most `r` columns each, with their concatenations. -/
theorem xorMapR_cost_le {Z : ℕ} (r a b : ℕ) (BR : ℕ → ℕ → Cnt Bool) (xR yR : ℕ → Cnt ℕ) (c : ℕ)
    {cb cx cy : ℕ} (ha : a < 2 ^ Z) (hb : b < 2 ^ Z)
    (hB : ∀ i j, i < b → j < a → (BR i j).cost ≤ cb)
    (hx : ∀ j, j < a → (xR j).cost ≤ cx) (hy : ∀ i, i < b → (yR i).cost ≤ cy) :
    (xorMapR r a b BR xR yR c).cost ≤ (a + b) * cB Z + a * (2 * r + 1) +
      a * (b * (r * (2 * cb + 3) + cy + 2) + 2 ^ (r + 1) * (cx + 5) + r * 2 ^ (r + 2) + 1) := by
  have h1 := rangeC_cost_le' ha
  have h2 := rangeC_cost_le' hb
  have h3 := blocksR_cost_le r a (Gen.rangeC a).val
  set bl := (blocksR r a (Gen.rangeC a).val).val with hbl
  have hbl' : bl = Gray.blocks r a (List.range a) := by rw [hbl, blocksR_val, rangeC_val']
  have hlen : bl.length ≤ a := by rw [hbl']; exact length_blocks_le_bound r a _
  have hmem : ∀ js ∈ bl, (∀ j ∈ js, j < a) ∧ js.length ≤ r := by
    intro js hjs
    rw [hbl'] at hjs
    refine ⟨fun j hj => List.mem_range.1 (mem_of_mem_blocks r a _ js hjs j hj), ?_⟩
    exact Gray.length_le_of_mem_blocks a _ js hjs
  have h4 := flatMapC_cost_le (fun js => treeR BR xR yR c js (Gen.rangeC b).val) bl
    (B := b * (r * (2 * cb + 3) + cy + 2) + 2 ^ (r + 1) * (cx + 5) + r * 2 ^ (r + 2) + 1)
    fun js hjs => by
      obtain ⟨hj, hr⟩ := hmem js hjs
      have ht := treeR_cost_le BR xR yR c hB hx hy js (Gen.rangeC b).val hj
        (fun i hi => by rw [rangeC_val'] at hi; exact List.mem_range.1 hi)
      have hl := length_treeR_le BR xR yR c js (Gen.rangeC b).val
      have hb' : (Gen.rangeC b).val.length = b := by rw [rangeC_val', List.length_range]
      rw [hb'] at ht hl
      have hp : 2 ^ js.length ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      have hp1 : 2 ^ (js.length + 1) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp2 : 2 ^ (js.length + 2) ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hq1 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      have m1 : b * (js.length * (2 * cb + 3) + cy + 1) ≤ b * (r * (2 * cb + 3) + cy + 1) := by
        gcongr
      have m2 : 2 ^ (js.length + 1) * (cx + 4) ≤ 2 ^ (r + 1) * (cx + 4) := by gcongr
      have m3 : js.length * 2 ^ (js.length + 2) ≤ r * 2 ^ (r + 2) := by gcongr
      have m4 : b * (r * (2 * cb + 3) + cy + 2) = b * (r * (2 * cb + 3) + cy + 1) + b := by ring
      have m5 : 2 ^ (r + 1) * (cx + 5) = 2 ^ (r + 1) * (cx + 4) + 2 ^ (r + 1) := by ring
      rw [m4, m5]
      omega
  simp only [xorMapR, cost_bind]
  rw [← hbl]
  have h5 : bl.length * (b * (r * (2 * cb + 3) + cy + 2) + 2 ^ (r + 1) * (cx + 5) +
      r * 2 ^ (r + 2) + 1) ≤ a * (b * (r * (2 * cb + 3) + cy + 2) + 2 ^ (r + 1) * (cx + 5) +
      r * 2 ^ (r + 2) + 1) := Nat.mul_le_mul_right _ hlen
  nlinarith

end Map

end Gray

end Gen

end Graded
