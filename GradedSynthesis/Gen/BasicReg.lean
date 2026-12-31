import GradedSynthesis.Gen.Core
import GradedSynthesis.Semantics.RegGates
import GradedSynthesis.Semantics.Sign

/-!
# Counted generation of register layers and small gadgets (Theorem 2.2)

The generator of the circuit description works on wire numbers (`Gen/Reg.lean`): a gate list
`G x …` of the construction is produced by a counted function `GR xR …` whose value is the gate
list relabelled by any numbering `f` that the counted families compute. This file gives the
generators of the register layers of `Semantics/RegGates.lean` and of a few small gadgets of
`Semantics/Classical.lean` and `Semantics/Sign.lean`:

* helpers: `litC` (a literal list, one operation per cell), `reverseC` (a counted reversal),
  `forC`/`forFlatC` (a counted loop over `0, …, m − 1`), `numC` (the number of a wire given by
  a counted rank, in a counted numbering of the wires on their ranks);
* `hLayerR`, `hRegR`, `xRegR`, `zRegR`, `cxRegR`: the Hadamard layer `Circ.hLayer` and the
  register layers `Circ.hReg`, `Circ.xReg`, `Circ.zReg`, `Circ.cxReg`;
* `cnotOfR`, `cnotLayerR`, `tofOfR`, `tofLayerR`: the gates `Circ.cnotOf`, `Circ.tofOf` and their
  layers;
* `andChainR`: the Toffoli AND-ladder `Circ.andChain`;
* `negGadgetR`: the global sign `negGadget` (`X, Z, X, Z`).

Every generator has a relational value lemma (`*_val`) and an explicit cost bound
(`*_cost_le`, or an exact cost).
-/

namespace Graded

namespace Gen

open Exec

/-! ### List helpers -/

section Helpers

variable {α β : Type}

/-- **A literal list**: one operation per cell. -/
def litC (l : List α) : Cnt (List α) := mapC pure l

@[simp] lemma litC_val (l : List α) : (litC l).val = l := by simp [litC]

@[simp] lemma litC_cost (l : List α) : (litC l).cost = l.length := by simp [litC, mapC_cost]

/-- The reversal of `l` in front of the accumulator `acc`: one operation per cell. -/
def revOntoC : List α → List α → Cnt (List α)
  | [], acc => pure acc
  | a :: l, acc => do
    tick 1
    revOntoC l (a :: acc)

/-- **A counted reversal**: one operation per cell. -/
def reverseC (l : List α) : Cnt (List α) := revOntoC l []

lemma revOntoC_val : ∀ (l acc : List α), (revOntoC l acc).val = l.reverse ++ acc
  | [], _ => rfl
  | a :: l, acc => by simp [revOntoC, revOntoC_val l]

lemma revOntoC_cost : ∀ (l acc : List α), (revOntoC l acc).cost = l.length
  | [], _ => rfl
  | a :: l, acc => by
    simp only [revOntoC, cost_bind, cost_tick, revOntoC_cost l, List.length_cons]
    ring

@[simp] lemma reverseC_val (l : List α) : (reverseC l).val = l.reverse := by
  simp [reverseC, revOntoC_val]

@[simp] lemma reverseC_cost (l : List α) : (reverseC l).cost = l.length := revOntoC_cost l []

/-- **A counted loop over `0, …, m − 1`**, collecting the results. -/
def forC (m : ℕ) (g : ℕ → Cnt β) : Cnt (List β) := do
  let is ← Gen.rangeC m
  mapC g is

/-- **A counted loop over `0, …, m − 1`**, concatenating the resulting lists. -/
def forFlatC (m : ℕ) (g : ℕ → Cnt (List β)) : Cnt (List β) := do
  let is ← Gen.rangeC m
  flatMapC g is

lemma forC_val (m : ℕ) (g : ℕ → Cnt β) :
    (forC m g).val = (List.finRange m).map fun (i : Fin m) => (g i).val := by
  simp only [forC, val_bind, mapC_val, rangeC_val']
  rw [← RkOrd.map_val_finRange, List.map_map]
  rfl

lemma forFlatC_val (m : ℕ) (g : ℕ → Cnt (List β)) :
    (forFlatC m g).val = (List.finRange m).flatMap fun (i : Fin m) => (g i).val := by
  simp only [forFlatC, val_bind, flatMapC_val, rangeC_val']
  rw [← RkOrd.map_val_finRange, List.flatMap_map]

lemma length_forC_val (m : ℕ) (g : ℕ → Cnt β) : (forC m g).val.length = m := by
  rw [forC_val, List.length_map, List.length_finRange]

/-- The cost of a counted loop: the loop counter and the bodies. -/
lemma forC_cost_le {Z B : ℕ} (m : ℕ) (g : ℕ → Cnt β) (hm : m < 2 ^ Z)
    (hg : ∀ i, i < m → (g i).cost ≤ B) : (forC m g).cost ≤ m * (cB Z + B + 1) := by
  simp only [forC, cost_bind]
  have h1 := rangeC_cost_le' hm
  have h2 := mapC_cost_le g (Gen.rangeC m).val (B := B) fun i hi => by
    rw [rangeC_val', List.mem_range] at hi
    exact hg i hi
  have hlen : (Gen.rangeC m).val.length = m := by rw [rangeC_val', List.length_range]
  rw [hlen] at h2
  calc (Gen.rangeC m).cost + (mapC g (Gen.rangeC m).val).cost ≤ m * cB Z + m * (B + 1) :=
        Nat.add_le_add h1 h2
    _ = m * (cB Z + B + 1) := by ring

/-- The cost of a counted concatenating loop: the loop counter, the bodies and the
concatenations. -/
lemma forFlatC_cost_le {Z B : ℕ} (m : ℕ) (g : ℕ → Cnt (List β)) (hm : m < 2 ^ Z)
    (hg : ∀ i, i < m → (g i).cost + ((g i).val.length + 1) ≤ B) :
    (forFlatC m g).cost ≤ m * (cB Z + B) := by
  simp only [forFlatC, cost_bind]
  have h1 := rangeC_cost_le' hm
  have h2 := flatMapC_cost_le g (Gen.rangeC m).val (B := B) fun i hi => by
    rw [rangeC_val', List.mem_range] at hi
    exact hg i hi
  have hlen : (Gen.rangeC m).val.length = m := by rw [rangeC_val', List.length_range]
  rw [hlen] at h2
  calc (Gen.rangeC m).cost + (flatMapC g (Gen.rangeC m).val).cost ≤ m * cB Z + m * B :=
        Nat.add_le_add h1 h2
    _ = m * (cB Z + B) := by ring

/-- **The number of a wire given by a counted rank** `rR`, in a counted numbering `wR` of the
wires on their ranks. -/
def numC (wR : ℕ → Cnt ℕ) (rR : Cnt ℕ) : Cnt ℕ := rR >>= wR

lemma numC_val {γ : Type*} [Rk γ] {f : γ → ℕ} {wR : ℕ → Cnt ℕ}
    (hw : ∀ v : γ, (wR (Rk.rk v)).val = f v) {rR : Cnt ℕ} {v : γ}
    (h : rR.val = (Rk.rk v : ℕ)) : (numC wR rR).val = f v := by
  rw [numC, val_bind, h, hw]

lemma numC_cost (wR : ℕ → Cnt ℕ) (rR : Cnt ℕ) :
    (numC wR rR).cost = rR.cost + (wR rR.val).cost := rfl

/-- A filter of `0, …, m − 1` by a test that agrees with `q` on `Fin m` is the filter of
`Fin m` by `q`. -/
lemma filter_range_eq {m : ℕ} (p : ℕ → Bool) (q : Fin m → Bool) (h : ∀ i : Fin m, p i = q i) :
    (List.range m).filter p = ((List.finRange m).filter q).map Fin.val := by
  rw [← RkOrd.map_val_finRange, List.filter_map]
  congr 1
  exact List.filter_congr fun i _ => h i

end Helpers

/-! ### Hadamard and register layers -/

section Layers

variable {ι : Type*}

/-- **The counted Hadamard layer** `Circ.hLayer` on a list of wire numbers. -/
def hLayerR (ws : List ℕ) : Cnt (List (Gate ℕ)) := mapC (fun w => pure (Gate.h w)) ws

/-- The Hadamard layer relabelled by `f`. -/
theorem hLayerR_val (f : ι → ℕ) (ws : List ι) :
    (hLayerR (ws.map f)).val = (Circ.hLayer ws).map (Gate.map f) := by
  simp [hLayerR, Circ.hLayer, Gate.map]

@[simp] lemma hLayerR_cost (ws : List ℕ) : (hLayerR ws).cost = ws.length := by
  simp [hLayerR, mapC_cost]

lemma length_hLayerR (ws : List ℕ) : (hLayerR ws).val.length = ws.length := by
  simp [hLayerR]

/-- **The counted Hadamards on a register** (`Circ.hReg`): register wires `rR` on `0, …, m − 1`. -/
def hRegR (m : ℕ) (rR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) :=
  forC m fun i => do
    let w ← rR i
    pure (Gate.h w)

/-- The Hadamards on a register relabelled by `f`. -/
theorem hRegR_val (f : ι → ℕ) {m : ℕ} (r : Fin m → ι) (rR : ℕ → Cnt ℕ)
    (hr : ∀ i : Fin m, (rR i).val = f (r i)) :
    (hRegR m rR).val = (Circ.hReg r).map (Gate.map f) := by
  rw [hRegR, forC_val, Circ.hReg, Circ.hLayer, List.ofFn_eq_map, List.map_map, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [hr i, Gate.map]

/-- The cost of the Hadamards on a register, for register families of cost at most `cr`. -/
theorem hRegR_cost_le {Z : ℕ} (m : ℕ) (rR : ℕ → Cnt ℕ) (cr : ℕ) (hm : m < 2 ^ Z)
    (hr : ∀ i, i < m → (rR i).cost ≤ cr) : (hRegR m rR).cost ≤ m * (cB Z + cr + 1) :=
  forC_cost_le m _ hm fun i hi => by simpa using hr i hi

/-- **The counted CNOT layer of two registers** (`Circ.cxReg`): controls `cR`, targets `tR`. -/
def cxRegR (m : ℕ) (cR tR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) :=
  forC m fun i => do
    let a ← cR i
    let b ← tR i
    pure (Gate.cnot a b)

/-- The CNOT layer of two registers relabelled by `f`. -/
theorem cxRegR_val (f : ι → ℕ) {m : ℕ} (c t : Fin m → ι) (cR tR : ℕ → Cnt ℕ)
    (hc : ∀ i : Fin m, (cR i).val = f (c i)) (ht : ∀ i : Fin m, (tR i).val = f (t i)) :
    (cxRegR m cR tR).val = (Circ.cxReg c t).map (Gate.map f) := by
  rw [cxRegR, forC_val, Circ.cxReg, List.map_map, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [hc i, ht i, Circ.cnotOf, Gate.map]

/-- The cost of the CNOT layer of two registers. -/
theorem cxRegR_cost_le {Z : ℕ} (m : ℕ) (cR tR : ℕ → Cnt ℕ) (cc ct : ℕ) (hm : m < 2 ^ Z)
    (hc : ∀ i, i < m → (cR i).cost ≤ cc) (ht : ∀ i, i < m → (tR i).cost ≤ ct) :
    (cxRegR m cR tR).cost ≤ m * (cB Z + (cc + ct) + 1) :=
  forC_cost_le m _ hm fun i hi => by
    simp only [cost_bind, cost_pure, add_zero]
    exact Nat.add_le_add (hc i hi) (ht i hi)

/-- **The counted `X^u` on a register** (`Circ.xReg`): the data `u` is a counted bit family
`uR` on `0, …, m − 1`. -/
def xRegR (m : ℕ) (rR : ℕ → Cnt ℕ) (uR : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let is ← Gen.rangeC m
  let js ← filterC uR is
  mapC (fun i => do let w ← rR i; pure (Gate.x w)) js

/-- **The counted `Z^v` on a register** (`Circ.zReg`). -/
def zRegR (m : ℕ) (rR : ℕ → Cnt ℕ) (vR : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let is ← Gen.rangeC m
  let js ← filterC vR is
  mapC (fun i => do let w ← rR i; pure (Gate.z w)) js

/-- `X^u` on a register relabelled by `f`. -/
theorem xRegR_val (f : ι → ℕ) {m : ℕ} (r : Fin m → ι) (u : Bits (Fin m)) (rR : ℕ → Cnt ℕ)
    (uR : ℕ → Cnt Bool) (hr : ∀ i : Fin m, (rR i).val = f (r i))
    (hu : ∀ i : Fin m, (uR i).val = u i) :
    (xRegR m rR uR).val = (Circ.xReg r u).map (Gate.map f) := by
  simp only [xRegR, val_bind, filterC_val, mapC_val, rangeC_val', val_pure]
  rw [filter_range_eq _ (fun i => u i) hu, Circ.xReg, List.map_map, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [hr i, Gate.map]

/-- `Z^v` on a register relabelled by `f`. -/
theorem zRegR_val (f : ι → ℕ) {m : ℕ} (r : Fin m → ι) (v : Bits (Fin m)) (rR : ℕ → Cnt ℕ)
    (vR : ℕ → Cnt Bool) (hr : ∀ i : Fin m, (rR i).val = f (r i))
    (hv : ∀ i : Fin m, (vR i).val = v i) :
    (zRegR m rR vR).val = (Circ.zReg r v).map (Gate.map f) := by
  simp only [zRegR, val_bind, filterC_val, mapC_val, rangeC_val', val_pure]
  rw [filter_range_eq _ (fun i => v i) hv, Circ.zReg, List.map_map, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [hr i, Gate.map]

/-- The cost of a filtered register layer. -/
lemma regLayer_cost_le {Z : ℕ} (m : ℕ) (rR : ℕ → Cnt ℕ) (uR : ℕ → Cnt Bool)
    (mk : ℕ → Gate ℕ) (cr cu : ℕ) (hm : m < 2 ^ Z)
    (hr : ∀ i, i < m → (rR i).cost ≤ cr) (hu : ∀ i, i < m → (uR i).cost ≤ cu) :
    (do
      let is ← Gen.rangeC m
      let js ← filterC uR is
      mapC (fun i => do let w ← rR i; pure (mk w)) js : Cnt (List (Gate ℕ))).cost ≤
      m * (cB Z + cu + cr + 2) := by
  simp only [cost_bind]
  have h1 := rangeC_cost_le' hm
  have h2 := filterC_cost_le uR (Gen.rangeC m).val (B := cu) fun i hi => by
    rw [rangeC_val', List.mem_range] at hi
    exact hu i hi
  have hmem : ∀ i ∈ (filterC uR (Gen.rangeC m).val).val, i < m := by
    intro i hi
    rw [filterC_val, rangeC_val'] at hi
    exact List.mem_range.1 (List.mem_of_mem_filter hi)
  have h3 := mapC_cost_le (fun i => do let w ← rR i; pure (mk w))
    (filterC uR (Gen.rangeC m).val).val (B := cr) fun i hi => by
      simpa using hr i (hmem i hi)
  have hlen : (filterC uR (Gen.rangeC m).val).val.length ≤ m := by
    rw [filterC_val, rangeC_val']
    exact (List.length_filter_le _ _).trans (List.length_range).le
  have hlen' : (Gen.rangeC m).val.length = m := by rw [rangeC_val', List.length_range]
  rw [hlen'] at h2
  have h4 : (filterC uR (Gen.rangeC m).val).val.length * (cr + 1) ≤ m * (cr + 1) :=
    Nat.mul_le_mul_right _ hlen
  calc (Gen.rangeC m).cost + ((filterC uR (Gen.rangeC m).val).cost +
        (mapC (fun i => do let w ← rR i; pure (mk w)) (filterC uR (Gen.rangeC m).val).val).cost)
      ≤ m * cB Z + (m * (cu + 1) + m * (cr + 1)) := by omega
    _ = m * (cB Z + cu + cr + 2) := by ring

/-- The cost of `X^u` on a register. -/
theorem xRegR_cost_le {Z : ℕ} (m : ℕ) (rR : ℕ → Cnt ℕ) (uR : ℕ → Cnt Bool) (cr cu : ℕ)
    (hm : m < 2 ^ Z) (hr : ∀ i, i < m → (rR i).cost ≤ cr) (hu : ∀ i, i < m → (uR i).cost ≤ cu) :
    (xRegR m rR uR).cost ≤ m * (cB Z + cu + cr + 2) :=
  regLayer_cost_le m rR uR Gate.x cr cu hm hr hu

/-- The cost of `Z^v` on a register. -/
theorem zRegR_cost_le {Z : ℕ} (m : ℕ) (rR : ℕ → Cnt ℕ) (vR : ℕ → Cnt Bool) (cr cv : ℕ)
    (hm : m < 2 ^ Z) (hr : ∀ i, i < m → (rR i).cost ≤ cr) (hv : ∀ i, i < m → (vR i).cost ≤ cv) :
    (zRegR m rR vR).cost ≤ m * (cB Z + cv + cr + 2) :=
  regLayer_cost_le m rR vR Gate.z cr cv hm hr hv

end Layers

/-! ### CNOT and Toffoli layers, the AND-ladder and the sign -/

section Small

variable {ι : Type*}

/-- **The counted CNOT of a pair** (`Circ.cnotOf`): a constructor, not charged. -/
def cnotOfR (p : ℕ × ℕ) : Cnt (Gate ℕ) := pure (Gate.cnot p.1 p.2)

theorem cnotOfR_val (f : ι → ℕ) (p : ι × ι) :
    (cnotOfR (f p.1, f p.2)).val = (Circ.cnotOf p).map f := rfl

@[simp] lemma cnotOfR_cost (p : ℕ × ℕ) : (cnotOfR p).cost = 0 := rfl

/-- **The counted CNOT layer** `ps.map Circ.cnotOf` of a list of pairs of wire numbers. -/
def cnotLayerR (ps : List (ℕ × ℕ)) : Cnt (List (Gate ℕ)) := mapC cnotOfR ps

theorem cnotLayerR_val (f : ι → ℕ) (ps : List (ι × ι)) :
    (cnotLayerR (ps.map fun p => (f p.1, f p.2))).val =
      (ps.map Circ.cnotOf).map (Gate.map f) := by
  simp only [cnotLayerR, mapC_val, List.map_map]
  rfl

@[simp] lemma cnotLayerR_cost (ps : List (ℕ × ℕ)) : (cnotLayerR ps).cost = ps.length := by
  simp [cnotLayerR, mapC_cost]

/-- **The counted Toffoli gate of a triple** (`Circ.tofOf`): a constructor, not charged. -/
def tofOfR (g : ℕ × ℕ × ℕ) : Cnt (Gate ℕ) := pure (Gate.toffoli g.1 g.2.1 g.2.2)

theorem tofOfR_val (f : ι → ℕ) (g : ι × ι × ι) :
    (tofOfR (f g.1, f g.2.1, f g.2.2)).val = (Circ.tofOf g).map f := rfl

@[simp] lemma tofOfR_cost (g : ℕ × ℕ × ℕ) : (tofOfR g).cost = 0 := rfl

/-- **The counted Toffoli layer** `gs.map Circ.tofOf` of a list of triples of wire numbers. -/
def tofLayerR (gs : List (ℕ × ℕ × ℕ)) : Cnt (List (Gate ℕ)) := mapC tofOfR gs

theorem tofLayerR_val (f : ι → ℕ) (gs : List (ι × ι × ι)) :
    (tofLayerR (gs.map fun g => (f g.1, f g.2.1, f g.2.2))).val =
      (gs.map Circ.tofOf).map (Gate.map f) := by
  simp only [tofLayerR, mapC_val, List.map_map]
  rfl

@[simp] lemma tofLayerR_cost (gs : List (ℕ × ℕ × ℕ)) : (tofLayerR gs).cost = gs.length := by
  simp [tofLayerR, mapC_cost]

/-- **The counted Toffoli AND-ladder** (`Circ.andChain`), one operation per step. -/
def andChainR : ℕ → List ℕ → List ℕ → Cnt (List (Gate ℕ))
  | prev, w :: ws, a :: as => do
    let rest ← andChainR a ws as
    tick 1
    pure (Gate.toffoli prev w a :: rest)
  | _, _, _ => pure []

/-- The AND-ladder relabelled by `f`. -/
theorem andChainR_val (f : ι → ℕ) :
    ∀ (prev : ι) (ws as : List ι),
      (andChainR (f prev) (ws.map f) (as.map f)).val =
        (Circ.andChain prev ws as).map (Gate.map f)
  | prev, w :: ws, a :: as => by
    simp only [List.map_cons, andChainR, val_bind, val_pure, Circ.andChain,
      andChainR_val f a ws as]
    rfl
  | _, [], _ => by simp [andChainR, Circ.andChain]
  | _, _ :: _, [] => by simp [andChainR, Circ.andChain]

/-- The AND-ladder costs one operation per step. -/
theorem andChainR_cost_le : ∀ (prev : ℕ) (ws as : List ℕ),
    (andChainR prev ws as).cost ≤ ws.length
  | prev, w :: ws, a :: as => by
    simp only [andChainR, cost_bind, cost_tick, cost_pure, List.length_cons]
    have := andChainR_cost_le a ws as
    omega
  | _, [], _ => by simp [andChainR]
  | _, _ :: _, [] => by simp [andChainR]

lemma length_andChainR_le : ∀ (prev : ℕ) (ws as : List ℕ),
    (andChainR prev ws as).val.length ≤ ws.length
  | prev, w :: ws, a :: as => by
    simp only [andChainR, val_bind, val_pure, List.length_cons]
    have := length_andChainR_le a ws as
    omega
  | _, [], _ => by simp [andChainR]
  | _, _ :: _, [] => by simp [andChainR]

/-- **The counted global sign** (`negGadget`): `X, Z, X, Z` on the wire `w`. -/
def negGadgetR (w : ℕ) : Cnt (List (Gate ℕ)) := litC [Gate.x w, Gate.z w, Gate.x w, Gate.z w]

theorem negGadgetR_val (f : ι → ℕ) (w : ι) :
    (negGadgetR (f w)).val = (negGadget w).map (Gate.map f) := by
  simp [negGadgetR, negGadget, Gate.map]

@[simp] lemma negGadgetR_cost (w : ℕ) : (negGadgetR w).cost = 4 := by simp [negGadgetR]

end Small

end Gen

end Graded
