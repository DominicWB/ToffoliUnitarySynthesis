import GradedSynthesis.Gen.Core
import GradedSynthesis.Micro.SLP

/-!
# Counted generation of compiled Boolean programs (Section 5.4 leaves)

A Boolean straight-line program (`BProg I ng O`, `Programs/BoolProg.lean`) is finite data: its
gates are two-input gates in algebraic normal form on signals `I ⊕ Fin ng`, and its outputs are
signals. Its clean reversible compilation `BProg.compile` (forward pass, copy of the outputs,
reversed forward pass) is generated here on wire numbers (Theorem 2.2):

* the program is given by the **list of its gates with signals replaced by their ranks**
  (`rkGate`, a list of `BGate ℕ`, `rkGates`) and a counted function giving the rank of the signal
  of each output (`outR`);
* the wires `BW I ng O = I ⊕ Fin ng ⊕ O` are given by a counted family `wR` on their ranks; the
  rank of the wire `sigW u` of a signal is the rank of the signal (`rk_sigW`), and the ancilla of
  gate `j` has rank `|I| + j`.

`gateBlockR`, `fwdR`, `copyOutR`, `compileR` generate `BProg.gateGates`, `BProg.fwd`,
`BProg.copyOut` (outputs in the order of `Enum.elems`, ranks `0, 1, …` by `RkOrd`) and
`BProg.compile`, relabelled by any numbering computed by `wR` (`*_val`), with explicit cost bounds
(`*_cost_le`). For a straight-line program with absolute signal indices (`Micro.SLP.toBProg`), the
rank list is computed from the gate list itself (`toBProgGatesR`, `trRkR` for `Micro.SLP.trI`), and
the rank of an output signal is its index.

The indexed traversals `Leaf.mapIdxC`, `Leaf.flatMapIdxC` (one increment of the index per cell)
and the counted reversal `Leaf.reverseC` are used throughout the generators of the leaves.
-/

namespace Graded

namespace Gen

open Exec

namespace Leaf

variable {α β : Type}

/-! ### Indexed traversals -/

/-- **A counted indexed map**: `F k a₀, F (k + 1) a₁, …`, one increment of the index and one more
operation per cell. -/
def mapIdxC (F : ℕ → α → Cnt β) : ℕ → List α → Cnt (List β)
  | _, [] => pure []
  | k, a :: l => do
    let b ← F k a
    let k' ← addN k 1
    let bs ← mapIdxC F k' l
    tick 1
    pure (b :: bs)

/-- **A counted indexed flat map**: the lists `F k a₀, F (k + 1) a₁, …`, concatenated. -/
def flatMapIdxC (F : ℕ → α → Cnt (List β)) : ℕ → List α → Cnt (List β)
  | _, [] => pure []
  | k, a :: l => do
    let b ← F k a
    let k' ← addN k 1
    let bs ← flatMapIdxC F k' l
    appendC b bs

/-- **A counted reversal**: one operation per cell, and one more. -/
def reverseC (l : List α) : Cnt (List α) := ⟨l.reverse, l.length + 1⟩

@[simp] lemma reverseC_val (l : List α) : (reverseC l).val = l.reverse := rfl
@[simp] lemma reverseC_cost (l : List α) : (reverseC l).cost = l.length + 1 := rfl

lemma mapIdxC_val (F : ℕ → α → Cnt β) : ∀ (k : ℕ) (l : List α),
    (mapIdxC F k l).val = List.ofFn fun i : Fin l.length => (F (k + i) l[i]).val
  | _, [] => rfl
  | k, a :: l => by
    simp only [mapIdxC, val_bind, addN_val, val_pure, mapIdxC_val F (k + 1) l, tick,
      List.length_cons, List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    refine List.ofFn_inj.2 (funext fun i => ?_)
    rw [Nat.add_assoc, Nat.add_comm 1]
    rfl

lemma flatMapIdxC_val (F : ℕ → α → Cnt (List β)) : ∀ (k : ℕ) (l : List α),
    (flatMapIdxC F k l).val = (List.ofFn fun i : Fin l.length => (F (k + i) l[i]).val).flatten
  | _, [] => rfl
  | k, a :: l => by
    simp only [flatMapIdxC, val_bind, addN_val, appendC_val, flatMapIdxC_val F (k + 1) l,
      List.length_cons, List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ,
      List.flatten_cons]
    congr 2
    refine List.ofFn_inj.2 (funext fun i => ?_)
    rw [Nat.add_assoc, Nat.add_comm 1]
    rfl

lemma length_mapIdxC (F : ℕ → α → Cnt β) (k : ℕ) (l : List α) :
    (mapIdxC F k l).val.length = l.length := by
  rw [mapIdxC_val, List.length_ofFn]

/-- The cost of a counted indexed map, from a uniform bound on the cells. -/
lemma mapIdxC_cost_le (F : ℕ → α → Cnt β) {B : ℕ} : ∀ (k : ℕ) (l : List α),
    (∀ i (hi : i < l.length), (F (k + i) l[i]).cost + cN (k + i) 1 + 1 ≤ B) →
    (mapIdxC F k l).cost ≤ l.length * B
  | _, [], _ => by simp [mapIdxC]
  | k, a :: l, h => by
    simp only [mapIdxC, cost_bind, addN_cost, addN_val, cost_tick, cost_pure, List.length_cons]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have ih := mapIdxC_cost_le F (k + 1) l (fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    rw [Nat.succ_mul]
    omega

/-- The cost of a counted indexed flat map, from a uniform bound on the cells including their
concatenation charges. -/
lemma flatMapIdxC_cost_le (F : ℕ → α → Cnt (List β)) {B : ℕ} : ∀ (k : ℕ) (l : List α),
    (∀ i (hi : i < l.length),
      (F (k + i) l[i]).cost + cN (k + i) 1 + ((F (k + i) l[i]).val.length + 1) ≤ B) →
    (flatMapIdxC F k l).cost ≤ l.length * B
  | _, [], _ => by simp [flatMapIdxC]
  | k, a :: l, h => by
    simp only [flatMapIdxC, cost_bind, addN_cost, addN_val, appendC_cost, List.length_cons]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have ih := flatMapIdxC_cost_le F (k + 1) l (fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    rw [Nat.succ_mul]
    omega

/-- A flattened `ofFn` over two equal lengths. -/
lemma ofFn_cast_flatten {γ : Type*} {m n : ℕ} (h : m = n) (A : Fin m → List γ)
    (B : Fin n → List γ) (hAB : ∀ i : Fin m, A i = B (Fin.cast h i)) :
    (List.ofFn A).flatten = (List.ofFn B).flatten := by
  subst h
  congr 1
  exact List.ofFn_inj.2 (funext hAB)

end Leaf

/-! ### Boolean programs -/

namespace BProg

open Leaf

/-- **A gate with its signals replaced by their ranks.** -/
def rkGate {S : Type*} [Rk S] (g : BGate S) : BGate ℕ :=
  ⟨Rk.rk g.a, Rk.rk g.b, g.c₀, g.c₁, g.c₂, g.c₃⟩

/-- **The list of the gates of a program, with ranked signals**, in the order of the gates. -/
def rkGates {I O : Type*} [Rk I] {ng : ℕ} (P : BProg I ng O) : List (BGate ℕ) :=
  List.ofFn fun j => rkGate (P.gate j)

lemma length_rkGates {I O : Type*} [Rk I] {ng : ℕ} (P : BProg I ng O) :
    (rkGates P).length = ng := List.length_ofFn

variable {I O : Type*} [Rk I] [Rk O] {ng : ℕ}

/-- **The wire of a signal has the rank of the signal.** -/
lemma rk_sigW (u : I ⊕ Fin ng) :
    ((Rk.rk (BProg.sigW u : BW I ng O) : Fin (Rk.card (BW I ng O))) : ℕ) =
      (Rk.rk u : Fin (Rk.card (I ⊕ Fin ng))) := by
  cases u <;> rfl

lemma rk_anc (j : Fin ng) :
    ((Rk.rk (.inr (.inl j) : BW I ng O) : Fin (Rk.card (BW I ng O))) : ℕ) = Rk.card I + j :=
  rfl

lemma rk_out (o : O) :
    ((Rk.rk (.inr (.inr o) : BW I ng O) : Fin (Rk.card (BW I ng O))) : ℕ) =
      Rk.card I + (ng + Rk.rk o) := rfl

lemma rk_signal_lt (u : I ⊕ Fin ng) :
    ((Rk.rk u : Fin (Rk.card (I ⊕ Fin ng))) : ℕ) < Rk.card I + ng :=
  (Rk.rk u).isLt

/-- **The compiled gates of one gate** with signal ranks `g` and ancilla rank `t`, on the wire
numbers given by `wR`. -/
def gateBlockR (wR : ℕ → Cnt ℕ) (t : ℕ) (g : BGate ℕ) : Cnt (List (Gate ℕ)) := do
  let a ← wR g.a
  let b ← wR g.b
  let w ← wR t
  tick 1
  pure ((if g.c₃ then [Gate.toffoli a b w] else []) ++ (if g.c₁ then [Gate.cnot a w] else []) ++
    (if g.c₂ then [Gate.cnot b w] else []) ++ (if g.c₀ then [Gate.x w] else []))

lemma length_gateBlockR (wR : ℕ → Cnt ℕ) (t : ℕ) (g : BGate ℕ) :
    (gateBlockR wR t g).val.length ≤ 4 := by
  simp only [gateBlockR, val_bind, val_pure, tick, List.length_append]
  split_ifs <;> simp

lemma gateBlockR_cost (wR : ℕ → Cnt ℕ) (t : ℕ) (g : BGate ℕ) :
    (gateBlockR wR t g).cost = (wR g.a).cost + (wR g.b).cost + (wR t).cost + 1 := by
  simp only [gateBlockR, cost_bind, cost_tick, cost_pure]
  omega

/-- **One compiled gate, relabelled.** -/
theorem gateBlockR_val (P : BProg I ng O) (f : BW I ng O → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : BW I ng O, (wR (Rk.rk v : Fin (Rk.card (BW I ng O)))).val = f v) (j : Fin ng) :
    (gateBlockR wR (Rk.card I + j) (rkGate (P.gate j))).val =
      (P.gateGates j).map (Gate.map f) := by
  have ha : (wR (rkGate (P.gate j)).a).val = f (BProg.sigW (P.gate j).a) := by
    rw [← hw, rk_sigW]; rfl
  have hb : (wR (rkGate (P.gate j)).b).val = f (BProg.sigW (P.gate j).b) := by
    rw [← hw, rk_sigW]; rfl
  have ht : (wR (Rk.card I + j)).val = f (.inr (.inl j)) := by
    rw [← hw, rk_anc]
  simp only [gateBlockR, val_bind, val_pure, tick, BProg.gateGates, List.map_append, ha, hb, ht]
  simp only [rkGate]
  split_ifs <;> rfl

/-- **The forward pass**: the compiled gates of the listed gates, ancilla ranks from `nI`. -/
def fwdR (nI : ℕ) (wR : ℕ → Cnt ℕ) (gl : List (BGate ℕ)) : Cnt (List (Gate ℕ)) :=
  flatMapIdxC (gateBlockR wR) nI gl

/-- **The forward pass, relabelled.** -/
theorem fwdR_val (P : BProg I ng O) (f : BW I ng O → ℕ) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : BW I ng O, (wR (Rk.rk v : Fin (Rk.card (BW I ng O)))).val = f v)
    {nI : ℕ} (hnI : nI = Rk.card I) :
    (fwdR nI wR (rkGates P)).val = P.fwd.map (Gate.map f) := by
  subst hnI
  rw [fwdR, flatMapIdxC_val, BProg.fwd, List.map_flatMap, List.flatMap_def,
    ← List.ofFn_eq_map]
  refine ofFn_cast_flatten (length_rkGates P) _ _ fun i => ?_
  have hi : (rkGates P)[i] = rkGate (P.gate (Fin.cast (length_rkGates P) i)) := by
    show (rkGates P)[(i : ℕ)] = _
    simp only [rkGates, List.getElem_ofFn]
    rfl
  rw [hi]
  exact gateBlockR_val P f wR hw _

lemma length_fwdR_le (nI : ℕ) (wR : ℕ → Cnt ℕ) (gl : List (BGate ℕ)) :
    (fwdR nI wR gl).val.length ≤ 4 * gl.length := by
  rw [fwdR, flatMapIdxC_val, List.length_flatten, List.map_ofFn]
  calc (List.ofFn (List.length ∘ fun i : Fin gl.length => (gateBlockR wR (nI + i) gl[i]).val)).sum
      ≤ (List.ofFn fun _ : Fin gl.length => 4).sum := by
        rw [List.sum_ofFn, List.sum_ofFn]
        exact Finset.sum_le_sum fun i _ => length_gateBlockR _ _ _
    _ = 4 * gl.length := by simp [Nat.mul_comm]

/-- **The cost of the forward pass**: with `wR` costing at most `cw` on the ranks below
`nI + |gl|` and `nI + |gl| < 2^Z`, at most `|gl| (3 cw + cB Z + 6)`. -/
theorem fwdR_cost_le {Z : ℕ} (nI : ℕ) (wR : ℕ → Cnt ℕ) (gl : List (BGate ℕ)) (cw : ℕ)
    (hZ : nI + gl.length < 2 ^ Z) (hsig : ∀ g ∈ gl, g.a < nI + gl.length ∧ g.b < nI + gl.length)
    (hw : ∀ r, r < nI + gl.length → (wR r).cost ≤ cw) :
    (fwdR nI wR gl).cost ≤ gl.length * (3 * cw + cB Z + 6) := by
  refine flatMapIdxC_cost_le _ nI gl fun i hi => ?_
  have hmem : gl[i] ∈ gl := List.getElem_mem hi
  obtain ⟨ha, hb⟩ := hsig _ hmem
  rw [gateBlockR_cost]
  have h1 := hw _ ha
  have h2 := hw _ hb
  have h3 := hw (nI + i) (by omega)
  have h4 : cN (nI + i) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h5 := length_gateBlockR wR (nI + i) gl[i]
  omega

/-- **The copy of the outputs**: for the output ranks `0, …, nO - 1`, a CNOT from the wire of the
output's signal (`outR` gives its rank) into the output wire (rank `nIg + r`). -/
def copyOutR (nIg nO : ℕ) (wR outR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let rs ← rangeC nO
  mapC (fun r => do
    let s ← outR r
    let a ← wR s
    let u ← addN nIg r
    let b ← wR u
    pure (Gate.cnot a b)) rs

/-- **The copy of the outputs, relabelled.** -/
theorem copyOutR_val [Enum O] [RkOrd O] (P : BProg I ng O) (f : BW I ng O → ℕ)
    (wR outR : ℕ → Cnt ℕ)
    (hw : ∀ v : BW I ng O, (wR (Rk.rk v : Fin (Rk.card (BW I ng O)))).val = f v)
    (hout : ∀ o : O, (outR (Rk.rk o : Fin (Rk.card O))).val =
      (Rk.rk (P.out o) : Fin (Rk.card (I ⊕ Fin ng))))
    {nIg nO : ℕ} (hnIg : nIg = Rk.card I + ng) (hnO : nO = Rk.card O) :
    (copyOutR nIg nO wR outR).val = P.copyOut.map (Gate.map f) := by
  subst hnIg hnO
  simp only [copyOutR, val_bind, mapC_val, rangeC_val', addN_val, val_pure]
  rw [← RkOrd.ranks (α := O), List.map_map, BProg.copyOut, List.map_map, Enum.elems_eq]
  refine List.map_congr_left fun o _ => ?_
  simp only [Function.comp_apply, Gate.map, hout]
  rw [← rk_sigW (O := O), hw, show Rk.card I + ng + (Rk.rk o : ℕ) = Rk.card I + (ng + Rk.rk o)
    by ring, ← rk_out (I := I) (ng := ng) o, hw]

lemma length_copyOutR (nIg nO : ℕ) (wR outR : ℕ → Cnt ℕ) :
    (copyOutR nIg nO wR outR).val.length = nO := by
  simp [copyOutR, rangeC_val']

/-- **The cost of the copy**: with `outR` costing at most `co` on `r < nO`, `wR` at most `cw` on
the ranks below `nIg + nO` and on the output signal ranks, and `nIg + nO < 2^Z`. -/
theorem copyOutR_cost_le {Z : ℕ} (nIg nO : ℕ) (wR outR : ℕ → Cnt ℕ) (cw co : ℕ)
    (hZ : nIg + nO < 2 ^ Z) (hout : ∀ r, r < nO → (outR r).cost ≤ co ∧ (outR r).val < nIg)
    (hw : ∀ r, r < nIg + nO → (wR r).cost ≤ cw) :
    (copyOutR nIg nO wR outR).cost ≤ nO * (2 * cB Z + co + 2 * cw + 1) := by
  simp only [copyOutR, cost_bind, rangeC_val']
  have h1 := rangeC_cost_le' (n := nO) (Z := Z) (by omega)
  have h2 := mapC_cost_le (fun r => do
    let s ← outR r
    let a ← wR s
    let u ← addN nIg r
    let b ← wR u
    pure (Gate.cnot a b) : ℕ → Cnt (Gate ℕ)) (List.range nO) (B := co + 2 * cw + cB Z)
    (fun r hr => by
      rw [List.mem_range] at hr
      simp only [cost_bind, addN_cost, addN_val, cost_pure]
      obtain ⟨ho1, ho2⟩ := hout r hr
      have := hw _ (show (outR r).val < nIg + nO by omega)
      have := hw (nIg + r) (by omega)
      have : cN nIg r ≤ cB Z := cN_le_cB (by omega) (by omega)
      omega)
  rw [List.length_range] at h2
  nlinarith

/-- **The clean reversible compilation**: forward pass, copy of the outputs, reversed forward
pass. `nI = |I|`, `nIg = |I| + ng`, `nO = |O|`. -/
def compileR (nI nIg nO : ℕ) (wR outR : ℕ → Cnt ℕ) (gl : List (BGate ℕ)) :
    Cnt (List (Gate ℕ)) := do
  let fw ← fwdR nI wR gl
  let co ← copyOutR nIg nO wR outR
  let rv ← reverseC fw
  let l₁ ← appendC fw co
  appendC l₁ rv

/-- **The compilation, relabelled by any numbering computed by `wR`.** -/
theorem compileR_val [Enum O] [RkOrd O] (P : BProg I ng O) (f : BW I ng O → ℕ)
    (wR outR : ℕ → Cnt ℕ)
    (hw : ∀ v : BW I ng O, (wR (Rk.rk v : Fin (Rk.card (BW I ng O)))).val = f v)
    (hout : ∀ o : O, (outR (Rk.rk o : Fin (Rk.card O))).val =
      (Rk.rk (P.out o) : Fin (Rk.card (I ⊕ Fin ng))))
    {nI nIg nO : ℕ} (hnI : nI = Rk.card I) (hnIg : nIg = Rk.card I + ng)
    (hnO : nO = Rk.card O) :
    (compileR nI nIg nO wR outR (rkGates P)).val = P.compile.map (Gate.map f) := by
  simp only [compileR, val_bind, appendC_val, reverseC_val, fwdR_val P f wR hw hnI,
    copyOutR_val P f wR outR hw hout hnIg hnO, BProg.compile, List.map_append, List.map_reverse]

lemma length_compileR_le (nI nIg nO : ℕ) (wR outR : ℕ → Cnt ℕ) (gl : List (BGate ℕ)) :
    (compileR nI nIg nO wR outR gl).val.length ≤ 8 * gl.length + nO := by
  simp only [compileR, val_bind, appendC_val, reverseC_val, List.length_append,
    List.length_reverse, length_copyOutR]
  have := length_fwdR_le nI wR gl
  omega

/-- **The cost of the compilation**: with `|gl| = ng`, the ranks of the signals below `nIg`,
`nIg = nI + ng`, `nIg + nO < 2^Z`, `wR` costing at most `cw` below `nIg + nO` and `outR` at most
`co` below `nO` (with values below `nIg`). -/
theorem compileR_cost_le {Z : ℕ} (nI nIg nO : ℕ) (wR outR : ℕ → Cnt ℕ) (gl : List (BGate ℕ))
    (cw co : ℕ) (hnIg : nIg = nI + gl.length) (hZ : nIg + nO < 2 ^ Z)
    (hsig : ∀ g ∈ gl, g.a < nIg ∧ g.b < nIg)
    (hout : ∀ r, r < nO → (outR r).cost ≤ co ∧ (outR r).val < nIg)
    (hw : ∀ r, r < nIg + nO → (wR r).cost ≤ cw) :
    (compileR nI nIg nO wR outR gl).cost ≤
      (gl.length + nO + 1) * (co + 3 * cw + 2 * cB Z + 20) := by
  simp only [compileR, cost_bind, appendC_cost, reverseC_cost, appendC_val, List.length_append,
    length_copyOutR]
  have h1 := fwdR_cost_le (Z := Z) nI wR gl cw (by omega) (fun g hg => by
    have := hsig g hg; omega) (fun r hr => hw r (by omega))
  have h2 := copyOutR_cost_le (Z := Z) nIg nO wR outR cw co hZ hout hw
  have h3 := length_fwdR_le nI wR gl
  generalize (fwdR nI wR gl).val.length = A at *
  generalize gl.length = n at *
  generalize cB Z = B at *
  nlinarith [Nat.zero_le (n * co), Nat.zero_le (nO * co), Nat.zero_le (n * cw),
    Nat.zero_le (nO * cw), Nat.zero_le (n * B), Nat.zero_le (nO * B)]

end BProg

/-! ### Straight-line programs with absolute signal indices -/

namespace Micro

namespace SLP

open Leaf

/-- **The rank of a read** (`Micro.SLP.trI`): a read of signal `i` by the gate at absolute
position `q = nin + j` is `i` if `i < q` and the gate's own signal `q` otherwise. -/
def trRkR (q i : ℕ) : Cnt ℕ := do
  let c ← ltC i q
  pure (if c then i else q)

lemma rk_trI (nin : ℕ) {ng : ℕ} (j : Fin ng) (i : ℕ) :
    ((Rk.rk (_root_.Graded.Micro.SLP.trI nin j i) : Fin (Rk.card (Fin nin ⊕ Fin ng))) : ℕ) =
      if i < nin + j then i else nin + j := by
  unfold _root_.Graded.Micro.SLP.trI
  by_cases h : i < nin
  · rw [dif_pos h, if_pos (by omega)]; rfl
  · rw [dif_neg h]
    by_cases h' : i - nin < j.val
    · rw [dif_pos h', if_pos (by omega)]
      show nin + (i - nin) = i
      omega
    · rw [dif_neg h', if_neg (by omega)]
      rfl

lemma trRkR_val (q i : ℕ) : (trRkR q i).val = if i < q then i else q := by
  simp [trRkR]

lemma trRkR_cost (q i : ℕ) : (trRkR q i).cost = cN i q := by
  simp [trRkR]

/-- One gate with ranked signals, at absolute position `q`. -/
def trGateR (q : ℕ) (g : BGate ℕ) : Cnt (BGate ℕ) := do
  let a ← trRkR q g.a
  let b ← trRkR q g.b
  pure ⟨a, b, g.c₀, g.c₁, g.c₂, g.c₃⟩

/-- **The ranked gates of `Micro.SLP.toBProg`**, from the gate list. -/
def toBProgGatesR (nin : ℕ) (gs : List (BGate ℕ)) : Cnt (List (BGate ℕ)) :=
  mapIdxC trGateR nin gs

theorem toBProgGatesR_val (nin : ℕ) (gs : List (BGate ℕ)) {O : Type*} (out : O → ℕ)
    (hout : ∀ o, out o < nin + gs.length) :
    (toBProgGatesR nin gs).val =
      BProg.rkGates (_root_.Graded.Micro.SLP.toBProg nin gs out hout) := by
  rw [toBProgGatesR, mapIdxC_val, BProg.rkGates]
  refine List.ofFn_inj.2 (funext fun j => ?_)
  simp only [trGateR, val_bind, trRkR_val, val_pure, BProg.rkGate,
    _root_.Graded.Micro.SLP.toBProg, rk_trI]

lemma length_toBProgGatesR (nin : ℕ) (gs : List (BGate ℕ)) :
    (toBProgGatesR nin gs).val.length = gs.length :=
  length_mapIdxC _ _ _

/-- The cost of the ranked gate list: with every read below `2^Z` and `nin + |gs| < 2^Z`, at most
`|gs| (3 cB Z + 1)`. -/
theorem toBProgGatesR_cost_le {Z : ℕ} (nin : ℕ) (gs : List (BGate ℕ))
    (hZ : nin + gs.length < 2 ^ Z) (hrd : ∀ g ∈ gs, g.a < 2 ^ Z ∧ g.b < 2 ^ Z) :
    (toBProgGatesR nin gs).cost ≤ gs.length * (3 * cB Z + 1) := by
  refine mapIdxC_cost_le _ nin gs fun i hi => ?_
  obtain ⟨ha, hb⟩ := hrd _ (List.getElem_mem hi)
  simp only [trGateR, cost_bind, trRkR_cost, cost_pure, trRkR_val]
  have h1 : cN gs[i].a (nin + i) ≤ cB Z := cN_le_cB ha (by omega)
  have h2 : cN gs[i].b (nin + i) ≤ cB Z := cN_le_cB hb (by omega)
  have h3 : cN (nin + i) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  omega

/-- The ranked signals of `toBProg` lie below `nin + |gs|`. -/
lemma toBProgGatesR_sig_lt (nin : ℕ) (gs : List (BGate ℕ)) :
    ∀ g ∈ (toBProgGatesR nin gs).val, g.a < nin + gs.length ∧ g.b < nin + gs.length := by
  intro g hg
  rw [toBProgGatesR, mapIdxC_val, List.mem_ofFn] at hg
  obtain ⟨i, rfl⟩ := hg
  simp only [trGateR, val_bind, trRkR_val, val_pure]
  have := i.isLt
  constructor <;> split_ifs <;> omega

/-- **The output ranks of `toBProg`** are the output signal indices. -/
lemma rk_toBProg_out (nin : ℕ) (gs : List (BGate ℕ)) {O : Type*} (out : O → ℕ)
    (hout : ∀ o, out o < nin + gs.length) (o : O) :
    ((Rk.rk ((_root_.Graded.Micro.SLP.toBProg nin gs out hout).out o) :
      Fin (Rk.card (Fin nin ⊕ Fin gs.length))) : ℕ) = out o := by
  simp only [_root_.Graded.Micro.SLP.toBProg]
  split_ifs with h
  · rfl
  · show nin + (out o - nin) = out o
    omega

end SLP

end Micro

end Gen

end Graded
