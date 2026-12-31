import GradedSynthesis.Lower.Model
import GradedSynthesis.Lower.CliffordT

/-!
# The general dynamic circuit model of Section 2.1

`PaperCircuit` (in `Lower/Model.lean`) keeps the `n` data qubits live for the whole program and
reads the output on them, in their original order. The circuit model of Section 2.1 is more
permissive: every qubit, the input qubits included, may be discarded during the computation, and
at the end of each branch the program names the live qubits holding the `n` output qubits, in
order. This file treats that wire discipline with five primitive one-qubit Cliffords. See `GenModel.PaperCircuitGen24` for the full library.

* `DynCircGen n`: programs on qubits named by natural numbers; the input is written in binary on
  the qubits `0, …, n - 1`. The instructions are `prep`, `gate`, `meas`, `reset` and `discard` on
  arbitrary qubit names, and `stop out`, where `out : Fin n → ℕ` lists the output qubits in
  order. `DynCircGen.WFG` is the live discipline (a preparation takes a qubit that is not live,
  every other instruction acts on live qubits, and `out` is injective with live values).
* `DynCircGen.krausG`: one Kraus operator per complete record and per computational-basis value
  of every discarded qubit, including the live qubits other than the output at the end
  (`outG`, which also reorders the output qubits).
* `PaperCircuitGen N`: the input dimension; counts on the most expensive record (`tofCount`,
  `tcount`, `gateCount` with free discards) and the peak number of live qubits (`peakWidth`).
* `PaperCircuitGen.compile`: an `AdaptiveCircuit` on `peakWidth` wires. Live qubits are placed
  on positions (data positions included); a preparation takes a free position, a discard or a
  reset becomes a measurement followed by a conditional `X`, and at the end of each branch the
  output qubits are moved to the data positions by `CNOT`-swaps.
* `GenModel.compile_approximates_iff`: the data channels agree, so `Approximates` transfers.
  The compiled circuit has the same Toffoli and non-Clifford counts, is elementary (resp.
  Toffoli-free) whenever the program is, has width equal to the peak width, and at most
  `4 gateCount + 5 n` operations (`GenModel.compile_spec`).
-/

open Matrix
open scoped Kronecker

namespace Graded

/-- **Programs of the general dynamic model.** Qubits are named by natural numbers; the input
occupies the qubits `0, …, n - 1`. `stop out` ends a branch with the output qubits `out 0, …,
out (n - 1)` in this order; every other live qubit is discarded. -/
inductive DynCircGen (n : ℕ) : Type where
  | stop (out : Fin n → ℕ) : DynCircGen n
  | prep (w : ℕ) (c : DynCircGen n) : DynCircGen n
  | gate (g : Gate ℕ) (c : DynCircGen n) : DynCircGen n
  | meas (w : ℕ) (c₀ c₁ : DynCircGen n) : DynCircGen n
  | reset (w : ℕ) (c : DynCircGen n) : DynCircGen n
  | discard (w : ℕ) (c : DynCircGen n) : DynCircGen n

namespace DynCircGen

variable {n : ℕ}

/-- The live qubits when the qubits `L` are live. -/
abbrev Wr (L : Finset ℕ) : Type := {w // w ∈ L}

/-- A qubit as a live qubit, if it is live. -/
def liveG (L : Finset ℕ) (w : ℕ) : Option (Wr L) :=
  if h : w ∈ L then some ⟨w, h⟩ else none

/-- A gate as a gate on the live qubits, if all its qubits are live. -/
def gateLiveG (L : Finset ℕ) : Gate ℕ → Option (Gate (Wr L))
  | .h i => (liveG L i).map .h
  | .x i => (liveG L i).map .x
  | .z i => (liveG L i).map .z
  | .s i => (liveG L i).map .s
  | .sdg i => (liveG L i).map .sdg
  | .t i => (liveG L i).map .t
  | .tdg i => (liveG L i).map .tdg
  | .cnot c t => (liveG L c).bind fun c' => (liveG L t).map (.cnot c')
  | .cz a b => (liveG L a).bind fun a' => (liveG L b).map (.cz a')
  | .toffoli c₁ c₂ t =>
    (liveG L c₁).bind fun a => (liveG L c₂).bind fun b => (liveG L t).map (.toffoli a b)

/-- Preparation of the qubit `w` in `|0⟩`. -/
def prepBitsG (L : Finset ℕ) (w : ℕ) (z : Bits (Wr L)) : Bits (Wr (insert w L)) :=
  fun l => if h : (l : ℕ) = w then false else z ⟨l, (Finset.mem_insert.1 l.2).resolve_left h⟩

/-- The basis value on the live qubits `L` with the value `b` on the qubit `w`. -/
def discBitsG (L : Finset ℕ) (w : ℕ) (b : Bool) (z : Bits (Wr (L.erase w))) : Bits (Wr L) :=
  fun l => if h : (l : ℕ) = w then b else z ⟨l, Finset.mem_erase.2 ⟨h, l.2⟩⟩

/-- The live qubits that are not output qubits. -/
def restG (L : Finset ℕ) (out : Fin n → ℕ) : Finset ℕ := L.filter fun w => ∀ i, out i ≠ w

/-- `⟨x, u|`: the output `x` read on the qubits `out`, in order, and the final discard of the
other live qubits at the value `u`. -/
noncomputable def outG (L : Finset ℕ) (out : Fin n → ℕ) (u : Bits (Wr (restG L out))) :
    Matrix (Bits (Fin n)) (Bits (Wr L)) ℂ :=
  Matrix.of fun x z => if (∀ i (h : out i ∈ L), z ⟨out i, h⟩ = x i) ∧
      (∀ r : Wr (restG L out), z ⟨r.1, (Finset.mem_filter.1 r.2).1⟩ = u r) then 1 else 0

/-- **The Kraus operators of a program** from the live qubits `L` to the output: one per
complete record and per computational-basis value of every discarded qubit. -/
noncomputable def krausG : (L : Finset ℕ) → DynCircGen n →
    List (Matrix (Bits (Fin n)) (Bits (Wr L)) ℂ)
  | L, stop out => (Finset.univ : Finset (Bits (Wr (restG L out)))).toList.map (outG L out)
  | L, prep w c => (krausG (insert w L) c).map (· * bemb (prepBitsG L w))
  | L, gate g c => match gateLiveG L g with
    | some g' => (krausG L c).map (· * g'.op)
    | none => []
  | L, meas w c₀ c₁ => match liveG L w with
    | some u =>
      (krausG L c₀).map (fun K : Matrix (Bits (Fin n)) (Bits (Wr L)) ℂ =>
          K * Circ.proj u false) ++
        (krausG L c₁).map (fun K : Matrix (Bits (Fin n)) (Bits (Wr L)) ℂ =>
          K * Circ.proj u true)
    | none => []
  | L, reset w c => match liveG L w with
    | some u =>
      (krausG L c).map (fun K : Matrix (Bits (Fin n)) (Bits (Wr L)) ℂ =>
          K * Circ.proj u false) ++
        (krausG L c).map (fun K : Matrix (Bits (Fin n)) (Bits (Wr L)) ℂ =>
          K * ((Gate.x u).op * Circ.proj u true))
    | none => []
  | L, discard w c => (krausG (L.erase w) c).map (· * (bemb (discBitsG L w false))ᴴ) ++
      (krausG (L.erase w) c).map (· * (bemb (discBitsG L w true))ᴴ)

/-- **The live discipline**: a preparation takes a qubit that is not live, gates, measurements,
resets and discards act on live qubits, and the output qubits are distinct and live. -/
def WFG : Finset ℕ → DynCircGen n → Prop
  | L, stop out => Function.Injective out ∧ ∀ i, out i ∈ L
  | L, prep w c => w ∉ L ∧ WFG (insert w L) c
  | L, gate g c => (gateLiveG L g).isSome ∧ WFG L c
  | L, meas w c₀ c₁ => (liveG L w).isSome ∧ WFG L c₀ ∧ WFG L c₁
  | L, reset w c => (liveG L w).isSome ∧ WFG L c
  | L, discard w c => w ∈ L ∧ WFG (L.erase w) c

/-- Decidability of the live discipline. -/
def decWFG : (L : Finset ℕ) → (c : DynCircGen n) → Decidable (WFG L c)
  | L, stop out => inferInstanceAs (Decidable (Function.Injective out ∧ ∀ i, out i ∈ L))
  | L, prep w c =>
    haveI := decWFG (insert w L) c
    inferInstanceAs (Decidable (w ∉ L ∧ WFG (insert w L) c))
  | L, gate g c =>
    haveI := decWFG L c
    inferInstanceAs (Decidable ((gateLiveG L g).isSome ∧ WFG L c))
  | L, meas w c₀ c₁ =>
    haveI := decWFG L c₀
    haveI := decWFG L c₁
    inferInstanceAs (Decidable ((liveG L w).isSome ∧ WFG L c₀ ∧ WFG L c₁))
  | L, reset w c =>
    haveI := decWFG L c
    inferInstanceAs (Decidable ((liveG L w).isSome ∧ WFG L c))
  | L, discard w c =>
    haveI := decWFG (L.erase w) c
    inferInstanceAs (Decidable (w ∈ L ∧ WFG (L.erase w) c))

instance (L : Finset ℕ) (c : DynCircGen n) : Decidable (WFG L c) := decWFG L c

/-- Every gate on every branch is elementary. -/
def Elem : DynCircGen n → Prop
  | stop _ => True
  | prep _ c => Elem c
  | gate g c => g.Elem ∧ Elem c
  | meas _ c₀ c₁ => Elem c₀ ∧ Elem c₁
  | reset _ c => Elem c
  | discard _ c => Elem c

/-- Decidability of `DynCircGen.Elem`. -/
def decElem : (c : DynCircGen n) → Decidable c.Elem
  | stop _ => isTrue trivial
  | prep _ c => decElem c
  | gate g c =>
    haveI := DynCirc.decGateElem g
    haveI := decElem c
    inferInstanceAs (Decidable (g.Elem ∧ c.Elem))
  | meas _ c₀ c₁ =>
    haveI := decElem c₀
    haveI := decElem c₁
    inferInstanceAs (Decidable (c₀.Elem ∧ c₁.Elem))
  | reset _ c => decElem c
  | discard _ c => decElem c

instance (c : DynCircGen n) : Decidable c.Elem := decElem c

/-- No gate on any branch is a Toffoli gate (Clifford+`T`). -/
def NoToffoli : DynCircGen n → Prop
  | stop _ => True
  | prep _ c => NoToffoli c
  | gate g c => g.isToffoli = false ∧ NoToffoli c
  | meas _ c₀ c₁ => NoToffoli c₀ ∧ NoToffoli c₁
  | reset _ c => NoToffoli c
  | discard _ c => NoToffoli c

/-- Decidability of `DynCircGen.NoToffoli`. -/
def decNoToffoli : (c : DynCircGen n) → Decidable c.NoToffoli
  | stop _ => isTrue trivial
  | prep _ c => decNoToffoli c
  | gate g c =>
    haveI := decNoToffoli c
    inferInstanceAs (Decidable (g.isToffoli = false ∧ c.NoToffoli))
  | meas _ c₀ c₁ =>
    haveI := decNoToffoli c₀
    haveI := decNoToffoli c₁
    inferInstanceAs (Decidable (c₀.NoToffoli ∧ c₁.NoToffoli))
  | reset _ c => decNoToffoli c
  | discard _ c => decNoToffoli c

instance (c : DynCircGen n) : Decidable c.NoToffoli := decNoToffoli c

/-- The largest number of Toffoli gates on a record. -/
def tofCount : DynCircGen n → ℕ
  | stop _ => 0
  | prep _ c => tofCount c
  | gate g c => g.tof + tofCount c
  | meas _ c₀ c₁ => max (tofCount c₀) (tofCount c₁)
  | reset _ c => tofCount c
  | discard _ c => tofCount c

/-- The largest number of non-Clifford gates (`T`, `T†`, Toffoli) on a record. -/
def tcount : DynCircGen n → ℕ
  | stop _ => 0
  | prep _ c => tcount c
  | gate g c => g.cost + tcount c
  | meas _ c₀ c₁ => max (tcount c₀) (tcount c₁)
  | reset _ c => tcount c
  | discard _ c => tcount c

/-- The largest number of operations on a record: each preparation, gate, measurement and reset
counts once; discards and the naming of the output qubits are free. -/
def opCount : DynCircGen n → ℕ
  | stop _ => 0
  | prep _ c => 1 + opCount c
  | gate _ c => 1 + opCount c
  | meas _ c₀ c₁ => 1 + max (opCount c₀) (opCount c₁)
  | reset _ c => 1 + opCount c
  | discard _ c => opCount c

/-- The largest number of live qubits at any time on any record, starting from `L`. -/
def peakG : Finset ℕ → DynCircGen n → ℕ
  | L, stop _ => L.card
  | L, prep w c => max L.card (peakG (insert w L) c)
  | L, gate _ c => max L.card (peakG L c)
  | L, meas _ c₀ c₁ => max L.card (max (peakG L c₀) (peakG L c₁))
  | L, reset _ c => max L.card (peakG L c)
  | L, discard w c => max L.card (peakG (L.erase w) c)

/-! ### Placing a program on positions -/

/-- The data position `i`. -/
def dat {m : ℕ} (i : Fin n) : DynCirc.Pos n m := .inl (.inl i)

/-- All positions: the data positions, then the temporaries. -/
def allPos (n m : ℕ) : List (DynCirc.Pos n m) :=
  (List.finRange n).map dat ++ (List.finRange m).map .inr

/-- A position that holds no live qubit, if there is one. -/
def freeG (m : ℕ) (L : Finset ℕ) (σ : Wr L → DynCirc.Pos n m) : Option (DynCirc.Pos n m) :=
  (allPos n m).find? fun q => decide (∀ l, σ l ≠ q)

/-- The placement after preparing `w` on the position `q`. -/
def insG {m : ℕ} {L : Finset ℕ} (σ : Wr L → DynCirc.Pos n m) (w : ℕ) (q : DynCirc.Pos n m) :
    Wr (insert w L) → DynCirc.Pos n m :=
  fun l => if h : (l : ℕ) = w then q else σ ⟨l, (Finset.mem_insert.1 l.2).resolve_left h⟩

/-- The placement after discarding `w`. -/
def ersG {m : ℕ} {L : Finset ℕ} (σ : Wr L → DynCirc.Pos n m) (w : ℕ) :
    Wr (L.erase w) → DynCirc.Pos n m :=
  fun l => σ ⟨l, Finset.mem_of_mem_erase l.2⟩

/-- The exchange of two positions by three `CNOT` gates. -/
def swap3 {ι : Type*} (p q : ι) : List (Gate ι) := [.cnot p q, .cnot q p, .cnot p q]

/-- **Moving the output qubits to the data positions**: for each `i` in turn, the position of
the output qubit `o i` is exchanged with the data position `i`, unless they agree. -/
def swapsG {m : ℕ} {L : Finset ℕ} (o : Fin n → Wr L) :
    (Wr L → DynCirc.Pos n m) → List (Fin n) → List (Gate (DynCirc.Pos n m))
  | _, [] => []
  | σ, i :: is =>
    if σ (o i) = dat i then swapsG o σ is
    else swap3 (σ (o i)) (dat i) ++ swapsG o (fun l => Equiv.swap (σ (o i)) (dat i) (σ l)) is

/-- The placement after `swapsG`. -/
def finG {m : ℕ} {L : Finset ℕ} (o : Fin n → Wr L) :
    (Wr L → DynCirc.Pos n m) → List (Fin n) → Wr L → DynCirc.Pos n m
  | σ, [] => σ
  | σ, i :: is =>
    if σ (o i) = dat i then finG o σ is
    else finG o (fun l => Equiv.swap (σ (o i)) (dat i) (σ l)) is

/-- **Placing a program on the positions** `(Fin n ⊕ Empty) ⊕ Fin m`, the live qubits `L` being
placed by `σ`. A preparation takes a free position, which holds `|0⟩`; a discard measures the
position and applies `X` on outcome one, so that it holds `|0⟩` again; a reset is compiled the
same way, keeping the qubit live; at the end the output qubits are swapped onto the data
positions. -/
def allocG (m : ℕ) : (L : Finset ℕ) → (Wr L → DynCirc.Pos n m) → DynCircGen n →
    Circ (DynCirc.Pos n m)
  | L, σ, stop out =>
    if h : ∀ i, out i ∈ L then Circ.ofList (swapsG (fun i => ⟨out i, h i⟩) σ (List.finRange n))
    else .stop
  | L, σ, prep w c => match freeG m L σ with
    | some q => allocG m (insert w L) (insG σ w q) c
    | none => .stop
  | L, σ, gate g c => match gateLiveG L g with
    | some g' => .gate (g'.map σ) (allocG m L σ c)
    | none => .stop
  | L, σ, meas w c₀ c₁ => match liveG L w with
    | some u => .meas (σ u) (allocG m L σ c₀) (allocG m L σ c₁)
    | none => .stop
  | L, σ, reset w c => match liveG L w with
    | some u => .meas (σ u) (allocG m L σ c) (.gate (.x (σ u)) (allocG m L σ c))
    | none => .stop
  | L, σ, discard w c => match liveG L w with
    | some u => .meas (σ u) (allocG m (L.erase w) (ersG σ w) c)
        (.gate (.x (σ u)) (allocG m (L.erase w) (ersG σ w) c))
    | none => .stop

/-- The initial placement: the input qubit `i` on the data position `i`. -/
def initG (n m : ℕ) : Wr (Finset.range n) → DynCirc.Pos n m :=
  fun w => dat ⟨w.1, Finset.mem_range.1 w.2⟩

end DynCircGen

/-! ### Circuits of the general dynamic model -/

/-- **A circuit of the general dynamic model** for `N`-dimensional inputs: the input in binary on
the qubits `0, …, n - 1`, and a program that may discard any qubit and names its output qubits
at the end of each branch. -/
structure PaperCircuitGen (N : ℕ) where
  /-- Number of input (and output) qubits. -/
  n : ℕ
  /-- The program. -/
  prog : DynCircGen n
  dim_le : N ≤ 2 ^ n

namespace PaperCircuitGen

open DynCircGen

variable {N : ℕ} (p : PaperCircuitGen N)

/-- The program respects the live discipline, starting from the live input qubits. -/
def WF : Prop := WFG (Finset.range p.n) p.prog

/-- The program is elementary. -/
def Elem : Prop := p.prog.Elem

/-- The program uses no Toffoli gate. -/
def NoToffoli : Prop := p.prog.NoToffoli

instance : Decidable p.WF := inferInstanceAs (Decidable (WFG (Finset.range p.n) p.prog))

instance : Decidable p.Elem := inferInstanceAs (Decidable p.prog.Elem)

instance : Decidable p.NoToffoli := inferInstanceAs (Decidable p.prog.NoToffoli)

/-- Toffolis on the most expensive record. -/
def tofCount : ℕ := p.prog.tofCount

/-- Non-Clifford gates on the most expensive record. -/
def tcount : ℕ := p.prog.tcount

/-- Elementary operations: the preparations of the input qubits not carrying the input, and the
operations on the most expensive record (discards free). -/
def gateCount : ℕ := (p.n - Nat.clog 2 N) + p.prog.opCount

/-- **The peak width**: the largest number of simultaneously live qubits. -/
def peakWidth : ℕ := peakG (Finset.range p.n) p.prog

/-- The input embedding: the index in binary on the qubits `0, …, n - 1`. -/
noncomputable def inEmb : Matrix (Bits (Wr (Finset.range p.n))) (Fin N) ℂ :=
  bemb fun j : Fin N => fun w : Wr (Finset.range p.n) => Nat.testBit j w.1

/-- The Kraus operators of the output channel. -/
noncomputable def kraus : List (Matrix (Bits (Fin p.n)) (Fin N) ℂ) :=
  (krausG (Finset.range p.n) p.prog).map (· * p.inEmb)

/-- **The output channel is within `ε` of `U` in diamond norm**, with an arbitrary finite
reference. -/
def Approximates (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ), TraceNormLE X 1 →
    TraceNormLE ((p.kraus.map fun K => (K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
        (K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ).sum -
      ((bemb (fun i : Fin N => binEnc p.n i) * U) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
        ((bemb (fun i : Fin N => binEnc p.n i) * U) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ) ε

/-- **The compiled adaptive circuit**: the program placed on `peakWidth` wires, `n` of them the
data positions. -/
abbrev compile : AdaptiveCircuit N where
  n := p.n
  A := Empty
  T := Fin (p.peakWidth - p.n)
  circ := allocG _ (Finset.range p.n) (initG _ _) p.prog
  dim_le := p.dim_le

/-- Each branch discards a different input, reuses its slot and returns the
new wire first. Both branches fit in the two original positions. -/
def recycledPair : PaperCircuitGen 4 where
  n := 2
  dim_le := by decide
  prog := .meas 1
    (.discard 0 (.prep 7 (.stop (fun i => if i = 0 then 7 else 1))))
    (.discard 1 (.prep 9 (.stop (fun i => if i = 0 then 9 else 0))))

theorem recycledPair_spec :
    recycledPair.WF ∧ recycledPair.peakWidth = 2 ∧ recycledPair.gateCount = 2 ∧
    recycledPair.tofCount = 0 ∧ recycledPair.tcount = 0 := by
  decide

end PaperCircuitGen

end Graded
