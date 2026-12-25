import GradedSynthesis.Semantics.Ops

/-!
# Finite adaptive Clifford+T+Toffoli circuits

A circuit on the wire set `ι` is a finite decision tree. Each internal node either applies a gate
from a fixed finite library, or measures one wire in the computational basis and continues with
one of two subcircuits according to the outcome. A measured qubit stays on its wire in the
observed basis state; it may be reset or reused by later (classically controlled) gates.
Classical feedforward is therefore the choice of subtree.

* `Gate ι` is the gate library: the Clifford gates `H, X, Z, S, S†, CNOT, CZ` and the
  non-Clifford gates `T, T†, Toffoli`. Only the latter three are charged by `Gate.cost`.
* `Circ.recs c` lists the record maps: for each complete measurement record (root-to-leaf path)
  the product of the gate matrices and outcome projectors along that path.
* `Circ.tcount c` is the worst-record number of non-Clifford gates.
* The number of qubits used by a circuit on `ι` is `Fintype.card ι`.
-/

open Matrix

namespace Graded

/-! ### Single-qubit matrices and classical gate functions -/

/-- `1/√2` as a complex number. -/
noncomputable def invSqrt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

/-- The Hadamard matrix, indexed by `Bool` with `false = |0⟩`. -/
noncomputable def hadamardMat : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a && b then -invSqrt2 else invSqrt2

/-- The eighth root of unity `e^{iπ/4}` used by the `T` gate. -/
noncomputable def omega8 : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)

/-- The conjugate eighth root of unity `e^{-iπ/4}` used by the `T†` gate. -/
noncomputable def omega8inv : ℂ := Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I)

variable {ι : Type*} [DecidableEq ι]

/-- `X` on wire `t`. -/
def xFun (t : ι) (x : Bits ι) : Bits ι := Function.update x t (!x t)

/-- `CNOT` with control `c` and target `t` (the identity if `c = t`). -/
def cnotFun (c t : ι) (x : Bits ι) : Bits ι :=
  if c = t then x else Function.update x t (xor (x t) (x c))

/-- Toffoli with controls `c₁, c₂` and target `t` (the identity if a control equals `t`). -/
def tofFun (c₁ c₂ t : ι) (x : Bits ι) : Bits ι :=
  if c₁ = t ∨ c₂ = t then x else Function.update x t (xor (x t) (x c₁ && x c₂))

/-- Phase of a diagonal gate that multiplies `|1⟩` on wire `t` by `ω`. -/
def phaseOn (t : ι) (ω : ℂ) (x : Bits ι) : ℂ := if x t then ω else 1

/-- Phase of `CZ` on wires `a, b`. -/
def czPhase (a b : ι) (x : Bits ι) : ℂ := if x a && x b then -1 else 1

/-! ### The gate library -/

/-- The finite gate library. -/
inductive Gate (ι : Type*) where
  | h (i : ι)
  | x (i : ι)
  | z (i : ι)
  | s (i : ι)
  | sdg (i : ι)
  | cnot (c t : ι)
  | cz (a b : ι)
  | t (i : ι)
  | tdg (i : ι)
  | toffoli (c₁ c₂ t : ι)
  deriving DecidableEq

namespace Gate

/-- Non-Clifford cost: `T`, `T†` and Toffoli each cost one; Clifford gates are free. -/
def cost : Gate ι → ℕ
  | t _ => 1
  | tdg _ => 1
  | toffoli _ _ _ => 1
  | _ => 0

/-- Rename the wires of a gate. -/
def map {κ : Type*} (f : ι → κ) : Gate ι → Gate κ
  | h i => h (f i)
  | x i => x (f i)
  | z i => z (f i)
  | s i => s (f i)
  | sdg i => sdg (f i)
  | cnot c tg => cnot (f c) (f tg)
  | cz a b => cz (f a) (f b)
  | t i => t (f i)
  | tdg i => tdg (f i)
  | toffoli c₁ c₂ tg => toffoli (f c₁) (f c₂) (f tg)

@[simp] lemma cost_map {κ : Type*} (f : ι → κ) (g : Gate ι) : (g.map f).cost = g.cost := by
  cases g <;> rfl

/-- Whether the gate is a Hadamard gate (the only gate that is not monomial). -/
def isH : Gate ι → Bool
  | h _ => true
  | _ => false

/-- The basis map of a monomial gate. -/
def fn : Gate ι → Bits ι → Bits ι
  | x i => xFun i
  | cnot c tg => cnotFun c tg
  | toffoli c₁ c₂ tg => tofFun c₁ c₂ tg
  | _ => id

/-- The phase of a monomial gate. -/
noncomputable def ph : Gate ι → Bits ι → ℂ
  | z i => phaseOn i (-1)
  | s i => phaseOn i Complex.I
  | sdg i => phaseOn i (-Complex.I)
  | cz a b => czPhase a b
  | t i => phaseOn i omega8
  | tdg i => phaseOn i omega8inv
  | _ => fun _ => 1

variable [Fintype ι]

/-- The matrix of a gate. -/
noncomputable def op (g : Gate ι) : Op ι :=
  match g with
  | h i => oneQ i hadamardMat
  | g => mono g.fn g.ph

lemma op_h (i : ι) : (h i).op = oneQ i hadamardMat := rfl

lemma op_eq_mono (g : Gate ι) (hg : g.isH = false) : g.op = mono g.fn g.ph := by
  cases g <;> first | rfl | simp [isH] at hg

end Gate

/-! ### Circuits -/

/-- A finite adaptive circuit: apply a gate and continue, or measure a wire and branch. -/
inductive Circ (ι : Type*) where
  | stop : Circ ι
  | gate (g : Gate ι) (c : Circ ι) : Circ ι
  | meas (i : ι) (c₀ c₁ : Circ ι) : Circ ι

namespace Circ

variable {κ : Type*}

/-- The projector onto outcome `b` of a computational-basis measurement of wire `i`. -/
noncomputable def proj [Fintype ι] (i : ι) (b : Bool) : Op ι :=
  mono id fun x => if x i = b then 1 else 0

/-- Record maps: one matrix per complete measurement record (root-to-leaf path). -/
noncomputable def recs [Fintype ι] : Circ ι → List (Op ι)
  | stop => [1]
  | gate g c => (recs c).map (· * g.op)
  | meas i c₀ c₁ => (recs c₀).map (· * proj i false) ++ (recs c₁).map (· * proj i true)

/-- Worst-record count of non-Clifford gates. -/
def tcount : Circ ι → ℕ
  | stop => 0
  | gate g c => g.cost + tcount c
  | meas _ c₀ c₁ => max (tcount c₀) (tcount c₁)

/-- Sequential composition: run `c`, then `d` after every record of `c`. -/
def seq : Circ ι → Circ ι → Circ ι
  | stop, d => d
  | gate g c, d => gate g (seq c d)
  | meas i c₀ c₁, d => meas i (seq c₀ d) (seq c₁ d)

/-- Rename the wires of a circuit. -/
def map (f : ι → κ) : Circ ι → Circ κ
  | stop => stop
  | gate g c => gate (g.map f) (map f c)
  | meas i c₀ c₁ => meas (f i) (map f c₀) (map f c₁)

/-- The measurement-free circuit applying a list of gates from left to right. -/
def ofList : List (Gate ι) → Circ ι
  | [] => stop
  | g :: gs => gate g (ofList gs)

lemma tcount_seq (c d : Circ ι) : (seq c d).tcount = c.tcount + d.tcount := by
  induction c with
  | stop => simp [seq, tcount]
  | gate g c ih => simp [seq, tcount, ih, Nat.add_assoc]
  | meas i c₀ c₁ ih₀ ih₁ => simp only [seq, tcount, ih₀, ih₁]; omega

lemma tcount_map (f : ι → κ) (c : Circ ι) : (map f c).tcount = c.tcount := by
  induction c with
  | stop => rfl
  | gate g c ih => simp [map, tcount, ih]
  | meas i c₀ c₁ ih₀ ih₁ => simp [map, tcount, ih₀, ih₁]

lemma tcount_ofList (gs : List (Gate ι)) : (ofList gs).tcount = (gs.map Gate.cost).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ofList, tcount, ih]

lemma map_seq (f : ι → κ) (c d : Circ ι) : map f (seq c d) = seq (map f c) (map f d) := by
  induction c with
  | stop => rfl
  | gate g c ih => simp [seq, map, ih]
  | meas i c₀ c₁ ih₀ ih₁ => simp [seq, map, ih₀, ih₁]

lemma map_ofList (f : ι → κ) (gs : List (Gate ι)) :
    map f (ofList gs) = ofList (gs.map (Gate.map f)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ofList, map, ih]

lemma ofList_append (gs hs : List (Gate ι)) :
    ofList (gs ++ hs) = seq (ofList gs) (ofList hs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ofList, seq, ih]

lemma seq_assoc (c d e : Circ ι) : seq (seq c d) e = seq c (seq d e) := by
  induction c with
  | stop => rfl
  | gate g c ih => simp [seq, ih]
  | meas i c₀ c₁ ih₀ ih₁ => simp [seq, ih₀, ih₁]

variable [Fintype ι]

/-- The product of the gate matrices of a gate list, applied from left to right. -/
noncomputable def listOp : List (Gate ι) → Op ι
  | [] => 1
  | g :: gs => listOp gs * g.op

lemma listOp_append (gs hs : List (Gate ι)) : listOp (gs ++ hs) = listOp hs * listOp gs := by
  induction gs with
  | nil => simp [listOp]
  | cons g gs ih => simp [listOp, ih, Matrix.mul_assoc]

lemma recs_ofList (gs : List (Gate ι)) : (ofList gs).recs = [listOp gs] := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ofList, recs, ih, listOp]

lemma recs_seq (c d : Circ ι) :
    (seq c d).recs = c.recs.flatMap fun R => d.recs.map (· * R) := by
  induction c with
  | stop => simp [seq, recs]
  | gate g c ih =>
    simp only [seq, recs, ih, List.map_flatMap, List.flatMap_map, List.map_map]
    congr 1
    funext R
    apply List.map_congr_left
    intro S _
    simp [Matrix.mul_assoc]
  | meas i c₀ c₁ ih₀ ih₁ =>
    simp only [seq, recs, ih₀, ih₁, List.map_flatMap, List.flatMap_map, List.map_map,
      List.flatMap_append]
    congr 1 <;>
    · congr 1
      funext R
      apply List.map_congr_left
      intro S _
      simp [Matrix.mul_assoc]

end Circ

end Graded
