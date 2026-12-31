import GradedSynthesis.Lower.Count
import GradedSynthesis.Semantics.Elementary

/-!
# Measurement records as paths of steps

A measurement record of a finite adaptive circuit is a root-to-leaf path of its decision tree. We
list it as the sequence of its *steps*: the gates applied and the measured wires with their
outcomes (`Step`). The record map is the product of the step matrices (`evalPath`), and
`recs_eq_map_evalPath` identifies the records of `Circ.recs` with the paths `cpaths`. A path has at
most `opCount` steps and at most `tofCount` Toffoli gates, and its gates are elementary if the
circuit is.

Relabelling the wires along an injection `e` conjugates the path map: the entries of the original
map are entries of the relabelled one, with every wire outside the range of `e` held at `0`
(`evalPath_entry_map`).

`branch_eq_evalPath`: a refined branch of an adaptive circuit is an entry of the map of the
corresponding path, between the output value on the data and the other wires and the input value
(the index in binary on the data, `0` elsewhere).
-/

open Matrix

namespace Graded

namespace Lower

/-- A step of a measurement record: a gate, or a measured wire with its outcome. -/
inductive Step (ι : Type*) where
  | gate (g : Gate ι)
  | meas (i : ι) (b : Bool)

namespace Step

variable {ι κ : Type*}

/-- Rename the wires of a step. -/
def map (f : ι → κ) : Step ι → Step κ
  | gate g => gate (g.map f)
  | meas i b => meas (f i) b

/-- One for a Toffoli gate. -/
def tof : Step ι → ℕ
  | gate g => g.tof
  | meas _ _ => 0

/-- One for a Hadamard gate. -/
def had : Step ι → ℕ
  | gate (Gate.h _) => 1
  | _ => 0

/-- The step is an elementary gate or a measurement. -/
def Elem : Step ι → Prop
  | gate g => g.Elem
  | meas _ _ => True

/-- The matrix of a step: the gate, or the projector onto the outcome. -/
noncomputable def op [Fintype ι] [DecidableEq ι] : Step ι → Op ι
  | gate g => g.op
  | meas i b => Circ.proj i b

lemma op_map [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (s : Step ι) : (s.map f).op = liftOp f s.op := by
  cases s with
  | gate g => exact Gate.op_map hf g
  | meas i b => exact (Circ.proj_map hf i b).symm

@[simp] lemma tof_map (f : ι → κ) (s : Step ι) : (s.map f).tof = s.tof := by
  cases s with
  | gate g => exact Gate.tof_map f g
  | meas i b => rfl

@[simp] lemma had_map (f : ι → κ) (s : Step ι) : (s.map f).had = s.had := by
  cases s with
  | gate g => cases g <;> rfl
  | meas i b => rfl

lemma Elem.map {s : Step ι} (h : s.Elem) {f : ι → κ} (hf : Function.Injective f) :
    (s.map f).Elem := by
  cases s with
  | gate g => exact Gate.Elem.map h hf
  | meas i b => trivial

end Step

variable {ι κ : Type*}

/-- The map of a path: the product of the step matrices, the first step rightmost. -/
noncomputable def evalPath [Fintype ι] [DecidableEq ι] : List (Step ι) → Op ι
  | [] => 1
  | s :: p => evalPath p * s.op

/-- The paths of a circuit, in the order of its records. -/
def cpaths : Circ ι → List (List (Step ι))
  | Circ.stop => [[]]
  | Circ.gate g c => (cpaths c).map (Step.gate g :: ·)
  | Circ.meas i c₀ c₁ =>
      (cpaths c₀).map (Step.meas i false :: ·) ++ (cpaths c₁).map (Step.meas i true :: ·)

/-- **The records are the maps of the paths.** -/
theorem recs_eq_map_evalPath [Fintype ι] [DecidableEq ι] (c : Circ ι) :
    c.recs = (cpaths c).map evalPath := by
  induction c with
  | stop => rfl
  | gate g c ih =>
    simp only [Circ.recs, cpaths, ih, List.map_map]
    rfl
  | meas i c₀ c₁ ih₀ ih₁ =>
    simp only [Circ.recs, cpaths, ih₀, ih₁, List.map_map, List.map_append]
    rfl

lemma length_cpaths [Fintype ι] [DecidableEq ι] (c : Circ ι) :
    (cpaths c).length = c.recs.length := by
  rw [recs_eq_map_evalPath, List.length_map]

/-- A path has at most `opCount` steps. -/
theorem length_le_opCount (c : Circ ι) : ∀ p ∈ cpaths c, p.length ≤ c.opCount := by
  induction c with
  | stop => intro p hp; simp [cpaths] at hp; subst hp; simp
  | gate g c ih =>
    intro p hp
    simp only [cpaths, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [List.length_cons, Circ.opCount]
    have := ih q hq
    omega
  | meas i c₀ c₁ ih₀ ih₁ =>
    intro p hp
    simp only [cpaths, List.mem_append, List.mem_map] at hp
    simp only [Circ.opCount]
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := ih₀ q hq; simp only [List.length_cons]; omega
    · have := ih₁ q hq; simp only [List.length_cons]; omega

/-- A path has at most `tofCount` Toffoli gates. -/
theorem tof_le_tofCount (c : Circ ι) : ∀ p ∈ cpaths c, (p.map Step.tof).sum ≤ c.tofCount := by
  induction c with
  | stop => intro p hp; simp [cpaths] at hp; subst hp; simp
  | gate g c ih =>
    intro p hp
    simp only [cpaths, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [List.map_cons, List.sum_cons, Circ.tofCount, Step.tof]
    have := ih q hq
    omega
  | meas i c₀ c₁ ih₀ ih₁ =>
    intro p hp
    simp only [cpaths, List.mem_append, List.mem_map] at hp
    simp only [Circ.tofCount]
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := ih₀ q hq; simp only [List.map_cons, List.sum_cons, Step.tof]; omega
    · have := ih₁ q hq; simp only [List.map_cons, List.sum_cons, Step.tof]; omega

/-- The steps of an elementary circuit are elementary. -/
theorem elem_of_mem_cpaths {c : Circ ι} (hc : c.Elem) : ∀ p ∈ cpaths c, ∀ s ∈ p, s.Elem := by
  induction c with
  | stop => intro p hp; simp [cpaths] at hp; subst hp; simp
  | gate g c ih =>
    intro p hp s hs
    simp only [cpaths, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rcases List.mem_cons.1 hs with rfl | hs'
    · exact hc.1
    · exact ih hc.2 q hq s hs'
  | meas i c₀ c₁ ih₀ ih₁ =>
    intro p hp s hs
    simp only [cpaths, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rcases List.mem_cons.1 hs with rfl | hs'
      · trivial
      · exact ih₀ hc.1 q hq s hs'
    · rcases List.mem_cons.1 hs with rfl | hs'
      · trivial
      · exact ih₁ hc.2 q hq s hs'

/-! ### Relabelling -/

section Relabel

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma evalPath_map {f : ι → κ} (hf : Function.Injective f) (p : List (Step ι)) :
    evalPath (p.map (Step.map f)) = liftOp f (evalPath p) := by
  induction p with
  | nil => simp [evalPath, liftOp_one hf]
  | cons s p ih =>
    simp only [List.map_cons, evalPath, ih, Step.op_map hf, liftOp_mul hf]

/-- The entries of a path map are entries of the relabelled path map, with the wires outside the
range held at `0`. -/
theorem evalPath_entry_map {f : ι → κ} (hf : Function.Injective f) (p : List (Step ι))
    (z w : Bits ι) :
    evalPath p z w =
      evalPath (p.map (Step.map f)) (Function.extend f z fun _ => false)
        (Function.extend f w fun _ => false) := by
  rw [evalPath_map hf, liftOp_apply hf, if_pos, Function.extend_comp hf,
    Function.extend_comp hf]
  intro k hk
  rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]

end Relabel

/-! ### Branches as path entries -/

namespace Circuit

variable {N : ℕ} (a : AdaptiveCircuit N)

/-- The input basis value: the index in binary on the data, `0` on the other wires. -/
def inBits (j : Fin N) : Bits ((Fin a.n ⊕ a.A) ⊕ a.T) :=
  Sum.elim (Sum.elim (binEnc a.n j) fun _ => false) fun _ => false

/-- The path of a record. -/
def pathOf (i : Fin a.circ.recs.length) : List (Step ((Fin a.n ⊕ a.A) ⊕ a.T)) :=
  (cpaths a.circ).get ⟨i, by rw [length_cpaths]; exact i.2⟩

lemma pathOf_mem (i : Fin a.circ.recs.length) : pathOf a i ∈ cpaths a.circ :=
  List.get_mem _ _

/-- **A refined branch is an entry of a path map.** -/
theorem branch_eq_evalPath (i : Fin a.circ.recs.length) (v : Bits (a.A ⊕ a.T))
    (x : Bits (Fin a.n)) (j : Fin N) :
    a.branch i v x j = evalPath (pathOf a i) (a.joinBits x v) (inBits a j) := by
  have hrec : a.circ.recs.get i = evalPath (pathOf a i) := by
    have h := recs_eq_map_evalPath a.circ
    have hi : (i : ℕ) < ((cpaths a.circ).map evalPath).length := by
      rw [← h]; exact i.2
    rw [List.get_eq_getElem, pathOf, List.get_eq_getElem]
    simp only [h, List.getElem_map]
  rw [AdaptiveCircuit.branch, Matrix.of_apply, hrec, AdaptiveCircuit.inEmb, cleanEmb, dataEmb,
    bemb_mul_bemb, mul_bemb_apply]
  rfl

end Circuit

end Lower

end Graded
