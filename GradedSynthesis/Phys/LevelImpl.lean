import GradedSynthesis.Phys.Template
import GradedSynthesis.Prog.Select
import GradedSynthesis.Desc.Lang

/-!
# Resource-consuming implementations of a recursion level

A `LevelImpl` packages one level of the recursive construction in the form needed by its parent:
programs `Prog` with logical unitaries `sem p` on `work ⊕ data`, a public template of dense
coefficient events `e : Ev` with widths `width e` and per-program coefficient matrices `coeff p e`,
and, for every finite family of coherently selected *calls* (program, adjoint flag, enable flag)
indexed by a label register, a consumption circuit. Its input carries the Choi resources of the
selected program's events (prepared by the parent before the call; they do not depend on the
adjoint and enable flags); it implements `Σ_x |x⟩⟨x| ⊗ execOp (sem p_x) adj_x en_x` with nonnegative,
label-independent record amplitudes (`Transfers`). The actual adjoint uses direction-dependent
routing. In the tower, each parent passes the enable flag down to the microleaf interpreter.
Resources are supplied unconditionally. The masked-port construction of Section 6.2 is proved
separately in `Semantics/MaskedPort.lean`.

The resource layout `ResLayoutG` generalises `ResLayout` (Phys/Template.lean) from `Fin H` to an
arbitrary finite event type, so that triple-structured templates (`Ev = Fin T × Fin 3`) need no
casts.
-/

open Matrix

namespace Graded

/-- Placement of resources for events `Ev` inside the temporary wires `T`: event `e` has a
reference register `R e` and an output register `O e`, each of `2 w_e` wires (ports
`a = castAdd`, `b = natAdd`). -/
structure ResLayoutG (T : Type*) (Ev : Type*) (w : Ev → ℕ) where
  R : ∀ e, Fin (w e + w e) → T
  O : ∀ e, Fin (w e + w e) → T
  inj : Function.Injective fun p : (Σ e, Fin (w e + w e)) ⊕ (Σ e, Fin (w e + w e)) =>
    Sum.elim (fun q => R q.1 q.2) (fun q => O q.1 q.2) p

namespace ResLayoutG

variable {P : Type*} [Fintype P] [DecidableEq P] {T : Type*} [Fintype T] [DecidableEq T]
variable {Ev : Type*} [Fintype Ev] [DecidableEq Ev] {w : Ev → ℕ}

/-- Port `a` of event `e`. -/
def portA (lay : ResLayoutG T Ev w) (e : Ev) : Fin (w e) → P ⊕ T :=
  fun i => Sum.inr (lay.O e (Fin.castAdd (w e) i))

/-- Port `b` of event `e`. -/
def portB (lay : ResLayoutG T Ev w) (e : Ev) : Fin (w e) → P ⊕ T :=
  fun i => Sum.inr (lay.O e (Fin.natAdd (w e) i))

/-- Bell-pair preparation for all resources (events in the order of `Finset.univ.toList`). -/
noncomputable def bellGates (lay : ResLayoutG T Ev w) : List (Gate (P ⊕ T)) :=
  (Finset.univ.toList : List Ev).flatMap fun e =>
    Circ.hReg (fun i => Sum.inr (lay.R e i)) ++
      Circ.cxReg (fun i => Sum.inr (lay.R e i)) (fun i => Sum.inr (lay.O e i))

/-- The coherently selected modules on the output halves, selected by the label read from
`lab : Lw → P` (an arbitrary label wire type). -/
noncomputable def selMod {Lw : Type*} (lay : ResLayoutG T Ev w) (lab : Lw → P)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) : Op (P ⊕ T) :=
  mono id fun z => sgn (∑ e, Circ.zbil (F (z ∘ Sum.inl ∘ lab) e) (z ∘ lay.portA (P := P) e)
    (z ∘ lay.portB (P := P) e))

/-- The input of a consumption circuit: clean persistent input, Bell pairs on all resources, and
the selected modules on their output halves. -/
noncomputable def resEmb {Lw : Type*} (lay : ResLayoutG T Ev w) (lab : Lw → P)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    Matrix (Bits (P ⊕ T)) (Bits P) ℂ :=
  lay.selMod lab F * Circ.listOp (lay.bellGates (P := P)) * cleanEmb P T

end ResLayoutG

/-- The operation executed by a call: `U`, its adjoint, or the identity if disabled. -/
def execOp {S : Type*} [Fintype S] [DecidableEq S] (U : Op S) (adj en : Bool) : Op S :=
  if en then (if adj then Uᴴ else U) else 1

lemma execOp_mem_unitaryGroup {S : Type*} [Fintype S] [DecidableEq S] {U : Op S}
    (hU : U ∈ Matrix.unitaryGroup (Bits S) ℂ) (adj en : Bool) :
    execOp U adj en ∈ Matrix.unitaryGroup (Bits S) ℂ := by
  unfold execOp
  split_ifs
  · rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU
  · exact hU
  · exact one_mem _

namespace Node

/-- **A label-first consumer**: resources for the events `Ev` selected
by the label, its circuit `c` on the label wires `Lw`, the remaining persistent wires `X` and the
temporaries `T`, logical operator `selOpG M`, non-Clifford cost `≤ tc`, width
`≤ wc + Σ_e 4 w_e` and a description of size `≤ sc`. -/
structure LCons (Lw X Ev : Type) [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
    [Fintype Ev] [DecidableEq Ev] (w : Ev → ℕ)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (M : Bits Lw → Op X)
    (tc wc sc : ℝ) : Type 1 where
  T : Type
  fT : Fintype T
  dT : DecidableEq T
  lay : ResLayoutG T Ev w
  c : Circ ((Lw ⊕ X) ⊕ T)
  tr : Transfers c (lay.resEmb Sum.inl F) (cleanEmb (Lw ⊕ X) T) (selOpG M)
  ht : (c.tcount : ℝ) ≤ tc
  hw : (Fintype.card T : ℝ) ≤ wc + ∑ e, (4 * w e : ℝ)
  hd : Describes c sc

/-- **A label-first resource-free step** on clean ancillas. -/
structure LFree (Lw X : Type) [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
    (M : Bits Lw → Op X) (tc wc sc : ℝ) : Type 1 where
  T : Type
  fT : Fintype T
  dT : DecidableEq T
  c : Circ ((Lw ⊕ X) ⊕ T)
  tr : Transfers c (cleanEmb (Lw ⊕ X) T) (cleanEmb (Lw ⊕ X) T) (selOpG M)
  ht : (c.tcount : ℝ) ≤ tc
  hw : (Fintype.card T : ℝ) ≤ wc
  hd : Describes c sc

attribute [instance] LCons.fT LCons.dT LFree.fT LFree.dT

end Node

/-- One level of the recursive construction with its resource-consuming implementation. Labels
live on a split label wire type `Lz ⊕ Lw`: the *undecoded* part `Lz` (the column index of the
external label, Section 7.5) is only ever read by split loads, the part `Lw` (the external row
index together with the internal address) may be decoded into one-hot indicators. The costs are
functions of `|Lz|` and `|Lw|`. -/
structure LevelImpl : Type 1 where
  W : Type
  Dw : Type
  fW : Fintype W
  dW : DecidableEq W
  fD : Fintype Dw
  dD : DecidableEq Dw
  Prog : Type
  sem : Prog → Op (W ⊕ Dw)
  sem_unitary : ∀ p, sem p ∈ Matrix.unitaryGroup (Bits (W ⊕ Dw)) ℂ
  Ev : Type
  fE : Fintype Ev
  dE : DecidableEq Ev
  width : Ev → ℕ
  coeff : Prog → ∀ e, Matrix (Fin (width e)) (Fin (width e)) (ZMod 2)
  /-- Non-Clifford cost of one call whose label has `lz` undecoded and `lw` decoded wires. -/
  tcost : ℕ → ℕ → ℝ
  /-- Temporary width of one call (besides label, work, data and resource wires). -/
  wcost : ℕ → ℕ → ℝ
  /-- Description size of one call (gates and correction rules, `Desc/Lang.lean`). -/
  scost : ℕ → ℕ → ℝ
  /-- The consumption circuit of every family of calls, as data. -/
  consume : ∀ (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]
      (tgt : Bits (Lz ⊕ Lw) → Prog × Bool × Bool),
    Node.LCons (Lz ⊕ Lw) (W ⊕ Dw) Ev width (fun x => coeff (tgt x).1)
      (fun x => execOp (sem (tgt x).1) (tgt x).2.1 (tgt x).2.2)
      (tcost (Fintype.card Lz) (Fintype.card Lw)) (wcost (Fintype.card Lz) (Fintype.card Lw))
      (scost (Fintype.card Lz) (Fintype.card Lw))

attribute [instance] LevelImpl.fW LevelImpl.dW LevelImpl.fD LevelImpl.dD LevelImpl.fE
  LevelImpl.dE

/-- The coefficient area of a level's template. -/
noncomputable def LevelImpl.area (I : LevelImpl) : ℝ := ∑ e, ((I.width e : ℕ) : ℝ) ^ 2

/-- A level whose template consists of triples of events with equal widths and matrices
(events `≃ Fin T × Fin 3`), as produced by every internal node (`Λ, Λᴴ, Λ` per piece). The
matrices are given per triple and transported along `Fin.cast` (no dependent casts). -/
structure LevelImpl.Triple (I : LevelImpl) where
  T : ℕ
  equiv : I.Ev ≃ Fin T × Fin 3
  tw : Fin T → ℕ
  width_eq : ∀ e, I.width e = tw (equiv e).1
  coeffT : I.Prog → ∀ t, Matrix (Fin (tw t)) (Fin (tw t)) (ZMod 2)
  coeff_eq : ∀ p e, I.coeff p e =
    (coeffT p (equiv e).1).submatrix (Fin.cast (width_eq e)) (Fin.cast (width_eq e))

end Graded
