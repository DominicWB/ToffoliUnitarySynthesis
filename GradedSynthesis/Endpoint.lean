import GradedSynthesis.Semantics.Channel
import GradedSynthesis.Semantics.Implements
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Circuit witnesses and the two-resource endpoint of the cubic construction

Theorem 1.1 here follows `docs/CUBIC_CONSTRUCTION.md`. The current simultaneous
resource bounds are expressed by `SimBounds` in `Endpoint/Counts.lean`.

The circuit model is the one of `GradedSynthesis/Semantics` (finite adaptive circuits over
`{H, S, S†, X, Z, CNOT, CZ}` (free) and `{T, T†, Toffoli}` (cost 1), with mid-circuit
measurements). The elementary circuits of the main results (`Circ.Elem`) use the single-qubit
Clifford gates `H, X, Z, S, S†`, CNOT and Toffoli. The circuit model of Section 2.1 allows any
single-qubit Clifford gate at unit cost; each is, up to a global phase, a product of a bounded
number of `H` and `S` gates, so the counts differ by at most a constant factor and the asymptotic
statements are the same.

**The graded witness** (`GradedWitness`). The final theorem is stated about a witness that carries
exactly the data whose resources were counted:

* `circ`: the finite adaptive circuit;
* `V`: its logical unitary; `records`: the corrected action on **every complete measurement
  record** (`Implements`: each record acts as `γ_h V` on the clean embedding, `γ_h ≥ 0`,
  `∑ γ_h² = 1`);
* `block`: its **actual clean block** `J_dataᴴ V J_data` (`GradedWitness.block`);
* `diamond`: the full-output channel error;
* `tcount`: the **worst-record non-Clifford count** (`Circ.tcount` is the maximum over the
  branches of the measurement tree);
* `width`: the number of wires. In this model every wire (data, persistent work, temporaries and
  prepared resources) is allocated for the whole circuit, so this is the **peak live width**; it
  bounds the peak number of live qubits of any schedule of the same circuit.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

/-- Binary encoding of the basis index `i` on `n` qubits: qubit `j` holds bit `j` of `i`. -/
def binEnc (n i : ℕ) : Bits (Fin n) := fun j => Nat.testBit i j

/-- Clean embedding of the persistent wires `P` into the wires `P ⊕ T`: temporaries start in
`|0⟩`. -/
noncomputable def cleanEmb (P T : Type*) [Fintype P] [DecidableEq P] [Fintype T]
    [DecidableEq T] : Matrix (Bits (P ⊕ T)) (Bits P) ℂ :=
  bemb fun x => Sum.elim x fun _ => false

/-- Data embedding: the basis index `i < N` is written in binary on the `n` data qubits and the
persistent work qubits `A` start in `|0⟩`. -/
noncomputable def dataEmb (N n : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    Matrix (Bits (Fin n ⊕ A)) (Fin N) ℂ :=
  bemb fun i => Sum.elim (binEnc n i) fun _ => false

/-- `ℓ = log₂ (1/ε)`. -/
noncomputable def ell (ε : ℝ) : ℝ := Real.logb 2 (1 / ε)

/-- A synthesis certificate. -/
def Synthesizes (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) (ε B : ℝ) : Prop :=
  ∃ (n : ℕ) (A T : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype T)
    (_ : DecidableEq T) (c : Circ ((Fin n ⊕ A) ⊕ T)) (V : Op (Fin n ⊕ A)),
    N ≤ 2 ^ n ∧
    Implements c (cleanEmb (Fin n ⊕ A) T) V ∧
    DiamondLE (V * dataEmb N n A) (dataEmb N n A * U) ε ∧
    (c.tcount : ℝ) ≤ B ∧ (Fintype.card ((Fin n ⊕ A) ⊕ T) : ℝ) ≤ B

/-- For `N ≥ 2`, unitary targets and `0 < ε ≤ 1/2`, Theorem 1.1 in the cubic notes bounds both resources by `C (N √ℓ + ℓ)`. -/
def UniformSynthesisStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      Synthesizes N U ε (C * (N * Real.sqrt (ell ε) + ell ε))

lemma Synthesizes.mono {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε B B' : ℝ}
    (h : Synthesizes N U ε B) (hB : B ≤ B') : Synthesizes N U ε B' := by
  obtain ⟨n, A, T, i1, i2, i3, i4, c, V, h1, h2, h3, h4, h5⟩ := h
  exact ⟨n, A, T, i1, i2, i3, i4, c, V, h1, h2, h3, h4.trans hB, h5.trans hB⟩

/-- The coherently selected family `∑ₓ |x⟩⟨x| ⊗ W x`: label wires `Fin L`, target wires `R`. -/
def selectOp {L : ℕ} {R : Type*} [Fintype R] [DecidableEq R] (W : Bits (Fin L) → Op R) :
    Op (Fin L ⊕ R) :=
  Matrix.of fun z z' =>
    if z ∘ Sum.inl = z' ∘ Sum.inl then W (z ∘ Sum.inl) (z ∘ Sum.inr) (z' ∘ Sum.inr) else 0

/-! ### The graded witness -/

/-- **The circuit witness of the graded construction** for the target `U` at error `ε`. -/
structure GradedWitness (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) where
  /-- Number of data qubits. -/
  n : ℕ
  /-- Persistent work wires (signal, flags, grades, timestamps, coins, …). -/
  A : Type
  /-- Temporary wires (scratch, indicators, prepared resources). -/
  T : Type
  [instFA : Fintype A]
  [instDA : DecidableEq A]
  [instFT : Fintype T]
  [instDT : DecidableEq T]
  /-- The finite adaptive circuit. -/
  circ : Circ ((Fin n ⊕ A) ⊕ T)
  /-- Its logical unitary on data and persistent work. -/
  V : Op (Fin n ⊕ A)
  dim_le : N ≤ 2 ^ n
  /-- **Corrected action on every measurement record**: each complete record acts as `γ_h V`. -/
  records : Implements circ (cleanEmb (Fin n ⊕ A) T) V
  /-- Full-output diamond-norm error. -/
  diamond : DiamondLE (V * dataEmb N n A) (dataEmb N n A * U) ε

attribute [instance] GradedWitness.instFA GradedWitness.instDA GradedWitness.instFT
  GradedWitness.instDT

namespace GradedWitness

variable {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ} (w : GradedWitness N U ε)

/-- **The actual clean block** of the witness on the data. -/
noncomputable def block : Matrix (Fin N) (Fin N) ℂ :=
  (dataEmb N w.n w.A)ᴴ * w.V * dataEmb N w.n w.A

/-- **The worst-record non-Clifford count.** -/
def tcount : ℕ := w.circ.tcount

/-- **The peak live width** (every wire is live for the whole circuit in this model). -/
def width : ℕ := Fintype.card ((Fin w.n ⊕ w.A) ⊕ w.T)

/-- A graded witness with counted resources is a synthesis certificate. -/
theorem synthesizes {B : ℝ} (hT : (w.tcount : ℝ) ≤ B) (hW : (w.width : ℝ) ≤ B) :
    Synthesizes N U ε B :=
  ⟨w.n, w.A, w.T, inferInstance, inferInstance, inferInstance, inferInstance, w.circ, w.V,
    w.dim_le, w.records, w.diamond, hT, hW⟩

end GradedWitness

/-- **The graded witness for Theorem 1.1 of the cubic notes**: for `N ≥ 2`, unitary targets and `0 < ε ≤ 1/2`, one constant bounds the counted resources of
the graded witness. -/
def GradedUniformStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ w : GradedWitness N U ε,
      (w.tcount : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
      (w.width : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε)

theorem uniform_of_graded (h : GradedUniformStatement) : UniformSynthesisStatement := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun N hN U hU ε h0 h1 => ?_⟩
  obtain ⟨w, hT, hW⟩ := h N hN U hU ε h0 h1
  exact w.synthesizes hT hW

end Graded
