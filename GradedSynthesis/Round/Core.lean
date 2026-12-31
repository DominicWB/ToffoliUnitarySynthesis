import GradedSynthesis.Round.Work

/-!
# The concrete scheme without the selection

`SchemeCore`: the fields of `Precision.ProgScheme` other than the coherent selection `select`.
`SelectFor K`: the `select` field for the denotation of `K`; `SchemeCore.toScheme` assembles a
`Precision.ProgScheme` from a core and its selection, and so `FixedAccuracyStatement`
(`fixedAccuracy_of_core`).

`concCore hB`: **the core of the auxiliary model** `ConcDesc` (`Round/Scheme.lean`),
conditional on Lemma 5.2 for its `exists_desc` field. Its descriptions admit every tree of unitary
bases, so `SelectFor (concCore hB)` asks too much and cannot hold (see `Round/Scheme.lean`); the
finite core `Round.finCore` (`Round/FinCore.lean`) replaces it on the route to Proposition 3.1.
Its fields:

* `work q = concWork q ≤ 200 · 2^q` (`concWork_le`);
* `Desc D = ConcDesc D`: a tree of unitary bases, the prescribed root target and a leaf draw;
* `unit = concUnit`: the program unitary relabelled to the interface's wires (the identity
  below `q = 4095`), unitary on the whole persistent space for every description
  (`concUnit_mem`);
* `exists_desc`: `conc_exists_desc`, from `BalancingStatement`.

`fixedAccuracy_of_balancing_select` remains a valid implication, but its hypothesis
`SelectFor (concCore hB)` is not satisfiable.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Round

open Precision

/-- The fields of `Precision.ProgScheme` other than the coherent selection. -/
structure SchemeCore : Type 1 where
  C : ℝ
  one_le_C : 1 ≤ C
  work : ℕ → ℕ
  work_le : ∀ q, (work q : ℝ) ≤ C * 2 ^ q
  Desc : ∀ (D : Type) [Fintype D] [DecidableEq D], Type
  unit : ∀ {D : Type} [Fintype D] [DecidableEq D],
    Desc D → Op (D ⊕ Fin (work (Fintype.card D)))
  unit_mem : ∀ {D : Type} [Fintype D] [DecidableEq D] (x : Desc D),
    unit x ∈ Matrix.unitaryGroup (Bits (D ⊕ Fin (work (Fintype.card D)))) ℂ
  exists_desc : ∀ (D : Type) [Fintype D] [DecidableEq D], 4095 ≤ Fintype.card D →
    ∀ A : Op D, ‖A‖ ≤ cRad → ∃ x : Desc D, ‖Precision.progBlock (unit x) - A‖ ≤ cRad / 4

/-- The `select` field of `Precision.ProgScheme` for the denotation of a core. -/
def SelectFor (K : SchemeCore) : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D], 4095 ≤ Fintype.card D →
    ∀ (L : ℕ) (xs : Bits (Fin L) → K.Desc D),
      ∃ (t : ℕ) (cs : Circ ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (K.work (Fintype.card D))))) ⊕ Fin t)),
        cs.Elem ∧
        Implements cs (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (K.work (Fintype.card D))))) (Fin t))
          (modeSelect fun y => K.unit (xs y)) ∧
        (cs.tofCount : ℝ) ≤ K.C * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (K.work (Fintype.card D))))) ⊕ Fin t) : ℝ) ≤
          K.C * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        ((t + cs.opCount : ℕ) : ℝ) ≤
          K.C * (((2 : ℝ) ^ Fintype.card D) ^ 2 * 2 ^ L /
            Real.logb 2 (2 + 2 ^ Fintype.card D * 2 ^ L))

/-- A core and its selection form a program scheme. -/
def SchemeCore.toScheme (K : SchemeCore) (hsel : SelectFor K) : ProgScheme where
  C := K.C
  one_le_C := K.one_le_C
  work := K.work
  work_le := K.work_le
  Desc := K.Desc
  unit := K.unit
  unit_mem := K.unit_mem
  exists_desc := K.exists_desc
  select := hsel

/-- **A core and its selection give `FixedAccuracyStatement` for approximation and global modes.** -/
theorem fixedAccuracy_of_core (K : SchemeCore) (hsel : SelectFor K) : FixedAccuracyStatement :=
  fixedAccuracy_of_scheme (K.toScheme hsel)

/-- **The core of the auxiliary model** `ConcDesc`, conditional on Lemma 5.2 for its `exists_desc`
field. Its selection `SelectFor (concCore hB)` cannot hold, since its descriptions admit every tree
of unitary bases; `Round.finCore` is the core on the route to Proposition 3.1. -/
noncomputable def concCore (hB : BalancingStatement) : SchemeCore where
  C := 200
  one_le_C := by norm_num
  work := concWork
  work_le := concWork_le
  Desc := fun D _ _ => ConcDesc D
  unit := fun x => concUnit x
  unit_mem := fun x => concUnit_mem x
  exists_desc := fun D _ _ hl A hA => conc_exists_desc hB D hl A hA

/-- A valid implication for the auxiliary model: Lemma 5.2 and the selection field for its
denotation give `FixedAccuracyStatement`. The hypothesis `SelectFor (concCore hB)` is not
satisfiable; use `Round.fixedAccuracy_of_finite` or `Round.fixedAccuracy_of_balancing_finite`. -/
theorem fixedAccuracy_of_balancing_select (hB : BalancingStatement)
    (hsel : SelectFor (concCore hB)) : FixedAccuracyStatement :=
  fixedAccuracy_of_core (concCore hB) hsel

end Round

end Graded
