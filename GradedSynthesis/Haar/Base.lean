import GradedSynthesis.Semantics.Control
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Haar measure on `U(z)` and the two-qubit Clifford+T alphabet (definitions)

These definitions are shared by the published inputs to the balancing lemma of the construction with
a cubic amplification step (docs/CUBIC_CONSTRUCTION.md) in `Haar/Axioms.lean`, the Haar moment
estimates in `Haar/Moment.lean`, and the proof of density of the Clifford+T alphabet in
`Haar/CTUniversal.lean`. Nothing here is an axiom.

* `UGrp z`: the unitary group as a type, with the Borel σ-algebra of its subspace topology; it is
  compact (`isCompact_unitaryGroup`). `IsHaarProb μ`: a probability measure invariant under left
  and right multiplication (by uniqueness of Haar measure on a compact group this is *the* Haar
  probability measure); `haar_exists` (proved from Mathlib's `MeasureTheory.Measure.haarMeasure`).
* `ctWord`, `ctGate`: the determinant-normalised two-qubit Clifford+T alphabet (library gates times
  unimodular scalars), with determinant one (`ctGate_mem`), inverse pairs (`ctGate_inv`), algebraic
  entries (`ctGate_algebraic`) and injectivity (`ctGate_injective`).
-/

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker

namespace Graded

/-! ### Haar measure on `U(z)` -/

section Haar

/-- The unitary group `U(z)` as a type. -/
abbrev UGrp (z : Type) [Fintype z] [DecidableEq z] : Type := ↥(Matrix.unitaryGroup z ℂ)

variable {z : Type} [Fintype z] [DecidableEq z]

/-- The Borel σ-algebra of the subspace topology. -/
noncomputable instance instMeasurableSpaceUGrp : MeasurableSpace (UGrp z) := borel _

instance instBorelSpaceUGrp : BorelSpace (UGrp z) := ⟨rfl⟩

/-- `U(z)` is compact: closed, with entries of modulus at most one. -/
lemma isCompact_unitaryGroup : IsCompact (Matrix.unitaryGroup z ℂ : Set (Matrix z z ℂ)) := by
  have hc : IsCompact (Set.pi Set.univ fun _ : z =>
      Set.pi Set.univ fun _ : z => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hcl : IsClosed (Matrix.unitaryGroup z ℂ : Set (Matrix z z ℂ)) := by
    have e : (Matrix.unitaryGroup z ℂ : Set (Matrix z z ℂ)) =
        {U | Uᴴ * U = 1} ∩ {U | U * Uᴴ = 1} := by
      ext U
      simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hU
        exact ⟨(Matrix.mem_unitaryGroup_iff').1 hU, (Matrix.mem_unitaryGroup_iff).1 hU⟩
      · intro hU
        exact (Matrix.mem_unitaryGroup_iff).2 hU.2
    rw [e]
    exact (isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
      continuous_const).inter
      (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const)
  refine hc.of_isClosed_subset hcl ?_
  intro U hU
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  intro i j
  exact entry_norm_bound_of_unitary hU i j

instance instCompactSpaceUGrp : CompactSpace (UGrp z) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup

/-- **A Haar probability measure on `U(z)`**: invariant under left and right multiplication. -/
structure IsHaarProb (μ : Measure (UGrp z)) : Prop where
  prob : IsProbabilityMeasure μ
  left : μ.IsMulLeftInvariant
  right : μ.IsMulRightInvariant

/-- Existence of the Haar probability measure on the compact group `U(z)` (Mathlib's
`MeasureTheory.Measure.haarMeasure`, normalised on the whole group). -/
theorem haar_exists (z : Type) [Fintype z] [DecidableEq z] :
    ∃ μ : Measure (UGrp z), IsHaarProb μ := by
  let μ : Measure (UGrp z) := Measure.haarMeasure ⊤
  have hprob : IsProbabilityMeasure μ := by
    constructor
    have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (UGrp z)))
    simpa using this
  refine ⟨μ, hprob, inferInstance, ?_⟩
  constructor
  intro g
  have h1 := Measure.map_right_mul_eq_modularCharacterFun_smul μ g
  have h2 : (Measure.map (· * g) μ) Set.univ = 1 := by
    rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ]
    simp
  rw [h1] at h2
  simp only [Measure.smul_apply, measure_univ] at h2
  rw [ENNReal.smul_def, smul_eq_mul, mul_one] at h2
  have h3 : Measure.modularCharacterFun g = 1 := by
    exact_mod_cast h2
  rw [h1, h3, one_smul]

end Haar

/-! ### The determinant-normalised two-qubit Clifford+T alphabet -/

section Alphabet

/-- The alphabet as (scalar, library word on `Fin 2`): the identity, `H` on either wire,
`e^{∓iπ/8} T^{±1}` on either wire, `e^{±iπ/4} CNOT` in both directions. Every element has
determinant one; inverses have inverse scalars. -/
noncomputable def ctWord : Fin 11 → ℂ × List (Gate (Fin 2)) :=
  ![(1, []), (1, [Gate.h 0]), (1, [Gate.h 1]),
    (Complex.exp (((-(Real.pi / 8)) : ℝ) * Complex.I), [Gate.t 0]),
    (Complex.exp (((-(Real.pi / 8)) : ℝ) * Complex.I), [Gate.t 1]),
    (Complex.exp (((Real.pi / 8) : ℝ) * Complex.I), [Gate.tdg 0]),
    (Complex.exp (((Real.pi / 8) : ℝ) * Complex.I), [Gate.tdg 1]),
    (Complex.exp (((Real.pi / 4) : ℝ) * Complex.I), [Gate.cnot 0 1]),
    (Complex.exp (((-(Real.pi / 4)) : ℝ) * Complex.I), [Gate.cnot 0 1]),
    (Complex.exp (((Real.pi / 4) : ℝ) * Complex.I), [Gate.cnot 1 0]),
    (Complex.exp (((-(Real.pi / 4)) : ℝ) * Complex.I), [Gate.cnot 1 0])]

/-- The matrices of the alphabet. -/
noncomputable def ctGate (i : Fin 11) : Op (Fin 2) := (ctWord i).1 • Circ.listOp (ctWord i).2

namespace CTAlph

/-! ### Two-qubit basis states -/

lemma bits2_eq (x : Bits (Fin 2)) : x = ![x 0, x 1] := by
  funext k; fin_cases k <;> rfl

lemma bits2_ext {x y : Bits (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext k; fin_cases k
  · exact h0
  · exact h1

lemma listOp_single (g : Gate (Fin 2)) : Circ.listOp [g] = g.op := by
  simp [Circ.listOp]

lemma ctGate_eq (i : Fin 11) : ctGate i = (ctWord i).1 • Circ.listOp (ctWord i).2 := rfl

/-- Phases `exp(θ i)`. -/
lemma norm_expI (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

lemma star_expI (θ : ℝ) :
    star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
  change (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

lemma expI_pow4 (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) ^ 4 = Complex.exp (((4 * θ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma expI_mul (θ φ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma im_expI (θ : ℝ) : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ :=
  Complex.exp_ofReal_mul_I_im θ


/-! ### Determinants of the library gates on two qubits -/

lemma update0_iff (x y : Bits (Fin 2)) : x = Function.update y 0 (x 0) ↔ x 1 = y 1 := by
  constructor
  · intro h
    have := congrFun h 1
    simpa using this
  · intro h
    refine bits2_ext (by simp) ?_
    simp [h]

lemma update1_iff (x y : Bits (Fin 2)) : x = Function.update y 1 (x 1) ↔ x 0 = y 0 := by
  constructor
  · intro h
    have := congrFun h 0
    simpa using this
  · intro h
    refine bits2_ext ?_ (by simp)
    simp [h]

/-- Bits of two qubits as pairs. -/
def e2 : Bits (Fin 2) ≃ Bool × Bool := finTwoArrowEquiv Bool

lemma reindex_oneQ0 (g : Matrix Bool Bool ℂ) :
    Matrix.reindex e2 e2 (oneQ (0 : Fin 2) g) = g ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    oneQ_apply, Matrix.one_apply]
  have hs : ∀ u v : Bool, e2.symm (u, v) = ![u, v] := fun u v => by
    funext k; fin_cases k <;> rfl
  rw [hs, hs]
  by_cases h : b = b'
  · rw [if_pos ((update0_iff _ _).2 (by simpa using h))]
    simp [h]
  · rw [if_neg (fun h' => h (by simpa using (update0_iff _ _).1 h'))]
    simp [h]

lemma reindex_oneQ1 (g : Matrix Bool Bool ℂ) :
    Matrix.reindex e2 e2 (oneQ (1 : Fin 2) g) = (1 : Matrix Bool Bool ℂ) ⊗ₖ g := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    oneQ_apply, Matrix.one_apply]
  have hs : ∀ u v : Bool, e2.symm (u, v) = ![u, v] := fun u v => by
    funext k; fin_cases k <;> rfl
  rw [hs, hs]
  by_cases h : a = a'
  · rw [if_pos ((update1_iff _ _).2 (by simpa using h))]
    simp [h]
  · rw [if_neg (fun h' => h (by simpa using (update1_iff _ _).1 h'))]
    simp [h]

lemma det_hadamard_sq : hadamardMat.det ^ 2 = 1 := by
  rw [sq, ← Matrix.det_mul, hadamardMat_mul_self, Matrix.det_one]

lemma det_oneQ_had (i : Fin 2) : (oneQ i hadamardMat).det = 1 := by
  rw [← Matrix.det_reindex_self e2]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [reindex_oneQ0, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
    simpa using det_hadamard_sq
  · simp only [Fin.mk_one]
    rw [reindex_oneQ1, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
    simpa using det_hadamard_sq

lemma prod_bits2 (f : Bits (Fin 2) → ℂ) :
    ∏ x, f x = f ![false, false] * f ![false, true] * (f ![true, false] * f ![true, true]) := by
  rw [← e2.symm.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool,
    Fintype.prod_bool]
  have hs : ∀ u v : Bool, e2.symm (u, v) = ![u, v] := fun u v => by
    funext k; fin_cases k <;> rfl
  simp only [hs]
  ring

lemma det_phase (i : Fin 2) (ω : ℂ) : (mono id (phaseOn i ω) : Op (Fin 2)).det = ω ^ 2 := by
  rw [mono_id_eq_diagonal, Matrix.det_diagonal, prod_bits2]
  fin_cases i <;> simp [phaseOn] <;> ring

lemma card_bits2 : Fintype.card (Bits (Fin 2)) = 4 := by simp


lemma cnot01_eq (x : Bits (Fin 2)) :
    cnotFun (0 : Fin 2) 1 x = Equiv.swap ![true, false] ![true, true] x := by
  revert x; decide

lemma cnot10_eq (x : Bits (Fin 2)) :
    cnotFun (1 : Fin 2) 0 x = Equiv.swap ![false, true] ![true, true] x := by
  revert x; decide

lemma mono_swap (u v : Bits (Fin 2)) (f : Bits (Fin 2) → Bits (Fin 2))
    (hf : ∀ x, f x = Equiv.swap u v x) :
    (mono f (fun _ => (1 : ℂ)) : Op (Fin 2)) = (Equiv.swap u v).permMatrix ℂ := by
  ext a b
  rw [mono_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hf]
  simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases h : a = Equiv.swap u v b
  · rw [if_pos h, if_pos (by rw [h, Equiv.swap_apply_self])]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h', Equiv.swap_apply_self]))]

lemma det_cnot01 : (Gate.cnot (0 : Fin 2) 1).op.det = -1 := by
  rw [Gate.op_eq_mono _ rfl]
  rw [show (Gate.cnot (0 : Fin 2) 1).ph = fun _ => (1 : ℂ) from rfl]
  rw [mono_swap _ _ (Gate.cnot (0 : Fin 2) 1).fn cnot01_eq, Matrix.det_permutation, Equiv.Perm.sign_swap (by decide)]
  simp

lemma det_cnot10 : (Gate.cnot (1 : Fin 2) 0).op.det = -1 := by
  rw [Gate.op_eq_mono _ rfl]
  rw [show (Gate.cnot (1 : Fin 2) 0).ph = fun _ => (1 : ℂ) from rfl]
  rw [mono_swap _ _ (Gate.cnot (1 : Fin 2) 0).fn cnot10_eq, Matrix.det_permutation, Equiv.Perm.sign_swap (by decide)]
  simp


/-! ### Phases -/

lemma expI_eq_of (θ : ℝ) (w : ℂ) (h : (θ : ℂ) * Complex.I = w) :
    Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp w := by rw [h]

lemma exp_pi_div_two_I : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  have := Complex.exp_pi_div_two_mul_I
  convert this using 2; push_cast; ring

lemma exp_neg_pi_div_two_I :
    Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  have := Complex.exp_neg_pi_div_two_mul_I
  convert this using 2; push_cast; ring

lemma exp_pi_I' : Complex.exp (((Real.pi : ℝ) : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I

lemma exp_neg_pi_I' : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
  rw [show (((-Real.pi : ℝ) : ℂ) * Complex.I) = -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

lemma omega8_sq : omega8 ^ 2 = Complex.I := by
  unfold omega8
  rw [← Complex.exp_nat_mul]
  convert exp_pi_div_two_I using 2
  push_cast; ring

lemma omega8inv_sq : omega8inv ^ 2 = -Complex.I := by
  unfold omega8inv
  rw [← Complex.exp_nat_mul]
  convert exp_neg_pi_div_two_I using 2
  push_cast; ring

lemma star_omega8 : star omega8 = omega8inv := by
  unfold omega8 omega8inv; rw [star_expI]

lemma star_omega8inv : star omega8inv = omega8 := by
  unfold omega8 omega8inv; rw [star_expI]; simp

/-! ### Special unitarity -/

lemma smul_mem_unitaryGroup' {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : ‖c‖ = 1)
    {U : Op ι} (hU : U ∈ Matrix.unitaryGroup (Bits ι) ℂ) :
    c • U ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  rw [star_smul, smul_mul_smul_comm, hU, star_mul_self_of_norm_eq_one hc, one_smul]

noncomputable abbrev cexp (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

lemma listOp_mem (w : List (Gate (Fin 2))) :
    Circ.listOp w ∈ Matrix.unitaryGroup (Bits (Fin 2)) ℂ := by
  induction w with
  | nil => exact one_mem _
  | cons g gs ih => exact mul_mem ih g.op_mem_unitaryGroup

lemma ct_su {c : ℂ} (hc : ‖c‖ = 1) {U : Op (Fin 2)} (hU : U ∈ Matrix.unitaryGroup (Bits (Fin 2)) ℂ)
    (hdet : c ^ 4 * U.det = 1) : c • U ∈ Matrix.specialUnitaryGroup (Bits (Fin 2)) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨smul_mem_unitaryGroup' hc hU, ?_⟩
  rw [Matrix.det_smul, card_bits2, hdet]

lemma ctGate_0 : ctGate 0 = 1 := by simp [ctGate, ctWord, Circ.listOp]
lemma ctGate_1 : ctGate 1 = (Gate.h (0 : Fin 2)).op := by simp [ctGate, ctWord, Circ.listOp]
lemma ctGate_2 : ctGate 2 = (Gate.h (1 : Fin 2)).op := by simp [ctGate, ctWord, Circ.listOp]
lemma ctGate_3 : ctGate 3 = cexp (-(Real.pi / 8)) • (Gate.t (0 : Fin 2)).op := by
  rw [ctGate, show ctWord 3 = (cexp (-(Real.pi / 8)), [Gate.t (0 : Fin 2)]) from rfl, listOp_single]
lemma ctGate_4 : ctGate 4 = cexp (-(Real.pi / 8)) • (Gate.t (1 : Fin 2)).op := by
  rw [ctGate, show ctWord 4 = (cexp (-(Real.pi / 8)), [Gate.t (1 : Fin 2)]) from rfl, listOp_single]
lemma ctGate_5 : ctGate 5 = cexp (Real.pi / 8) • (Gate.tdg (0 : Fin 2)).op := by
  rw [ctGate, show ctWord 5 = (cexp (Real.pi / 8), [Gate.tdg (0 : Fin 2)]) from rfl, listOp_single]
lemma ctGate_6 : ctGate 6 = cexp (Real.pi / 8) • (Gate.tdg (1 : Fin 2)).op := by
  rw [ctGate, show ctWord 6 = (cexp (Real.pi / 8), [Gate.tdg (1 : Fin 2)]) from rfl, listOp_single]
lemma ctGate_7 : ctGate 7 = cexp (Real.pi / 4) • (Gate.cnot (0 : Fin 2) 1).op := by
  rw [ctGate, show ctWord 7 = (cexp (Real.pi / 4), [Gate.cnot (0 : Fin 2) 1]) from rfl, listOp_single]
lemma ctGate_8 : ctGate 8 = cexp (-(Real.pi / 4)) • (Gate.cnot (0 : Fin 2) 1).op := by
  rw [ctGate, show ctWord 8 = (cexp (-(Real.pi / 4)), [Gate.cnot (0 : Fin 2) 1]) from rfl, listOp_single]
lemma ctGate_9 : ctGate 9 = cexp (Real.pi / 4) • (Gate.cnot (1 : Fin 2) 0).op := by
  rw [ctGate, show ctWord 9 = (cexp (Real.pi / 4), [Gate.cnot (1 : Fin 2) 0]) from rfl, listOp_single]
lemma ctGate_10 : ctGate 10 = cexp (-(Real.pi / 4)) • (Gate.cnot (1 : Fin 2) 0).op := by
  rw [ctGate, show ctWord 10 = (cexp (-(Real.pi / 4)), [Gate.cnot (1 : Fin 2) 0]) from rfl, listOp_single]

lemma t_op (i : Fin 2) : (Gate.t i).op = mono id (phaseOn i omega8) := Gate.op_eq_mono _ rfl
lemma tdg_op (i : Fin 2) : (Gate.tdg i).op = mono id (phaseOn i omega8inv) := Gate.op_eq_mono _ rfl
lemma cnot_op (c t : Fin 2) : (Gate.cnot c t).op = mono (cnotFun c t) (fun _ => 1) :=
  Gate.op_eq_mono _ rfl

lemma det_t (i : Fin 2) : (Gate.t i).op.det = Complex.I := by
  rw [t_op, det_phase, omega8_sq]
lemma det_tdg (i : Fin 2) : (Gate.tdg i).op.det = -Complex.I := by
  rw [tdg_op, det_phase, omega8inv_sq]

lemma su_h (i : Fin 2) : (Gate.h i).op ∈ Matrix.specialUnitaryGroup (Bits (Fin 2)) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  exact ⟨Gate.op_mem_unitaryGroup _, by rw [Gate.op_h, det_oneQ_had]⟩

lemma ctGate_mem' (i : Fin 11) : ctGate i ∈ Matrix.specialUnitaryGroup (Bits (Fin 2)) ℂ := by
  fin_cases i
  · exact (show ctGate 0 ∈ _ by rw [ctGate_0]; exact one_mem _)
  · exact (show ctGate 1 ∈ _ by rw [ctGate_1]; exact su_h 0)
  · exact (show ctGate 2 ∈ _ by rw [ctGate_2]; exact su_h 1)
  · exact (show ctGate 3 ∈ _ by
      rw [ctGate_3]
      refine ct_su (norm_expI _) (Gate.op_mem_unitaryGroup _) ?_
      rw [det_t, expI_pow4, show (4 * -(Real.pi / 8) : ℝ) = -(Real.pi / 2) by ring,
        exp_neg_pi_div_two_I]; simp)
  · exact (show ctGate 4 ∈ _ by
      rw [ctGate_4]
      refine ct_su (norm_expI _) (Gate.op_mem_unitaryGroup _) ?_
      rw [det_t, expI_pow4, show (4 * -(Real.pi / 8) : ℝ) = -(Real.pi / 2) by ring,
        exp_neg_pi_div_two_I]; simp)
  · exact (show ctGate 5 ∈ _ by
      rw [ctGate_5]
      refine ct_su (norm_expI _) (Gate.op_mem_unitaryGroup _) ?_
      rw [det_tdg, expI_pow4, show (4 * (Real.pi / 8) : ℝ) = Real.pi / 2 by ring,
        exp_pi_div_two_I]; simp)
  · exact (show ctGate 6 ∈ _ by
      rw [ctGate_6]
      refine ct_su (norm_expI _) (Gate.op_mem_unitaryGroup _) ?_
      rw [det_tdg, expI_pow4, show (4 * (Real.pi / 8) : ℝ) = Real.pi / 2 by ring,
        exp_pi_div_two_I]; simp)
  · exact (show ctGate 7 ∈ _ by
      rw [ctGate_7]
      refine ct_su (norm_expI _) (Gate.op_mem_unitaryGroup _) ?_
      rw [det_cnot01, expI_pow4, show (4 * (Real.pi / 4) : ℝ) = Real.pi by ring, exp_pi_I']
      simp)
  · exact (show ctGate 8 ∈ _ by
      rw [ctGate_8]
      refine ct_su (norm_expI _) (Gate.op_mem_unitaryGroup _) ?_
      rw [det_cnot01, expI_pow4, show (4 * -(Real.pi / 4) : ℝ) = -Real.pi by ring, exp_neg_pi_I']
      simp)
  · exact (show ctGate 9 ∈ _ by
      rw [ctGate_9]
      refine ct_su (norm_expI _) (Gate.op_mem_unitaryGroup _) ?_
      rw [det_cnot10, expI_pow4, show (4 * (Real.pi / 4) : ℝ) = Real.pi by ring, exp_pi_I']
      simp)
  · exact (show ctGate 10 ∈ _ by
      rw [ctGate_10]
      refine ct_su (norm_expI _) (Gate.op_mem_unitaryGroup _) ?_
      rw [det_cnot10, expI_pow4, show (4 * -(Real.pi / 4) : ℝ) = -Real.pi by ring, exp_neg_pi_I']
      simp)


/-! ### Inverse pairs -/

lemma hadamardMat_conjT : hadamardMatᴴ = hadamardMat := by
  ext a b
  simp only [conjTranspose_apply, hadamardMat, Matrix.of_apply]
  cases a <;> cases b <;> simp [star_invSqrt2]

lemma h_op_conjT (i : Fin 2) : (Gate.h i).opᴴ = (Gate.h i).op := by
  rw [Gate.op_h, oneQ_conjTranspose, hadamardMat_conjT]

lemma conjT_mono_id {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : Bits ι → ℂ) :
    (mono id θ : Op ι)ᴴ = mono id (fun x => star (θ x)) := by
  ext a b
  rw [conjTranspose_apply, mono_apply, mono_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg (fun h' => h (by simpa using h'.symm)), if_neg (by simpa using h), star_zero]

lemma star_phaseOn {ι : Type*} (i : ι) (ω : ℂ) (x : Bits ι) :
    star (phaseOn i ω x) = phaseOn i (star ω) x := by
  unfold phaseOn; split_ifs <;> simp

lemma t_op_conjT (i : Fin 2) : (Gate.t i).opᴴ = (Gate.tdg i).op := by
  rw [t_op, tdg_op, conjT_mono_id]
  simp only [star_phaseOn, star_omega8]

lemma tdg_op_conjT (i : Fin 2) : (Gate.tdg i).opᴴ = (Gate.t i).op := by
  rw [t_op, tdg_op, conjT_mono_id]
  simp only [star_phaseOn, star_omega8inv]

lemma cnot_op_conjT (c t : Fin 2) : (Gate.cnot c t).opᴴ = (Gate.cnot c t).op := by
  ext a b
  rw [conjTranspose_apply, cnot_op, mono_apply, mono_apply]
  have hinv := cnotFun_involutive c t
  by_cases h : a = cnotFun c t b
  · rw [if_pos h, if_pos (by rw [h, hinv]), star_one]
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', hinv])), star_zero]

lemma star_cexp (θ : ℝ) : star (cexp θ) = cexp (-θ) := star_expI θ

lemma ctGate_inv' (i : Fin 11) : ∃ j, ctGate j = (ctGate i)ᴴ := by
  fin_cases i
  · exact ⟨0, (show ctGate 0 = (ctGate 0)ᴴ by rw [ctGate_0, conjTranspose_one])⟩
  · exact ⟨1, (show ctGate 1 = (ctGate 1)ᴴ by rw [ctGate_1, h_op_conjT])⟩
  · exact ⟨2, (show ctGate 2 = (ctGate 2)ᴴ by rw [ctGate_2, h_op_conjT])⟩
  · exact ⟨5, (show ctGate 5 = (ctGate 3)ᴴ by
      rw [ctGate_5, ctGate_3, conjTranspose_smul, star_cexp, t_op_conjT, neg_neg])⟩
  · exact ⟨6, (show ctGate 6 = (ctGate 4)ᴴ by
      rw [ctGate_6, ctGate_4, conjTranspose_smul, star_cexp, t_op_conjT, neg_neg])⟩
  · exact ⟨3, (show ctGate 3 = (ctGate 5)ᴴ by
      rw [ctGate_5, ctGate_3, conjTranspose_smul, star_cexp, tdg_op_conjT])⟩
  · exact ⟨4, (show ctGate 4 = (ctGate 6)ᴴ by
      rw [ctGate_6, ctGate_4, conjTranspose_smul, star_cexp, tdg_op_conjT])⟩
  · exact ⟨8, (show ctGate 8 = (ctGate 7)ᴴ by
      rw [ctGate_8, ctGate_7, conjTranspose_smul, star_cexp, cnot_op_conjT])⟩
  · exact ⟨7, (show ctGate 7 = (ctGate 8)ᴴ by
      rw [ctGate_8, ctGate_7, conjTranspose_smul, star_cexp, cnot_op_conjT, neg_neg])⟩
  · exact ⟨10, (show ctGate 10 = (ctGate 9)ᴴ by
      rw [ctGate_10, ctGate_9, conjTranspose_smul, star_cexp, cnot_op_conjT])⟩
  · exact ⟨9, (show ctGate 9 = (ctGate 10)ᴴ by
      rw [ctGate_10, ctGate_9, conjTranspose_smul, star_cexp, cnot_op_conjT, neg_neg])⟩

/-! ### Algebraic entries -/

lemma alg_of_pow_one {x : ℂ} {n : ℕ} (hn : 0 < n) (h : x ^ n = 1) : IsAlgebraic ℚ x :=
  IsAlgebraic.of_pow hn (by rw [h]; exact isAlgebraic_one)

lemma alg_cexp (θ : ℝ) (m : ℤ) (h : 16 * θ = 2 * Real.pi * m) : IsAlgebraic ℚ (cexp θ) := by
  refine alg_of_pow_one (n := 16) (by norm_num) ?_
  rw [cexp, ← Complex.exp_nat_mul]
  have e : ((16 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    have : ((16 * θ : ℝ) : ℂ) = ((2 * Real.pi * m : ℝ) : ℂ) := by rw [h]
    push_cast at this
    linear_combination Complex.I * this
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

lemma alg_I : IsAlgebraic ℚ Complex.I :=
  alg_of_pow_one (n := 4) (by norm_num) (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp)

lemma alg_omega8 : IsAlgebraic ℚ omega8 := alg_cexp (Real.pi / 4) 2 (by push_cast; ring)
lemma alg_omega8inv : IsAlgebraic ℚ omega8inv := alg_cexp (-(Real.pi / 4)) (-2) (by push_cast; ring)

lemma alg_invSqrt2 : IsAlgebraic ℚ invSqrt2 := by
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
  rw [sq, invSqrt2_mul_self]
  have : (1 / 2 : ℂ) = algebraMap ℚ ℂ (1 / 2) := by simp
  rw [this]
  exact isAlgebraic_algebraMap _

lemma alg_ite {p : Prop} [Decidable p] {a : ℂ} (ha : IsAlgebraic ℚ a) :
    IsAlgebraic ℚ (if p then a else 0) := by
  split_ifs
  · exact ha
  · exact isAlgebraic_zero

lemma alg_gate_entry (g : Gate (Fin 2)) (x y : Bits (Fin 2)) : IsAlgebraic ℚ (g.op x y) := by
  by_cases hg : g.isH = true
  · cases g with
    | h i =>
      rw [Gate.op_h, oneQ_apply]
      refine alg_ite ?_
      simp only [hadamardMat, Matrix.of_apply]
      split_ifs
      · exact alg_invSqrt2.neg
      · exact alg_invSqrt2
    | _ => simp [Gate.isH] at hg
  · rw [Gate.op_eq_mono _ (by simpa using hg), mono_apply]
    refine alg_ite ?_
    cases g <;> simp only [Gate.ph, phaseOn, czPhase] <;> (try split_ifs) <;>
      first
      | exact isAlgebraic_one
      | exact isAlgebraic_one.neg
      | exact alg_I
      | exact alg_I.neg
      | exact alg_omega8
      | exact alg_omega8inv

lemma alg_listOp (w : List (Gate (Fin 2))) (hw : w.length ≤ 1) (x y : Bits (Fin 2)) :
    IsAlgebraic ℚ (Circ.listOp w x y) := by
  rcases w with _ | ⟨g, _ | ⟨g', w⟩⟩
  · simp only [Circ.listOp, Matrix.one_apply]
    exact alg_ite isAlgebraic_one
  · rw [listOp_single]; exact alg_gate_entry g x y
  · simp at hw

lemma ctGate_algebraic' (i : Fin 11) (x y : Bits (Fin 2)) : IsAlgebraic ℚ (ctGate i x y) := by
  rw [ctGate, Matrix.smul_apply, smul_eq_mul]
  refine IsAlgebraic.mul ?_ (alg_listOp _ ?_ x y)
  · fin_cases i
    · exact isAlgebraic_one
    · exact isAlgebraic_one
    · exact isAlgebraic_one
    · exact alg_cexp _ (-1) (by push_cast; ring)
    · exact alg_cexp _ (-1) (by push_cast; ring)
    · exact alg_cexp _ 1 (by push_cast; ring)
    · exact alg_cexp _ 1 (by push_cast; ring)
    · exact alg_cexp _ 2 (by push_cast; ring)
    · exact alg_cexp _ (-2) (by push_cast; ring)
    · exact alg_cexp _ 2 (by push_cast; ring)
    · exact alg_cexp _ (-2) (by push_cast; ring)
  · fin_cases i <;> simp [ctWord]


/-! ### Injectivity -/

/-- A left inverse of the alphabet, reading a few entries. -/
noncomputable def decode (M : Op (Fin 2)) : Fin 11 := by
  classical
  exact
  if M ![true, false] ![false, false] ≠ 0 then 1
  else if M ![false, true] ![false, false] ≠ 0 then 2
  else if M ![true, true] ![true, false] ≠ 0 then
    (if 0 < (M ![false, false] ![false, false]).im then 7 else 8)
  else if M ![true, true] ![false, true] ≠ 0 then
    (if 0 < (M ![false, false] ![false, false]).im then 9 else 10)
  else if (M ![false, false] ![false, false]).im = 0 then 0
  else if (M ![false, false] ![false, false]).im < 0 then
    (if 0 < (M ![true, false] ![true, false]).im then 3 else 4)
  else (if (M ![true, false] ![true, false]).im < 0 then 5 else 6)

lemma cexp_ne_zero (θ : ℝ) : cexp θ ≠ 0 := Complex.exp_ne_zero _

lemma im_cexp (θ : ℝ) : (cexp θ).im = Real.sin θ := im_expI θ

lemma sin_pi8_pos : 0 < Real.sin (Real.pi / 8) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

lemma sin_pi4_pos : 0 < Real.sin (Real.pi / 4) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

lemma invSqrt2_ne_zero : invSqrt2 ≠ 0 := by
  intro h
  have := invSqrt2_mul_self
  rw [h, zero_mul] at this
  norm_num at this

lemma cexp_mul_cexp (θ φ : ℝ) : cexp θ * cexp φ = cexp (θ + φ) := expI_mul θ φ

lemma omega8_eq_cexp : omega8 = cexp (Real.pi / 4) := rfl
lemma omega8inv_eq_cexp : omega8inv = cexp (-(Real.pi / 4)) := rfl

lemma decode_0 : decode (ctGate 0) = 0 := by
  rw [ctGate_0]; simp [decode, Matrix.one_apply]

lemma decode_1 : decode (ctGate 1) = 1 := by
  rw [ctGate_1, Gate.op_h]
  simp only [decode]
  rw [if_pos]
  rw [oneQ_apply]
  have : (![true, false] : Bits (Fin 2)) =
      Function.update ![false, false] 0 ((![true, false] : Bits (Fin 2)) 0) := by decide
  rw [if_pos this]
  simp [hadamardMat, invSqrt2_ne_zero]

lemma decode_2 : decode (ctGate 2) = 2 := by
  rw [ctGate_2, Gate.op_h]
  simp only [decode]
  have h1 : ¬ ((![true, false] : Bits (Fin 2)) =
      Function.update ![false, false] 1 ((![true, false] : Bits (Fin 2)) 1)) := by decide
  have h2 : (![false, true] : Bits (Fin 2)) =
      Function.update ![false, false] 1 ((![false, true] : Bits (Fin 2)) 1) := by decide
  rw [if_neg (by rw [oneQ_apply, if_neg h1]; simp), if_pos]
  rw [oneQ_apply, if_pos h2]
  simp [hadamardMat, invSqrt2_ne_zero]


lemma smul_mono_apply (c : ℂ) (f : Bits (Fin 2) → Bits (Fin 2)) (θ : Bits (Fin 2) → ℂ)
    (a b : Bits (Fin 2)) : (c • (mono f θ : Op (Fin 2))) a b = if a = f b then c * θ b else 0 := by
  rw [Matrix.smul_apply, mono_apply, smul_eq_mul]
  split_ifs <;> simp

lemma decode_3 : decode (ctGate 3) = 3 := by
  rw [ctGate_3, t_op]
  simp (config := { decide := true }) only [decode, smul_mono_apply, id, phaseOn, ne_eq,
    not_true_eq_false, if_false, if_true]
  have h1 : (cexp (-(Real.pi / 8)) * 1).im < 0 := by
    rw [mul_one, im_cexp, Real.sin_neg]; linarith [sin_pi8_pos]
  have h2 : 0 < (cexp (-(Real.pi / 8)) * omega8).im := by
    rw [omega8_eq_cexp, cexp_mul_cexp, im_cexp,
      show -(Real.pi / 8) + Real.pi / 4 = Real.pi / 8 by ring]
    exact sin_pi8_pos
  rw [if_neg h1.ne, if_pos h1, if_pos h2]


lemma decode_4 : decode (ctGate 4) = 4 := by
  rw [ctGate_4, t_op]
  simp (config := { decide := true }) only [decode, smul_mono_apply, id, phaseOn, ne_eq,
    not_true_eq_false, if_false, if_true]
  have h1 : (cexp (-(Real.pi / 8)) * 1).im < 0 := by
    rw [mul_one, im_cexp, Real.sin_neg]; linarith [sin_pi8_pos]
  rw [if_neg h1.ne, if_pos h1, if_neg (not_lt.2 h1.le)]

lemma decode_5 : decode (ctGate 5) = 5 := by
  rw [ctGate_5, tdg_op]
  simp (config := { decide := true }) only [decode, smul_mono_apply, id, phaseOn, ne_eq,
    not_true_eq_false, if_false, if_true]
  have h1 : 0 < (cexp (Real.pi / 8) * 1).im := by
    rw [mul_one, im_cexp]; exact sin_pi8_pos
  have h2 : (cexp (Real.pi / 8) * omega8inv).im < 0 := by
    rw [omega8inv_eq_cexp, cexp_mul_cexp, im_cexp,
      show Real.pi / 8 + -(Real.pi / 4) = -(Real.pi / 8) by ring, Real.sin_neg]
    linarith [sin_pi8_pos]
  rw [if_neg h1.ne', if_neg (not_lt.2 h1.le), if_pos h2]

lemma decode_6 : decode (ctGate 6) = 6 := by
  rw [ctGate_6, tdg_op]
  simp (config := { decide := true }) only [decode, smul_mono_apply, id, phaseOn, ne_eq,
    not_true_eq_false, if_false, if_true]
  have h1 : 0 < (cexp (Real.pi / 8) * 1).im := by
    rw [mul_one, im_cexp]; exact sin_pi8_pos
  rw [if_neg h1.ne', if_neg (not_lt.2 h1.le), if_neg (not_lt.2 h1.le)]

lemma decode_7 : decode (ctGate 7) = 7 := by
  rw [ctGate_7, cnot_op]
  simp (config := { decide := true }) only [decode, smul_mono_apply, ne_eq,
    not_true_eq_false, if_false, if_true, mul_one, cexp_ne_zero, not_false_eq_true]
  have h1 : 0 < (cexp (Real.pi / 4)).im := by rw [im_cexp]; exact sin_pi4_pos
  rw [if_pos h1]

lemma decode_8 : decode (ctGate 8) = 8 := by
  rw [ctGate_8, cnot_op]
  simp (config := { decide := true }) only [decode, smul_mono_apply, ne_eq,
    not_true_eq_false, if_false, if_true, mul_one, cexp_ne_zero, not_false_eq_true]
  have h1 : (cexp (-(Real.pi / 4))).im < 0 := by
    rw [im_cexp, Real.sin_neg]; linarith [sin_pi4_pos]
  rw [if_neg (not_lt.2 h1.le)]

lemma decode_9 : decode (ctGate 9) = 9 := by
  rw [ctGate_9, cnot_op]
  simp (config := { decide := true }) only [decode, smul_mono_apply, ne_eq,
    not_true_eq_false, if_false, if_true, mul_one, cexp_ne_zero, not_false_eq_true]
  have h1 : 0 < (cexp (Real.pi / 4)).im := by rw [im_cexp]; exact sin_pi4_pos
  rw [if_pos h1]

lemma decode_10 : decode (ctGate 10) = 10 := by
  rw [ctGate_10, cnot_op]
  simp (config := { decide := true }) only [decode, smul_mono_apply, ne_eq,
    not_true_eq_false, if_false, if_true, mul_one, cexp_ne_zero, not_false_eq_true]
  have h1 : (cexp (-(Real.pi / 4))).im < 0 := by
    rw [im_cexp, Real.sin_neg]; linarith [sin_pi4_pos]
  rw [if_neg (not_lt.2 h1.le)]

lemma decode_ctGate (i : Fin 11) : decode (ctGate i) = i := by
  fin_cases i
  · exact decode_0
  · exact decode_1
  · exact decode_2
  · exact decode_3
  · exact decode_4
  · exact decode_5
  · exact decode_6
  · exact decode_7
  · exact decode_8
  · exact decode_9
  · exact decode_10

lemma ctGate_injective' : Function.Injective ctGate := by
  intro i j h
  have := congrArg decode h
  rwa [decode_ctGate, decode_ctGate] at this


end CTAlph

lemma ctGate_injective : Function.Injective ctGate := CTAlph.ctGate_injective'

lemma ctGate_mem (i : Fin 11) : ctGate i ∈ Matrix.specialUnitaryGroup (Bits (Fin 2)) ℂ :=
  CTAlph.ctGate_mem' i

lemma ctGate_inv (i : Fin 11) : ∃ j, ctGate j = (ctGate i)ᴴ := CTAlph.ctGate_inv' i

lemma ctGate_algebraic (i : Fin 11) (x y : Bits (Fin 2)) : IsAlgebraic ℚ (ctGate i x y) :=
  CTAlph.ctGate_algebraic' i x y

namespace CTAlph

lemma list_prod_smul {α ι : Type} [Fintype ι] [DecidableEq ι] (l : List α) (c : α → ℂ)
    (M : α → Op ι) : (l.map fun x => c x • M x).prod = (l.map c).prod • (l.map M).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [smul_mul_smul_comm]

lemma norm_list_prod_eq_one {α : Type} (l : List α) (c : α → ℂ) (hc : ∀ x, ‖c x‖ = 1) :
    ‖(l.map c).prod‖ = 1 := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.prod_cons, norm_mul, hc a, ih]

lemma norm_ctWord (j : Fin 11) : ‖(ctWord j).1‖ = 1 := by
  fin_cases j <;> simp [ctWord, Complex.norm_exp]

end CTAlph

end Alphabet

end Graded
