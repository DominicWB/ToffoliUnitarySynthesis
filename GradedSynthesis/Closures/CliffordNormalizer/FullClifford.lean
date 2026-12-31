import GradedSynthesis.Lower.Model
import GradedSynthesis.Lower.WidthImp
import GradedSynthesis.Lower.CliffordT
import GradedSynthesis.Closures.CliffordNormalizer.LowerEndpoints
import GradedSynthesis.Closures.CliffordNormalizer.PaperCliffordT

/-!
# Full 24-element single-qubit Clifford group and lower-bound transfer

`Gate.Elem` restricts primitive single-qubit Clifford gates to `{H, X, Z, S, S†}`. This module
defines the **full single-qubit Clifford group** `IsClifford1Q` by its exact normalizer
condition (`U ∈ U(2)` conjugating `X` and `Z` into `±{X, Y, Z}`, covering all 24 projective
single-qubit Clifford gates up to arbitrary global phase `e^{iθ} ∈ U(1)`), proves exact
decomposition into at most `5` generators from `{H, X, Z, S}` (`exists_decomp_of_isClifford1Q`),
and wires all 24 single-qubit Cliffords at unit gate cost into BOTH:

* static adaptive circuits (`Gate24`, `Circ24`, `AdaptiveCircuit24`), and
* fixed-output dynamic circuits with preparation, reset, discard and reuse (`DynCirc24`, `PaperCircuit24`),

covering both Clifford+Toffoli (`Elem`) and Clifford+`T` (`NoToffoli`), with exact preservation
of width / `peakWidth`, `tofCount`, `tcount`, and the data-output quantum channel (global phases
cancel identically in conjugation), and at most a factor of `5` in `gateCount`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace Graded

namespace Lower

/-! ### 1. Single-qubit Pauli and Clifford matrices -/

/-- Single-qubit Pauli `X` on `Bool` (`false = |0⟩`, `true = |1⟩`). -/
def pauliX : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = !b then 1 else 0

/-- Single-qubit Pauli `Y` on `Bool`. -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => match a, b with
    | false, true => -Complex.I
    | true, false => Complex.I
    | _, _ => 0

/-- Single-qubit Pauli `Z` on `Bool`. -/
def pauliZ : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then (if a then -1 else 1) else 0

/-- Single-qubit phase gate `S = diag(1, i)` on `Bool`. -/
def sMat1Q : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then (if a then Complex.I else 1) else 0

/-- Single-qubit gate generators from `{H, X, Z, S}` (all elementary, zero non-Clifford cost). -/
inductive CliffGen where
  | h | x | z | s
  deriving DecidableEq

/-- The `2 × 2` matrix of a generator in `{H, X, Z, S}`. -/
noncomputable def CliffGen.mat : CliffGen → Matrix Bool Bool ℂ
  | .h => hadamardMat
  | .x => pauliX
  | .z => pauliZ
  | .s => sMat1Q

/-- Place a single-qubit generator on wire `w`. -/
def CliffGen.toGate {ι : Type*} (w : ι) : CliffGen → Gate ι
  | .h => .h w
  | .x => .x w
  | .z => .z w
  | .s => .s w

lemma CliffGen.toGate_elem {ι : Type*} [DecidableEq ι] (w : ι) (g : CliffGen) :
    (g.toGate w).Elem := by
  cases g <;> trivial

lemma CliffGen.toGate_isToffoli {ι : Type*} (w : ι) (g : CliffGen) :
    (g.toGate w).isToffoli = false := by
  cases g <;> rfl

lemma CliffGen.toGate_tof {ι : Type*} (w : ι) (g : CliffGen) :
    (g.toGate w).tof = 0 := by
  cases g <;> rfl

lemma CliffGen.toGate_cost {ι : Type*} (w : ι) (g : CliffGen) :
    (g.toGate w).cost = 0 := by
  cases g <;> rfl

lemma CliffGen.toGate_map {ι κ : Type*} (f : ι → κ) (w : ι) (g : CliffGen) :
    (g.toGate w).map f = g.toGate (f w) := by
  cases g <;> rfl

lemma CliffGen.toGate_op {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι) (g : CliffGen) :
    (g.toGate w).op = oneQ w g.mat := by
  cases g with
  | h => rfl
  | x =>
    ext z₁ z₂
    simp only [toGate, Gate.op, Gate.fn, Gate.ph, mono_apply, oneQ_apply, mat, pauliX,
      Matrix.of_apply]
    by_cases h : z₁ = xFun w z₂
    · subst h
      simp [xFun]
    · rw [if_neg h]
      by_cases hu : z₁ = Function.update z₂ w (z₁ w)
      · rw [if_pos hu]
        have hne : z₁ w ≠ !z₂ w := by
          intro hw
          apply h
          rw [hu, hw]
          rfl
        simp [hne]
      · rw [if_neg hu]
  | z =>
    ext z₁ z₂
    simp only [toGate, Gate.op, Gate.fn, Gate.ph, mono_apply, id_eq, phaseOn, oneQ_apply, mat,
      pauliZ, Matrix.of_apply]
    by_cases h : z₁ = z₂
    · subst h
      simp
    · rw [if_neg h]
      by_cases hu : z₁ = Function.update z₂ w (z₁ w)
      · rw [if_pos hu]
        have hne : z₁ w ≠ z₂ w := by
          intro hw
          apply h
          rw [hu, hw, Function.update_eq_self]
        simp [hne]
      · rw [if_neg hu]
  | s =>
    ext z₁ z₂
    simp only [toGate, Gate.op, Gate.fn, Gate.ph, mono_apply, id_eq, phaseOn, oneQ_apply, mat,
      sMat1Q, Matrix.of_apply]
    by_cases h : z₁ = z₂
    · subst h
      simp
    · rw [if_neg h]
      by_cases hu : z₁ = Function.update z₂ w (z₁ w)
      · rw [if_pos hu]
        have hne : z₁ w ≠ z₂ w := by
          intro hw
          apply h
          rw [hu, hw, Function.update_eq_self]
        simp [hne]
      · rw [if_neg hu]

/-- Product of a list of single-qubit generators applied left-to-right (head applied first). -/
noncomputable def list1Q : List CliffGen → Matrix Bool Bool ℂ
  | [] => 1
  | g :: gs => list1Q gs * g.mat

lemma list1Q_append (gs hs : List CliffGen) :
    list1Q (gs ++ hs) = list1Q hs * list1Q gs := by
  induction gs with
  | nil => simp [list1Q]
  | cons g gs ih => simp [list1Q, ih, Matrix.mul_assoc]

lemma oneQ_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι) (c : ℂ)
    (M : Matrix Bool Bool ℂ) :
    oneQ w (c • M) = c • oneQ w M := by
  ext z₁ z₂
  simp only [oneQ_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma listOp_toGate {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι) (gs : List CliffGen) :
    Circ.listOp (gs.map (CliffGen.toGate w)) = oneQ w (list1Q gs) := by
  induction gs with
  | nil => simp [Circ.listOp, list1Q, oneQ_one]
  | cons g gs ih =>
    simp only [List.map_cons, Circ.listOp, ih, g.toGate_op, list1Q, ← oneQ_mul]

/-! ### 2. Exact normalizer definition and classification of the single-qubit Clifford group -/

/-- The six signed non-identity single-qubit Pauli matrices `±X, ±Y, ±Z`. -/
def IsSignedPauli (P : Matrix Bool Bool ℂ) : Prop :=
  ∃ (s : ℂ), (s = 1 ∨ s = -1) ∧ (P = s • pauliX ∨ P = s • pauliY ∨ P = s • pauliZ)

/-- **Full single-qubit Clifford group `Cl₁`**: a `2 × 2` unitary matrix `U` conjugating `X`
and `Z` into `±{X, Y, Z}` (all 24 projective single-qubit Cliffords with arbitrary global phase
`e^{iθ} ∈ U(1)`). -/
def IsClifford1Q (U : Matrix Bool Bool ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup Bool ℂ ∧
  IsSignedPauli (U * pauliX * Uᴴ) ∧
  IsSignedPauli (U * pauliZ * Uᴴ)

private lemma hadamard_conjTranspose_eq : hadamardMatᴴ = hadamardMat := by
  ext a b
  cases a <;> cases b <;> simp [hadamardMat, star_invSqrt2, conjTranspose_apply]

private lemma pauliX_mem_unitary : pauliX ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b; cases a <;> cases b <;>
    simp [pauliX, Matrix.mul_apply]

private lemma pauliZ_mem_unitary : pauliZ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b; cases a <;> cases b <;>
    simp [pauliZ, Matrix.mul_apply]

private lemma sMat1Q_mem_unitary : sMat1Q ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b; cases a <;> cases b <;>
    simp [sMat1Q, Matrix.mul_apply]

private lemma cliffGen_mem_unitary (g : CliffGen) : g.mat ∈ Matrix.unitaryGroup Bool ℂ := by
  cases g with
  | h => exact hadamardMat_mem_unitaryGroup
  | x => exact pauliX_mem_unitary
  | z => exact pauliZ_mem_unitary
  | s => exact sMat1Q_mem_unitary

private lemma list1Q_mem_unitary (gs : List CliffGen) :
    list1Q gs ∈ Matrix.unitaryGroup Bool ℂ := by
  induction gs with
  | nil => exact OneMemClass.one_mem _
  | cons g gs ih => exact Submonoid.mul_mem _ ih (cliffGen_mem_unitary g)

private lemma invSqrt2_sq : invSqrt2 ^ 2 = (1 / 2 : ℂ) := by
  rw [sq]; exact invSqrt2_mul_self

private lemma h_conj_X : hadamardMat * pauliX * hadamardMatᴴ = pauliZ := by
  rw [hadamard_conjTranspose_eq]
  ext a b
  cases a <;> cases b <;>
    simp [hadamardMat, pauliX, pauliZ, Matrix.mul_apply] <;>
    (ring_nf; simp [invSqrt2_sq])

private lemma h_conj_Z : hadamardMat * pauliZ * hadamardMatᴴ = pauliX := by
  rw [hadamard_conjTranspose_eq]
  ext a b
  cases a <;> cases b <;>
    simp [hadamardMat, pauliX, pauliZ, Matrix.mul_apply] <;>
    (ring_nf; simp [invSqrt2_sq])

private lemma h_conj_Y : hadamardMat * pauliY * hadamardMatᴴ = -pauliY := by
  rw [hadamard_conjTranspose_eq]
  ext a b
  cases a <;> cases b <;>
    simp [hadamardMat, pauliY, Matrix.mul_apply] <;>
    (ring_nf; simp [invSqrt2_sq]; try ring)

private lemma s_conj_X : sMat1Q * pauliX * sMat1Qᴴ = pauliY := by
  ext a b
  cases a <;> cases b <;>
    simp [sMat1Q, pauliX, pauliY, Matrix.mul_apply, conjTranspose_apply]

private lemma s_conj_Z : sMat1Q * pauliZ * sMat1Qᴴ = pauliZ := by
  ext a b
  cases a <;> cases b <;>
    simp [sMat1Q, pauliZ, Matrix.mul_apply, conjTranspose_apply]

private lemma x_conj_X : pauliX * pauliX * pauliXᴴ = pauliX := by
  ext a b; cases a <;> cases b <;>
    simp [pauliX, Matrix.mul_apply, conjTranspose_apply]

private lemma x_conj_Z : pauliX * pauliZ * pauliXᴴ = -pauliZ := by
  ext a b; cases a <;> cases b <;>
    simp [pauliX, pauliZ, Matrix.mul_apply, conjTranspose_apply]

private lemma z_conj_X : pauliZ * pauliX * pauliZᴴ = -pauliX := by
  ext a b; cases a <;> cases b <;>
    simp [pauliX, pauliZ, Matrix.mul_apply, conjTranspose_apply]

private lemma z_conj_Z : pauliZ * pauliZ * pauliZᴴ = pauliZ := by
  ext a b; cases a <;> cases b <;>
    simp [pauliZ, Matrix.mul_apply, conjTranspose_apply]

private lemma pauli_sq_eq_one (P : Matrix Bool Bool ℂ)
    (hP : P = pauliX ∨ P = pauliY ∨ P = pauliZ) : P * P = 1 := by
  rcases hP with rfl | rfl | rfl <;>
  · ext a b; cases a <;> cases b <;>
      simp [pauliX, pauliY, pauliZ, Matrix.mul_apply]

private lemma pauliX_pauliZ_anticomm : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext a b; cases a <;> cases b <;>
    simp [pauliX, pauliZ, Matrix.mul_apply]

private lemma unitary_mul_conjTranspose {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) : M * Mᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.1 hM

private lemma unitary_conjTranspose_mul {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) : Mᴴ * M = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 hM

private lemma unitary_conjTranspose_mem {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) : Mᴴ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change Mᴴᴴ * Mᴴ = 1
  rw [conjTranspose_conjTranspose]
  exact unitary_mul_conjTranspose hM

private lemma conj_eq_of_unitary {W A B : Matrix Bool Bool ℂ}
    (hW : W ∈ Matrix.unitaryGroup Bool ℂ) (h : W * A * Wᴴ = B) :
    Wᴴ * B * W = A := by
  rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, unitary_conjTranspose_mul hW, Matrix.mul_one,
    ← Matrix.mul_assoc, unitary_conjTranspose_mul hW, Matrix.one_mul]

private lemma comm_X_Z_eq_smul_one {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ)
    (hX : M * pauliX * Mᴴ = pauliX) (hZ : M * pauliZ * Mᴴ = pauliZ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ M = ω • (1 : Matrix Bool Bool ℂ) := by
  have hXc : M * pauliX = pauliX * M := by
    calc M * pauliX = M * pauliX * (Mᴴ * M) := by rw [unitary_conjTranspose_mul hM, Matrix.mul_one]
      _ = (M * pauliX * Mᴴ) * M := by simp only [Matrix.mul_assoc]
      _ = pauliX * M := by rw [hX]
  have hZc : M * pauliZ = pauliZ * M := by
    calc M * pauliZ = M * pauliZ * (Mᴴ * M) := by rw [unitary_conjTranspose_mul hM, Matrix.mul_one]
      _ = (M * pauliZ * Mᴴ) * M := by simp only [Matrix.mul_assoc]
      _ = pauliZ * M := by rw [hZ]
  have h01 : M false true = 0 := by
    have h := congrFun (congrFun hZc false) true
    simp [Matrix.mul_apply, pauliZ] at h
    linear_combination -h / 2
  have h10 : M true false = 0 := by
    have h := congrFun (congrFun hZc true) false
    simp [Matrix.mul_apply, pauliZ] at h
    linear_combination h / 2
  have hdiag : M true true = M false false := by
    have h := congrFun (congrFun hXc false) true
    simp [Matrix.mul_apply, pauliX] at h
    exact h.symm
  refine ⟨M false false, ?_, ?_⟩
  · have hu := congrFun (congrFun (unitary_conjTranspose_mul hM) false) false
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_bool, Matrix.one_apply_eq,
      h10, star_zero, mul_zero, zero_add] at hu
    have hsq : ‖M false false‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hu
      have hmul : (star (M false false) * M false false).re = ‖M false false‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [hmul, Complex.one_re] at hre
      exact hre
    have hnn : 0 ≤ ‖M false false‖ := norm_nonneg _
    nlinarith
  · ext a b
    cases a <;> cases b <;> simp [h01, h10, hdiag]

private lemma exists_pauli_align {V : Matrix Bool Bool ℂ}
    {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hX : V * pauliX * Vᴴ = s₁ • pauliX) (hZ : V * pauliZ * Vᴴ = s₂ • pauliZ) :
    ∃ (ps : List CliffGen), ps.length ≤ 2 ∧
      (list1Q ps)ᴴ * (V * pauliX * Vᴴ) * list1Q ps = pauliX ∧
      (list1Q ps)ᴴ * (V * pauliZ * Vᴴ) * list1Q ps = pauliZ := by
  rw [hX, hZ]
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · refine ⟨[], by simp, by simp [list1Q], by simp [list1Q]⟩
  · refine ⟨[.x], by simp, ?_, ?_⟩
    · simp only [list1Q, one_mul, CliffGen.mat, one_smul]
      exact conj_eq_of_unitary pauliX_mem_unitary x_conj_X
    · simp only [list1Q, one_mul, CliffGen.mat, neg_smul, one_smul]
      have h := conj_eq_of_unitary pauliX_mem_unitary x_conj_Z
      simpa [Matrix.mul_neg, Matrix.neg_mul] using h
  · refine ⟨[.z], by simp, ?_, ?_⟩
    · simp only [list1Q, one_mul, CliffGen.mat, neg_smul, one_smul]
      have h := conj_eq_of_unitary pauliZ_mem_unitary z_conj_X
      simpa [Matrix.mul_neg, Matrix.neg_mul] using h
    · simp only [list1Q, one_mul, CliffGen.mat, one_smul]
      exact conj_eq_of_unitary pauliZ_mem_unitary z_conj_Z
  · refine ⟨[.x, .z], by simp, ?_, ?_⟩
    · simp only [list1Q, one_mul, CliffGen.mat, neg_smul, one_smul, conjTranspose_mul,
        Matrix.mul_neg, Matrix.neg_mul]
      have h1 : pauliZ * (pauliX * pauliX * pauliXᴴ) * pauliZᴴ = -pauliX := by
        rw [x_conj_X, z_conj_X]
      have h2 := conj_eq_of_unitary (Submonoid.mul_mem _ pauliZ_mem_unitary pauliX_mem_unitary)
        (show (pauliZ * pauliX) * (-pauliX) * (pauliZ * pauliX)ᴴ = pauliX by
          simp only [Matrix.mul_neg, Matrix.neg_mul, conjTranspose_mul, Matrix.mul_assoc]
          have : pauliZ * (pauliX * (pauliX * (pauliXᴴ * pauliZᴴ))) =
              pauliZ * (pauliX * pauliX * pauliXᴴ) * pauliZᴴ := by simp only [Matrix.mul_assoc]
          rw [this, h1, neg_neg])
      simpa only [conjTranspose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc] using
        congrArg Neg.neg h2 |>.trans (by simp)
    · simp only [list1Q, one_mul, CliffGen.mat, neg_smul, one_smul, conjTranspose_mul,
        Matrix.mul_neg, Matrix.neg_mul]
      have h1 : pauliZ * (pauliX * pauliZ * pauliXᴴ) * pauliZᴴ = -pauliZ := by
        rw [x_conj_Z, Matrix.mul_neg, Matrix.neg_mul, z_conj_Z]
      have h2 := conj_eq_of_unitary (Submonoid.mul_mem _ pauliZ_mem_unitary pauliX_mem_unitary)
        (show (pauliZ * pauliX) * (-pauliZ) * (pauliZ * pauliX)ᴴ = pauliZ by
          simp only [Matrix.mul_neg, Matrix.neg_mul, conjTranspose_mul, Matrix.mul_assoc]
          have : pauliZ * (pauliX * (pauliZ * (pauliXᴴ * pauliZᴴ))) =
              pauliZ * (pauliX * pauliZ * pauliXᴴ) * pauliZᴴ := by simp only [Matrix.mul_assoc]
          rw [this, h1, neg_neg])
      simpa only [conjTranspose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc] using
        congrArg Neg.neg h2 |>.trans (by simp)

private lemma exists_coset_align {P₁ P₂ : Matrix Bool Bool ℂ}
    (h₁ : P₁ = pauliX ∨ P₁ = pauliY ∨ P₁ = pauliZ)
    (h₂ : P₂ = pauliX ∨ P₂ = pauliY ∨ P₂ = pauliZ)
    (hne : P₁ ≠ P₂) :
    ∃ (ws : List CliffGen) (t₁ t₂ : ℂ), ws.length ≤ 3 ∧
      (t₁ = 1 ∨ t₁ = -1) ∧ (t₂ = 1 ∨ t₂ = -1) ∧
      (list1Q ws)ᴴ * P₁ * list1Q ws = t₁ • pauliX ∧
      (list1Q ws)ᴴ * P₂ * list1Q ws = t₂ • pauliZ := by
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · refine ⟨[.h, .s, .h], 1, -1, by simp, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
    · have hW : list1Q [.h, .s, .h] = hadamardMat * sMat1Q * hadamardMat := by
        simp [list1Q, CliffGen.mat, Matrix.mul_assoc]
      rw [hW]
      have hconj : (hadamardMat * sMat1Q * hadamardMat) * pauliX *
          (hadamardMat * sMat1Q * hadamardMat)ᴴ = pauliX := by
        calc (hadamardMat * sMat1Q * hadamardMat) * pauliX * (hadamardMat * sMat1Q * hadamardMat)ᴴ
            = hadamardMat * (sMat1Q * (hadamardMat * pauliX * hadamardMatᴴ) * sMat1Qᴴ) * hadamardMatᴴ := by
              simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = pauliX := by rw [h_conj_X, s_conj_Z, h_conj_Z]
      simpa using conj_eq_of_unitary
        (Submonoid.mul_mem _ (Submonoid.mul_mem _ hadamardMat_mem_unitaryGroup sMat1Q_mem_unitary)
          hadamardMat_mem_unitaryGroup) hconj
    · have hW : list1Q [.h, .s, .h] = hadamardMat * sMat1Q * hadamardMat := by
        simp [list1Q, CliffGen.mat, Matrix.mul_assoc]
      rw [hW]
      have hconj : (hadamardMat * sMat1Q * hadamardMat) * (-pauliZ) *
          (hadamardMat * sMat1Q * hadamardMat)ᴴ = pauliY := by
        calc (hadamardMat * sMat1Q * hadamardMat) * (-pauliZ) * (hadamardMat * sMat1Q * hadamardMat)ᴴ
            = -(hadamardMat * (sMat1Q * (hadamardMat * pauliZ * hadamardMatᴴ) * sMat1Qᴴ) * hadamardMatᴴ) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, conjTranspose_mul, Matrix.mul_assoc]
          _ = pauliY := by rw [h_conj_Z, s_conj_X, h_conj_Y, neg_neg]
      simpa using conj_eq_of_unitary
        (Submonoid.mul_mem _ (Submonoid.mul_mem _ hadamardMat_mem_unitaryGroup sMat1Q_mem_unitary)
          hadamardMat_mem_unitaryGroup) hconj
  · exact ⟨[], 1, 1, by simp, Or.inl rfl, Or.inl rfl, by simp [list1Q], by simp [list1Q]⟩
  · refine ⟨[.s, .h], -1, 1, by simp, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
    · have hW : list1Q [.s, .h] = hadamardMat * sMat1Q := by simp [list1Q, CliffGen.mat]
      rw [hW]
      have hconj : (hadamardMat * sMat1Q) * (-pauliX) * (hadamardMat * sMat1Q)ᴴ = pauliY := by
        calc (hadamardMat * sMat1Q) * (-pauliX) * (hadamardMat * sMat1Q)ᴴ
            = -(hadamardMat * (sMat1Q * pauliX * sMat1Qᴴ) * hadamardMatᴴ) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, conjTranspose_mul, Matrix.mul_assoc]
          _ = pauliY := by rw [s_conj_X, h_conj_Y, neg_neg]
      simpa using conj_eq_of_unitary
        (Submonoid.mul_mem _ hadamardMat_mem_unitaryGroup sMat1Q_mem_unitary) hconj
    · have hW : list1Q [.s, .h] = hadamardMat * sMat1Q := by simp [list1Q, CliffGen.mat]
      rw [hW]
      have hconj : (hadamardMat * sMat1Q) * pauliZ * (hadamardMat * sMat1Q)ᴴ = pauliX := by
        calc (hadamardMat * sMat1Q) * pauliZ * (hadamardMat * sMat1Q)ᴴ
            = hadamardMat * (sMat1Q * pauliZ * sMat1Qᴴ) * hadamardMatᴴ := by
              simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = pauliX := by rw [s_conj_Z, h_conj_Z]
      simpa using conj_eq_of_unitary
        (Submonoid.mul_mem _ hadamardMat_mem_unitaryGroup sMat1Q_mem_unitary) hconj
  · exact absurd rfl hne
  · refine ⟨[.s], 1, 1, by simp, Or.inl rfl, Or.inl rfl, ?_, ?_⟩
    · simpa [list1Q, CliffGen.mat] using conj_eq_of_unitary sMat1Q_mem_unitary s_conj_X
    · simpa [list1Q, CliffGen.mat] using conj_eq_of_unitary sMat1Q_mem_unitary s_conj_Z
  · refine ⟨[.h], 1, 1, by simp, Or.inl rfl, Or.inl rfl, ?_, ?_⟩
    · simpa [list1Q, CliffGen.mat] using conj_eq_of_unitary hadamardMat_mem_unitaryGroup h_conj_X
    · simpa [list1Q, CliffGen.mat] using conj_eq_of_unitary hadamardMat_mem_unitaryGroup h_conj_Z
  · refine ⟨[.h, .s], 1, 1, by simp, Or.inl rfl, Or.inl rfl, ?_, ?_⟩
    · have hW : list1Q [.h, .s] = sMat1Q * hadamardMat := by simp [list1Q, CliffGen.mat]
      rw [hW]
      have hconj : (sMat1Q * hadamardMat) * pauliX * (sMat1Q * hadamardMat)ᴴ = pauliZ := by
        calc (sMat1Q * hadamardMat) * pauliX * (sMat1Q * hadamardMat)ᴴ
            = sMat1Q * (hadamardMat * pauliX * hadamardMatᴴ) * sMat1Qᴴ := by
              simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = pauliZ := by rw [h_conj_X, s_conj_Z]
      simpa using conj_eq_of_unitary
        (Submonoid.mul_mem _ sMat1Q_mem_unitary hadamardMat_mem_unitaryGroup) hconj
    · have hW : list1Q [.h, .s] = sMat1Q * hadamardMat := by simp [list1Q, CliffGen.mat]
      rw [hW]
      have hconj : (sMat1Q * hadamardMat) * pauliZ * (sMat1Q * hadamardMat)ᴴ = pauliY := by
        calc (sMat1Q * hadamardMat) * pauliZ * (sMat1Q * hadamardMat)ᴴ
            = sMat1Q * (hadamardMat * pauliZ * hadamardMatᴴ) * sMat1Qᴴ := by
              simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = pauliY := by rw [h_conj_Z, s_conj_X]
      simpa using conj_eq_of_unitary
        (Submonoid.mul_mem _ sMat1Q_mem_unitary hadamardMat_mem_unitaryGroup) hconj
  · exact absurd rfl hne

private lemma sign_mul_sign {a b : ℂ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- **Classification of the full single-qubit Clifford group**: every `U : Matrix Bool Bool ℂ`
satisfying `IsClifford1Q U` factors as `ω • list1Q gs` for a unit-modulus global phase `‖ω‖ = 1`
and a list `gs` of at most `5` generators in `{H, X, Z, S}`. -/
theorem exists_decomp_of_isClifford1Q {U : Matrix Bool Bool ℂ} (hU : IsClifford1Q U) :
    ∃ (gs : List CliffGen) (ω : ℂ),
      gs.length ≤ 5 ∧ ‖ω‖ = 1 ∧ U = ω • list1Q gs := by
  obtain ⟨hUmem, ⟨s₁, hs₁, hXeq⟩, ⟨s₂, hs₂, hZeq⟩⟩ := hU
  have hP₁ : ∃ P₁, (P₁ = pauliX ∨ P₁ = pauliY ∨ P₁ = pauliZ) ∧ U * pauliX * Uᴴ = s₁ • P₁ := by
    rcases hXeq with h | h | h
    · exact ⟨pauliX, Or.inl rfl, h⟩
    · exact ⟨pauliY, Or.inr (Or.inl rfl), h⟩
    · exact ⟨pauliZ, Or.inr (Or.inr rfl), h⟩
  have hP₂ : ∃ P₂, (P₂ = pauliX ∨ P₂ = pauliY ∨ P₂ = pauliZ) ∧ U * pauliZ * Uᴴ = s₂ • P₂ := by
    rcases hZeq with h | h | h
    · exact ⟨pauliX, Or.inl rfl, h⟩
    · exact ⟨pauliY, Or.inr (Or.inl rfl), h⟩
    · exact ⟨pauliZ, Or.inr (Or.inr rfl), h⟩
  obtain ⟨P₁, hP₁m, hUX⟩ := hP₁
  obtain ⟨P₂, hP₂m, hUZ⟩ := hP₂
  have hne : P₁ ≠ P₂ := by
    intro hEq
    subst hEq
    have hanti : (U * pauliX * Uᴴ) * (U * pauliZ * Uᴴ) =
        -((U * pauliZ * Uᴴ) * (U * pauliX * Uᴴ)) := by
      calc (U * pauliX * Uᴴ) * (U * pauliZ * Uᴴ)
          = U * (pauliX * (Uᴴ * U) * pauliZ) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (pauliX * pauliZ) * Uᴴ := by rw [unitary_conjTranspose_mul hUmem, Matrix.mul_one]
        _ = -(U * (pauliZ * pauliX) * Uᴴ) := by rw [pauliX_pauliZ_anticomm]; simp
        _ = -(U * (pauliZ * (Uᴴ * U) * pauliX) * Uᴴ) := by
            rw [unitary_conjTranspose_mul hUmem, Matrix.mul_one]
        _ = -((U * pauliZ * Uᴴ) * (U * pauliX * Uᴴ)) := by simp only [Matrix.mul_assoc]
    rw [hUX, hUZ, Matrix.smul_mul, Matrix.mul_smul, pauli_sq_eq_one P₁ hP₁m,
      Matrix.smul_mul, Matrix.mul_smul, pauli_sq_eq_one P₁ hP₁m, smul_smul, smul_smul] at hanti
    have h00 := congrFun (congrFun hanti false) false
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one] at h00
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num at h00
  obtain ⟨ws, t₁, t₂, hwsLen, ht₁, ht₂, hWX, hWZ⟩ := exists_coset_align hP₁m hP₂m hne
  let W := list1Q ws
  have hWmem : W ∈ Matrix.unitaryGroup Bool ℂ := list1Q_mem_unitary ws
  let V := Wᴴ * U
  have hVmem : V ∈ Matrix.unitaryGroup Bool ℂ :=
    Submonoid.mul_mem _ (unitary_conjTranspose_mem hWmem) hUmem
  have hVX : V * pauliX * Vᴴ = (s₁ * t₁) • pauliX := by
    calc V * pauliX * Vᴴ = Wᴴ * (U * pauliX * Uᴴ) * W := by
          simp only [V, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = s₁ • (Wᴴ * P₁ * W) := by rw [hUX, Matrix.mul_smul, Matrix.smul_mul]
      _ = (s₁ * t₁) • pauliX := by rw [hWX, smul_smul]
  have hVZ : V * pauliZ * Vᴴ = (s₂ * t₂) • pauliZ := by
    calc V * pauliZ * Vᴴ = Wᴴ * (U * pauliZ * Uᴴ) * W := by
          simp only [V, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = s₂ • (Wᴴ * P₂ * W) := by rw [hUZ, Matrix.mul_smul, Matrix.smul_mul]
      _ = (s₂ * t₂) • pauliZ := by rw [hWZ, smul_smul]
  obtain ⟨ps, hpsLen, hPX, hPZ⟩ :=
    exists_pauli_align (sign_mul_sign hs₁ ht₁) (sign_mul_sign hs₂ ht₂) hVX hVZ
  let P := list1Q ps
  have hPmem : P ∈ Matrix.unitaryGroup Bool ℂ := list1Q_mem_unitary ps
  let M := Pᴴ * V
  have hMmem : M ∈ Matrix.unitaryGroup Bool ℂ :=
    Submonoid.mul_mem _ (unitary_conjTranspose_mem hPmem) hVmem
  have hMX : M * pauliX * Mᴴ = pauliX := by
    calc M * pauliX * Mᴴ = Pᴴ * (V * pauliX * Vᴴ) * P := by
          simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = pauliX := hPX
  have hMZ : M * pauliZ * Mᴴ = pauliZ := by
    calc M * pauliZ * Mᴴ = Pᴴ * (V * pauliZ * Vᴴ) * P := by
          simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = pauliZ := hPZ
  obtain ⟨ω, hω, hMeq⟩ := comm_X_Z_eq_smul_one hMmem hMX hMZ
  refine ⟨ps ++ ws, ω, by rw [List.length_append]; omega, hω, ?_⟩
  rw [list1Q_append]
  calc U = W * (P * M) := by
        calc U = 1 * U := (Matrix.one_mul U).symm
          _ = (W * Wᴴ) * U := by rw [unitary_mul_conjTranspose hWmem]
          _ = W * (1 * V) := by simp only [V, Matrix.one_mul, Matrix.mul_assoc]
          _ = W * ((P * Pᴴ) * V) := by rw [unitary_mul_conjTranspose hPmem]
          _ = W * (P * M) := by simp only [M, Matrix.mul_assoc]
    _ = W * (P * (ω • (1 : Matrix Bool Bool ℂ))) := by rw [hMeq]
    _ = ω • (W * P) := by simp

/-! ### 3. Extended gate library `Gate24` with all 24 single-qubit Cliffords -/

/-- Extended gate library: any `Gate ι` or any single-qubit Clifford gate `U ∈ Cl₁` on wire `i`
at unit gate cost. -/
inductive Gate24 (ι : Type*) where
  | base (g : Gate ι)
  | cliff1 (i : ι) (U : Matrix Bool Bool ℂ) (hU : IsClifford1Q U)

namespace Gate24

variable {ι κ : Type*}

/-- Elementary predicate: all single-qubit Cliffords in `Cl₁`, distinct-wire `CNOT`, distinct-wire
`Toffoli`. -/
def Elem [DecidableEq ι] : Gate24 ι → Prop
  | base g => g.Elem
  | cliff1 _ _ _ => True

/-- Whether the gate is a Toffoli gate (`false` for every single-qubit Clifford). -/
def isToffoli : Gate24 ι → Bool
  | base g => g.isToffoli
  | cliff1 _ _ _ => false

/-- Toffoli count (`0` for every single-qubit Clifford). -/
def tof : Gate24 ι → ℕ
  | base g => g.tof
  | cliff1 _ _ _ => 0

/-- Non-Clifford cost (`0` for every single-qubit Clifford). -/
def cost : Gate24 ι → ℕ
  | base g => g.cost
  | cliff1 _ _ _ => 0

/-- Rename the wires of a `Gate24`. -/
def map (f : ι → κ) : Gate24 ι → Gate24 κ
  | base g => base (g.map f)
  | cliff1 i U hU => cliff1 (f i) U hU

/-- The unitary matrix of a `Gate24`. -/
noncomputable def op [Fintype ι] [DecidableEq ι] : Gate24 ι → Op ι
  | base g => g.op
  | cliff1 i U _ => oneQ i U

/-- Chosen decomposition of a single-qubit Clifford into `≤ 5` generators from `{H, X, Z, S}`. -/
noncomputable def decomp1Q {U : Matrix Bool Bool ℂ} (hU : IsClifford1Q U) : List CliffGen :=
  Classical.choose (exists_decomp_of_isClifford1Q hU)

lemma decomp1Q_spec {U : Matrix Bool Bool ℂ} (hU : IsClifford1Q U) :
    ∃ ω : ℂ, (decomp1Q hU).length ≤ 5 ∧ ‖ω‖ = 1 ∧ U = ω • list1Q (decomp1Q hU) :=
  Classical.choose_spec (exists_decomp_of_isClifford1Q hU)

/-- Compile one `Gate24` into a list of at most `5` primitive `Gate ι` operations. -/
noncomputable def compile : Gate24 ι → List (Gate ι)
  | base g => [g]
  | cliff1 i _ hU => (decomp1Q hU).map (CliffGen.toGate i)

lemma compile_length_le (g : Gate24 ι) : g.compile.length ≤ 5 := by
  cases g with
  | base g => simp [compile]
  | cliff1 i U hU =>
    obtain ⟨_, hlen, -, -⟩ := decomp1Q_spec hU
    simpa [compile] using hlen

lemma compile_elem [DecidableEq ι] {g : Gate24 ι} (hg : g.Elem) :
    ∀ g' ∈ g.compile, g'.Elem := by
  cases g with
  | base g =>
    intro g' hm
    simp only [compile, List.mem_singleton] at hm
    subst hm; exact hg
  | cliff1 i U hU =>
    intro g' hm
    simp only [compile, List.mem_map] at hm
    obtain ⟨c, -, rfl⟩ := hm
    exact c.toGate_elem i

lemma compile_isToffoli {g : Gate24 ι} (hg : g.isToffoli = false) :
    ∀ g' ∈ g.compile, g'.isToffoli = false := by
  cases g with
  | base g =>
    intro g' hm
    simp only [compile, List.mem_singleton] at hm
    subst hm; exact hg
  | cliff1 i U hU =>
    intro g' hm
    simp only [compile, List.mem_map] at hm
    obtain ⟨c, -, rfl⟩ := hm
    exact c.toGate_isToffoli i

lemma compile_tof (g : Gate24 ι) : (g.compile.map Gate.tof).sum = g.tof := by
  cases g with
  | base g => simp [compile, tof]
  | cliff1 i U hU =>
    simp only [compile, tof]
    induction decomp1Q hU with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, List.sum_cons, CliffGen.toGate_tof, zero_add, ih]

lemma compile_cost (g : Gate24 ι) : (g.compile.map Gate.cost).sum = g.cost := by
  cases g with
  | base g => simp [compile, cost]
  | cliff1 i U hU =>
    simp only [compile, cost]
    induction decomp1Q hU with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, List.sum_cons, CliffGen.toGate_cost, zero_add, ih]

lemma compile_op_phase [Fintype ι] [DecidableEq ι] (g : Gate24 ι) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ g.op = ω • Circ.listOp g.compile := by
  cases g with
  | base g =>
    exact ⟨1, norm_one, by simp [op, compile, Circ.listOp]⟩
  | cliff1 i U hU =>
    obtain ⟨ω, -, hω, hUeq⟩ := decomp1Q_spec hU
    refine ⟨ω, hω, ?_⟩
    calc oneQ i U = oneQ i (ω • list1Q (decomp1Q hU)) := congrArg (oneQ i) hUeq
      _ = ω • oneQ i (list1Q (decomp1Q hU)) := oneQ_smul i ω _
      _ = ω • Circ.listOp ((decomp1Q hU).map (CliffGen.toGate i)) := by rw [listOp_toGate]

end Gate24

/-! ### 4. Static full-Clifford adaptive circuits (`Circ24`, `AdaptiveCircuit24`) -/

/-- Adaptive circuits admitting all 24 single-qubit Clifford gates at unit gate cost. -/
inductive Circ24 (ι : Type*) where
  | stop : Circ24 ι
  | gate (g : Gate24 ι) (c : Circ24 ι) : Circ24 ι
  | meas (i : ι) (c₀ c₁ : Circ24 ι) : Circ24 ι

namespace Circ24

variable {ι : Type*}

/-- Record maps of a `Circ24`. -/
noncomputable def recs [Fintype ι] [DecidableEq ι] : Circ24 ι → List (Op ι)
  | stop => [1]
  | gate g c => (recs c).map (· * g.op)
  | meas i c₀ c₁ => (recs c₀).map (· * Circ.proj i false) ++ (recs c₁).map (· * Circ.proj i true)

/-- Elementary full-Clifford + `CNOT` + `Toffoli` circuits. -/
def Elem [DecidableEq ι] : Circ24 ι → Prop
  | stop => True
  | gate g c => g.Elem ∧ Elem c
  | meas _ c₀ c₁ => Elem c₀ ∧ Elem c₁

/-- Clifford+`T` circuits (full single-qubit Cliffords, no Toffoli). -/
def NoToffoli : Circ24 ι → Prop
  | stop => True
  | gate g c => g.isToffoli = false ∧ NoToffoli c
  | meas _ c₀ c₁ => NoToffoli c₀ ∧ NoToffoli c₁

/-- Worst-record Toffoli count. -/
def tofCount : Circ24 ι → ℕ
  | stop => 0
  | gate g c => g.tof + tofCount c
  | meas _ c₀ c₁ => max (tofCount c₀) (tofCount c₁)

/-- Worst-record non-Clifford (`T`/`T†` on `NoToffoli`) count. -/
def tcount : Circ24 ι → ℕ
  | stop => 0
  | gate g c => g.cost + tcount c
  | meas _ c₀ c₁ => max (tcount c₀) (tcount c₁)

/-- Worst-record operation count (unit cost per `Gate24` and per measurement). -/
def opCount : Circ24 ι → ℕ
  | stop => 0
  | gate _ c => 1 + opCount c
  | meas _ c₀ c₁ => 1 + max (opCount c₀) (opCount c₁)

/-- Compile a `Circ24 ι` into a primitive `Circ ι` over `{H, X, Z, S, S†, CNOT, CZ, T, T†, Toffoli}`. -/
noncomputable def compile : Circ24 ι → Circ ι
  | stop => .stop
  | gate g c => Circ.seq (Circ.ofList g.compile) c.compile
  | meas i c₀ c₁ => .meas i c₀.compile c₁.compile

private lemma elem_seq [DecidableEq ι] {c d : Circ ι} (hc : c.Elem) (hd : d.Elem) :
    (Circ.seq c d).Elem := by
  induction c with
  | stop => exact hd
  | gate g c ih => exact ⟨hc.1, ih hc.2⟩
  | meas _ c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ hc.1, ih₁ hc.2⟩

private lemma elem_ofList [DecidableEq ι] {gs : List (Gate ι)} (h : ∀ g ∈ gs, g.Elem) :
    (Circ.ofList gs).Elem := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨h g List.mem_cons_self, ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩

private lemma noToffoli_seq {c d : Circ ι} (hc : c.NoToffoli) (hd : d.NoToffoli) :
    (Circ.seq c d).NoToffoli := by
  induction c with
  | stop => exact hd
  | gate g c ih => exact ⟨hc.1, ih hc.2⟩
  | meas _ c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ hc.1, ih₁ hc.2⟩

private lemma noToffoli_ofList {gs : List (Gate ι)} (h : ∀ g ∈ gs, g.isToffoli = false) :
    (Circ.ofList gs).NoToffoli := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨h g List.mem_cons_self, ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩

lemma compile_elem [DecidableEq ι] {c : Circ24 ι} (hc : c.Elem) : c.compile.Elem := by
  induction c with
  | stop => trivial
  | gate g c ih => exact elem_seq (elem_ofList (Gate24.compile_elem hc.1)) (ih hc.2)
  | meas _ c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ hc.1, ih₁ hc.2⟩

lemma compile_noToffoli {c : Circ24 ι} (hc : c.NoToffoli) : c.compile.NoToffoli := by
  induction c with
  | stop => trivial
  | gate g c ih => exact noToffoli_seq (noToffoli_ofList (Gate24.compile_isToffoli hc.1)) (ih hc.2)
  | meas _ c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ hc.1, ih₁ hc.2⟩

lemma compile_tofCount (c : Circ24 ι) : c.compile.tofCount = c.tofCount := by
  induction c with
  | stop => rfl
  | gate g c ih =>
    rw [compile, Circ.tofCount_seq, Circ.tofCount_ofList, Gate24.compile_tof, ih, tofCount]
  | meas _ c₀ c₁ ih₀ ih₁ => simp [compile, Circ.tofCount, tofCount, ih₀, ih₁]

private lemma tcount_seq_ofList (gs : List (Gate ι)) (d : Circ ι) :
    (Circ.seq (Circ.ofList gs) d).tcount = (gs.map Gate.cost).sum + d.tcount := by
  induction gs with
  | nil => simp [Circ.ofList, Circ.seq]
  | cons g gs ih => simp [Circ.ofList, Circ.seq, Circ.tcount, ih, Nat.add_assoc]

lemma compile_tcount (c : Circ24 ι) : c.compile.tcount = c.tcount := by
  induction c with
  | stop => rfl
  | gate g c ih =>
    rw [compile, tcount_seq_ofList, Gate24.compile_cost, ih, tcount]
  | meas _ c₀ c₁ ih₀ ih₁ => simp [compile, Circ.tcount, tcount, ih₀, ih₁]

lemma compile_opCount_le (c : Circ24 ι) : c.compile.opCount ≤ 5 * c.opCount := by
  induction c with
  | stop => simp [compile, Circ.opCount, opCount]
  | gate g c ih =>
    have hlen := g.compile_length_le
    rw [compile, Circ.opCount_seq, Circ.opCount_ofList, opCount]
    omega
  | meas _ c₀ c₁ ih₀ ih₁ =>
    simp only [compile, Circ.opCount, opCount]
    omega

/-- Two record lists agree up to per-record unit global phases. -/
def PhaseRel {α β : Type*} (A B : Matrix α β ℂ) : Prop :=
  ∃ ω : ℂ, ‖ω‖ = 1 ∧ A = ω • B

private lemma forall₂_map {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    (f : α → γ) (g : β → δ) {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hfg : ∀ a b, R a b → S (f a) (g b)) :
    List.Forall₂ S (l₁.map f) (l₂.map g) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hfg _ _ hab) ih

private lemma forall₂_append {α β : Type*} {R : α → β → Prop}
    {l₁ l₁' : List α} {l₂ l₂' : List β}
    (h : List.Forall₂ R l₁ l₂) (h' : List.Forall₂ R l₁' l₂') :
    List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂') := by
  induction h with
  | nil => exact h'
  | cons hab _ ih => exact .cons hab ih

lemma recs_compile_phase [Fintype ι] [DecidableEq ι] (c : Circ24 ι) :
    List.Forall₂ PhaseRel c.recs c.compile.recs := by
  induction c with
  | stop =>
    exact List.Forall₂.cons ⟨1, norm_one, (one_smul ℂ _).symm⟩ List.Forall₂.nil
  | gate g c ih =>
    obtain ⟨ω₀, hω₀, hgop⟩ := g.compile_op_phase
    rw [recs, compile, Circ.recs_seq, Circ.recs_ofList]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine forall₂_map _ _ ih ?_
    rintro R R' ⟨ω, hω, rfl⟩
    refine ⟨ω * ω₀, by rw [norm_mul, hω, hω₀, mul_one], ?_⟩
    rw [hgop, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  | meas i c₀ c₁ ih₀ ih₁ =>
    rw [recs, compile, Circ.recs]
    refine forall₂_append ?_ ?_
    · refine forall₂_map _ _ ih₀ ?_
      rintro R R' ⟨ω, hω, rfl⟩
      exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
    · refine forall₂_map _ _ ih₁ ?_
      rintro R R' ⟨ω, hω, rfl⟩
      exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩

end Circ24

/-- Static adaptive circuit admitting all 24 single-qubit Clifford gates at unit cost. -/
structure AdaptiveCircuit24 (N : ℕ) where
  n : ℕ
  A : Type
  T : Type
  [instFA : Fintype A]
  [instDA : DecidableEq A]
  [instFT : Fintype T]
  [instDT : DecidableEq T]
  circ : Circ24 ((Fin n ⊕ A) ⊕ T)
  dim_le : N ≤ 2 ^ n

attribute [instance] AdaptiveCircuit24.instFA AdaptiveCircuit24.instDA AdaptiveCircuit24.instFT
  AdaptiveCircuit24.instDT

namespace AdaptiveCircuit24

variable {N : ℕ} (a : AdaptiveCircuit24 N)

noncomputable def inEmb : Matrix (Bits ((Fin a.n ⊕ a.A) ⊕ a.T)) (Fin N) ℂ :=
  cleanEmb (Fin a.n ⊕ a.A) a.T * dataEmb N a.n a.A

def joinBits (x : Bits (Fin a.n)) (v : Bits (a.A ⊕ a.T)) : Bits ((Fin a.n ⊕ a.A) ⊕ a.T) :=
  Sum.elim (Sum.elim x (v ∘ Sum.inl)) (v ∘ Sum.inr)

noncomputable def branch (i : Fin a.circ.recs.length) (v : Bits (a.A ⊕ a.T)) :
    Matrix (Bits (Fin a.n)) (Fin N) ℂ :=
  Matrix.of fun x j => (a.circ.recs.get i * a.inEmb) (a.joinBits x v) j

noncomputable def ideal (U : Matrix (Fin N) (Fin N) ℂ) : Matrix (Bits (Fin a.n)) (Fin N) ℂ :=
  bemb (fun i : Fin N => binEnc a.n i) * U

def Approximates (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ), TraceNormLE X 1 →
    TraceNormLE ((∑ i, ∑ v, (a.branch i v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
        (a.branch i v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ) -
      (a.ideal U ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
        (a.ideal U ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ) ε

def tofCount : ℕ := a.circ.tofCount

def tcount : ℕ := a.circ.tcount

def width : ℕ := Fintype.card ((Fin a.n ⊕ a.A) ⊕ a.T)

def gateCount : ℕ := (a.n - Nat.clog 2 N) + Fintype.card a.A + Fintype.card a.T + a.circ.opCount

/-- Compile into a primitive `AdaptiveCircuit N` on the exact same wires. -/
noncomputable abbrev compile : AdaptiveCircuit N where
  n := a.n
  A := a.A
  T := a.T
  circ := a.circ.compile
  dim_le := a.dim_le

end AdaptiveCircuit24

private lemma conjRef_phase_eq {α β : Type*} [Fintype β] (k : ℕ) {ω : ℂ} (hω : ‖ω‖ = 1)
    (M : Matrix α β ℂ) (Y : Matrix (β × Fin k) (β × Fin k) ℂ) :
    conjRef k (ω • M) Y = conjRef k M Y := by
  rw [conjRef_smul]
  have h1 : ω * star ω = 1 := by
    rw [mul_comm]
    exact star_mul_self_of_norm_eq_one hω
  rw [h1, one_smul]

private lemma sum_map_eq_of_forall₂ {α β M : Type*} [AddCommMonoid M]
    {R : α → β → Prop} {f : α → M} {g : β → M}
    (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      (l₁.map f).sum = (l₂.map g).sum
  | _, _, .nil => rfl
  | _, _, .cons hab hrest => by
    simp only [List.map_cons, List.sum_cons, hfg _ _ hab, sum_map_eq_of_forall₂ hfg hrest]

lemma AdaptiveCircuit24.compile_channel {N : ℕ} (a : AdaptiveCircuit24 N) (k : ℕ)
    (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ) :
    ∑ i, ∑ v, conjRef k (a.branch i v) X = ∑ i, ∑ v, conjRef k (a.compile.branch i v) X := by
  set F : Op ((Fin a.n ⊕ a.A) ⊕ a.T) → Matrix (Bits (Fin a.n) × Fin k) (Bits (Fin a.n) × Fin k) ℂ :=
    fun R => ∑ v : Bits (a.A ⊕ a.T), conjRef k (outRow a.n v * (R * a.inEmb)) X
  have hbr : ∀ i : Fin a.circ.recs.length,
      ∑ v, conjRef k (a.branch i v) X = F (a.circ.recs[(i : ℕ)]) := by
    intro i
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    ext x j
    rw [AdaptiveCircuit24.branch, Matrix.of_apply, outRow, List.get_eq_getElem]
    symm
    rw [Matrix.mul_apply, Finset.sum_eq_single (a.joinBits x v)]
    · simp [conjTranspose_apply, bemb_apply, joinBits]
    · intro b _ hb
      dsimp only [joinBits] at hb
      simp only [conjTranspose_apply, bemb_apply, if_neg hb, star_zero, zero_mul]
    · simp
  have hbr' : ∀ i : Fin a.compile.circ.recs.length,
      ∑ v, conjRef k (a.compile.branch i v) X = F (a.compile.circ.recs[(i : ℕ)]) := by
    intro i
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [branch_eq_outRow, List.get_eq_getElem]
    rfl
  calc ∑ i, ∑ v, conjRef k (a.branch i v) X
      = ∑ i : Fin a.circ.recs.length, F (a.circ.recs[(i : ℕ)]) :=
        Finset.sum_congr rfl fun i _ => hbr i
    _ = (a.circ.recs.map F).sum := Fin.sum_univ_fun_getElem _ _
    _ = (a.compile.circ.recs.map F).sum := by
        refine sum_map_eq_of_forall₂ (fun R R' hR => ?_) (Circ24.recs_compile_phase a.circ)
        obtain ⟨ω, hω, rfl⟩ := hR
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, conjRef_phase_eq k hω]
    _ = ∑ i : Fin a.compile.circ.recs.length, F (a.compile.circ.recs[(i : ℕ)]) :=
        (Fin.sum_univ_fun_getElem _ _).symm
    _ = ∑ i, ∑ v, conjRef k (a.compile.branch i v) X :=
        Finset.sum_congr rfl fun i _ => (hbr' i).symm

theorem AdaptiveCircuit24.compile_approximates_iff {N : ℕ} (a : AdaptiveCircuit24 N)
    (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    a.compile.Approximates U ε ↔ a.Approximates U ε := by
  constructor <;> intro h k X hX
  · have h1 := h k X hX
    change TraceNormLE (∑ i, ∑ v, conjRef k (a.compile.branch i v) X -
      conjRef k (a.compile.ideal U) X) ε at h1
    change TraceNormLE (∑ i, ∑ v, conjRef k (a.branch i v) X -
      conjRef k (a.ideal U) X) ε
    rw [a.compile_channel k X]
    exact h1
  · have h1 := h k X hX
    change TraceNormLE (∑ i, ∑ v, conjRef k (a.branch i v) X -
      conjRef k (a.ideal U) X) ε at h1
    change TraceNormLE (∑ i, ∑ v, conjRef k (a.compile.branch i v) X -
      conjRef k (a.compile.ideal U) X) ε
    rw [← a.compile_channel k X]
    exact h1

theorem AdaptiveCircuit24.compile_spec {N : ℕ} (a : AdaptiveCircuit24 N) :
    (a.circ.Elem → a.compile.circ.Elem) ∧
      (a.circ.NoToffoli → a.compile.circ.NoToffoli) ∧
      (∀ (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ), a.compile.Approximates U ε ↔ a.Approximates U ε) ∧
      a.compile.tofCount = a.tofCount ∧
      a.compile.circ.tcount = a.tcount ∧
      a.compile.gateCount ≤ 5 * a.gateCount ∧
      a.compile.width = a.width := by
  refine ⟨Circ24.compile_elem, Circ24.compile_noToffoli, a.compile_approximates_iff,
    a.circ.compile_tofCount, a.circ.compile_tcount, ?_, rfl⟩
  have h := a.circ.compile_opCount_le
  simp only [AdaptiveCircuit.gateCount, AdaptiveCircuit24.gateCount]
  omega

/-! ### 5. Dynamic full-Clifford circuits (`DynCirc24`, `PaperCircuit24`) -/

/-- Dynamic programs admitting all 24 single-qubit Clifford gates at unit gate cost, with
preparation, measurement with feed-forward, 1-operation reset, and free discard/reuse. -/
inductive DynCirc24 (n : ℕ) : Type where
  | stop : DynCirc24 n
  | prep (w : ℕ) (c : DynCirc24 n) : DynCirc24 n
  | gate (g : Gate24 (Fin n ⊕ ℕ)) (c : DynCirc24 n) : DynCirc24 n
  | meas (w : Fin n ⊕ ℕ) (c₀ c₁ : DynCirc24 n) : DynCirc24 n
  | reset (w : Fin n ⊕ ℕ) (c : DynCirc24 n) : DynCirc24 n
  | discard (w : ℕ) (c : DynCirc24 n) : DynCirc24 n

namespace DynCirc24

variable {n : ℕ}

/-- Place a `Gate24` on the live wires `Live n L` if all its wires are live. -/
def gateLive24 (L : Finset ℕ) : Gate24 (Fin n ⊕ ℕ) → Option (Gate24 (DynCirc.Live n L))
  | .base g => (DynCirc.gateLive L g).map .base
  | .cliff1 w U hU => (DynCirc.liveWire L w).map fun u => .cliff1 u U hU

/-- Kraus operators of a dynamic full-Clifford program. -/
noncomputable def kraus : (L : Finset ℕ) → DynCirc24 n →
    List (Matrix (Bits (Fin n)) (Bits (DynCirc.Live n L)) ℂ)
  | L, stop => (Finset.univ : Finset (Bits {w // w ∈ L})).toList.map (DynCirc.outLive L)
  | L, prep w c => (kraus (insert w L) c).map (· * bemb (DynCirc.prepBits L w))
  | L, gate g c => match gateLive24 L g with
    | some g' => (kraus L c).map (· * g'.op)
    | none => []
  | L, meas w c₀ c₁ => match DynCirc.liveWire L w with
    | some u =>
      (kraus L c₀).map (fun K : Matrix (Bits (Fin n)) (Bits (DynCirc.Live n L)) ℂ =>
          K * Circ.proj u false) ++
        (kraus L c₁).map (fun K : Matrix (Bits (Fin n)) (Bits (DynCirc.Live n L)) ℂ =>
          K * Circ.proj u true)
    | none => []
  | L, reset w c => match DynCirc.liveWire L w with
    | some u =>
      (kraus L c).map (fun K : Matrix (Bits (Fin n)) (Bits (DynCirc.Live n L)) ℂ =>
          K * Circ.proj u false) ++
        (kraus L c).map (fun K : Matrix (Bits (Fin n)) (Bits (DynCirc.Live n L)) ℂ =>
          K * ((Gate.x u).op * Circ.proj u true))
    | none => []
  | L, discard w c => (kraus (L.erase w) c).map (· * (bemb (DynCirc.discBits L w false))ᴴ) ++
      (kraus (L.erase w) c).map (· * (bemb (DynCirc.discBits L w true))ᴴ)

/-- Live-wire discipline for `DynCirc24`. -/
def WF : Finset ℕ → DynCirc24 n → Prop
  | _, stop => True
  | L, prep w c => w ∉ L ∧ WF (insert w L) c
  | L, gate g c => (gateLive24 L g).isSome ∧ WF L c
  | L, meas w c₀ c₁ => (DynCirc.liveWire L w).isSome ∧ WF L c₀ ∧ WF L c₁
  | L, reset w c => (DynCirc.liveWire L w).isSome ∧ WF L c
  | L, discard w c => w ∈ L ∧ WF (L.erase w) c

/-- Elementary predicate (full 24-Clifford + distinct-wire `CNOT` + distinct-wire `Toffoli`). -/
def Elem : DynCirc24 n → Prop
  | stop => True
  | prep _ c => Elem c
  | gate g c => g.Elem ∧ Elem c
  | meas _ c₀ c₁ => Elem c₀ ∧ Elem c₁
  | reset _ c => Elem c
  | discard _ c => Elem c

/-- Clifford+`T` predicate (full 24-Clifford, no Toffoli). -/
def NoToffoli : DynCirc24 n → Prop
  | stop => True
  | prep _ c => NoToffoli c
  | gate g c => g.isToffoli = false ∧ NoToffoli c
  | meas _ c₀ c₁ => NoToffoli c₀ ∧ NoToffoli c₁
  | reset _ c => NoToffoli c
  | discard _ c => NoToffoli c

def tofCount : DynCirc24 n → ℕ
  | stop => 0
  | prep _ c => tofCount c
  | gate g c => g.tof + tofCount c
  | meas _ c₀ c₁ => max (tofCount c₀) (tofCount c₁)
  | reset _ c => tofCount c
  | discard _ c => tofCount c

def tcount : DynCirc24 n → ℕ
  | stop => 0
  | prep _ c => tcount c
  | gate g c => g.cost + tcount c
  | meas _ c₀ c₁ => max (tcount c₀) (tcount c₁)
  | reset _ c => tcount c
  | discard _ c => tcount c

def opCount : DynCirc24 n → ℕ
  | stop => 0
  | prep _ c => 1 + opCount c
  | gate _ c => 1 + opCount c
  | meas _ c₀ c₁ => 1 + max (opCount c₀) (opCount c₁)
  | reset _ c => 1 + opCount c
  | discard _ c => opCount c

def peakWork : Finset ℕ → DynCirc24 n → ℕ
  | L, stop => L.card
  | L, prep w c => max L.card (peakWork (insert w L) c)
  | L, gate _ c => max L.card (peakWork L c)
  | L, meas _ c₀ c₁ => max L.card (max (peakWork L c₀) (peakWork L c₁))
  | L, reset _ c => max L.card (peakWork L c)
  | L, discard w c => max L.card (peakWork (L.erase w) c)

/-- Prepend a list of primitive gates to a `DynCirc n`. -/
def prependGates : List (Gate (Fin n ⊕ ℕ)) → DynCirc n → DynCirc n
  | [], c => c
  | g :: gs, c => .gate g (prependGates gs c)

/-- Compile a `DynCirc24 n` into a primitive `DynCirc n`. -/
noncomputable def toDyn : DynCirc24 n → DynCirc n
  | stop => .stop
  | prep w c => .prep w c.toDyn
  | gate g c => prependGates g.compile c.toDyn
  | meas w c₀ c₁ => .meas w c₀.toDyn c₁.toDyn
  | reset w c => .reset w c.toDyn
  | discard w c => .discard w c.toDyn

private lemma wf_prependGates {L : Finset ℕ} {gs : List (Gate (Fin n ⊕ ℕ))} {c : DynCirc n}
    (hgs : ∀ g ∈ gs, (DynCirc.gateLive L g).isSome) (hc : DynCirc.WF L c) :
    DynCirc.WF L (prependGates gs c) := by
  induction gs with
  | nil => exact hc
  | cons g gs ih =>
    exact ⟨hgs g List.mem_cons_self, ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')⟩

private lemma elem_prependGates {gs : List (Gate (Fin n ⊕ ℕ))} {c : DynCirc n}
    (hgs : ∀ g ∈ gs, g.Elem) (hc : c.Elem) : (prependGates gs c).Elem := by
  induction gs with
  | nil => exact hc
  | cons g gs ih =>
    exact ⟨hgs g List.mem_cons_self, ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')⟩

private lemma noToffoli_prependGates {gs : List (Gate (Fin n ⊕ ℕ))} {c : DynCirc n}
    (hgs : ∀ g ∈ gs, g.isToffoli = false) (hc : c.NoToffoli) :
    (prependGates gs c).NoToffoli := by
  induction gs with
  | nil => exact hc
  | cons g gs ih =>
    exact ⟨hgs g List.mem_cons_self, ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')⟩

private lemma tofCount_prependGates (gs : List (Gate (Fin n ⊕ ℕ))) (c : DynCirc n) :
    (prependGates gs c).tofCount = (gs.map Gate.tof).sum + c.tofCount := by
  induction gs with
  | nil => simp [prependGates]
  | cons g gs ih => simp [prependGates, DynCirc.tofCount, ih, Nat.add_assoc]

private lemma tcount_prependGates (gs : List (Gate (Fin n ⊕ ℕ))) (c : DynCirc n) :
    (prependGates gs c).tcount = (gs.map Gate.cost).sum + c.tcount := by
  induction gs with
  | nil => simp [prependGates]
  | cons g gs ih => simp [prependGates, DynCirc.tcount, ih, Nat.add_assoc]

private lemma opCount_prependGates (gs : List (Gate (Fin n ⊕ ℕ))) (c : DynCirc n) :
    (prependGates gs c).opCount = gs.length + c.opCount := by
  induction gs with
  | nil => simp [prependGates]
  | cons g gs ih => simp [prependGates, DynCirc.opCount, ih]; omega

private lemma peakWork_prependGates (L : Finset ℕ) (gs : List (Gate (Fin n ⊕ ℕ))) (c : DynCirc n) :
    DynCirc.peakWork L (prependGates gs c) = DynCirc.peakWork L c := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [prependGates, DynCirc.peakWork, ih]
    exact max_eq_right (card_le_peakWork L c)

private lemma gateLive_toGate {L : Finset ℕ} {w : Fin n ⊕ ℕ} {u : DynCirc.Live n L}
    (hw : DynCirc.liveWire L w = some u) (g : CliffGen) :
    DynCirc.gateLive L (g.toGate w) = some (g.toGate u) := by
  cases g <;> simp [CliffGen.toGate, DynCirc.gateLive, hw]

private lemma kraus_prependGates_toGate {L : Finset ℕ} {w : Fin n ⊕ ℕ} {u : DynCirc.Live n L}
    (hw : DynCirc.liveWire L w = some u) (gs : List CliffGen) (c : DynCirc n) :
    DynCirc.kraus L (prependGates (gs.map (CliffGen.toGate w)) c) =
      (DynCirc.kraus L c).map (fun K : Matrix (Bits (Fin n)) (Bits (DynCirc.Live n L)) ℂ =>
        K * Circ.listOp (gs.map (CliffGen.toGate u))) := by
  induction gs with
  | nil => simp [prependGates, Circ.listOp]
  | cons g gs ih =>
    simp only [List.map_cons, prependGates, DynCirc.kraus, gateLive_toGate hw g, ih,
      Circ.listOp, List.map_map]
    refine List.map_congr_left fun K _ => ?_
    simp only [Function.comp_apply, Matrix.mul_assoc]

lemma toDyn_wf (c : DynCirc24 n) : ∀ L : Finset ℕ, WF L c → DynCirc.WF L c.toDyn := by
  induction c with
  | stop => intro L _; trivial
  | prep w c ih => intro L h; exact ⟨h.1, ih _ h.2⟩
  | gate g c ih =>
    intro L h
    refine wf_prependGates ?_ (ih L h.2)
    cases g with
    | base g =>
      intro g' hg'
      simp only [Gate24.compile, List.mem_singleton] at hg'
      subst hg'
      simpa [gateLive24] using h.1
    | cliff1 w U hU =>
      obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 h.1
      simp only [gateLive24, Option.map_eq_some_iff] at hg'
      obtain ⟨u, hu, -⟩ := hg'
      intro g0 hg0
      simp only [Gate24.compile, List.mem_map] at hg0
      obtain ⟨cg, -, rfl⟩ := hg0
      simp [gateLive_toGate hu cg]
  | meas w c₀ c₁ ih₀ ih₁ => intro L h; exact ⟨h.1, ih₀ L h.2.1, ih₁ L h.2.2⟩
  | reset w c ih => intro L h; exact ⟨h.1, ih L h.2⟩
  | discard w c ih => intro L h; exact ⟨h.1, ih _ h.2⟩

lemma toDyn_elem {c : DynCirc24 n} (hc : c.Elem) : c.toDyn.Elem := by
  induction c with
  | stop => trivial
  | prep _ c ih => exact ih hc
  | gate g c ih => exact elem_prependGates (Gate24.compile_elem hc.1) (ih hc.2)
  | meas _ c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ hc.1, ih₁ hc.2⟩
  | reset _ c ih => exact ih hc
  | discard _ c ih => exact ih hc

lemma toDyn_noToffoli {c : DynCirc24 n} (hc : c.NoToffoli) : c.toDyn.NoToffoli := by
  induction c with
  | stop => trivial
  | prep _ c ih => exact ih hc
  | gate g c ih => exact noToffoli_prependGates (Gate24.compile_isToffoli hc.1) (ih hc.2)
  | meas _ c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ hc.1, ih₁ hc.2⟩
  | reset _ c ih => exact ih hc
  | discard _ c ih => exact ih hc

lemma toDyn_tofCount (c : DynCirc24 n) : c.toDyn.tofCount = c.tofCount := by
  induction c with
  | stop => rfl
  | prep _ c ih => exact ih
  | gate g c ih => rw [toDyn, tofCount_prependGates, Gate24.compile_tof, ih, tofCount]
  | meas _ c₀ c₁ ih₀ ih₁ => simp [toDyn, DynCirc.tofCount, tofCount, ih₀, ih₁]
  | reset _ c ih => exact ih
  | discard _ c ih => exact ih

lemma toDyn_tcount (c : DynCirc24 n) : c.toDyn.tcount = c.tcount := by
  induction c with
  | stop => rfl
  | prep _ c ih => exact ih
  | gate g c ih => rw [toDyn, tcount_prependGates, Gate24.compile_cost, ih, tcount]
  | meas _ c₀ c₁ ih₀ ih₁ => simp [toDyn, DynCirc.tcount, tcount, ih₀, ih₁]
  | reset _ c ih => exact ih
  | discard _ c ih => exact ih

lemma toDyn_opCount_le (c : DynCirc24 n) : c.toDyn.opCount ≤ 5 * c.opCount := by
  induction c with
  | stop => simp [toDyn, DynCirc.opCount, opCount]
  | prep _ c ih => simp only [toDyn, DynCirc.opCount, opCount]; omega
  | gate g c ih =>
    have hlen := g.compile_length_le
    rw [toDyn, opCount_prependGates, opCount]
    omega
  | meas _ c₀ c₁ ih₀ ih₁ => simp only [toDyn, DynCirc.opCount, opCount]; omega
  | reset _ c ih => simp only [toDyn, DynCirc.opCount, opCount]; omega
  | discard _ c ih => exact ih

lemma toDyn_peakWork (c : DynCirc24 n) : ∀ L : Finset ℕ,
    DynCirc.peakWork L c.toDyn = peakWork L c := by
  induction c with
  | stop => intro L; rfl
  | prep w c ih => intro L; simp [toDyn, DynCirc.peakWork, peakWork, ih]
  | gate g c ih =>
    intro L
    rw [toDyn, peakWork_prependGates, ih, peakWork]
    have hcard : L.card ≤ peakWork L c := by
      rw [← ih L]; exact card_le_peakWork L c.toDyn
    exact (max_eq_right hcard).symm
  | meas w c₀ c₁ ih₀ ih₁ => intro L; simp [toDyn, DynCirc.peakWork, peakWork, ih₀, ih₁]
  | reset w c ih => intro L; simp [toDyn, DynCirc.peakWork, peakWork, ih]
  | discard w c ih => intro L; simp [toDyn, DynCirc.peakWork, peakWork, ih]

private lemma forall₂_map_k {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    (f : α → γ) (g : β → δ) {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hfg : ∀ a b, R a b → S (f a) (g b)) :
    List.Forall₂ S (l₁.map f) (l₂.map g) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hfg _ _ hab) ih

private lemma forall₂_append_k {α β : Type*} {R : α → β → Prop}
    {l₁ l₁' : List α} {l₂ l₂' : List β}
    (h : List.Forall₂ R l₁ l₂) (h' : List.Forall₂ R l₁' l₂') :
    List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂') := by
  induction h with
  | nil => exact h'
  | cons hab _ ih => exact .cons hab ih

lemma toDyn_kraus_phase (c : DynCirc24 n) : ∀ L : Finset ℕ, WF L c →
    List.Forall₂ Circ24.PhaseRel (kraus L c) (DynCirc.kraus L c.toDyn) := by
  induction c with
  | stop =>
    intro L _
    simp only [kraus, toDyn, DynCirc.kraus]
    exact forall₂_map_k _ _ (List.forall₂_iff_get.2 ⟨rfl, fun _ _ _ => rfl⟩)
      fun _ _ h => ⟨1, norm_one, by rw [h, one_smul]⟩
  | prep w c ih =>
    intro L h
    simp only [kraus, toDyn, DynCirc.kraus]
    refine forall₂_map_k _ _ (ih _ h.2) ?_
    rintro K K' ⟨ω, hω, rfl⟩
    exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
  | gate g c ih =>
    intro L h
    cases g with
    | base g =>
      obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 h.1
      simp only [gateLive24, Option.map_eq_some_iff] at hg'
      obtain ⟨g₀, hg₀, rfl⟩ := hg'
      simp only [kraus, gateLive24, hg₀, Option.map_some, Gate24.op, toDyn, Gate24.compile,
        prependGates, DynCirc.kraus]
      refine forall₂_map_k _ _ (ih L h.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩
      exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
    | cliff1 w U hU =>
      obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 h.1
      simp only [gateLive24, Option.map_eq_some_iff] at hg'
      obtain ⟨u, hu, rfl⟩ := hg'
      obtain ⟨ω₀, -, hω₀, hUeq⟩ := Gate24.decomp1Q_spec hU
      have hop : oneQ u U = ω₀ • Circ.listOp ((Gate24.decomp1Q hU).map (CliffGen.toGate u)) := by
        calc oneQ u U = oneQ u (ω₀ • list1Q (Gate24.decomp1Q hU)) := congrArg (oneQ u) hUeq
          _ = ω₀ • oneQ u (list1Q (Gate24.decomp1Q hU)) := oneQ_smul u ω₀ _
          _ = ω₀ • Circ.listOp ((Gate24.decomp1Q hU).map (CliffGen.toGate u)) := by
            rw [listOp_toGate]
      simp only [kraus, gateLive24, hu, Option.map_some, Gate24.op, toDyn, Gate24.compile]
      rw [kraus_prependGates_toGate hu]
      refine forall₂_map_k _ _ (ih L h.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩
      refine ⟨ω * ω₀, by rw [norm_mul, hω, hω₀, mul_one], ?_⟩
      rw [hop, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h.1
    simp only [kraus, toDyn, DynCirc.kraus, hu]
    refine forall₂_append_k ?_ ?_
    · refine forall₂_map_k _ _ (ih₀ L h.2.1) ?_
      rintro K K' ⟨ω, hω, rfl⟩; exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
    · refine forall₂_map_k _ _ (ih₁ L h.2.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩; exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
  | reset w c ih =>
    intro L h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h.1
    simp only [kraus, toDyn, DynCirc.kraus, hu]
    refine forall₂_append_k ?_ ?_
    · refine forall₂_map_k _ _ (ih L h.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩; exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
    · refine forall₂_map_k _ _ (ih L h.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩; exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
  | discard w c ih =>
    intro L h
    simp only [kraus, toDyn, DynCirc.kraus]
    refine forall₂_append_k ?_ ?_
    · refine forall₂_map_k _ _ (ih _ h.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩; exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
    · refine forall₂_map_k _ _ (ih _ h.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩; exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩

end DynCirc24

/-- Dynamic circuit with fixed data outputs admitting all 24 single-qubit Clifford gates at unit cost. -/
structure PaperCircuit24 (N : ℕ) where
  n : ℕ
  prog : DynCirc24 n
  dim_le : N ≤ 2 ^ n

namespace PaperCircuit24

variable {N : ℕ} (p : PaperCircuit24 N)

def WF : Prop := DynCirc24.WF ∅ p.prog

def Elem : Prop := p.prog.Elem

def NoToffoli : Prop := p.prog.NoToffoli

def tofCount : ℕ := p.prog.tofCount

def tcount : ℕ := p.prog.tcount

def gateCount : ℕ := (p.n - Nat.clog 2 N) + p.prog.opCount

def peakWidth : ℕ := p.n + DynCirc24.peakWork ∅ p.prog

noncomputable def inEmb : Matrix (Bits (DynCirc.Live p.n ∅)) (Fin N) ℂ :=
  bemb fun j : Fin N => (Sum.elim (binEnc p.n j) fun _ => false : Bits (DynCirc.Live p.n ∅))

noncomputable def kraus : List (Matrix (Bits (Fin p.n)) (Fin N) ℂ) :=
  (DynCirc24.kraus ∅ p.prog).map (· * p.inEmb)

def Approximates (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ), TraceNormLE X 1 →
    TraceNormLE ((p.kraus.map fun K => (K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
        (K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ).sum -
      ((bemb (fun i : Fin N => binEnc p.n i) * U) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
        ((bemb (fun i : Fin N => binEnc p.n i) * U) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ) ε

/-- Compile into a primitive `PaperCircuit N` preserving `peakWidth`, `tofCount`, `tcount`, and
the data-output quantum channel exactly. -/
noncomputable abbrev toPaper : PaperCircuit N where
  n := p.n
  prog := p.prog.toDyn
  dim_le := p.dim_le

theorem toPaper_wf (hp : p.WF) : p.toPaper.WF := DynCirc24.toDyn_wf p.prog ∅ hp

theorem toPaper_elem (he : p.Elem) : p.toPaper.Elem := DynCirc24.toDyn_elem he

theorem toPaper_noToffoli (hnt : p.NoToffoli) : p.toPaper.NoToffoli :=
  DynCirc24.toDyn_noToffoli hnt

theorem toPaper_tofCount : p.toPaper.tofCount = p.tofCount := DynCirc24.toDyn_tofCount p.prog

theorem toPaper_tcount : p.toPaper.tcount = p.tcount := DynCirc24.toDyn_tcount p.prog

theorem toPaper_peakWidth : p.toPaper.peakWidth = p.peakWidth := by
  simp [toPaper, PaperCircuit.peakWidth, peakWidth, DynCirc24.toDyn_peakWork]

theorem toPaper_gateCount_le : p.toPaper.gateCount ≤ 5 * p.gateCount := by
  have h := DynCirc24.toDyn_opCount_le p.prog
  simp only [toPaper, PaperCircuit.gateCount, gateCount]
  omega

theorem toPaper_approximates_iff (hp : p.WF) (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    p.toPaper.Approximates U ε ↔ p.Approximates U ε := by
  have hch : ∀ (k : ℕ) (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ),
      (p.kraus.map fun K => conjRef k K X).sum =
        (p.toPaper.kraus.map fun K => conjRef k K X).sum := by
    intro k X
    rw [kraus, PaperCircuit.kraus, List.map_map, List.map_map]
    refine sum_map_eq_of_forall₂ ?_ (DynCirc24.toDyn_kraus_phase p.prog ∅ hp)
    rintro K K' ⟨ω, hω, rfl⟩
    show conjRef k ((ω • K') * p.inEmb) X = conjRef k (K' * p.toPaper.inEmb) X
    rw [Matrix.smul_mul, conjRef_phase_eq k hω]
    rfl
  constructor <;> intro h k X hX
  · have h1 := h k X hX
    change TraceNormLE ((p.toPaper.kraus.map fun K => conjRef k K X).sum - _) ε at h1
    change TraceNormLE ((p.kraus.map fun K => conjRef k K X).sum - _) ε
    rw [hch k X]
    exact h1
  · have h1 := h k X hX
    change TraceNormLE ((p.kraus.map fun K => conjRef k K X).sum - _) ε at h1
    change TraceNormLE ((p.toPaper.kraus.map fun K => conjRef k K X).sum - _) ε
    rw [← hch k X]
    exact h1

end PaperCircuit24

/-! ### 6. Full-Clifford lower bounds (static `AdaptiveCircuit24` and dynamic `PaperCircuit24`) -/

section StaticFullClifford

theorem tofLower_cliff24 {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε)
    {Tb : ℝ} (hTb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).tofCount : ℝ) ≤ Tb) :
    1 / 2 ^ 19 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb :=
  tofLower hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨Circ24.compile_elem (hF U hU).1,
      ((F U).compile_approximates_iff U ε).2 (hF U hU).2⟩)
    (fun U hU => by rw [(F U).compile_spec.2.2.2.1]; exact hTb U hU)

theorem gateLower_cliff24 {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε)
    {Gb : ℝ} (hGb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) :
    1 / 2 ^ 18 / 220 * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb := by
  have h := gateLower hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨Circ24.compile_elem (hF U hU).1,
      ((F U).compile_approximates_iff U ε).2 (hF U hU).2⟩)
    (Gb := 5 * Gb) (fun U hU => by
      have h5 : ((F U).compile.gateCount : ℝ) ≤ 5 * (F U).gateCount := by
        exact_mod_cast (F U).compile_spec.2.2.2.2.2.1
      linarith [hGb U hU])
  linarith

theorem width_product_cliff24 {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε)
    {Tb Wb : ℝ} (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb) :
    1 / 2 ^ 30 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb :=
  width_product_main hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨Circ24.compile_elem (hF U hU).1,
      ((F U).compile_approximates_iff U ε).2 (hF U hU).2⟩)
    (fun U hU => ⟨by rw [(F U).compile_spec.2.2.2.1]; exact (hB U hU).1,
      by rw [(F U).compile_spec.2.2.2.2.2.2]; exact (hB U hU).2⟩)

theorem widthLower_cliff24 {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε)
    {K Tb Wb : ℝ} (hK : 0 ≤ K) (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb)
    (hTb : Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε)) :
    min 1 (1 / 2 ^ 27 / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb :=
  widthLower hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨Circ24.compile_elem (hF U hU).1,
      ((F U).compile_approximates_iff U ε).2 (hF U hU).2⟩)
    hK (fun U hU => ⟨by rw [(F U).compile_spec.2.2.2.1]; exact (hB U hU).1,
      by rw [(F U).compile_spec.2.2.2.2.2.2]; exact (hB U hU).2⟩) hTb

theorem tLower_cliff24_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε)
    {Tb : ℝ} (hTb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).tcount : ℝ) ≤ Tb) :
    1 / 2 ^ 19 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb :=
  tLower_cliffordT hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨Circ24.compile_noToffoli (hF U hU).1,
      ((F U).compile_approximates_iff U ε).2 (hF U hU).2⟩)
    (fun U hU => by rw [(F U).compile_spec.2.2.2.2.1]; exact hTb U hU)

theorem gateLower_cliff24_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε)
    {Gb : ℝ} (hGb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) :
    1 / 2 ^ 18 / 220 * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb := by
  have h := gateLower_cliffordT hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨Circ24.compile_noToffoli (hF U hU).1,
      ((F U).compile_approximates_iff U ε).2 (hF U hU).2⟩)
    (Gb := 5 * Gb) (fun U hU => by
      have h5 : ((F U).compile.gateCount : ℝ) ≤ 5 * (F U).gateCount := by
        exact_mod_cast (F U).compile_spec.2.2.2.2.2.1
      linarith [hGb U hU])
  linarith

theorem width_product_cliff24_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε)
    {Tb Wb : ℝ} (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb) :
    1 / 2 ^ 30 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb :=
  width_product_cliffordT hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨Circ24.compile_noToffoli (hF U hU).1,
      ((F U).compile_approximates_iff U ε).2 (hF U hU).2⟩)
    (fun U hU => ⟨by rw [(F U).compile_spec.2.2.2.2.1]; exact (hB U hU).1,
      by rw [(F U).compile_spec.2.2.2.2.2.2]; exact (hB U hU).2⟩)

theorem widthLower_cliff24_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε)
    {K Tb Wb : ℝ} (hK : 0 ≤ K) (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb)
    (hTb : Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε)) :
    min 1 (1 / 2 ^ 27 / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb :=
  widthLower_cliffordT hN hε0 hε1 hL (fun U => (F U).compile)
    (fun U hU => ⟨Circ24.compile_noToffoli (hF U hU).1,
      ((F U).compile_approximates_iff U ε).2 (hF U hU).2⟩)
    hK (fun U hU => ⟨by rw [(F U).compile_spec.2.2.2.2.1]; exact (hB U hU).1,
      by rw [(F U).compile_spec.2.2.2.2.2.2]; exact (hB U hU).2⟩) hTb

end StaticFullClifford

section DynamicFullClifford

theorem tofLower_paper_cliff24 {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    {Tb : ℝ} (hTb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).tofCount : ℝ) ≤ Tb) :
    1 / 2 ^ 19 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb :=
  tofLower_paper hN hε0 hε1 hL (fun U => (F U).toPaper)
    (fun U hU => ⟨(F U).toPaper_wf (hF U hU).1, (F U).toPaper_elem (hF U hU).2.1,
      ((F U).toPaper_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (fun U hU => by rw [(F U).toPaper_tofCount]; exact hTb U hU)

theorem gateLower_paper_cliff24 {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    {Gb : ℝ} (hGb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) :
    1 / 2 ^ 18 / 660 * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb := by
  have h := gateLower_paper hN hε0 hε1 hL (fun U => (F U).toPaper)
    (fun U hU => ⟨(F U).toPaper_wf (hF U hU).1, (F U).toPaper_elem (hF U hU).2.1,
      ((F U).toPaper_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (Gb := 5 * Gb) (fun U hU => by
      have h5 : ((F U).toPaper.gateCount : ℝ) ≤ 5 * (F U).gateCount := by
        exact_mod_cast (F U).toPaper_gateCount_le
      linarith [hGb U hU])
  linarith

theorem width_product_paper_cliff24 {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    {Tb Wb : ℝ} (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) :
    1 / 2 ^ 30 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb :=
  width_product_paper hN hε0 hε1 hL (fun U => (F U).toPaper)
    (fun U hU => ⟨(F U).toPaper_wf (hF U hU).1, (F U).toPaper_elem (hF U hU).2.1,
      ((F U).toPaper_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (fun U hU => ⟨by rw [(F U).toPaper_tofCount]; exact (hB U hU).1,
      by rw [(F U).toPaper_peakWidth]; exact (hB U hU).2⟩)

theorem widthLower_paper_cliff24 {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    {K Tb Wb : ℝ} (hK : 0 ≤ K) (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb)
    (hTb : Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε)) :
    min 1 (1 / 2 ^ 27 / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb :=
  widthLower_paper hN hε0 hε1 hL (fun U => (F U).toPaper)
    (fun U hU => ⟨(F U).toPaper_wf (hF U hU).1, (F U).toPaper_elem (hF U hU).2.1,
      ((F U).toPaper_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    hK (fun U hU => ⟨by rw [(F U).toPaper_tofCount]; exact (hB U hU).1,
      by rw [(F U).toPaper_peakWidth]; exact (hB U hU).2⟩) hTb

theorem tLower_paper_cliff24_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    {Tb : ℝ} (hTb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).tcount : ℝ) ≤ Tb) :
    1 / 2 ^ 19 * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb :=
  tLower_paper_cliffordT hN hε0 hε1 hL (fun U => (F U).toPaper)
    (fun U hU => ⟨(F U).toPaper_wf (hF U hU).1, (F U).toPaper_noToffoli (hF U hU).2.1,
      ((F U).toPaper_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (fun U hU => by rw [(F U).toPaper_tcount]; exact hTb U hU)

theorem gateLower_paper_cliff24_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    {Gb : ℝ} (hGb : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) :
    1 / 2 ^ 18 / 660 * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb := by
  have h := gateLower_paper_cliffordT hN hε0 hε1 hL (fun U => (F U).toPaper)
    (fun U hU => ⟨(F U).toPaper_wf (hF U hU).1, (F U).toPaper_noToffoli (hF U hU).2.1,
      ((F U).toPaper_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (Gb := 5 * Gb) (fun U hU => by
      have h5 : ((F U).toPaper.gateCount : ℝ) ≤ 5 * (F U).gateCount := by
        exact_mod_cast (F U).toPaper_gateCount_le
      linarith [hGb U hU])
  linarith

theorem width_product_paper_cliff24_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    {Tb Wb : ℝ} (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) :
    1 / 2 ^ 30 * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb :=
  width_product_paper_cliffordT hN hε0 hε1 hL (fun U => (F U).toPaper)
    (fun U hU => ⟨(F U).toPaper_wf (hF U hU).1, (F U).toPaper_noToffoli (hF U hU).2.1,
      ((F U).toPaper_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    (fun U hU => ⟨by rw [(F U).toPaper_tcount]; exact (hB U hU).1,
      by rw [(F U).toPaper_peakWidth]; exact (hB U hU).2⟩)

theorem widthLower_paper_cliff24_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuit24 N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε)
    {K Tb Wb : ℝ} (hK : 0 ≤ K) (hB : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb)
    (hTb : Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε)) :
    min 1 (1 / 2 ^ 27 / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb :=
  widthLower_paper_cliffordT hN hε0 hε1 hL (fun U => (F U).toPaper)
    (fun U hU => ⟨(F U).toPaper_wf (hF U hU).1, (F U).toPaper_noToffoli (hF U hU).2.1,
      ((F U).toPaper_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2⟩)
    hK (fun U hU => ⟨by rw [(F U).toPaper_tcount]; exact (hB U hU).1,
      by rw [(F U).toPaper_peakWidth]; exact (hB U hU).2⟩) hTb

end DynamicFullClifford

end Lower

/-! ### 7. Headline full-Clifford statements (static and dynamic, Toffoli and Clifford+`T`) -/

/-- **Full-Clifford `LowerStatement`** for static `AdaptiveCircuit24 N`, with `Wb * Tb`. -/
def LowerStatementFullClifford : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → Lower.AdaptiveCircuit24 N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).width : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb

/-- **Full-Clifford `LowerStatementCliffordT`** for static `AdaptiveCircuit24 N`, with `Wb * Tb`. -/
def LowerStatementCliffordTFullClifford : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → Lower.AdaptiveCircuit24 N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).width : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb

/-- **Full-Clifford `LowerStatementPaperModel`** for dynamic `PaperCircuit24 N` (`peakWidth`),
with `Wb * Tb`. -/
def LowerStatementPaperModelFullClifford : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → Lower.PaperCircuit24 N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb

/-- **Full-Clifford dynamic Clifford+`T` lower bounds** for `PaperCircuit24 N` (`peakWidth`),
with `Wb * Tb`. -/
def LowerStatementPaperModelCliffordTFullClifford : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → Lower.PaperCircuit24 N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).gateCount : ℝ) ≤ Gb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb ∧
      c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb ∧
      c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb

/-- **Full-Clifford `LowerWidthStatement`** (no `Gb`), static `AdaptiveCircuit24 N`. -/
def LowerWidthStatementFullClifford : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → Lower.AdaptiveCircuit24 N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb) →
      Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε) →
      min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb

/-- **Full-Clifford `LowerWidthStatement`** (no `Gb`), dynamic `PaperCircuit24 N` (`peakWidth`). -/
def LowerWidthStatementPaperModelFullClifford : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → Lower.PaperCircuit24 N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε) →
      min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb

/-- **Full-Clifford Clifford+`T` `LowerWidthStatement`** (no `Gb`), static `AdaptiveCircuit24 N`. -/
def LowerWidthStatementCliffordTFullClifford : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → Lower.AdaptiveCircuit24 N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).width : ℝ) ≤ Wb) →
      Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε) →
      min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb

/-- **Full-Clifford Clifford+`T` `LowerWidthStatement`** (no `Gb`), dynamic `PaperCircuit24 N`. -/
def LowerWidthStatementPaperModelCliffordTFullClifford : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → Lower.PaperCircuit24 N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε) →
      min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb

namespace Lower

theorem lowerStatementFullClifford : LowerStatementFullClifford := by
  refine ⟨1 / 2 ^ 30, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb hB
  have hℓ := one_le_ell hε0 hε1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hT := tofLower_cliff24 hN hε0 hε1 hL F hF (fun U hU => (hB U hU).1)
  have hG := gateLower_cliff24 hN hε0 hε1 hL F hF (fun U hU => (hB U hU).2.1)
  have hP := width_product_cliff24 hN hε0 hε1 hL F hF (fun U hU => ⟨(hB U hU).1, (hB U hU).2.2⟩)
  refine ⟨?_, ?_, hP⟩
  · have hX : (0 : ℝ) ≤ N * Real.sqrt (ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 19) hX).trans hT
  · have hX : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 18 / 220) hX).trans hG

theorem lowerStatementCliffordTFullClifford : LowerStatementCliffordTFullClifford := by
  refine ⟨1 / 2 ^ 30, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb hB
  have hℓ := one_le_ell hε0 hε1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hT := tLower_cliff24_cliffordT hN hε0 hε1 hL F hF (fun U hU => (hB U hU).1)
  have hG := gateLower_cliff24_cliffordT hN hε0 hε1 hL F hF (fun U hU => (hB U hU).2.1)
  have hP := width_product_cliff24_cliffordT hN hε0 hε1 hL F hF
    (fun U hU => ⟨(hB U hU).1, (hB U hU).2.2⟩)
  refine ⟨?_, ?_, hP⟩
  · have hX : (0 : ℝ) ≤ N * Real.sqrt (ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 19) hX).trans hT
  · have hX : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 18 / 220) hX).trans hG

theorem lowerStatementPaperModelFullClifford : LowerStatementPaperModelFullClifford := by
  refine ⟨1 / 2 ^ 30, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb hB
  have hℓ := one_le_ell hε0 hε1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hT := tofLower_paper_cliff24 hN hε0 hε1 hL F hF (fun U hU => (hB U hU).1)
  have hG := gateLower_paper_cliff24 hN hε0 hε1 hL F hF (fun U hU => (hB U hU).2.1)
  have hP := width_product_paper_cliff24 hN hε0 hε1 hL F hF
    (fun U hU => ⟨(hB U hU).1, (hB U hU).2.2⟩)
  refine ⟨?_, ?_, hP⟩
  · have hX : (0 : ℝ) ≤ N * Real.sqrt (ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 19) hX).trans hT
  · have hX : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 18 / 660) hX).trans hG

theorem lowerStatementPaperModelCliffordTFullClifford :
    LowerStatementPaperModelCliffordTFullClifford := by
  refine ⟨1 / 2 ^ 30, 2 ^ 100, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb hB
  have hℓ := one_le_ell hε0 hε1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog : 0 ≤ Real.logb 2 (2 + N * ell ε) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hT := tLower_paper_cliff24_cliffordT hN hε0 hε1 hL F hF (fun U hU => (hB U hU).1)
  have hG := gateLower_paper_cliff24_cliffordT hN hε0 hε1 hL F hF (fun U hU => (hB U hU).2.1)
  have hP := width_product_paper_cliff24_cliffordT hN hε0 hε1 hL F hF
    (fun U hU => ⟨(hB U hU).1, (hB U hU).2.2⟩)
  refine ⟨?_, ?_, hP⟩
  · have hX : (0 : ℝ) ≤ N * Real.sqrt (ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 19) hX).trans hT
  · have hX : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε := by positivity
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 18 / 660) hX).trans hG

theorem lowerWidthStatementFullClifford : LowerWidthStatementFullClifford :=
  ⟨1 / 2 ^ 27, 2 ^ 21, by positivity, fun _ hK _ hN _ hε0 hε1 hL F hF _ _ hB hTb =>
    widthLower_cliff24 hN hε0 hε1 hL F hF hK hB hTb⟩

theorem lowerWidthStatementPaperModelFullClifford : LowerWidthStatementPaperModelFullClifford :=
  ⟨1 / 2 ^ 27, 2 ^ 21, by positivity, fun _ hK _ hN _ hε0 hε1 hL F hF _ _ hB hTb =>
    widthLower_paper_cliff24 hN hε0 hε1 hL F hF hK hB hTb⟩

theorem lowerWidthStatementCliffordTFullClifford : LowerWidthStatementCliffordTFullClifford :=
  ⟨1 / 2 ^ 27, 2 ^ 21, by positivity, fun _ hK _ hN _ hε0 hε1 hL F hF _ _ hB hTb =>
    widthLower_cliff24_cliffordT hN hε0 hε1 hL F hF hK hB hTb⟩

theorem lowerWidthStatementPaperModelCliffordTFullClifford :
    LowerWidthStatementPaperModelCliffordTFullClifford :=
  ⟨1 / 2 ^ 27, 2 ^ 21, by positivity, fun _ hK _ hN _ hε0 hε1 hL F hF _ _ hB hTb =>
    widthLower_paper_cliff24_cliffordT hN hε0 hε1 hL F hF hK hB hTb⟩

end Lower

end Graded
