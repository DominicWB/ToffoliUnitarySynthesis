import GradedSynthesis.Closures.DynamicModel.DynGenSim

/-!
# Single-wire Clifford primitives for the general live-wire model

The normalization follows the argument in `CliffordNormalizer/FullClifford.lean`.
The GenModel namespace keeps the two overlays independent. Here the
word semantics uses GenModel.opsProd, shared with the output-swap proof.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace Graded.GenModel

open Lower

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
    opsProd (gs.map (CliffGen.toGate w)) = oneQ w (list1Q gs) := by
  induction gs with
  | nil => simp [opsProd, list1Q, oneQ_one]
  | cons g gs ih =>
    simp only [List.map_cons, opsProd, ih, g.toGate_op, list1Q, ← oneQ_mul]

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
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ g.op = ω • opsProd g.compile := by
  cases g with
  | base g =>
    exact ⟨1, norm_one, by simp [op, compile, opsProd]⟩
  | cliff1 i U hU =>
    obtain ⟨ω, -, hω, hUeq⟩ := decomp1Q_spec hU
    refine ⟨ω, hω, ?_⟩
    calc oneQ i U = oneQ i (ω • list1Q (decomp1Q hU)) := congrArg (oneQ i) hUeq
      _ = ω • oneQ i (list1Q (decomp1Q hU)) := oneQ_smul i ω _
      _ = ω • opsProd ((decomp1Q hU).map (CliffGen.toGate i)) := by rw [listOp_toGate]

end Gate24

end Graded.GenModel
