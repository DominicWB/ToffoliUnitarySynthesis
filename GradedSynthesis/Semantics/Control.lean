import GradedSynthesis.Semantics.Measure

/-!
# Controlled gates

`ctrlOp c M = |0⟩⟨0|_c ⊗ 1 + |1⟩⟨1|_c ⊗ M`. Every library gate `g` not touching the control `c`
or the clean ancilla `q` has a controlled version `g.ctrl c q`, a short exact Clifford+T gate
list: e.g. a controlled `T` is `Toffoli(c, t, q); T(q); Toffoli(c, t, q)`, and a controlled
Hadamard is `A† CNOT A` with `A = S H T H S†`. The ancilla is returned to `|0⟩`.
-/

open Matrix

namespace Graded

/-! ### Scalars -/

lemma omega8_eq : omega8 = invSqrt2 * (1 + Complex.I) := by
  unfold omega8 invSqrt2
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  rw [this]; push_cast; ring

lemma omega8inv_eq : omega8inv = invSqrt2 * (1 - Complex.I) := by
  unfold omega8inv invSqrt2
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  rw [this]; push_cast; ring

/-! ### The controlled Hadamard identity -/

/-- Single-qubit matrices. -/
noncomputable def sMat : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = b then (if a then Complex.I else 1) else 0
noncomputable def sdgMat : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then (if a then -Complex.I else 1) else 0
noncomputable def tMat : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = b then (if a then omega8 else 1) else 0
noncomputable def tdgMat : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then (if a then omega8inv else 1) else 0
def xMat : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = !b then 1 else 0

/-- `A = S H T H S†` conjugates `X` to `H`: `A† X A = H`, written as `(S H T† H S†) X (S H T H S†)`. -/
lemma ctrlH_core :
    sMat * hadamardMat * tdgMat * hadamardMat * sdgMat * xMat *
      (sMat * hadamardMat * tMat * hadamardMat * sdgMat) = hadamardMat := by
  have h := invSqrt2_mul_self
  have hI := Complex.I_sq
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool, sMat, sdgMat, tMat, tdgMat, xMat, hadamardMat,
    Matrix.of_apply, omega8_eq, omega8inv_eq]
  cases a <;> cases b
  · simp
    linear_combination (2 * invSqrt2 * (2 * invSqrt2 ^ 2 + 1)) * h + (-4 * invSqrt2 ^ 5) * hI
  · simp
    linear_combination (2 * invSqrt2 * (2 * invSqrt2 ^ 2 + 1)) * h + (-4 * invSqrt2 ^ 5) * hI
  · simp
    linear_combination (2 * invSqrt2 * (2 * invSqrt2 ^ 2 + 1)) * h + (-4 * invSqrt2 ^ 5) * hI
  · simp
    linear_combination (-2 * invSqrt2 * (2 * invSqrt2 ^ 2 + 1)) * h +
      (-4 * invSqrt2 ^ 5 * (Complex.I ^ 2 - 1)) * hI

lemma xMat_eq_mono_bool : xMat = Matrix.of fun a b => if a = !b then (1 : ℂ) else 0 := rfl

/-! ### Controlled operators -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ctrlOp c M`: identity when the control wire `c` is `0`, and `M` when it is `1`. -/
noncomputable def ctrlOp (c : ι) (M : Op ι) : Op ι := Circ.proj c false + Circ.proj c true * M

lemma proj_mul_proj_same (c : ι) (b b' : Bool) :
    Circ.proj c b * Circ.proj c b' = if b = b' then Circ.proj c b else 0 := by
  unfold Circ.proj
  rw [mono_mul_mono]
  split_ifs with h
  · subst h
    apply mono_congr
    · intro z; simp only [id]; split_ifs <;> simp
    · intro _ _; rfl
  · ext x y
    simp only [mono_apply, id, Matrix.zero_apply]
    split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; exact h (h2.symm.trans h3)) | simp_all

/-- Projectors commute with monomial matrices that preserve the projected wire. -/
lemma proj_comm_mono (c : ι) (b : Bool) (φ : Bits ι → Bits ι) (θ : Bits ι → ℂ)
    (hφ : ∀ z, φ z c = z c) : Circ.proj c b * mono φ θ = mono φ θ * Circ.proj c b := by
  unfold Circ.proj
  rw [mono_mul_mono, mono_mul_mono]
  apply mono_congr
  · intro z; simp only [id, hφ]; ring
  · intro _ _; rfl

/-- Projectors commute with single-qubit operators on other wires. -/
lemma proj_comm_oneQ {c t : ι} (hct : c ≠ t) (b : Bool) (g : Matrix Bool Bool ℂ) :
    Circ.proj c b * oneQ t g = oneQ t g * Circ.proj c b := by
  ext z z'
  unfold Circ.proj
  rw [mono_mul_apply, mul_mono_apply]
  rw [Finset.sum_eq_single z]
  · simp only [id, if_true]
    rw [oneQ_apply]
    by_cases h : z = Function.update z' t (z t)
    · have : z c = z' c := by rw [h, Function.update_of_ne hct]
      rw [if_pos h, this]; ring
    · rw [if_neg h]; ring
  · intro y _ hy
    rw [if_neg (fun h => hy (by simpa [id] using h.symm))]
  · simp

lemma proj_false_mul_true (c : ι) : Circ.proj c false * Circ.proj c true = 0 := by
  rw [proj_mul_proj_same]; simp

lemma proj_true_mul_false (c : ι) : Circ.proj c true * Circ.proj c false = 0 := by
  rw [proj_mul_proj_same]; simp

lemma proj_idem (c : ι) (b : Bool) : Circ.proj c b * Circ.proj c b = Circ.proj c b := by
  rw [proj_mul_proj_same]; simp

lemma ctrlOp_mul {c : ι} {M N : Op ι} (hM : ∀ b, Circ.proj c b * M = M * Circ.proj c b) :
    ctrlOp c M * ctrlOp c N = ctrlOp c (M * N) := by
  unfold ctrlOp
  have e1 : Circ.proj c false * (Circ.proj c true * N) = 0 := by
    rw [← Matrix.mul_assoc, proj_false_mul_true, Matrix.zero_mul]
  have e2 : Circ.proj c true * M * Circ.proj c false = 0 := by
    rw [Matrix.mul_assoc, ← hM false, ← Matrix.mul_assoc, proj_true_mul_false, Matrix.zero_mul]
  have e3 : Circ.proj c true * M * (Circ.proj c true * N) = Circ.proj c true * (M * N) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, ← hM true, Matrix.mul_assoc, ← Matrix.mul_assoc,
      proj_idem]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, proj_idem, e1, e2, e3, add_zero, zero_add]

lemma ctrlOp_mono {c : ι} (φ : Bits ι → Bits ι) (θ : Bits ι → ℂ) (hφ : ∀ z, φ z c = z c) :
    ctrlOp c (mono φ θ) =
      mono (fun z => if z c then φ z else z) fun z => if z c then θ z else 1 := by
  unfold ctrlOp Circ.proj
  rw [mono_mul_mono]
  ext x y
  simp only [Matrix.add_apply, mono_apply, id, Function.comp_apply, hφ]
  by_cases hy : y c
  · simp [hy]
  · simp [hy]

/-! ### Single-qubit gates as `oneQ` -/

/-- A diagonal single-qubit matrix. -/
noncomputable def dMat (ω : ℂ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then (if a then ω else 1) else 0

lemma oneQ_dMat (t : ι) (ω : ℂ) : oneQ t (dMat ω) = mono id (phaseOn t ω) := by
  ext z z'
  rw [oneQ_apply, mono_apply]
  simp only [dMat, Matrix.of_apply, id, phaseOn]
  by_cases h : z = z'
  · subst h; simp
  · rw [if_neg h]
    by_cases h1 : z = Function.update z' t (z t)
    · rw [if_pos h1, if_neg]
      intro h2; apply h; rw [h1, h2]; simp
    · rw [if_neg h1]

lemma oneQ_xMat (t : ι) : oneQ t xMat = mono (xFun t) fun _ => 1 := by
  ext z z'
  rw [oneQ_apply, mono_apply]
  simp only [xMat, Matrix.of_apply, xFun]
  by_cases h : z = Function.update z' t (!z' t)
  · rw [if_pos h]
    have h1 : z = Function.update z' t (z t) := by rw [h]; simp
    rw [if_pos h1, if_pos (by rw [h]; simp)]
  · rw [if_neg h]
    by_cases h1 : z = Function.update z' t (z t)
    · rw [if_pos h1, if_neg]
      intro h2; apply h; rw [h1, h2]
    · rw [if_neg h1]

lemma sMat_eq : sMat = dMat Complex.I := rfl
lemma sdgMat_eq : sdgMat = dMat (-Complex.I) := rfl
lemma tMat_eq : tMat = dMat omega8 := rfl
lemma tdgMat_eq : tdgMat = dMat omega8inv := rfl

lemma op_s (t : ι) : (Gate.s t).op = oneQ t sMat := by
  rw [sMat_eq, oneQ_dMat]; rfl
lemma op_sdg (t : ι) : (Gate.sdg t).op = oneQ t sdgMat := by
  rw [sdgMat_eq, oneQ_dMat]; rfl
lemma op_t (t : ι) : (Gate.t t).op = oneQ t tMat := by
  rw [tMat_eq, oneQ_dMat]; rfl
lemma op_tdg (t : ι) : (Gate.tdg t).op = oneQ t tdgMat := by
  rw [tdgMat_eq, oneQ_dMat]; rfl
lemma op_x (t : ι) : (Gate.x t).op = oneQ t xMat := by
  rw [oneQ_xMat]; rfl

lemma dMat_mul (ω ω' : ℂ) : dMat ω * dMat ω' = dMat (ω * ω') := by
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool, dMat, Matrix.of_apply]
  cases a <;> cases b <;> simp

lemma dMat_one : dMat 1 = 1 := by
  ext a b; simp only [dMat, Matrix.of_apply, Matrix.one_apply]; cases a <;> cases b <;> simp

lemma hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  have h := invSqrt2_mul_self
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool, hadamardMat, Matrix.of_apply, Matrix.one_apply]
  cases a <;> cases b <;> simp <;> linear_combination (2 : ℂ) * h

lemma omega8inv_mul_omega8 : omega8inv * omega8 = 1 := by
  rw [omega8_eq, omega8inv_eq]
  have h := invSqrt2_mul_self
  have hI := Complex.I_sq
  linear_combination (2 : ℂ) * h - invSqrt2 * invSqrt2 * hI

lemma omega8_mul_omega8inv : omega8 * omega8inv = 1 := by
  rw [mul_comm]; exact omega8inv_mul_omega8

/-- `A† A = 1` for `A = S H T H S†`. -/
lemma ctrlH_unitary :
    sMat * hadamardMat * tdgMat * hadamardMat * sdgMat *
      (sMat * hadamardMat * tMat * hadamardMat * sdgMat) = 1 := by
  have e1 : sdgMat * sMat = 1 := by
    rw [sdgMat_eq, sMat_eq, dMat_mul, ← dMat_one]; congr 1; rw [neg_mul, Complex.I_mul_I]; ring
  have e2 : tdgMat * tMat = 1 := by
    rw [tdgMat_eq, tMat_eq, dMat_mul, omega8inv_mul_omega8, dMat_one]
  have e3 : sMat * sdgMat = 1 := by
    rw [sdgMat_eq, sMat_eq, dMat_mul, ← dMat_one]; congr 1; rw [mul_neg, Complex.I_mul_I]; ring
  calc sMat * hadamardMat * tdgMat * hadamardMat * sdgMat *
        (sMat * hadamardMat * tMat * hadamardMat * sdgMat)
      = sMat * hadamardMat * tdgMat * hadamardMat * (sdgMat * sMat) * hadamardMat * tMat *
          hadamardMat * sdgMat := by simp only [Matrix.mul_assoc]
    _ = sMat * hadamardMat * (tdgMat * tMat) * hadamardMat * sdgMat := by
        rw [e1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc hadamardMat hadamardMat, hadamardMat_mul_self, Matrix.one_mul]
    _ = 1 := by
        rw [e2, Matrix.mul_one, Matrix.mul_assoc sMat, hadamardMat_mul_self, Matrix.mul_one, e3]

/-! ### Commutation with projectors -/

lemma zMat_eq : hadamardMat * xMat * hadamardMat = dMat (-1) := by
  have h := invSqrt2_mul_self
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool, hadamardMat, xMat, dMat, Matrix.of_apply]
  cases a <;> cases b <;> simp <;>
    first | linear_combination (2 : ℂ) * h | linear_combination (-2 : ℂ) * h

lemma op_z (i : ι) : (Gate.z i).op = oneQ i (dMat (-1)) := by
  rw [oneQ_dMat]; rfl

lemma op_eq_oneQ_h (i : ι) : (Gate.h i).op = oneQ i hadamardMat := rfl

/-- A projector on a wire not touched by a gate commutes with the gate. -/
lemma proj_comm_op {v : ι} (g : Gate ι) (hv : v ∉ g.wires) (b : Bool) :
    Circ.proj v b * g.op = g.op * Circ.proj v b := by
  cases g with
  | h i =>
    apply proj_comm_oneQ
    intro h; apply hv; simp [Gate.wires, h]
  | _ =>
    rw [Gate.op_eq_mono _ rfl]
    apply proj_comm_mono
    intro z
    exact Circ.gate_fn_apply_of_not_mem _ z v hv

lemma proj_comm_listOp {v : ι} (gs : List (Gate ι)) (hv : ∀ g ∈ gs, v ∉ g.wires) (b : Bool) :
    Circ.proj v b * Circ.listOp gs = Circ.listOp gs * Circ.proj v b := by
  induction gs with
  | nil => simp [Circ.listOp]
  | cons g gs ih =>
    rw [Circ.listOp, ← Matrix.mul_assoc, ih (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg')),
      Matrix.mul_assoc, proj_comm_op g (hv g List.mem_cons_self), Matrix.mul_assoc]

lemma proj_comm_proj (v w : ι) (b b' : Bool) :
    Circ.proj v b * Circ.proj w b' = Circ.proj w b' * Circ.proj v b := by
  unfold Circ.proj
  apply proj_comm_mono
  intro z; rfl

lemma proj_comm_ctrlOp {v c : ι} {M : Op ι} (hvc : v ≠ c) (b : Bool)
    (hM : Circ.proj v b * M = M * Circ.proj v b) :
    Circ.proj v b * ctrlOp c M = ctrlOp c M * Circ.proj v b := by
  have _ := hvc
  unfold ctrlOp
  rw [Matrix.mul_add, Matrix.add_mul, proj_comm_proj v c, ← Matrix.mul_assoc,
    proj_comm_proj v c, Matrix.mul_assoc, hM, ← Matrix.mul_assoc]

/-- Conjugating a controlled operator by an operator commuting with the control projectors. -/
lemma ctrlOp_conj {c : ι} {N N' M : Op ι} (hN : ∀ b, Circ.proj c b * N = N * Circ.proj c b)
    (hNN' : N * N' = 1) : N * ctrlOp c M * N' = ctrlOp c (N * M * N') := by
  unfold ctrlOp
  rw [Matrix.mul_add, Matrix.add_mul, ← hN false, Matrix.mul_assoc, hNN', Matrix.mul_one,
    ← Matrix.mul_assoc N, ← hN true]
  simp only [Matrix.mul_assoc]

lemma op_cnot_eq_ctrlOp {a i : ι} (hai : a ≠ i) :
    (Gate.cnot a i).op = ctrlOp a (oneQ i xMat) := by
  rw [oneQ_xMat, ctrlOp_mono _ _ (fun z => by simp [xFun, Function.update_of_ne hai])]
  rw [Gate.op_eq_mono _ rfl]
  apply mono_congr
  · intro z; simp [Gate.ph]
  · intro z _
    simp only [Gate.fn, cnotFun, if_neg hai, xFun]
    by_cases hz : z a
    · simp [hz]
    · simp only [hz, Bool.false_eq_true, if_false]
      funext w
      by_cases hw : w = i
      · subst hw; simp [hz]
      · rw [Function.update_of_ne hw]

lemma op_toffoli_eq_ctrlOp {c a i : ι} (hci : c ≠ i) (hai : a ≠ i) :
    (Gate.toffoli c a i).op = ctrlOp c (Gate.cnot a i).op := by
  rw [Gate.op_eq_mono (Gate.cnot a i) rfl,
    ctrlOp_mono _ _ (fun z => by simp [Gate.fn, cnotFun, if_neg hai, Function.update_of_ne hci])]
  rw [Gate.op_eq_mono _ rfl]
  apply mono_congr
  · intro z; simp [Gate.ph]
  · intro z _
    simp only [Gate.fn, tofFun, cnotFun, if_neg hai]
    rw [if_neg (by rintro (h | h) <;> contradiction)]
    by_cases hz : z c
    · simp [hz]
    · simp only [hz, Bool.false_and, Bool.xor_false, Bool.false_eq_true, if_false]
      funext w
      by_cases hw : w = i
      · subst hw; simp
      · rw [Function.update_of_ne hw]

lemma op_cz_eq_ctrlOp {a i : ι} (hai : a ≠ i) :
    (Gate.cz a i).op = ctrlOp a (oneQ i (dMat (-1))) := by
  rw [oneQ_dMat, ctrlOp_mono id _ (fun z => rfl), Gate.op_eq_mono _ rfl]
  apply mono_congr
  · intro z
    simp only [Gate.ph, czPhase, phaseOn, id]
    cases z a <;> cases z i <;> simp
  · intro z _
    simp only [Gate.fn, id]
    split_ifs <;> rfl

/-! ### Controlled gates -/

namespace Gate

/-- The controlled version of a gate: control `c`, clean ancilla `q`. -/
def ctrl (c q : ι) : Gate ι → List (Gate ι)
  | h i => [sdg i, h i, Gate.t i, h i, s i, cnot c i, sdg i, h i, tdg i, h i, s i]
  | x i => [cnot c i]
  | z i => [cz c i]
  | s i => [toffoli c i q, s q, toffoli c i q]
  | sdg i => [toffoli c i q, sdg q, toffoli c i q]
  | Gate.t i => [toffoli c i q, Gate.t q, toffoli c i q]
  | tdg i => [toffoli c i q, tdg q, toffoli c i q]
  | cnot a i => [toffoli c a i]
  | cz a i => [h i, toffoli c a i, h i]
  | toffoli a b i => [toffoli c a q, toffoli q b i, toffoli c a q]

lemma ctrl_cost_le (c q : ι) (g : Gate ι) : ((g.ctrl c q).map Gate.cost).sum ≤ 3 := by
  cases g <;> simp [ctrl, cost]

lemma wires_ctrl (c q : ι) (g : Gate ι) : ∀ g' ∈ g.ctrl c q, ∀ w ∈ g'.wires,
    w = c ∨ w = q ∨ w ∈ g.wires := by
  cases g <;> simp [ctrl, wires]

end Gate

lemma Gate.ph_toffoli (a b i : ι) : (Gate.toffoli a b i).ph = fun _ => 1 := rfl
lemma Gate.fn_toffoli (a b i : ι) : (Gate.toffoli a b i).fn = tofFun a b i := rfl

/-- The phase-gate control: `Toffoli(c, i, q); D(q); Toffoli(c, i, q)` with a clean ancilla. -/
lemma ctrl_phase_aux {c i q : ι} (hcq : c ≠ q) (hiq : i ≠ q) (g : Gate ι)
    (ω : ℂ) (hg : g.isH = false) (hfn : g.fn = id) (hph : g.ph = phaseOn q ω) :
    Circ.listOp [Gate.toffoli c i q, g, Gate.toffoli c i q] * Circ.proj q false =
      ctrlOp c (mono id (phaseOn i ω)) * Circ.proj q false := by
  rw [Circ.listOp_eq_mono _ (by intro g' hg'; simp at hg'; rcases hg' with rfl | rfl | rfl <;>
    first | rfl | exact hg), ctrlOp_mono id _ (fun z => rfl)]
  unfold Circ.proj
  rw [mono_mul_mono, mono_mul_mono]
  have htof : ∀ y : Bits ι, tofFun c i q y = Function.update y q (y q ^^ (y c && y i)) := by
    intro y; unfold tofFun; rw [if_neg (by rintro (h | h); exact hcq h; exact hiq h)]
  apply mono_congr
  · intro z
    simp only [Circ.listPh, id, hfn, hph, Gate.fn_toffoli, Gate.ph_toffoli, htof, phaseOn]
    by_cases hq : z q = false
    · simp only [hq, if_true, mul_one, Function.update_self, Bool.false_xor]
      cases z c <;> simp
    · simp [hq]
  · intro z hz
    have hq : z q = false := by
      by_contra h; simp [h] at hz
    simp only [Circ.listFn, Function.comp_apply, id, hfn, Gate.fn_toffoli, htof]
    split_ifs
    · funext w
      by_cases hw : w = q
      · subst hw
        simp [Function.update_of_ne hcq, Function.update_of_ne hiq, hq]
      · simp [Function.update_of_ne hw]
    · funext w
      by_cases hw : w = q
      · subst hw
        simp [Function.update_of_ne hcq, Function.update_of_ne hiq, hq]
      · simp [Function.update_of_ne hw]

lemma ctrl_toffoli_aux {c q a b i : ι} (hcq : c ≠ q) (hca : c ≠ a) (hcb : c ≠ b) (hci : c ≠ i)
    (hqa : q ≠ a) (hqb : q ≠ b) (hqi : q ≠ i) (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) :
    Circ.listOp [Gate.toffoli c a q, Gate.toffoli q b i, Gate.toffoli c a q] *
        Circ.proj q false =
      ctrlOp c (Gate.toffoli a b i).op * Circ.proj q false := by
  have _ := hca; have _ := hcb; have _ := hab
  rw [Circ.listOp_classical _ (by intro g hg; simp at hg; rcases hg with rfl | rfl | rfl <;> trivial),
    Gate.op_eq_mono _ rfl, ctrlOp_mono _ _ (fun z => by
      simp only [Gate.fn, tofFun]
      rw [if_neg (by rintro (h | h) <;> [exact hai h; exact hbi h]),
        Function.update_of_ne hci])]
  unfold Circ.proj
  rw [mono_mul_mono, mono_mul_mono]
  have t1 : ∀ y : Bits ι, tofFun c a q y = Function.update y q (y q ^^ (y c && y a)) := by
    intro y; unfold tofFun
    rw [if_neg (by rintro (h | h) <;> [exact hcq h; exact hqa h.symm])]
  have t2 : ∀ y : Bits ι, tofFun q b i y = Function.update y i (y i ^^ (y q && y b)) := by
    intro y; unfold tofFun
    rw [if_neg (by rintro (h | h) <;> [exact hqi h; exact hbi h])]
  have t3 : ∀ y : Bits ι, tofFun a b i y = Function.update y i (y i ^^ (y a && y b)) := by
    intro y; unfold tofFun
    rw [if_neg (by rintro (h | h) <;> [exact hai h; exact hbi h])]
  apply mono_congr
  · intro z; simp only [Gate.ph]; split_ifs <;> simp
  · intro z hz
    have hq : z q = false := by
      by_contra h; simp [h] at hz
    simp only [Circ.listFn, Function.comp_apply, id, Gate.fn, t1, t2, t3]
    funext w
    rcases eq_or_ne w q with rfl | hwq
    · simp only [Function.update_apply, if_true, hcq, hqi, hqa.symm, hqb.symm, hci, hai,
        hqi.symm, if_false, hq]
      split_ifs <;> simp [Function.update_apply, hqi, hq]
    · rcases eq_or_ne w i with rfl | hwi
      · simp only [Function.update_apply, if_true, hcq, hqi.symm, hqa.symm, hqb.symm, hci,
          hai, hbi, hqi, if_false, hq, hwq]
        rcases Bool.eq_false_or_eq_true (z c) with h1 | h1 <;>
          simp [h1]
      · simp only [Function.update_apply, hwq, hwi, if_false]
        split_ifs <;> simp [Function.update_apply, hwi]

/-- **Controlled gates.** On the clean-ancilla subspace, the controlled gate list implements
the controlled gate. -/
theorem listOp_ctrl {c q : ι} (g : Gate ι) (hc : c ∉ g.wires) (hq : q ∉ g.wires)
    (hnd : g.wires.Nodup) (hcq : c ≠ q) :
    Circ.listOp (g.ctrl c q) * Circ.proj q false = ctrlOp c g.op * Circ.proj q false := by
  cases g with
  | h i =>
    congr 1
    have hci : c ≠ i := fun h => hc (by simp [Gate.wires, h])
    simp only [Gate.ctrl, Circ.listOp, Matrix.one_mul]
    rw [op_s, op_sdg, op_t, op_tdg, op_eq_oneQ_h, op_cnot_eq_ctrlOp hci]
    have hN : ∀ b, Circ.proj c b * oneQ i (sMat * hadamardMat * tdgMat * hadamardMat * sdgMat) =
        oneQ i (sMat * hadamardMat * tdgMat * hadamardMat * sdgMat) * Circ.proj c b :=
      fun b => proj_comm_oneQ hci b _
    have hNN := ctrlOp_conj (M := oneQ i xMat) hN
      (N' := oneQ i (sMat * hadamardMat * tMat * hadamardMat * sdgMat))
      (by rw [oneQ_mul, ctrlH_unitary, oneQ_one])
    rw [oneQ_mul, oneQ_mul, ctrlH_core] at hNN
    rw [← hNN]
    simp only [← oneQ_mul, Matrix.mul_assoc]
  | x i =>
    congr 1
    have hci : c ≠ i := fun h => hc (by simp [Gate.wires, h])
    simp only [Gate.ctrl, Circ.listOp, Matrix.one_mul]
    rw [op_cnot_eq_ctrlOp hci, op_x]
  | z i =>
    congr 1
    have hci : c ≠ i := fun h => hc (by simp [Gate.wires, h])
    simp only [Gate.ctrl, Circ.listOp, Matrix.one_mul]
    rw [op_cz_eq_ctrlOp hci, op_z]
  | s i =>
    have hiq : i ≠ q := fun h => hq (by simp [Gate.wires, h])
    rw [Gate.op_eq_mono _ rfl]
    exact ctrl_phase_aux hcq hiq (Gate.s q) Complex.I rfl rfl rfl
  | sdg i =>
    have hiq : i ≠ q := fun h => hq (by simp [Gate.wires, h])
    rw [Gate.op_eq_mono _ rfl]
    exact ctrl_phase_aux hcq hiq (Gate.sdg q) (-Complex.I) rfl rfl rfl
  | t i =>
    have hiq : i ≠ q := fun h => hq (by simp [Gate.wires, h])
    rw [Gate.op_eq_mono _ rfl]
    exact ctrl_phase_aux hcq hiq (Gate.t q) omega8 rfl rfl rfl
  | tdg i =>
    have hiq : i ≠ q := fun h => hq (by simp [Gate.wires, h])
    rw [Gate.op_eq_mono _ rfl]
    exact ctrl_phase_aux hcq hiq (Gate.tdg q) omega8inv rfl rfl rfl
  | cnot a i =>
    congr 1
    have hci : c ≠ i := fun h => hc (by simp [Gate.wires, h])
    have hai : a ≠ i := by simp [Gate.wires] at hnd; exact hnd
    simp only [Gate.ctrl, Circ.listOp, Matrix.one_mul]
    rw [op_toffoli_eq_ctrlOp hci hai]
  | cz a i =>
    congr 1
    have hci : c ≠ i := fun h => hc (by simp [Gate.wires, h])
    have hai : a ≠ i := by simp [Gate.wires] at hnd; exact hnd
    simp only [Gate.ctrl, Circ.listOp, Matrix.one_mul]
    rw [op_toffoli_eq_ctrlOp hci hai, op_eq_oneQ_h,
      ctrlOp_conj (fun b => proj_comm_oneQ hci b _)
        (by rw [oneQ_mul, hadamardMat_mul_self, oneQ_one]),
      op_cnot_eq_ctrlOp hai, op_cz_eq_ctrlOp hai,
      ctrlOp_conj (fun b => proj_comm_oneQ hai b _)
        (by rw [oneQ_mul, hadamardMat_mul_self, oneQ_one]),
      oneQ_mul, oneQ_mul, zMat_eq]
  | toffoli a b i =>
    have hca : c ≠ a := fun h => hc (by simp [Gate.wires, h])
    have hcb : c ≠ b := fun h => hc (by simp [Gate.wires, h])
    have hci : c ≠ i := fun h => hc (by simp [Gate.wires, h])
    have hqa : q ≠ a := fun h => hq (by simp [Gate.wires, h])
    have hqb : q ≠ b := fun h => hq (by simp [Gate.wires, h])
    have hqi : q ≠ i := fun h => hq (by simp [Gate.wires, h])
    simp [Gate.wires] at hnd
    exact ctrl_toffoli_aux hcq hca hcb hci hqa hqb hqi hnd.1.1 hnd.1.2 hnd.2

/-- Controlled gate lists. -/
def ctrlList (c q : ι) (gs : List (Gate ι)) : List (Gate ι) := gs.flatMap (Gate.ctrl c q)

lemma ctrlList_cons (c q : ι) (g : Gate ι) (gs : List (Gate ι)) :
    ctrlList c q (g :: gs) = g.ctrl c q ++ ctrlList c q gs := by
  simp [ctrlList]

lemma proj_comm_ctrlOp_op {v c : ι} (g : Gate ι) (hv : v ∉ g.wires) (hvc : v ≠ c) (b : Bool) :
    Circ.proj v b * ctrlOp c g.op = ctrlOp c g.op * Circ.proj v b :=
  proj_comm_ctrlOp hvc b (proj_comm_op g hv b)

/-- **Controlled gate lists.** -/
theorem listOp_ctrlList {c q : ι} (gs : List (Gate ι)) (hc : ∀ g ∈ gs, c ∉ g.wires)
    (hq : ∀ g ∈ gs, q ∉ g.wires) (hnd : ∀ g ∈ gs, g.wires.Nodup) (hcq : c ≠ q) :
    Circ.listOp (ctrlList c q gs) * Circ.proj q false =
      ctrlOp c (Circ.listOp gs) * Circ.proj q false := by
  induction gs with
  | nil =>
    simp only [ctrlList, List.flatMap_nil, Circ.listOp]
    unfold ctrlOp
    rw [Matrix.mul_one, Circ.proj_add]
  | cons g gs ih =>
    have hc' := fun g' hg' => hc g' (List.mem_cons_of_mem g hg')
    have hq' := fun g' hg' => hq g' (List.mem_cons_of_mem g hg')
    have hnd' := fun g' hg' => hnd g' (List.mem_cons_of_mem g hg')
    have hgc := hc g List.mem_cons_self
    have hgq := hq g List.mem_cons_self
    rw [ctrlList_cons, Circ.listOp_append, Matrix.mul_assoc,
      listOp_ctrl g hgc hgq (hnd g List.mem_cons_self) hcq,
      ← proj_comm_ctrlOp_op g hgq hcq.symm, ← Matrix.mul_assoc, ih hc' hq' hnd',
      Matrix.mul_assoc, proj_comm_ctrlOp_op g hgq hcq.symm, ← Matrix.mul_assoc,
      ctrlOp_mul (fun b => proj_comm_listOp gs hc' b), Circ.listOp]

lemma cost_ctrlList_le (c q : ι) (gs : List (Gate ι)) :
    ((ctrlList c q gs).map Gate.cost).sum ≤ 3 * gs.length := by
  induction gs with
  | nil => simp [ctrlList]
  | cons g gs ih =>
    rw [ctrlList_cons, List.map_append, List.sum_append, List.length_cons]
    have := Gate.ctrl_cost_le c q g
    omega

lemma wires_ctrlList (c q : ι) (gs : List (Gate ι)) :
    ∀ g' ∈ ctrlList c q gs, ∀ w ∈ g'.wires, w = c ∨ w = q ∨ ∃ g ∈ gs, w ∈ g.wires := by
  intro g' hg' w hw
  simp only [ctrlList, List.mem_flatMap] at hg'
  obtain ⟨g, hg, hg'⟩ := hg'
  rcases Gate.wires_ctrl c q g g' hg' w hw with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨g, hg, h⟩)

end Graded
