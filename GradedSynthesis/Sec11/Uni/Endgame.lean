import GradedSynthesis.Sec11.Uni.Assembly

/-!
# From the assembled circuit to the endpoint statement

* `Pad N k`: the isometry `|i⟩ ↦ |bin(i)⟩` from `ℂ^N` into the `k` data qubits (`N ≤ 2^k`).
* `padU U = Pad U Padᴴ + (1 - Pad Padᴴ)`: the padded unitary on `2^k` dimensions, with
  `padU U · Pad = Pad · U`.
* `relabel`: the bijection of the persistent wires `Pers ≃ Fin k ⊕ Anc` separating the data
  wires from the coins and work wires.
* `endpoint_transfer`: if `‖𝒜 J - J Ū‖ ≤ δ` then the relabelled operator, restricted to the
  data embedding of the endpoint statement, is within diamond distance `2δ` of `U`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

/-! ### Binary encoding -/

lemma binEnc_injective {n N : ℕ} (hN : N ≤ 2 ^ n) :
    Function.Injective (fun i : Fin N => binEnc n i) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < n
  · have := congrFun h ⟨m, hm⟩
    simpa [binEnc] using this
  · have hmn : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hi : (i : ℕ) < 2 ^ m := lt_of_lt_of_le (lt_of_lt_of_le i.2 hN) hmn
    have hj : (j : ℕ) < 2 ^ m := lt_of_lt_of_le (lt_of_lt_of_le j.2 hN) hmn
    rw [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hj]

/-! ### Padding -/

section Padding

variable {N k : ℕ}

/-- The padding isometry `|i⟩ ↦ |bin(i)⟩`. -/
noncomputable def Pad (N k : ℕ) : Matrix (Bits (Fin k)) (Fin N) ℂ :=
  bemb fun i : Fin N => binEnc k i

lemma Pad_isometry (hN : N ≤ 2 ^ k) : (Pad N k)ᴴ * Pad N k = 1 :=
  conjTranspose_bemb_mul_bemb (binEnc_injective hN)

/-- The padded unitary `Ū = Pad U Padᴴ + (1 - Pad Padᴴ)`. -/
noncomputable def padU (k : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) : Op (Fin k) :=
  Pad N k * U * (Pad N k)ᴴ + (1 - Pad N k * (Pad N k)ᴴ)

lemma padU_mul_Pad (hN : N ≤ 2 ^ k) (U : Matrix (Fin N) (Fin N) ℂ) :
    padU k U * Pad N k = Pad N k * U := by
  have hP := Pad_isometry hN
  have e1 : Pad N k * U * (Pad N k)ᴴ * Pad N k = Pad N k * U := by
    rw [Matrix.mul_assoc _ (Pad N k)ᴴ, hP, Matrix.mul_one]
  have e2 : Pad N k * (Pad N k)ᴴ * Pad N k = Pad N k := by
    rw [Matrix.mul_assoc, hP, Matrix.mul_one]
  rw [padU, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, e1, e2, sub_self, add_zero]

lemma padU_mem_unitaryGroup (hN : N ≤ 2 ^ k) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    padU k U ∈ Matrix.unitaryGroup (Bits (Fin k)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  have hP := Pad_isometry (k := k) hN
  have hUU : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hU
    rwa [star_eq_conjTranspose] at this
  set Pd := Pad N k with hPd
  set B : Op (Fin k) := 1 - Pd * Pdᴴ with hB
  have hBs : Bᴴ = B := by
    rw [hB, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hBP : B * Pd = 0 := by
    rw [hB, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hP, Matrix.mul_one, sub_self]
  have hPB : Pdᴴ * B = 0 := by
    rw [hB, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hP, Matrix.one_mul, sub_self]
  have hBB : B * B = B := by
    nth_rewrite 2 [hB]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hBP, Matrix.zero_mul, sub_zero]
  have hpadU : padU k U = Pd * U * Pdᴴ + B := rfl
  rw [hpadU, conjTranspose_add, hBs, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hBB]
  have t1 : Pd * (Uᴴ * Pdᴴ) * (Pd * U * Pdᴴ) = Pd * Pdᴴ := by
    calc Pd * (Uᴴ * Pdᴴ) * (Pd * U * Pdᴴ) = Pd * (Uᴴ * (Pdᴴ * Pd) * U) * Pdᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Pd * Pdᴴ := by rw [hP, Matrix.mul_one, hUU, Matrix.mul_one]
  have t2 : Pd * (Uᴴ * Pdᴴ) * B = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hPB, Matrix.mul_zero, Matrix.mul_zero]
  have t3 : B * (Pd * U * Pdᴴ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBP, Matrix.zero_mul, Matrix.zero_mul]
  rw [t1, t2, t3, add_zero, zero_add, hB]
  abel

end Padding

/-! ### Relabelling the persistent wires -/

section Relabel

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Bit strings relabelled along a bijection of wires. -/
def bitsEquiv (e : ι ≃ κ) : Bits ι ≃ Bits κ := e.arrowCongr (Equiv.refl Bool)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma bitsEquiv_apply (e : ι ≃ κ) (x : Bits ι) : bitsEquiv e x = x ∘ e.symm := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma bitsEquiv_symm_apply (e : ι ≃ κ) (z : Bits κ) : (bitsEquiv e).symm z = z ∘ e := rfl

/-- Lifting along a bijection is conjugation by the relabelling permutation. -/
lemma liftOp_equiv_mul_bemb (e : ι ≃ κ) (M : Op ι) :
    liftOp e M * bemb (bitsEquiv e) = bemb (bitsEquiv e) * M := by
  ext z x
  rw [mul_bemb_apply, liftOp_apply e.injective, bemb, equiv_mono_mul_apply]
  have hA : AgreeOff e z (bitsEquiv e x) := fun w hw =>
    absurd ⟨e.symm w, e.apply_symm_apply w⟩ hw
  rw [if_pos hA, one_mul, bitsEquiv_symm_apply]
  congr 1
  funext i
  simp [bitsEquiv_apply]

end Relabel

namespace Layout

variable {k P a : ℕ}

/-- The non-data persistent wires: coins and work. -/
abbrev Anc (P a : ℕ) := Fin P ⊕ Fin a

/-- Relabelling of the persistent wires into data and the other persistent wires. -/
def relabel : Pers k P a ≃ Fin k ⊕ Anc P a where
  toFun := Sum.elim (fun i => .inr (.inl i)) (Sum.elim Sum.inl (fun w => .inr (.inr w)))
  invFun := Sum.elim (fun j => .inr (.inl j)) (Sum.elim Sum.inl (fun w => .inr (.inr w)))
  left_inv := by
    intro x
    rcases x with i | (j | w) <;> rfl
  right_inv := by
    intro x
    rcases x with j | (i | w) <;> rfl

lemma relabel_symm_inl (j : Fin k) : (relabel (P := P) (a := a)).symm (.inl j) = dataW j := rfl

lemma relabel_symm_inr_ne (α : Anc P a) (j : Fin k) :
    (relabel (k := k)).symm (.inr α) ≠ dataW j := by
  rcases α with i | w <;> simp [relabel, dataW]

/-- The endpoint data embedding is the relabelled clean data embedding after padding. -/
lemma dataEmb_eq (N : ℕ) :
    dataEmb N k (Anc P a) = bemb (bitsEquiv relabel) * (Jd * Pad N k) := by
  rw [dataEmb, Jd, Pad, bemb_mul_bemb, bemb_mul_bemb]
  congr 1
  funext i v
  show Sum.elim (binEnc k i) (fun _ => false) v =
    zeroExt dataW (binEnc k i) ((relabel (P := P) (a := a)).symm v)
  rcases v with j | α
  · rw [Sum.elim_inl, relabel_symm_inl, zeroExt_apply_image dataW_injective]
  · rw [Sum.elim_inr, zeroExt_apply_of_not_mem]
    rintro ⟨j, hj⟩
    exact relabel_symm_inr_ne α j hj.symm

lemma dataEmb_isometry {N : ℕ} (hN : N ≤ 2 ^ k) :
    (dataEmb N k (Anc P a))ᴴ * dataEmb N k (Anc P a) = 1 := by
  unfold dataEmb
  apply conjTranspose_bemb_mul_bemb
  intro i j h
  have := congrArg (fun z : Bits (Fin k ⊕ Anc P a) => z ∘ Sum.inl) h
  simp only [Sum.elim_comp_inl] at this
  exact binEnc_injective hN this

/-- **Endpoint transfer.** Operator-norm accuracy of the amplified word on the clean data
embedding gives diamond accuracy of the relabelled operator on the endpoint data embedding. -/
theorem endpoint_transfer {N : ℕ} (hN : N ≤ 2 ^ k) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {A : Op (Pers k P a)}
    (hA : A ∈ Matrix.unitaryGroup _ ℂ) {δ : ℝ} (h : ‖A * Jd - Jd * padU k U‖ ≤ δ) :
    DiamondLE (liftOp relabel A * dataEmb N k (Anc P a)) (dataEmb N k (Anc P a) * U)
      (2 * δ) := by
  have hDE := dataEmb_isometry (P := P) (a := a) hN
  have hL : liftOp relabel A ∈ Matrix.unitaryGroup _ ℂ :=
    liftOp_mem_unitaryGroup relabel.injective hA
  have hLL : (liftOp relabel A)ᴴ * liftOp relabel A = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hL
    rwa [star_eq_conjTranspose] at this
  have hUU : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hU
    rwa [star_eq_conjTranspose] at this
  have h1 : ‖liftOp relabel A * dataEmb N k (Anc P a)‖ ≤ 1 := by
    apply l2_opNorm_le_one_of_isometry
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (liftOp relabel A), hLL,
      Matrix.one_mul, hDE]
  have h2 : ‖dataEmb N k (Anc P a) * U‖ ≤ 1 := by
    apply l2_opNorm_le_one_of_isometry
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (dataEmb N k (Anc P a)), hDE,
      Matrix.one_mul, hUU]
  apply diamondLE_of_norm_sub_le h1 h2
  have e : liftOp relabel A * dataEmb N k (Anc P a) - dataEmb N k (Anc P a) * U =
      bemb (bitsEquiv relabel) * ((A * Jd - Jd * padU k U) * Pad N k) := by
    rw [dataEmb_eq, ← Matrix.mul_assoc, liftOp_equiv_mul_bemb, Matrix.sub_mul,
      Matrix.mul_assoc Jd, padU_mul_Pad hN]
    simp only [Matrix.mul_assoc, Matrix.mul_sub]
  rw [e]
  have hb : ‖(bemb (bitsEquiv (relabel (k := k) (P := P) (a := a))) :
      Matrix (Bits (Fin k ⊕ Anc P a)) (Bits (Pers k P a)) ℂ)‖ ≤ 1 :=
    norm_bemb_le_one (bitsEquiv relabel).injective
  have hp : ‖Pad N k‖ ≤ 1 := l2_opNorm_le_one_of_isometry (Pad_isometry hN)
  calc ‖bemb (bitsEquiv relabel) * ((A * Jd - Jd * padU k U) * Pad N k)‖
      ≤ ‖(bemb (bitsEquiv (relabel (k := k) (P := P) (a := a))) :
          Matrix (Bits (Fin k ⊕ Anc P a)) (Bits (Pers k P a)) ℂ)‖ *
          (‖A * Jd - Jd * padU k U‖ * ‖Pad N k‖) := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * (δ * 1) := by
        gcongr
        · exact (norm_nonneg _).trans h
    _ = δ := by ring

end Layout

end Graded
