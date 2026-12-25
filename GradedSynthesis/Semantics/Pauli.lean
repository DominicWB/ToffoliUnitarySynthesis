import GradedSynthesis.Semantics.Teleport

/-!
# Paulis, binary quadratic phases and teleportation through a coefficient module

On `m` qubits (`Op (Fin m)`):

* `xOp u = X^u`, `zOp v = Z^v`;
* `qOp Q = D_Q : |x⟩ ↦ (-1)^{xᵀ Q x} |x⟩` for a binary matrix `Q` (the coefficient module
  `D_F` on ports `(a, b)` is `D_Q` for the block matrix `Q = [[0, F], [0, 0]]`).

The conjugation identity `D_Q X^u D_Q = (-1)^{uᵀQu} X^u Z^{(Q + Qᵀ) u}` gives the exact
teleportation correction `C = (-1)^{uᵀQu} Z^v X^u Z^{(Q+Qᵀ)u}` with `C D_Q X^u Z^v = D_Q`
(including the scalar).
-/

open Matrix

namespace Graded

variable {m : ℕ}

/-- `X^u`. -/
noncomputable def xOp (u : Bits (Fin m)) : Op (Fin m) := mono (fun x => bxor x u) fun _ => 1

/-- `Z^v`. -/
noncomputable def zOp (v : Bits (Fin m)) : Op (Fin m) := mono id fun x => sgn (zdot v x)

/-- The binary quadratic form `xᵀ Q x`. -/
def zquad (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (x : Bits (Fin m)) : ZMod 2 :=
  Circ.zbil Q x x

/-- The quadratic phase `D_Q`. -/
noncomputable def qOp (Q : Matrix (Fin m) (Fin m) (ZMod 2)) : Op (Fin m) :=
  mono id fun x => sgn (zquad Q x)

/-- The bit string with `i`-th bit `1` iff `(M u)_i = 1`. -/
def matVecBits (M : Matrix (Fin m) (Fin m) (ZMod 2)) (u : Bits (Fin m)) : Bits (Fin m) :=
  fun i => decide ((∑ j, M i j * bv (u j)) = 1)

lemma bv_decide_eq_one (a : ZMod 2) : bv (decide (a = 1)) = a := by
  rcases zmod2_cases a with rfl | rfl <;> decide

lemma zdot_matVecBits (M : Matrix (Fin m) (Fin m) (ZMod 2)) (u x : Bits (Fin m)) :
    zdot (matVecBits M u) x = ∑ i, ∑ j, M i j * bv (u j) * bv (x i) := by
  unfold zdot matVecBits
  apply Finset.sum_congr rfl
  intro i _
  rw [bv_decide_eq_one, Finset.sum_mul]

lemma bv_bxor (x u : Bits (Fin m)) (i : Fin m) : bv (bxor x u i) = bv (x i) + bv (u i) :=
  bv_xor _ _

/-- Polarisation of the binary quadratic form. -/
lemma zquad_bxor (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (x u : Bits (Fin m)) :
    zquad Q (bxor x u) =
      zquad Q x + zquad Q u + zdot (matVecBits (Q + Qᵀ) u) x := by
  unfold zquad Circ.zbil
  rw [zdot_matVecBits]
  simp only [bv_bxor, Matrix.add_apply, Matrix.transpose_apply]
  have e1 : ∑ i, ∑ j, Q i j * (bv (x i) + bv (u i)) * (bv (x j) + bv (u j)) =
      ∑ i, ∑ j, Q i j * bv (x i) * bv (x j) + ∑ i, ∑ j, Q i j * bv (u i) * bv (u j) +
        (∑ i, ∑ j, Q i j * bv (x i) * bv (u j) + ∑ i, ∑ j, Q i j * bv (u i) * bv (x j)) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have e2 : ∑ i, ∑ j, (Q i j + Q j i) * bv (u j) * bv (x i) =
      ∑ i, ∑ j, Q i j * bv (x i) * bv (u j) + ∑ i, ∑ j, Q i j * bv (u i) * bv (x j) := by
    have h1 : ∑ i, ∑ j, (Q i j + Q j i) * bv (u j) * bv (x i) =
        ∑ i, ∑ j, Q i j * bv (x i) * bv (u j) + ∑ i, ∑ j, Q j i * bv (u j) * bv (x i) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [h1, Finset.sum_comm (f := fun i j => Q j i * bv (u j) * bv (x i))]
  rw [e1, e2]

lemma xOp_mul_zOp_apply_mono (u v : Bits (Fin m)) :
    xOp u * zOp v = mono (fun x => bxor x u) fun x => sgn (zdot v x) := by
  unfold xOp zOp
  rw [mono_mul_mono]
  congr 1
  funext x; simp

end Graded

namespace Graded

variable {m : ℕ}

lemma sgn_zquad_bxor (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (x u : Bits (Fin m)) :
    sgn (zquad Q (bxor x u)) * sgn (zquad Q x) =
      sgn (zquad Q u) * sgn (zdot (matVecBits (Q + Qᵀ) u) x) := by
  rw [zquad_bxor, sgn_add, sgn_add]
  have := sgn_mul_self (zquad Q x)
  linear_combination (sgn (zquad Q u) * sgn (zdot (matVecBits (Q + Qᵀ) u) x)) * this

lemma bxor_bxor_cancel (x u : Bits (Fin m)) : bxor (bxor x u) u = x := by
  rw [bxor_assoc, bxor_self, bxor_zero_right]

lemma qOp_mul_self (Q : Matrix (Fin m) (Fin m) (ZMod 2)) : qOp Q * qOp Q = 1 := by
  unfold qOp
  rw [mono_mul_mono, ← mono_id_one]
  congr 1
  funext x
  exact sgn_mul_self _

/-- The exact teleportation correction for the module `D_Q`, including its scalar. -/
noncomputable def corrOp (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m)) :
    Op (Fin m) :=
  sgn (zquad Q u) • (zOp v * xOp u * zOp (matVecBits (Q + Qᵀ) u))

lemma smul_mono {α β : Type*} [DecidableEq α] (c : ℂ) (φ : β → α) (θ : β → ℂ) :
    c • mono φ θ = mono φ fun b => c * θ b := by
  ext a b
  simp only [Matrix.smul_apply, mono_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `C(u, v) D_Q X^u Z^v = D_Q`, exactly. -/
lemma corrOp_mul (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m)) :
    corrOp Q u v * qOp Q * xOp u * zOp v = qOp Q := by
  unfold corrOp qOp xOp zOp
  simp only [Matrix.smul_mul, mono_mul_mono, smul_mono]
  apply mono_congr
  · intro b
    simp only [Function.comp_apply, id, mul_one, bxor_bxor_cancel]
    have hp := zquad_bxor Q (bxor b u) u
    rw [bxor_bxor_cancel] at hp
    rw [hp, sgn_add, sgn_add]
    have h2 := sgn_mul_self (zdot v b)
    linear_combination (sgn (zquad Q u) * sgn (zdot (matVecBits (Q + Qᵀ) u) (bxor b u)) *
      sgn (zquad Q (bxor b u))) * h2
  · intro b _
    simp [bxor_bxor_cancel]

/-! ### Lifting to registers -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma liftOp_mono_id {o : Fin m → ι} (ho : Function.Injective o) (θ : Bits (Fin m) → ℂ) :
    liftOp o (mono id θ) = mono id fun z => θ (z ∘ o) := by
  rw [liftOp_mono ho]
  apply mono_congr
  · intro z; rfl
  · intro z _; exact extend_comp_self ho z

lemma liftOp_zOp {o : Fin m → ι} (ho : Function.Injective o) (v : Bits (Fin m)) :
    liftOp o (zOp v) = Circ.listOp (Circ.zReg o v) := by
  rw [Circ.listOp_zReg, zOp, liftOp_mono_id ho]

lemma liftOp_qOp {o : Fin m → ι} (ho : Function.Injective o)
    (Q : Matrix (Fin m) (Fin m) (ZMod 2)) :
    liftOp o (qOp Q) = Circ.listOp (Circ.czReg Q o o) := by
  rw [Circ.listOp_czReg, qOp, liftOp_mono_id ho]
  rfl

lemma liftOp_xOp {o : Fin m → ι} (ho : Function.Injective o) (u : Bits (Fin m)) :
    liftOp o (xOp u) = Circ.listOp (Circ.xReg o u) := by
  rw [Circ.listOp_xReg ho, xOp, liftOp_mono ho]
  rfl

lemma moveXZ_zero_eq (a o : Fin m → ι) :
    moveXZ a o bzero bzero = mono (fun z => regSet o (z ∘ a) (regSet a bzero z)) fun _ => 1 := by
  unfold moveXZ
  apply mono_congr
  · intro z; simp
  · intro z _; simp

/-- The byproduct of a teleportation is a Pauli on the output register. -/
lemma moveXZ_eq {a o : Fin m → ι} (ha : Function.Injective a) (ho : Function.Injective o)
    (hao : ∀ i j, a i ≠ o j) (u v : Bits (Fin m)) :
    moveXZ a o u v = liftOp o (xOp u * zOp v) * moveXZ a o bzero bzero := by
  rw [xOp_mul_zOp_apply_mono, liftOp_mono ho, moveXZ_zero_eq, mono_mul_mono]
  unfold moveXZ
  apply mono_congr
  · intro z
    simp only [Function.comp_apply, mul_one]
    unfold regSet
    rw [Function.extend_comp ho]
  · intro z _
    simp only [Function.comp_apply]
    unfold regSet
    rw [Function.extend_comp ho, extend_extend_eq]

end Graded
