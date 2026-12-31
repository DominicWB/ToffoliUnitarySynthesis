import GradedSynthesis.Closures.InputPrecision.RecordedArithmetic
import GradedSynthesis.Walsh.WordCirc
import GradedSynthesis.Round.Lemma41

/-!
# Recorded changes of basis

A basis of Lemma 5.2 is a word `V = S_N H S_{N-1} H ⋯ H S_0` in diagonal sign matrices `S_i` and
Walsh–Hadamard transforms `H = 2^{-q/2} W` on an index of `2^q` elements. As in the proof of the
lemma on the precision of the classical computation (Section 8.2), we apply the integer transforms
`W`, omit every normalisation, and divide once at the end.

* `layered enc N σ`: the word with signs `σ`, on any index identified with `q`-bit strings by
  `enc`; `layered_unitary`.
* `changeC`: the recorded calculation of `V A W†`; `unchangeC`: that of `V† A W`. The exponent
  grows by `N q` (the final division by `2^{Nq/2}` for each of the two bases).
* `changeC_spec`, `unchangeC_spec`: exact values, and all the numerators formed have at most
  `2 N q` more bits than those of `A`.
-/

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded.Paper.BlockPrecision

local notation "ℤ[i]" => GaussianInt

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

/-! ### Words in sign layers and Walsh–Hadamard transforms -/

/-- A diagonal sign matrix: `-1` where the layer is `true`. -/
def signM (s : ι → Bool) : Matrix ι ι ℂ := Matrix.diagonal fun x => if s x then -1 else 1

/-- The normalised Walsh–Hadamard transform on an index identified with `q`-bit strings. -/
noncomputable def walshU (enc : ι ≃ Bits (Fin q)) : Matrix ι ι ℂ :=
  Matrix.reindex enc.symm enc.symm (Walsh.walshH q)

/-- **The word** `S_N H S_{N-1} H ⋯ H S_0` with the sign layers `σ`. -/
noncomputable def layered (enc : ι ≃ Bits (Fin q)) :
    (N : ℕ) → (Fin (N + 1) → ι → Bool) → Matrix ι ι ℂ
  | 0, σ => signM (σ 0)
  | N + 1, σ => signM (σ (Fin.last (N + 1))) * walshU enc * layered enc N (Fin.init σ)

lemma signM_conj (s : ι → Bool) : (signM s)ᴴ = signM s := by
  rw [signM, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

lemma signM_unitary (s : ι → Bool) : signM s ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, signM_conj, signM,
    Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x
  split_ifs <;> simp

lemma walshU_unitary (enc : ι ≃ Bits (Fin q)) : walshU enc ∈ Matrix.unitaryGroup ι ℂ :=
  Round.reindex_unitary _ (Walsh.walshH_mem_unitary q)

lemma walshU_conj (enc : ι ≃ Bits (Fin q)) : (walshU enc)ᴴ = walshU enc := by
  rw [walshU, Matrix.conjTranspose_reindex, Walsh.walshH_conjTranspose]

/-- **Every word is unitary.** -/
lemma layered_unitary (enc : ι ≃ Bits (Fin q)) : ∀ (N : ℕ) (σ : Fin (N + 1) → ι → Bool),
    layered enc N σ ∈ Matrix.unitaryGroup ι ℂ
  | 0, _ => signM_unitary _
  | N + 1, _ => Submonoid.mul_mem _ (Submonoid.mul_mem _ (signM_unitary _) (walshU_unitary enc))
      (layered_unitary enc N _)

/-- The normalisation `2^{q/2}` of one transform. -/
noncomputable def rt (q : ℕ) : ℂ := ((Real.sqrt (2 ^ q) : ℝ) : ℂ)

lemma rt_ne_zero (q : ℕ) : rt q ≠ 0 := by
  unfold rt
  exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'

lemma rt_sq (q : ℕ) : rt q * rt q = (2 : ℂ) ^ q := by
  unfold rt
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast; rfl

lemma walshU_apply (enc : ι ≃ Bits (Fin q)) (x y : ι) :
    walshU enc x y = (rt q)⁻¹ * (wsgn enc x y : ℤ) := by
  have h : walshU enc x y = Walsh.walshH q (enc x) (enc y) := rfl
  rw [h, Walsh.walshH, Matrix.smul_apply, Walsh.walshW, Matrix.of_apply, smul_eq_mul, rt,
    Complex.ofReal_inv]
  congr 1
  unfold wsgn sgn
  split_ifs <;> simp

/-! ### The recorded steps -/

/-- Change the signs of the rows. -/
def signRows (s : ι → Bool) (A : GMat ι κ) : GMat ι κ :=
  Matrix.of fun x j => if s x then -A x j else A x j

lemma val_signRows (e : ℕ) (s : ι → Bool) (A : GMat ι κ) :
    val e (signRows s A) = signM s * val e A := by
  ext x j
  rw [signM, Matrix.diagonal_mul]
  simp only [val, Matrix.smul_apply, Matrix.map_apply, signRows, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> simp

lemma Bd.signRows {K : ℤ} {A : GMat ι κ} (h : Bd K A) (s : ι → Bool) : Bd K (signRows s A) := by
  intro x j
  simp only [BlockPrecision.signRows, Matrix.of_apply]
  split_ifs
  · exact ⟨by rw [Zsqrtd.re_neg, abs_neg]; exact (h x j).1,
      by rw [Zsqrtd.im_neg, abs_neg]; exact (h x j).2⟩
  · exact h x j

lemma val_walshC (e : ℕ) (enc : ι ≃ Bits (Fin q)) (A : GMat ι κ) :
    val e (walshC e enc A).out = rt q • (walshU enc * val e A) := by
  have h : (Matrix.of fun x y => ((wsgn enc x y : ℤ) : ℤ[i])).map GaussianInt.toComplex =
      rt q • walshU enc := by
    ext x y
    rw [Matrix.map_apply, Matrix.of_apply, map_intCast, Matrix.smul_apply, walshU_apply,
      smul_eq_mul, mul_inv_cancel_left₀ (rt_ne_zero q)]
  change val e ((Matrix.of fun x y => ((wsgn enc x y : ℤ) : ℤ[i])) * A) = _
  rw [val, Matrix.map_mul, h, val, Matrix.smul_mul, Matrix.mul_smul, smul_comm]

/-- `V A` without the normalisation of the transforms. -/
def applyC (e : ℕ) (enc : ι ≃ Bits (Fin q)) :
    (N : ℕ) → (Fin (N + 1) → ι → Bool) → GMat ι κ → Calc (GMat ι κ)
  | 0, σ, A => emit e (signRows (σ 0) A)
  | N + 1, σ, A => do
      let A₁ ← applyC e enc N (Fin.init σ) A
      let A₂ ← walshC e enc A₁
      emit e (signRows (σ (Fin.last (N + 1))) A₂)

/-- `V† A` without the normalisation of the transforms. -/
def applyAdjC (e : ℕ) (enc : ι ≃ Bits (Fin q)) :
    (N : ℕ) → (Fin (N + 1) → ι → Bool) → GMat ι κ → Calc (GMat ι κ)
  | 0, σ, A => emit e (signRows (σ 0) A)
  | N + 1, σ, A => do
      let A₁ ← emit e (signRows (σ (Fin.last (N + 1))) A)
      let A₂ ← walshC e enc A₁
      applyAdjC e enc N (Fin.init σ) A₂

lemma applyC_val (e : ℕ) (enc : ι ≃ Bits (Fin q)) :
    ∀ (N : ℕ) (σ : Fin (N + 1) → ι → Bool) (A : GMat ι κ),
      val e (applyC e enc N σ A).out = rt q ^ N • (layered enc N σ * val e A)
  | 0, σ, A => by
    rw [pow_zero, one_smul]
    exact val_signRows e _ A
  | N + 1, σ, A => by
    simp only [applyC, Calc.bind_out, emit_out]
    rw [val_signRows, val_walshC, applyC_val e enc N, layered]
    simp only [Matrix.mul_smul, smul_smul, Matrix.mul_assoc, pow_succ']

lemma applyAdjC_val (e : ℕ) (enc : ι ≃ Bits (Fin q)) :
    ∀ (N : ℕ) (σ : Fin (N + 1) → ι → Bool) (A : GMat ι κ),
      val e (applyAdjC e enc N σ A).out = rt q ^ N • ((layered enc N σ)ᴴ * val e A)
  | 0, σ, A => by
    rw [pow_zero, one_smul, layered, signM_conj]
    exact val_signRows e _ A
  | N + 1, σ, A => by
    simp only [applyAdjC, Calc.bind_out, emit_out]
    rw [applyAdjC_val e enc N, val_walshC, val_signRows, layered, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, signM_conj, walshU_conj]
    simp only [Matrix.mul_smul, smul_smul, Matrix.mul_assoc, pow_succ]

lemma applyC_fits {e b : ℕ} (enc : ι ≃ Bits (Fin q)) (he : e ≤ b) :
    ∀ (N : ℕ) (σ : Fin (N + 1) → ι → Bool) (A : GMat ι κ) (k : ℕ), Bd (2 ^ k) A →
      N * q + k ≤ b →
      (applyC e enc N σ A).Fits b ∧ Bd (2 ^ (N * q + k)) (applyC e enc N σ A).out
  | 0, σ, A, k, hA, hk => by
    have h := hA.signRows (σ 0)
    have h0 : 0 * q + k = k := by omega
    rw [h0] at hk ⊢
    exact ⟨emit_fits he (h.mono (pow_le_pow_right₀ (by norm_num) hk)), h⟩
  | N + 1, σ, A, k, hA, hk => by
    have e1 : (N + 1) * q + k = q + (N * q + k) := by ring
    rw [e1] at hk ⊢
    obtain ⟨f1, b1⟩ := applyC_fits enc he N (Fin.init σ) A k hA (by omega)
    obtain ⟨f2, b2⟩ := walshC_fits enc b1 he hk
    have b3 := b2.signRows (σ (Fin.last (N + 1)))
    exact ⟨f1.bind (f2.bind (emit_fits he (b3.mono (pow_le_pow_right₀ (by norm_num) hk)))), b3⟩

lemma applyAdjC_fits {e b : ℕ} (enc : ι ≃ Bits (Fin q)) (he : e ≤ b) :
    ∀ (N : ℕ) (σ : Fin (N + 1) → ι → Bool) (A : GMat ι κ) (k : ℕ), Bd (2 ^ k) A →
      N * q + k ≤ b →
      (applyAdjC e enc N σ A).Fits b ∧ Bd (2 ^ (N * q + k)) (applyAdjC e enc N σ A).out
  | 0, σ, A, k, hA, hk => by
    have h := hA.signRows (σ 0)
    have h0 : 0 * q + k = k := by omega
    rw [h0] at hk ⊢
    exact ⟨emit_fits he (h.mono (pow_le_pow_right₀ (by norm_num) hk)), h⟩
  | N + 1, σ, A, k, hA, hk => by
    have e1 : (N + 1) * q + k = N * q + (q + k) := by ring
    rw [e1] at hk ⊢
    have b1 := hA.signRows (σ (Fin.last (N + 1)))
    obtain ⟨f2, b2⟩ := walshC_fits enc b1 he (by omega : q + k ≤ b)
    obtain ⟨f3, b3⟩ := applyAdjC_fits enc he N (Fin.init σ) _ (q + k) b2 hk
    exact ⟨(emit_fits he (b1.mono (pow_le_pow_right₀ (by norm_num) (by omega)))).bind
      (f2.bind f3), b3⟩

/-! ### Two changes of basis -/

/-- **The recorded calculation of `V A W†`**, `V` and `W` the words with signs `σ`, `τ`. The two
bases are applied to the rows of `A` and of `(VA)†`, and the result is divided by `2^{Nq}`. -/
def changeC (e : ℕ) (enc : ι ≃ Bits (Fin q)) (N : ℕ) (σ τ : Fin (N + 1) → ι → Bool)
    (A : GMat ι ι) : Calc (GMat ι ι) := do
  let A₁ ← applyC e enc N σ A
  let A₂ ← emit e A₁ᴴ
  let A₃ ← applyC e enc N τ A₂
  emit (e + N * q) A₃ᴴ

/-- **The recorded calculation of `V† A W`.** -/
def unchangeC (e : ℕ) (enc : ι ≃ Bits (Fin q)) (N : ℕ) (σ τ : Fin (N + 1) → ι → Bool)
    (A : GMat ι ι) : Calc (GMat ι ι) := do
  let A₁ ← applyAdjC e enc N σ A
  let A₂ ← emit e A₁ᴴ
  let A₃ ← applyAdjC e enc N τ A₂
  emit (e + N * q) A₃ᴴ

/-- The final division by `2^{Nq}` restores the normalisation of the two words. -/
private lemma normalise (e N : ℕ) (X : GMat ι ι) (Y : Matrix ι ι ℂ)
    (h : val e X = (rt q ^ N * star (rt q ^ N)) • Y) : val (e + N * q) X = Y := by
  have hs : star (rt q) = rt q := by unfold rt; exact Complex.conj_ofReal _
  have h2 : rt q ^ N * star (rt q ^ N) = (2 : ℂ) ^ (N * q) := by
    rw [star_pow, hs, ← mul_pow, rt_sq, ← pow_mul, mul_comm q]
  rw [val_shift, h, h2, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

theorem changeC_spec {e b k : ℕ} (enc : ι ≃ Bits (Fin q)) (N : ℕ) (σ τ : Fin (N + 1) → ι → Bool)
    {A : GMat ι ι} (hA : Bd (2 ^ k) A) (he : e + N * q ≤ b) (hk : 2 * (N * q) + k ≤ b) :
    val (e + N * q) (changeC e enc N σ τ A).out =
        layered enc N σ * val e A * (layered enc N τ)ᴴ ∧
      (changeC e enc N σ τ A).Fits b ∧
      Bd (2 ^ (2 * (N * q) + k)) (changeC e enc N σ τ A).out := by
  obtain ⟨f1, b1⟩ := applyC_fits (e := e) (b := b) enc (by omega) N σ A k hA (by omega)
  obtain ⟨f2, b2⟩ := applyC_fits (e := e) (b := b) enc (by omega) N τ
    (applyC e enc N σ A).outᴴ (N * q + k) b1.conj (by omega)
  have e1 : N * q + (N * q + k) = 2 * (N * q) + k := by ring
  rw [e1] at b2
  refine ⟨?_, f1.bind ((emit_fits (by omega) (b1.conj.mono
    (pow_le_pow_right₀ (by norm_num) (by omega)))).bind (f2.bind (emit_fits he (b2.conj.mono
      (pow_le_pow_right₀ (by norm_num) hk))))), b2.conj⟩
  refine normalise e N _ _ ?_
  change val e (applyC e enc N τ (applyC e enc N σ A).outᴴ).outᴴ = _
  rw [val_conj, applyC_val, val_conj, applyC_val]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_smul, smul_smul]
  rw [mul_comm, star_mul', star_star, mul_comm]

theorem unchangeC_spec {e b k : ℕ} (enc : ι ≃ Bits (Fin q)) (N : ℕ)
    (σ τ : Fin (N + 1) → ι → Bool)
    {A : GMat ι ι} (hA : Bd (2 ^ k) A) (he : e + N * q ≤ b) (hk : 2 * (N * q) + k ≤ b) :
    val (e + N * q) (unchangeC e enc N σ τ A).out =
        (layered enc N σ)ᴴ * val e A * layered enc N τ ∧
      (unchangeC e enc N σ τ A).Fits b ∧
      Bd (2 ^ (2 * (N * q) + k)) (unchangeC e enc N σ τ A).out := by
  obtain ⟨f1, b1⟩ := applyAdjC_fits (e := e) (b := b) enc (by omega) N σ A k hA (by omega)
  obtain ⟨f2, b2⟩ := applyAdjC_fits (e := e) (b := b) enc (by omega) N τ
    (applyAdjC e enc N σ A).outᴴ (N * q + k) b1.conj (by omega)
  have e1 : N * q + (N * q + k) = 2 * (N * q) + k := by ring
  rw [e1] at b2
  refine ⟨?_, f1.bind ((emit_fits (by omega) (b1.conj.mono
    (pow_le_pow_right₀ (by norm_num) (by omega)))).bind (f2.bind (emit_fits he (b2.conj.mono
      (pow_le_pow_right₀ (by norm_num) hk))))), b2.conj⟩
  refine normalise e N _ _ ?_
  change val e (applyAdjC e enc N τ (applyAdjC e enc N σ A).outᴴ).outᴴ = _
  rw [val_conj, applyAdjC_val, val_conj, applyAdjC_val]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_smul, smul_smul]
  rw [mul_comm, star_mul', star_star, mul_comm]

end Graded.Paper.BlockPrecision
