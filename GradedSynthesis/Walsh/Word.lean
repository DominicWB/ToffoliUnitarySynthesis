import GradedSynthesis.Walsh.SignLayer

/-!
# The basis words (A4) and their exact tensor moments

The word of (A4) on `q` qubits is `V = S_N H S_{N-1} H ⋯ H S_0` with the Walsh–Hadamard matrix
`H = 2^{-q/2} W`, `W_{xy} = (-1)^{x·y}`, and independent sign layers `S_ℓ` (`Walsh.signMat`), each
with its own `m` uniform field coefficients.

* `tensPow_mul`: `(AB)^{⊗t} = A^{⊗t} B^{⊗t}`.
* `walshH_mem_unitary`: `H` is unitary (orthogonality of binary characters).
* `EM_tensPow_word`: **`𝔼 V^{⊗m} = (Π H^{⊗m} Π)^N Π`** for `N + 1` independent uniform layers,
  and `= (Π H^{⊗m} Π)^N` for `N > 0` (`EM_tensPow_word_pos`). With `m = 2t` and `N = 8t` this is
  the identity `𝔼 V^{⊗2t} = K^{8t}`, `K = Π H^{⊗2t} Π`, of Appendix A.
* `word_mem_unitary`, `word_real`, `word_eq_smul_int`: every word is unitary and real, and equals
  `2^{-Nq/2}` times an integer matrix; for even `N` its entries are dyadic (`word_dyadic`).
-/

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

/-! ### Tensor powers -/

/-- **Tensor powers are multiplicative.** -/
lemma tensPow_mul {I : Type} [Fintype I] (t : ℕ) (A B : Matrix I I ℂ) :
    tensPow t (A * B) = tensPow t A * tensPow t B := by
  classical
  ext a b
  simp only [tensPow, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.prod_mul_distrib

/-- Tensor powers commute with relabelling the index. -/
lemma tensPow_reindex {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (t : ℕ)
    (A : Matrix I I ℂ) :
    tensPow t (Matrix.reindex e e A) =
      Matrix.reindex (Equiv.arrowCongr (Equiv.refl (Fin t)) e)
        (Equiv.arrowCongr (Equiv.refl (Fin t)) e) (tensPow t A) := by
  ext a b
  simp [tensPow, Matrix.reindex_apply, Equiv.arrowCongr_symm]

/-! ### The Walsh–Hadamard matrix -/

/-- The integer Walsh matrix `W_{xy} = (-1)^{x·y}` on `q`-bit strings. -/
def walshW (q : ℕ) : Op (Fin q) := Matrix.of fun x y => sgn (zdot x y)

/-- The normalised Walsh–Hadamard matrix `H = 2^{-q/2} W`. -/
noncomputable def walshH (q : ℕ) : Op (Fin q) :=
  (((Real.sqrt (2 ^ q))⁻¹ : ℝ) : ℂ) • walshW q

lemma bxor_eq_bzero_iff {q : ℕ} (x y : Bits (Fin q)) : bxor x y = bzero ↔ x = y := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [bxor, bzero] at this
    cases hx : x i <;> cases hy : y i <;> simp_all
  · rintro rfl
    exact bxor_self x

/-- `W Wᴴ = 2^q`. -/
lemma walshW_mul_conjTranspose (q : ℕ) :
    walshW q * (walshW q)ᴴ = ((2 : ℂ) ^ q) • (1 : Op (Fin q)) := by
  ext x y
  simp only [walshW, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_sgn,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have h : ∀ v, sgn (zdot x v) * sgn (zdot y v) = sgn (zdot (bxor x y) v) := by
    intro v
    rw [zdot_bxor_left, sgn_add]
  simp only [h, sum_sgn_zdot, bxor_eq_bzero_iff]
  split_ifs <;> simp

/-- **`H` is unitary.** -/
lemma walshH_mem_unitary (q : ℕ) : walshH q ∈ Matrix.unitaryGroup (Bits (Fin q)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, walshH,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    walshW_mul_conjTranspose, smul_smul]
  have h2 : (0 : ℝ) ≤ 2 ^ q := by positivity
  have hs : Real.sqrt (2 ^ q) ^ 2 = 2 ^ q := Real.sq_sqrt h2
  have hr : (Real.sqrt (2 ^ q))⁻¹ * (Real.sqrt (2 ^ q))⁻¹ * (2 : ℝ) ^ q = 1 := by
    rw [← mul_inv, ← sq, hs, inv_mul_cancel₀ (by positivity)]
  have hc : (((Real.sqrt (2 ^ q))⁻¹ : ℝ) : ℂ) * star (((Real.sqrt (2 ^ q))⁻¹ : ℝ) : ℂ) *
      (2 : ℂ) ^ q = 1 := by
    rw [Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast hr
  rw [hc, one_smul]

/-! ### The words -/

section Word

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-- **The word (A4)** `V = S_N H S_{N-1} H ⋯ H S_0`, where layer `ℓ` has the coefficients
`a ℓ`. -/
noncomputable def word (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ} :
    (N : ℕ) → (Fin (N + 1) → Fin m → K) → Op (Fin q)
  | 0, a => signMat φ lam (a 0)
  | N + 1, a => signMat φ lam (a (Fin.last (N + 1))) * walshH q * word φ lam N (Fin.init a)

/-- The same word with the integer Walsh matrix `W` in place of `H`. -/
def wordW (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ} :
    (N : ℕ) → (Fin (N + 1) → Fin m → K) → Op (Fin q)
  | 0, a => signMat φ lam (a 0)
  | N + 1, a => signMat φ lam (a (Fin.last (N + 1))) * walshW q * wordW φ lam N (Fin.init a)

/-- **Every word is unitary.** -/
lemma word_mem_unitary (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ} :
    ∀ (N : ℕ) (a : Fin (N + 1) → Fin m → K),
      word φ lam N a ∈ Matrix.unitaryGroup (Bits (Fin q)) ℂ
  | 0, a => signMat_mem_unitary φ lam (a 0)
  | N + 1, _ => Submonoid.mul_mem _ (Submonoid.mul_mem _ (signMat_mem_unitary φ lam _)
      (walshH_mem_unitary q)) (word_mem_unitary φ lam N _)

/-- `V = 2^{-Nq/2} V_W`. -/
lemma word_eq_smul (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ} :
    ∀ (N : ℕ) (a : Fin (N + 1) → Fin m → K),
      word φ lam N a = ((((Real.sqrt (2 ^ q))⁻¹ : ℝ) : ℂ) ^ N) • wordW φ lam N a
  | 0, a => by simp [word, wordW]
  | N + 1, a => by
    rw [word, wordW, word_eq_smul φ lam N, walshH]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_succ]

/-- An integer matrix, viewed in `ℂ`. -/
def IsIntMat {ι : Type*} (M : Matrix ι ι ℂ) : Prop :=
  ∃ A : Matrix ι ι ℤ, M = A.map (Int.cast : ℤ → ℂ)

lemma IsIntMat.mul {ι : Type*} [Fintype ι] {M N : Matrix ι ι ℂ} (hM : IsIntMat M)
    (hN : IsIntMat N) : IsIntMat (M * N) := by
  obtain ⟨A, rfl⟩ := hM
  obtain ⟨B, rfl⟩ := hN
  exact ⟨A * B, (Matrix.map_mul (f := Int.castRingHom ℂ)).symm⟩

lemma sgn_eq_intCast (a : ZMod 2) : sgn a = ((if a = 0 then 1 else -1 : ℤ) : ℂ) := by
  unfold sgn; split_ifs <;> simp

lemma signMat_isInt (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ} (a : Fin m → K) :
    IsIntMat (signMat φ lam a) := by
  classical
  refine ⟨Matrix.diagonal fun x => if lam (polyEval a (φ x)) = 0 then 1 else -1, ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [signMat, Matrix.diagonal_apply_eq, Matrix.map_apply, sgnL, sgn_eq_intCast]
  · simp [signMat, Matrix.diagonal_apply_ne _ hxy]

lemma walshW_isInt (q : ℕ) : IsIntMat (walshW q) :=
  ⟨Matrix.of fun x y => if zdot x y = 0 then 1 else -1, by
    ext x y
    simp only [walshW, Matrix.of_apply, Matrix.map_apply, sgn_eq_intCast]⟩

lemma wordW_isInt (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ} :
    ∀ (N : ℕ) (a : Fin (N + 1) → Fin m → K), IsIntMat (wordW φ lam N a)
  | 0, _ => signMat_isInt φ lam _
  | N + 1, _ => ((signMat_isInt φ lam _).mul (walshW_isInt q)).mul (wordW_isInt φ lam N _)

/-- **Every word is real.** -/
lemma word_real (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ} (N : ℕ)
    (a : Fin (N + 1) → Fin m → K) (x y : Bits (Fin q)) : (word φ lam N a x y).im = 0 := by
  obtain ⟨A, hA⟩ := wordW_isInt φ lam N a
  rw [word_eq_smul, hA, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- **Dyadic entries for an even number of Hadamard layers**: with `N = 2k`, every entry is an
integer divided by `2^{kq}`. -/
lemma word_dyadic (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ} (N k : ℕ) (hN : N = 2 * k)
    (a : Fin (N + 1) → Fin m → K) :
    ∀ x y, ∃ c : ℤ, word φ lam N a x y = (c : ℂ) / 2 ^ (k * q) := by
  subst hN
  obtain ⟨A, hA⟩ := wordW_isInt φ lam (2 * k) a
  intro x y
  refine ⟨A x y, ?_⟩
  rw [word_eq_smul, hA, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have h2 : (0 : ℝ) ≤ 2 ^ q := by positivity
  have hpow : ((((Real.sqrt (2 ^ q))⁻¹ : ℝ) : ℂ) ^ (2 * k)) = ((2 : ℂ) ^ (k * q))⁻¹ := by
    rw [← Complex.ofReal_pow, pow_mul, inv_pow, Real.sq_sqrt h2]
    push_cast
    rw [inv_pow, ← pow_mul, mul_comm q k]
  rw [hpow, div_eq_inv_mul]

/-! ### The exact tensor moment -/

/-- The uniform average of a product over a product of two finite types. -/
lemma EM_unif_prod {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {l m n : Type*} [Fintype m] (f : α → Matrix l m ℂ) (g : β → Matrix m n ℂ) :
    (unifLaw (α × β)).EM (fun p => f p.1 * g p.2) = (unifLaw α).EM f * (unifLaw β).EM g := by
  rw [EM_unif, EM_unif, EM_unif, Fintype.card_prod, Fintype.sum_prod_type, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]
  congr 1
  push_cast
  rw [mul_inv]

lemma snocEquiv_init {X : Type*} {N : ℕ} (ω : X × (Fin (N + 1) → X)) :
    Fin.init ((Fin.snocEquiv fun _ : Fin (N + 2) => X) ω) = ω.2 := by
  simp [Fin.snocEquiv]

variable [CharP K 2]

/-- `Π` absorbs on the left: `Π (K^N Π) = K^N Π` for `K = Π H_m Π`. -/
lemma evenProj_mul_pow_mul (q m N : ℕ) (H : Matrix (Fin m → Bits (Fin q)) (Fin m → Bits (Fin q)) ℂ) :
    evenProj q m * ((evenProj q m * H * evenProj q m) ^ N * evenProj q m) =
      (evenProj q m * H * evenProj q m) ^ N * evenProj q m := by
  cases N with
  | zero => simp [evenProj_mul_self]
  | succ N =>
    rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      evenProj_mul_self]

/-- **The exact tensor moment of a word** with `N + 1` independent uniform layers:
`𝔼 V^{⊗m} = (Π H^{⊗m} Π)^N Π`. -/
theorem EM_tensPow_word (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {u₀ : K}
    (hu : lam u₀ = 1) (m : ℕ) :
    ∀ N : ℕ, (unifLaw (Fin (N + 1) → Fin m → K)).EM (fun a => tensPow m (word φ lam N a)) =
      (evenProj q m * tensPow m (walshH q) * evenProj q m) ^ N * evenProj q m
  | 0 => by
    rw [pow_zero, Matrix.one_mul, ← EM_tensPow_signMat φ lam hu m,
      ← EM_unif_equiv (Equiv.funUnique (Fin 1) (Fin m → K)).symm]
    rfl
  | N + 1 => by
    have ih := EM_tensPow_word φ lam hu m N
    have e := EM_unif_equiv (Fin.snocEquiv (fun _ : Fin (N + 2) => Fin m → K))
      (fun a => tensPow m (word φ lam (N + 1) a))
    rw [← e]
    simp only [word, tensPow_mul, Fin.snocEquiv_apply, Fin.snoc_last, snocEquiv_init]
    rw [EM_unif_prod (α := Fin m → K) (β := Fin (N + 1) → Fin m → K)
      (fun c => tensPow m (signMat φ lam c) * tensPow m (walshH q))
      (fun a' => tensPow m (word φ lam N a')),
      FinLaw.EM_mul_right (unifLaw (Fin m → K)) (fun c => tensPow m (signMat φ lam c)),
      EM_tensPow_signMat φ lam hu m,
      ih, ← evenProj_mul_pow_mul q m N (tensPow m (walshH q))]
    rw [pow_succ']
    simp only [Matrix.mul_assoc]

/-- For `N > 0` the trailing projection is absorbed: `𝔼 V^{⊗m} = (Π H^{⊗m} Π)^N`. -/
theorem EM_tensPow_word_pos (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {u₀ : K}
    (hu : lam u₀ = 1) (m : ℕ) {N : ℕ} (hN : 0 < N) :
    (unifLaw (Fin (N + 1) → Fin m → K)).EM (fun a => tensPow m (word φ lam N a)) =
      (evenProj q m * tensPow m (walshH q) * evenProj q m) ^ N := by
  rw [EM_tensPow_word φ lam hu m N]
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hK : (evenProj q m * tensPow m (walshH q) * evenProj q m) * evenProj q m =
      evenProj q m * tensPow m (walshH q) * evenProj q m := by
    rw [Matrix.mul_assoc, evenProj_mul_self]
  rw [pow_succ, Matrix.mul_assoc ((evenProj q m * tensPow m (walshH q) * evenProj q m) ^ N), hK]

end Word

end Walsh

end Graded
