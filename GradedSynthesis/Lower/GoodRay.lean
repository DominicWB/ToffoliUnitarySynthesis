import GradedSynthesis.Endpoint.Statements
import GradedSynthesis.Lower.Basic

/-!
# A good refined branch on the maximally entangled input

Let an adaptive circuit approximate the unitary `U` of dimension `N` to diamond error `ε`. Feed
the maximally entangled vector `Φ = N^{−1/2} ∑_j |j, j⟩` with the second register as reference.
The refined branch `K` produces the vector `ψ_K = (K ⊗ 1) Φ = N^{−1/2} vec K`, and the ideal
output is `φ = N^{−1/2} vec (J U)`, a unit vector (`J` is the binary embedding of `ℂ^N`).

* `trace_refl`: for the reflection `Z = 2 φ φᴴ − 1` (a contraction) and any vector `ψ`,
  `tr (Z ψ ψᴴ) = 2 |⟨φ, ψ⟩|² − ‖ψ‖²`.
* `sum_fnsq_branch`: the branches preserve the trace, `∑_{i,v} ‖K_{iv}‖_F² = N`, because the
  record maps satisfy `∑ Rᴴ R = 1` and the input embedding is an isometry.
* `exists_good_branch`: testing the trace-norm bound against `Z` gives
  `∑_{iv} |⟨φ, ψ_{iv}⟩|² ≥ 1 − ε/2`, so some nonzero branch has squared overlap at least
  `(1 − ε/2) ‖ψ_{iv}‖²` with `φ`: `|⟨J U, K⟩_F|² ≥ (1 − ε/2) N ‖K‖_F²`.
* `score`: the overlap of the ideal output with a ray, `⟨φ, P φ⟩ N`; for the ray of `K` it is
  `|⟨J U, K⟩_F|² / ‖K‖_F²` (`score_rayOf`), and `exists_good_ray` gives a ray of the circuit
  with score at least `(1 − ε/2) N`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace Graded

namespace Lower

/-! ### Frobenius inner products -/

section Frob

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Frobenius inner product `∑ conj(A_{xj}) B_{xj}`. -/
def frobIP (A B : Matrix m n ℂ) : ℂ := ∑ x, ∑ j, star (A x j) * B x j

/-- The squared Frobenius norm. -/
noncomputable def fnsq (K : Matrix m n ℂ) : ℝ := ∑ x, ∑ j, ‖K x j‖ ^ 2

/-- A matrix as a vector indexed by pairs. -/
def vecOf (K : Matrix m n ℂ) : m × n → ℂ := fun p => K p.1 p.2

lemma nsq_vecOf (K : Matrix m n ℂ) : nsq (vecOf K) = fnsq K := by
  simp [nsq, fnsq, vecOf, Fintype.sum_prod_type]

lemma ip_vecOf (A B : Matrix m n ℂ) : ip (vecOf A) (vecOf B) = frobIP A B := by
  simp [ip, frobIP, vecOf, Fintype.sum_prod_type]

lemma fnsq_nonneg (K : Matrix m n ℂ) : 0 ≤ fnsq K := by
  rw [← nsq_vecOf]; exact nsq_nonneg _

lemma frobIP_eq_trace (A B : Matrix m n ℂ) : frobIP A B = (Aᴴ * B).trace := by
  simp only [frobIP, trace, diag, mul_apply, conjTranspose_apply]
  exact Finset.sum_comm

lemma fnsq_eq_trace (K : Matrix m n ℂ) : (fnsq K : ℂ) = (Kᴴ * K).trace := by
  rw [← frobIP_eq_trace, ← nsq_vecOf, ← ip_self, ip_vecOf]

lemma fnsq_pos {K : Matrix m n ℂ} (hK : K ≠ 0) : 0 < fnsq K := by
  rcases (fnsq_nonneg K).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hK
    have h0 := nsq_eq_zero (show nsq (vecOf K) = 0 by rw [nsq_vecOf]; exact h.symm)
    ext x j
    exact congrFun h0 (x, j)

end Frob

/-! ### The maximally entangled input -/

/-- `N^{−1/2}`. -/
noncomputable def sN (N : ℕ) : ℝ := (Real.sqrt N)⁻¹

lemma sN_sq (N : ℕ) : sN N ^ 2 = 1 / N := by
  rw [sN, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), one_div]

lemma sN_pos {N : ℕ} (hN : 0 < N) : 0 < sN N := by
  rw [sN]; positivity

/-- The maximally entangled vector `N^{−1/2} ∑_j |j, j⟩`. -/
noncomputable def maxEnt (N : ℕ) : Fin N × Fin N → ℂ :=
  fun p => if p.1 = p.2 then (sN N : ℂ) else 0

lemma nsq_maxEnt {N : ℕ} (hN : 0 < N) : nsq (maxEnt N) = 1 := by
  simp only [nsq, maxEnt, Fintype.sum_prod_type]
  have : ∀ i : Fin N, (∑ j : Fin N, ‖(if i = j then (sN N : ℂ) else 0)‖ ^ 2) = sN N ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [abs_of_pos (sN_pos hN)]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sN_sq N]
  field_simp

/-- The output vector `(B ⊗ 1) Φ = N^{−1/2} vec B`. -/
lemma kron_mulVec_maxEnt {α : Type*} {N : ℕ} (B : Matrix α (Fin N) ℂ) :
    (B ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ maxEnt N = fun p => (sN N : ℂ) * B p.1 p.2 := by
  funext ⟨x, r⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, maxEnt,
    Matrix.one_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single r]
    · simp [mul_comm]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · intro j _ hj
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hrt : r = t
    · subst hrt; simp [hj]
    · simp [hrt]
  · simp

/-- The input density matrix `Φ Φᴴ` has trace norm at most one. -/
lemma traceNormLE_maxEnt {N : ℕ} (hN : 0 < N) :
    TraceNormLE (vecMulVec (maxEnt N) (star (maxEnt N))) 1 := by
  intro Z hZ
  rw [mul_vecMulVec, trace_vecMulVec]
  have h1 : (Z *ᵥ maxEnt N) ⬝ᵥ star (maxEnt N) = star (ip (Z *ᵥ maxEnt N) (maxEnt N)) := by
    simp only [dotProduct, ip, star_sum, star_mul, star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [h1, norm_star]
  have hcs := norm_ip_sq_le (Z *ᵥ maxEnt N) (maxEnt N)
  have hZv : nsq (Z *ᵥ maxEnt N) ≤ 1 := by
    have := sum_norm_sq_mulVec_le Z (maxEnt N)
    have h2 : ‖Z‖ ^ 2 ≤ 1 := by
      have := norm_nonneg Z
      nlinarith
    calc nsq (Z *ᵥ maxEnt N) ≤ ‖Z‖ ^ 2 * nsq (maxEnt N) := this
      _ ≤ 1 * 1 := by rw [nsq_maxEnt hN]; nlinarith
      _ = 1 := by ring
  rw [nsq_maxEnt hN] at hcs
  have h0 := norm_nonneg (ip (Z *ᵥ maxEnt N) (maxEnt N))
  nlinarith

/-- Conjugating the maximally entangled density matrix. -/
lemma kron_conj_maxEnt {α : Type*} [Fintype α] {N : ℕ} (B : Matrix α (Fin N) ℂ) :
    (B ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) * vecMulVec (maxEnt N) (star (maxEnt N)) *
        (B ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ =
      vecMulVec ((B ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ maxEnt N)
        (star ((B ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ maxEnt N)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-! ### The reflection test -/

section Reflection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reflection `2 φ φᴴ − 1`. -/
noncomputable def refl (φ : ι → ℂ) : Matrix ι ι ℂ := (2 : ℂ) • vecMulVec φ (star φ) - 1

omit [DecidableEq ι] in
lemma star_dotProduct_eq_ip (u w : ι → ℂ) : star u ⬝ᵥ w = ip u w := by
  simp only [dotProduct, ip, Pi.star_apply]

omit [DecidableEq ι] in
lemma dotProduct_star_eq (u w : ι → ℂ) : u ⬝ᵥ star w = star (ip u w) := by
  simp only [dotProduct, ip, star_sum, star_mul, star_star, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma refl_norm_le {φ : ι → ℂ} (hφ : nsq φ = 1) : ‖refl φ‖ ≤ 1 := by
  apply l2_opNorm_le_one_of_isometry
  set P := vecMulVec φ (star φ) with hP
  have hPP : P * P = P := by
    rw [hP, vecMulVec_mul_vecMulVec, star_dotProduct_eq_ip, ip_self, hφ]
    simp
  have hPh : Pᴴ = P := by rw [hP, conjTranspose_vecMulVec, star_star]
  have hR : (refl φ)ᴴ = refl φ := by
    rw [refl, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, ← hP, hPh]
    simp
  rw [hR, refl, ← hP]
  rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hPP, Matrix.mul_one,
    Matrix.one_mul, Matrix.one_mul, smul_smul]
  have : ((2 : ℂ) * 2) • P - (2 : ℂ) • P - ((2 : ℂ) • P - 1) = (1 : Matrix ι ι ℂ) := by
    rw [show ((2 : ℂ) * 2) = 2 + 2 by norm_num, add_smul]
    abel
  exact this

/-- `tr (Z ψ ψᴴ) = 2 |⟨φ, ψ⟩|² − ‖ψ‖²` for the reflection `Z = 2 φ φᴴ − 1`. -/
lemma trace_refl (φ ψ : ι → ℂ) :
    (refl φ * vecMulVec ψ (star ψ)).trace = ((2 * ‖ip φ ψ‖ ^ 2 - nsq ψ : ℝ) : ℂ) := by
  rw [refl, sub_mul, Matrix.smul_mul, vecMulVec_mul_vecMulVec, Matrix.one_mul, trace_sub,
    trace_smul, trace_vecMulVec, trace_vecMulVec, star_dotProduct_eq_ip, dotProduct_smul,
    dotProduct_star_eq, dotProduct_star_eq, ip_self, smul_eq_mul, smul_eq_mul]
  have h : ip φ ψ * star (ip φ ψ) = ((‖ip φ ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
  rw [h]
  simp

end Reflection

/-! ### Trace preservation of the refined branches -/

/-- The binary encoding is injective on `Fin N` when `N ≤ 2^n`. -/
lemma binEnc_injective' {n N : ℕ} (hN : N ≤ 2 ^ n) :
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

/-- The binary embedding `J : ℂ^N → (ℂ²)^{⊗n}`. -/
noncomputable def Jn (n N : ℕ) : Matrix (Bits (Fin n)) (Fin N) ℂ :=
  bemb fun i : Fin N => binEnc n i

lemma Jn_isometry {n N : ℕ} (hN : N ≤ 2 ^ n) : (Jn n N)ᴴ * Jn n N = 1 :=
  conjTranspose_bemb_mul_bemb (binEnc_injective' hN)

lemma ideal_eq {N : ℕ} (a : AdaptiveCircuit N) (U : Matrix (Fin N) (Fin N) ℂ) :
    a.ideal U = Jn a.n N * U := rfl

/-- `‖J U‖_F² = N` for a unitary `U`. -/
lemma fnsq_Jn_mul {n N : ℕ} (hN : N ≤ 2 ^ n) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) : fnsq (Jn n N * U) = N := by
  have h := fnsq_eq_trace (Jn n N * U)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').1 hU
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Jn n N)ᴴ, Jn_isometry hN,
    Matrix.one_mul, hUU, trace_one, Fintype.card_fin] at h
  exact_mod_cast h

namespace Circuit

variable {N : ℕ} (a : AdaptiveCircuit N)

/-- Data and the other wires together. -/
def joinEquiv : Bits (Fin a.n) × Bits (a.A ⊕ a.T) ≃ Bits ((Fin a.n ⊕ a.A) ⊕ a.T) where
  toFun p := a.joinBits p.1 p.2
  invFun z := (fun i => z (Sum.inl (Sum.inl i)),
    Sum.elim (fun i => z (Sum.inl (Sum.inr i))) fun i => z (Sum.inr i))
  left_inv p := by
    rcases p with ⟨x, v⟩
    simp only [AdaptiveCircuit.joinBits, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    refine Prod.ext rfl ?_
    funext k
    rcases k with k | k <;> rfl
  right_inv z := by
    funext k
    rcases k with (k | k) | k <;> rfl

lemma sum_join (f : Bits ((Fin a.n ⊕ a.A) ⊕ a.T) → ℝ) :
    ∑ v, ∑ x, f (a.joinBits x v) = ∑ z, f z := by
  rw [← Fintype.sum_equiv (joinEquiv a) (fun p => f (a.joinBits p.1 p.2)) f (fun _ => rfl),
    Fintype.sum_prod_type, Finset.sum_comm]

/-- The input embedding is an isometry. -/
lemma inEmb_isometry : (a.inEmb)ᴴ * a.inEmb = 1 := by
  rw [AdaptiveCircuit.inEmb, cleanEmb, dataEmb, bemb_mul_bemb]
  apply conjTranspose_bemb_mul_bemb
  intro i j h
  apply binEnc_injective' a.dim_le
  funext k
  have := congrFun h (Sum.inl (Sum.inl k))
  simpa using this

/-- **Trace preservation**: `∑_{i,v} ‖K_{iv}‖_F² = N`. -/
theorem sum_fnsq_branch : ∑ i, ∑ v, fnsq (a.branch i v) = N := by
  have h1 : ∀ i, ∑ v, fnsq (a.branch i v) = fnsq (a.circ.recs.get i * a.inEmb) := by
    intro i
    unfold fnsq AdaptiveCircuit.branch
    simp only [Matrix.of_apply]
    exact sum_join a (fun z => ∑ j, ‖(a.circ.recs.get i * a.inEmb) z j‖ ^ 2)
  simp only [h1]
  have h2 : ((∑ i, fnsq (a.circ.recs.get i * a.inEmb) : ℝ) : ℂ) =
      ((a.inEmb)ᴴ * (∑ i, (a.circ.recs.get i)ᴴ * a.circ.recs.get i) * a.inEmb).trace := by
    rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fnsq_eq_trace, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h3 : ∑ i, (a.circ.recs.get i)ᴴ * a.circ.recs.get i = 1 := by
    simp only [List.get_eq_getElem]
    rw [Fin.sum_univ_fun_getElem a.circ.recs (fun R => Rᴴ * R)]
    exact Circ.sum_recs _
  rw [h3, Matrix.mul_one, inEmb_isometry, trace_one, Fintype.card_fin] at h2
  exact_mod_cast h2

end Circuit

/-! ### The good branch -/

/-- The output vector `N^{−1/2} vec B` of `B` on the maximally entangled input. -/
noncomputable def outVec {α : Type*} {N : ℕ} (B : Matrix α (Fin N) ℂ) : α × Fin N → ℂ :=
  fun p => (sN N : ℂ) * vecOf B p

lemma nsq_outVec {α : Type*} [Fintype α] {N : ℕ} (K : Matrix α (Fin N) ℂ) :
    nsq (outVec K) = fnsq K / N := by
  rw [← nsq_vecOf]
  simp only [outVec, nsq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    sN_sq N, ← Finset.mul_sum]
  ring

lemma ip_outVec {α : Type*} [Fintype α] {N : ℕ} (A K : Matrix α (Fin N) ℂ) :
    ip (outVec A) (outVec K) = frobIP A K / N := by
  rw [← ip_vecOf]
  have hs : star (sN N : ℂ) * (sN N : ℂ) = ((1 / N : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, sN_sq N]
  simp only [ip, outVec, star_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show star (vecOf A p) * star (sN N : ℂ) * ((sN N : ℂ) * vecOf K p) =
      (star (sN N : ℂ) * (sN N : ℂ)) * (star (vecOf A p) * vecOf K p) by ring, hs]
  push_cast
  ring

/-- The reflection test on a sum of pure outputs. -/
lemma trace_refl_sum {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ]
    (φ : ι → ℂ) (hφ : nsq φ = 1) (ψ : κ → τ → ι → ℂ) :
    (refl φ * (∑ i, ∑ v, vecMulVec (ψ i v) (star (ψ i v)) - vecMulVec φ (star φ))).trace =
      ((2 * ∑ i, ∑ v, ‖ip φ (ψ i v)‖ ^ 2 - ∑ i, ∑ v, nsq (ψ i v) - 1 : ℝ) : ℂ) := by
  rw [Matrix.mul_sub, Matrix.mul_sum, trace_sub, trace_sum, trace_refl, ip_self, hφ]
  simp only [Matrix.mul_sum, trace_sum, trace_refl]
  push_cast
  simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  norm_num

/-- **A good refined branch.** If an adaptive circuit approximates `U` to diamond error `ε`, some
nonzero refined branch `K` satisfies `|⟨J U, K⟩_F|² ≥ (1 − ε/2) N ‖K‖_F²`. -/
theorem exists_good_branch {N : ℕ} (hN : 0 < N) (a : AdaptiveCircuit N)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {ε : ℝ}
    (h : a.Approximates U ε) :
    ∃ i v, a.branch i v ≠ 0 ∧
      (1 - ε / 2) * N * fnsq (a.branch i v) ≤ ‖frobIP (a.ideal U) (a.branch i v)‖ ^ 2 := by
  classical
  have hT := h N _ (traceNormLE_maxEnt hN)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hidl : fnsq (a.ideal U) = N := fnsq_Jn_mul a.dim_le hU
  have hφ1 : nsq (outVec (a.ideal U)) = 1 := by rw [nsq_outVec, hidl, div_self hNr.ne']
  have hsum : ∑ i, ∑ v, nsq (outVec (a.branch i v)) = 1 := by
    simp only [nsq_outVec]
    simp_rw [← Finset.sum_div]
    rw [Circuit.sum_fnsq_branch, div_self hNr.ne']
  -- the outputs are pure
  have hconj : ∀ B : Matrix (Bits (Fin a.n)) (Fin N) ℂ,
      (B ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) * vecMulVec (maxEnt N) (star (maxEnt N)) *
        (B ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ = vecMulVec (outVec B) (star (outVec B)) := by
    intro B
    rw [kron_conj_maxEnt, kron_mulVec_maxEnt]
    rfl
  have htest := hT (refl (outVec (a.ideal U))) (refl_norm_le hφ1)
  simp only [hconj] at htest
  rw [trace_refl_sum _ hφ1, hsum, Complex.norm_real, Real.norm_eq_abs] at htest
  set p := ∑ i, ∑ v, ‖ip (outVec (a.ideal U)) (outVec (a.branch i v))‖ ^ 2 with hp
  have hp1 : 1 - ε / 2 ≤ p := by
    have := neg_abs_le (2 * p - 1 - 1)
    linarith
  -- some branch is good
  by_contra hcon
  push Not at hcon
  have hle : ∀ i v, ‖ip (outVec (a.ideal U)) (outVec (a.branch i v))‖ ^ 2 ≤
      (1 - ε / 2) * nsq (outVec (a.branch i v)) := by
    intro i v
    rw [ip_outVec, nsq_outVec]
    by_cases h0 : a.branch i v = 0
    · simp [h0, frobIP, fnsq]
    · have := (hcon i v h0).le
      rw [norm_div, div_pow, Complex.norm_natCast]
      rw [div_le_iff₀ (by positivity)]
      calc ‖frobIP (a.ideal U) (a.branch i v)‖ ^ 2 ≤ (1 - ε / 2) * N * fnsq (a.branch i v) :=
            this
        _ = (1 - ε / 2) * (fnsq (a.branch i v) / N) * (N : ℝ) ^ 2 := by
            field_simp
  have hne : ∃ i v, a.branch i v ≠ 0 := by
    by_contra h0
    push Not at h0
    have := Circuit.sum_fnsq_branch a
    simp only [h0] at this
    simp [fnsq] at this
    exact hNr.ne' this.symm
  obtain ⟨i₀, v₀, h₀⟩ := hne
  have hlt : p < ∑ i, ∑ v, (1 - ε / 2) * nsq (outVec (a.branch i v)) := by
    refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun v _ => hle i v)
      ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun v _ => hle i₀ v)
        ⟨v₀, Finset.mem_univ _, ?_⟩⟩
    rw [ip_outVec, nsq_outVec]
    have := hcon i₀ v₀ h₀
    rw [norm_div, div_pow, Complex.norm_natCast]
    rw [div_lt_iff₀ (by positivity)]
    calc ‖frobIP (a.ideal U) (a.branch i₀ v₀)‖ ^ 2 < (1 - ε / 2) * N * fnsq (a.branch i₀ v₀) :=
          this
      _ = (1 - ε / 2) * (fnsq (a.branch i₀ v₀) / N) * (N : ℝ) ^ 2 := by
          field_simp
  simp only [← Finset.mul_sum] at hlt
  rw [hsum, mul_one] at hlt
  linarith

end Lower

end Graded
