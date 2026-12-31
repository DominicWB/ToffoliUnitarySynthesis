import GradedSynthesis.Lower.GoodRay

/-!
# A good refined branch on an arbitrary pure input

The argument of `exists_good_branch` for an arbitrary unit input vector `u` on the data and a
reference `Fin k`: the refined branches satisfy `∑_{i,v} K_{iv}ᴴ K_{iv} = 1`
(`Circuit.sum_branch_conjTranspose_mul`), so the outputs `(K_{iv} ⊗ 1) u` have total squared
norm one, and testing the trace-norm bound against the reflection about the ideal output
`(J U ⊗ 1) u` gives a nonzero branch output with squared overlap at least `1 − ε/2` with it
(`exists_good_branch_input`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace Graded

namespace Lower

/-- A unit input has trace norm one. -/
lemma traceNormLE_unit {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) (hu : nsq u = 1) :
    TraceNormLE (vecMulVec u (star u)) 1 := by
  intro Z hZ
  rw [mul_vecMulVec, trace_vecMulVec]
  have h1 : (Z *ᵥ u) ⬝ᵥ star u = star (ip (Z *ᵥ u) u) := by
    simp only [dotProduct, ip, star_sum, star_mul, star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [h1, norm_star]
  have hcs := norm_ip_sq_le (Z *ᵥ u) u
  have hZv : nsq (Z *ᵥ u) ≤ 1 := by
    have := sum_norm_sq_mulVec_le Z u
    have h2 : ‖Z‖ ^ 2 ≤ 1 := by
      have := norm_nonneg Z
      nlinarith
    calc nsq (Z *ᵥ u) ≤ ‖Z‖ ^ 2 * nsq u := this
      _ ≤ 1 * 1 := by rw [hu]; nlinarith
      _ = 1 := by ring
  rw [hu] at hcs
  have h0 := norm_nonneg (ip (Z *ᵥ u) u)
  nlinarith

lemma ip_sum_right {ι α : Type*} [Fintype ι] (u : ι → ℂ) (s : Finset α) (f : α → ι → ℂ) :
    ip u (∑ a ∈ s, f a) = ∑ a ∈ s, ip u (f a) := by
  simp only [ip, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

section Kron

variable {m n : Type*}

lemma kron_one_conj_mul [Fintype m] (A : Matrix m n ℂ) (k : ℕ) :
    (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ * (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      (Aᴴ * A) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

lemma sum_kron_one {α : Type*} (s : Finset α) (A : α → Matrix m n ℂ) (k : ℕ) :
    ∑ a ∈ s, A a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) =
      (∑ a ∈ s, A a) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨i, a⟩ ⟨j, b⟩
    simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, add_kronecker]

end Kron

namespace Circuit

variable {N : ℕ} (a : AdaptiveCircuit N)

lemma sum_join_gen {β : Type*} [AddCommMonoid β] (f : Bits ((Fin a.n ⊕ a.A) ⊕ a.T) → β) :
    ∑ v, ∑ x, f (a.joinBits x v) = ∑ z, f z := by
  rw [← Fintype.sum_equiv (joinEquiv a) (fun p => f (a.joinBits p.1 p.2)) f (fun _ => rfl),
    Fintype.sum_prod_type, Finset.sum_comm]

/-- **Completeness of the refined branches**: `∑_{i,v} K_{iv}ᴴ K_{iv} = 1`. -/
theorem sum_branch_conjTranspose_mul :
    ∑ i, ∑ v, (a.branch i v)ᴴ * a.branch i v = 1 := by
  have h3 : ∑ i, (a.circ.recs.get i)ᴴ * a.circ.recs.get i = 1 := by
    simp only [List.get_eq_getElem]
    rw [Fin.sum_univ_fun_getElem a.circ.recs (fun R => Rᴴ * R)]
    exact Circ.sum_recs _
  have hE := inEmb_isometry a
  have hgoal : ∑ i, (a.circ.recs.get i * a.inEmb)ᴴ * (a.circ.recs.get i * a.inEmb) = 1 := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.sum_mul, h3, Matrix.one_mul, hE]
  rw [← hgoal]
  ext j j'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, AdaptiveCircuit.branch,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_join_gen a (fun z => star ((a.circ.recs.get i * a.inEmb) z j) *
    (a.circ.recs.get i * a.inEmb) z j')

end Circuit

/-- **A good refined branch on a pure input.** If an adaptive circuit approximates `U` to diamond
error `ε` and `u` is a unit input on the data and the reference `Fin k`, some refined branch has a
nonzero output `(K ⊗ 1) u` whose squared overlap with the ideal output `(J U ⊗ 1) u` is at least
`(1 − ε/2)` times its squared norm. -/
theorem exists_good_branch_input {N k : ℕ} (a : AdaptiveCircuit N)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {ε : ℝ}
    (h : a.Approximates U ε) (u : Fin N × Fin k → ℂ) (hu : nsq u = 1) :
    ∃ i v, (a.branch i v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u ≠ 0 ∧
      (1 - ε / 2) * nsq ((a.branch i v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u) ≤
        ‖ip ((a.ideal U ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)
          ((a.branch i v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)‖ ^ 2 := by
  classical
  have hT := h k _ (traceNormLE_unit u hu)
  set φ := (a.ideal U ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u with hφ
  set ψ : Fin a.circ.recs.length → Bits (a.A ⊕ a.T) → Bits (Fin a.n) × Fin k → ℂ :=
    fun i v => (a.branch i v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u with hψ
  -- the ideal output is a unit vector
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').1 hU
  have hiso : (a.ideal U ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ *
      (a.ideal U ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) = 1 := by
    rw [kron_one_conj_mul, ideal_eq, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Jn a.n N)ᴴ, Jn_isometry a.dim_le, Matrix.one_mul,
      hUU, one_kronecker_one]
  have hφ1 : nsq φ = 1 := by rw [hφ, nsq_mulVec_isometry hiso, hu]
  -- completeness: the outputs have total squared norm one
  have hsum : ∑ i, ∑ v, nsq (ψ i v) = 1 := by
    have hc : ∀ i v, ((nsq (ψ i v) : ℝ) : ℂ) =
        ip u ((((a.branch i v)ᴴ * a.branch i v) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u) := by
      intro i v
      rw [← ip_self, hψ, ip_mulVec_left, mulVec_mulVec, kron_one_conj_mul]
    have : ((∑ i, ∑ v, nsq (ψ i v) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast
      simp only [hc]
      rw [show (∑ i, ∑ v, ip u ((((a.branch i v)ᴴ * a.branch i v) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)) =
          ip u ((∑ i, ∑ v, ((a.branch i v)ᴴ * a.branch i v) ⊗ₖ
            (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u) by
        simp only [Matrix.sum_mulVec, ip_sum_right]]
      simp only [sum_kron_one]
      rw [Circuit.sum_branch_conjTranspose_mul, one_kronecker_one, one_mulVec, ip_self, hu]
      push_cast; rfl
    exact_mod_cast this
  -- the outputs are pure
  have hconj : ∀ B : Matrix (Bits (Fin a.n)) (Fin N) ℂ,
      (B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * vecMulVec u (star u) *
        (B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ =
      vecMulVec ((B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)
        (star ((B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)) := by
    intro B
    rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]
  have htest := hT (refl φ) (refl_norm_le hφ1)
  simp only [hconj] at htest
  rw [trace_refl_sum _ hφ1, hsum, Complex.norm_real, Real.norm_eq_abs] at htest
  set p := ∑ i, ∑ v, ‖ip φ (ψ i v)‖ ^ 2 with hp
  have hp1 : 1 - ε / 2 ≤ p := by
    have := neg_abs_le (2 * p - 1 - 1)
    linarith
  by_contra hcon
  push Not at hcon
  have hle : ∀ i v, ‖ip φ (ψ i v)‖ ^ 2 ≤ (1 - ε / 2) * nsq (ψ i v) := by
    intro i v
    by_cases h0 : ψ i v = 0
    · rw [h0]
      simp [ip, nsq]
    · exact (hcon i v h0).le
  have hne : ∃ i v, ψ i v ≠ 0 := by
    by_contra h0
    push Not at h0
    have : ∑ i, ∑ v, nsq (ψ i v) = 0 := by
      simp only [h0]; simp [nsq]
    rw [hsum] at this
    exact one_ne_zero this
  obtain ⟨i₀, v₀, h₀⟩ := hne
  have hlt : p < ∑ i, ∑ v, (1 - ε / 2) * nsq (ψ i v) :=
    Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun v _ => hle i v)
      ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun v _ => hle i₀ v)
        ⟨v₀, Finset.mem_univ _, hcon i₀ v₀ h₀⟩⟩
  simp only [← Finset.mul_sum] at hlt
  rw [hsum, mul_one] at hlt
  linarith

end Lower

end Graded
