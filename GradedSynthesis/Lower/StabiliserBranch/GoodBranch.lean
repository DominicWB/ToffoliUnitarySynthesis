import GradedSynthesis.Lower.StabiliserBranch.BranchPortion
import GradedSynthesis.Closures.DynamicModel.DynGenLower
import GradedSynthesis.Lower.GoodInput
import GradedSynthesis.Lower.GateLower

/-!
# A good branch for a given input

Section 10.1 of the paper: for each input there is a branch of nonzero probability whose output
has squared overlap at least `1 - ε/2` with the ideal output. The statements here are for the
Kraus operators of the circuits `GenModel.PaperCircuitGen24`; a branch is not normalised, so the
overlap is compared with the squared norm of its output.

* `exists_good_branch_live`: any unit input on the data and a reference.
* `exists_good_branch_vector`: a unit input `φ` with no reference.
* `exists_good_branch_bell`: the maximally entangled input.
-/

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace Graded.Paper.Branch

open Lower GenModel DynCircGen

variable {N : ℕ}

lemma conjRef_unit {α : Type*} [Fintype α] (k : ℕ) (K : Matrix α (Fin N) ℂ)
    (u : Fin N × Fin k → ℂ) : conjRef k K (vecMulVec u (star u)) =
      vecMulVec ((K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)
        (star ((K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)) := by
  rw [conjRef, mul_vecMulVec, vecMulVec_mul, star_mulVec]

lemma trace_vecMulVec_star {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    (vecMulVec w (star w)).trace = (nsq w : ℂ) := by
  rw [trace_vecMulVec, ← ip_self, ip, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The probabilities of the branches add up to one.** -/
theorem sum_nsq_kraus (p : PaperCircuitGen24 N) (hw : p.WF) {k : ℕ} (u : Fin N × Fin k → ℂ)
    (hu : nsq u = 1) :
    (p.kraus.map fun K => nsq ((K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)).sum = 1 := by
  -- the compiled circuit has the same probabilities
  have h1 : (p.kraus.map fun K => nsq ((K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)).sum =
      (p.toGen.kraus.map fun K => nsq ((K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)).sum := by
    rw [PaperCircuitGen24.kraus, PaperCircuitGen.kraus, List.map_map, List.map_map]
    have hall := DynCircGen24.toGen_kraus_phase p.prog (Finset.range p.n) hw
    refine congrArg List.sum ?_
    refine List.forall₂_eq_eq_eq ▸ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (hall.imp ?_)))
    rintro K K' ⟨ω, hω, rfl⟩
    change nsq ((((ω • K') * p.inEmb) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u) =
      nsq (((K' * p.toGen.inEmb) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)
    rw [Matrix.smul_mul, smul_kronecker, smul_mulVec]
    simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, hω, one_mul]
    rfl
  rw [h1]
  have h2 : ((p.toGen.kraus.map fun K =>
      nsq ((K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)).sum : ℂ) =
      ((p.toGen.kraus.map fun K => conjRef k K (vecMulVec u (star u))).sum).trace := by
    induction p.toGen.kraus with
    | nil => simp
    | cons K l ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, trace_add, ← ih,
        conjRef_unit, trace_vecMulVec_star]
      push_cast
      rfl
  have h3 := GenModel.compile_channel p.toGen (p.toGen_wf hw) k (vecMulVec u (star u))
  set a := p.toGen.compile
  have hsum : ∑ i, ∑ v, nsq ((a.branch i v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u) = 1 := by
    have hc : ∀ i v, ((nsq ((a.branch i v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u) : ℝ) : ℂ) =
        ip u ((((a.branch i v)ᴴ * a.branch i v) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u) := by
      intro i v
      rw [← ip_self, ip_mulVec_left, mulVec_mulVec, kron_one_conj_mul]
    have : ((∑ i, ∑ v, nsq ((a.branch i v ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u) : ℝ) : ℂ) =
        ((1 : ℝ) : ℂ) := by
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
  have h4 : ((p.toGen.kraus.map fun K =>
      nsq ((K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)).sum : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [h2, ← h3, ← hsum, trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trace_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [conjRef_unit, trace_vecMulVec_star]
  exact_mod_cast h4

/-- **A good branch** (Section 10.1). If a circuit approximates `U` to diamond error `ε` and `u`
is a unit input on the data and a reference, some branch `K` has a nonzero output `(K ⊗ 1) u`
whose squared overlap with the ideal output is at least `1 - ε/2` times its squared norm. -/
theorem exists_good_branch_live (p : PaperCircuitGen24 N) (hw : p.WF)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ) {ε : ℝ}
    (h : p.Approximates U ε) {k : ℕ} (u : Fin N × Fin k → ℂ) (hu : nsq u = 1) :
    ∃ K ∈ p.kraus, (K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u ≠ 0 ∧
      (1 - ε / 2) * nsq ((K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u) ≤
        ‖ip (((Jn p.n N * U) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)
          ((K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u)‖ ^ 2 := by
  classical
  set φ := ((Jn p.n N * U) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u with hφ
  set ψ : Fin p.kraus.length → Unit → Bits (Fin p.n) × Fin k → ℂ :=
    fun i _ => (p.kraus[(i : ℕ)] ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ u with hψ
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').1 hU
  have hφ1 : nsq φ = 1 := by
    rw [hφ, nsq_mulVec_isometry _ u, hu]
    rw [kron_one_conj_mul, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Jn p.n N)ᴴ, Jn_isometry p.dim_le, Matrix.one_mul,
      hUU, one_kronecker_one]
  have hsum : ∑ i, ∑ v, nsq (ψ i v) = 1 := by
    rw [← sum_nsq_kraus p hw u hu, ← Fin.sum_univ_fun_getElem]
    exact Finset.sum_congr rfl fun i _ => by simp [hψ]
  have hT := h k _ (traceNormLE_unit u hu)
  change TraceNormLE ((p.kraus.map fun K => conjRef k K (vecMulVec u (star u))).sum -
    conjRef k (Jn p.n N * U) (vecMulVec u (star u))) ε at hT
  have htest := hT (refl φ) (refl_norm_le hφ1)
  have hs : (p.kraus.map fun K => conjRef k K (vecMulVec u (star u))).sum =
      ∑ i, ∑ v, vecMulVec (ψ i v) (star (ψ i v)) := by
    rw [← Fin.sum_univ_fun_getElem]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Fintype.sum_unique, conjRef_unit]
  rw [hs, conjRef_unit, trace_refl_sum _ hφ1, hsum, Complex.norm_real, Real.norm_eq_abs] at htest
  set q := ∑ i, ∑ v, ‖ip φ (ψ i v)‖ ^ 2 with hq
  have hq1 : 1 - ε / 2 ≤ q := by
    have := neg_abs_le (2 * q - 1 - 1)
    linarith
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ i v, ψ i v ≠ 0 → ‖ip φ (ψ i v)‖ ^ 2 < (1 - ε / 2) * nsq (ψ i v) :=
    fun i _ h0 => hcon _ (List.getElem_mem _) h0
  have hle : ∀ i v, ‖ip φ (ψ i v)‖ ^ 2 ≤ (1 - ε / 2) * nsq (ψ i v) := by
    intro i v
    by_cases h0 : ψ i v = 0
    · rw [h0]
      simp [ip, nsq]
    · exact (hcon' i v h0).le
  have hne : ∃ i v, ψ i v ≠ 0 := by
    by_contra h0
    push Not at h0
    have : ∑ i, ∑ v, nsq (ψ i v) = 0 := by
      simp only [h0]; simp [nsq]
    rw [hsum] at this
    exact one_ne_zero this
  obtain ⟨i₀, v₀, h₀⟩ := hne
  have hlt : q < ∑ i, ∑ v, (1 - ε / 2) * nsq (ψ i v) :=
    Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun v _ => hle i v)
      ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun v _ => hle i₀ v)
        ⟨v₀, Finset.mem_univ _, hcon' i₀ v₀ h₀⟩⟩
  simp only [← Finset.mul_sum] at hlt
  rw [hsum, mul_one] at hlt
  linarith

/-- **A good branch for an input with no reference.** -/
theorem exists_good_branch_vector (p : PaperCircuitGen24 N) (hw : p.WF)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ) {ε : ℝ}
    (h : p.Approximates U ε) (φ : Fin N → ℂ) (hφ : nsq φ = 1) :
    ∃ K ∈ p.kraus, K *ᵥ φ ≠ 0 ∧
      (1 - ε / 2) * nsq (K *ᵥ φ) ≤ ‖ip (Jn p.n N *ᵥ (U *ᵥ φ)) (K *ᵥ φ)‖ ^ 2 := by
  have hk : ∀ (A : Matrix (Bits (Fin p.n)) (Fin N) ℂ) (x : Bits (Fin p.n)) (i : Fin 1),
      ((A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ fun q => φ q.1) (x, i) = (A *ᵥ φ) x := by
    intro A x i
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique, kroneckerMap_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subsingleton.elim i default, one_apply_eq, mul_one]
  have hn : ∀ w : Bits (Fin p.n) × Fin 1 → ℂ, nsq w = nsq fun x => w (x, 0) := by
    intro w
    simp only [nsq, Fintype.sum_prod_type, Fintype.sum_unique]
    rfl
  have hi : ∀ w w' : Bits (Fin p.n) × Fin 1 → ℂ,
      ip w w' = ip (fun x => w (x, 0)) fun x => w' (x, 0) := by
    intro w w'
    simp only [ip, Fintype.sum_prod_type, Fintype.sum_unique]
    rfl
  obtain ⟨K, hK, h0, hgood⟩ := exists_good_branch_live p hw hU h (k := 1) (fun q => φ q.1) (by
    rw [← hφ]; simp only [nsq, Fintype.sum_prod_type, Fintype.sum_unique])
  rw [hn, hi] at hgood
  simp only [hk] at hgood
  refine ⟨K, hK, fun h1 => h0 (funext fun q => ?_), ?_⟩
  · rw [show q = (q.1, q.2) from rfl, hk, h1]; rfl
  · rw [← mulVec_mulVec] at hgood
    exact hgood

/-- **A good branch for the maximally entangled input**, in terms of the matrix elements of the
map: some compressed branch `B`, `B i j = K (bin i) j`, is not zero and satisfies
`|⟨U, B⟩|² ≥ (1 - ε/2) N ‖B‖²` for the Frobenius inner product. -/
theorem exists_good_branch_bell (hN : 0 < N) (p : PaperCircuitGen24 N) (hw : p.WF)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ) {ε : ℝ} (hε : ε < 2)
    (h : p.Approximates U ε) :
    ∃ K ∈ p.kraus, compressK K ≠ 0 ∧
      (1 - ε / 2) * N * fnsq (compressK K) ≤ ‖frobIP U (compressK K)‖ ^ 2 := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have ho : ∀ B : Matrix (Bits (Fin p.n)) (Fin N) ℂ,
      (B ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ maxEnt N = outVec B := kron_mulVec_maxEnt
  obtain ⟨K, hK, h0, hgood⟩ := exists_good_branch_live p hw hU h (maxEnt N) (nsq_maxEnt hN)
  rw [ho] at h0
  rw [ho, ho, nsq_outVec, ip_outVec, norm_div, div_pow, Complex.norm_natCast,
    frobIP_Jn_eq_compress, le_div_iff₀ (by positivity)] at hgood
  have hgood' : (1 - ε / 2) * N * fnsq K ≤ ‖frobIP U (compressK K)‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) hgood
    field_simp
  have hc0 : 0 < (1 - ε / 2) * N := mul_pos (by linarith) hNr
  have hK0 : K ≠ 0 := by
    rintro rfl
    refine h0 (funext fun q => ?_)
    simp [outVec, vecOf]
  refine ⟨K, hK, fun h1 => ?_,
    (mul_le_mul_of_nonneg_left (fnsq_compressK_le p.dim_le K) hc0.le).trans hgood'⟩
  rw [h1] at hgood'
  have hfr : frobIP U (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [frobIP]
  rw [hfr, norm_zero] at hgood'
  have := mul_pos hc0 (fnsq_pos hK0)
  nlinarith

end Graded.Paper.Branch
