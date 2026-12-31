import GradedSynthesis.Lower.OutputStates.NumberOfStates

/-!
# The number of branch states of a family of circuits

Section 10.1 of the paper for adaptive circuits. For a family of circuits approximating every
`U ∈ U(N)` to diamond-norm error `ε ≤ 1/2`, apply the circuit for `U` to one half of a maximally
entangled state. On some branch the normalised output has squared overlap at least `1 - ε/2` with
`|Φ_U⟩`, Eq. (289), so the normalised branch outputs form a set as in Lemma 10.1.

* `normState`, `overlap_normState`: the normalised output state of a branch and its overlaps.
* `exists_branch_state`: the branch of Eq. (289).
* `serving_card_log`: a finite set of matrices whose normalised states serve every unitary has at least
  `2^{N² log₂(1/ε)/4 - N}` elements.
* `number_of_branch_states`: the same bound for the normalised branch states, up to phase, of the family.
* `volumeStatement`: the bound `2^{N² ℓ/8}` for `N² ℓ ≥ 64`, in the form `Graded.VolumeStatement`.
* `volume_serving`: the form with constant `2^{-18}` for `N² ℓ ≥ 2^{21}`, used for the counts of descriptions
  in the lower bounds on the gate counts and the width.
-/

open Matrix
open Graded.Lower

namespace Graded.Paper.OutputStateCount

/-! ### Normalised branch outputs -/

section Norm

variable {α : Type*} [Fintype α] {N : ℕ}

/-- The factor `√(N / ‖K‖_F²)` that normalises `(K ⊗ I)|Φ⟩`. -/
lemma nsq_normalised (hN : 0 < N) {K : Matrix α (Fin N) ℂ} (hK : K ≠ 0) :
    nsq ((Real.sqrt (N / fnsq K) : ℂ) • outVec K) = 1 := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hf := fnsq_pos hK
  rw [nsq_smul_right, nsq_outVec, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  field_simp

/-- The normalised output `(K ⊗ I)|Φ⟩ / ‖(K ⊗ I)|Φ⟩‖` of a nonzero branch map `K`, up to phase. -/
noncomputable def normState (hN : 0 < N) {K : Matrix α (Fin N) ℂ} (hK : K ≠ 0) :
    PureState (α × Fin N) :=
  PureState.mk _ (nsq_normalised hN hK)

/-- The squared overlap of the normalised output of `K` with `(A ⊗ I)|Φ⟩` is
`|⟨A, K⟩_F|² / (N ‖K‖_F²)`. -/
lemma overlap_normState (hN : 0 < N) {K : Matrix α (Fin N) ℂ} (hK : K ≠ 0)
    (A : Matrix α (Fin N) ℂ) :
    (normState hN hK).overlap (outVec A) = ‖frobIP A K‖ ^ 2 / (N * fnsq K) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hf := fnsq_pos hK
  rw [normState, PureState.overlap_mk, ip_smul_right, ip_outVec, norm_mul, mul_pow, norm_div,
    div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity), Complex.norm_natCast]
  field_simp

/-- The overlap condition for the normalised output of `K`. -/
lemma le_overlap_normState (hN : 0 < N) {K : Matrix α (Fin N) ℂ} (hK : K ≠ 0)
    {A : Matrix α (Fin N) ℂ} {c : ℝ} (h : c * N * fnsq K ≤ ‖frobIP A K‖ ^ 2) :
    c ≤ (normState hN hK).overlap (outVec A) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [overlap_normState, le_div_iff₀ (mul_pos hNr (fnsq_pos hK)), ← mul_assoc]
  exact h

end Norm

variable {N : ℕ} {ε : ℝ}

/-- **A good branch for the maximally entangled input**, Eq. (289): if a circuit approximates `U` to
diamond-norm error `ε`, the normalised output of some branch of nonzero probability has squared
overlap at least `1 - ε/2` with the ideal output. -/
theorem exists_branch_state (hN : 0 < N) (a : AdaptiveCircuit N) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (h : a.Approximates U ε) :
    ∃ i v, ∃ hK : a.branch i v ≠ 0,
      1 - ε / 2 ≤ (normState hN hK).overlap (outVec (a.ideal U)) := by
  obtain ⟨i, v, hK, hgood⟩ := exists_good_branch hN a hU h
  exact ⟨i, v, hK, le_overlap_normState hN hK hgood⟩

/-! ### The bounds -/

/-- **Counting matrices that serve every unitary**: if for every `U ∈ U(N)` a finite set contains
some `K ≠ 0` whose normalised state has squared overlap at least `1 - ε/2` with `|Φ_U⟩`, then its
number of elements satisfies the bound of Lemma 10.1. -/
theorem serving_card_log (hN : 2 ≤ N) (hε0 : 0 < ε) (hε1 : ε < 1)
    (S : Finset (Matrix (Fin N) (Fin N) ℂ)) (hS : ServesAll N ε S) :
    (N : ℝ) ^ 2 / 4 * Real.logb 2 (1 / ε) - N ≤ Real.logb 2 S.card := by
  classical
  have hN0 : 0 < N := by omega
  -- the normalised states of the nonzero elements of `S`
  obtain ⟨R, hR, hle⟩ : ∃ R : Finset (PureState (Fin N × Fin N)),
      (∀ K ∈ S, ∀ hK : K ≠ 0, normState hN0 hK ∈ R) ∧ R.card ≤ S.card := by
    let f : {K : Matrix (Fin N) (Fin N) ℂ // K ≠ 0} → PureState (Fin N × Fin N) :=
      fun K => normState hN0 K.2
    refine ⟨(S.subtype (· ≠ 0)).image f, fun K hKS hK => ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨⟨K, hK⟩, Finset.mem_subtype.2 hKS, rfl⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_subtype]
      exact Finset.card_filter_le _ _
  replace hR : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ∃ s ∈ R, 1 - ε / 2 ≤ s.overlap (outVec U) := by
    intro U hU
    obtain ⟨K, hKS, hK, h⟩ := hS U hU
    exact ⟨normState hN0 hK, hR K hKS hK, le_overlap_normState hN0 hK h⟩
  have hpos : 0 < R.card := by
    obtain ⟨s, hs, _⟩ := hR 1 (one_mem _)
    exact Finset.card_pos.2 ⟨s, hs⟩
  exact (number_of_output_states_general hN hε0 hε1 R hR).trans
    (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) (by exact_mod_cast hle))

/-- A serving set is not empty. -/
lemma serving_card_pos (S : Finset (Matrix (Fin N) (Fin N) ℂ)) (hS : ServesAll N ε S) :
    (0 : ℝ) < S.card := by
  obtain ⟨K, hK, _⟩ := hS 1 (one_mem _)
  exact_mod_cast Finset.card_pos.2 ⟨K, hK⟩

/-- **Number of branch states**: if circuits approximate every `U ∈ U(N)` to diamond-norm error
`ε ≤ 1/2`, a finite set containing the normalised branch states of all of them, up to phase, has
`log₂ |S| ≥ (N²/4) log₂(1/ε) - N`. -/
theorem number_of_branch_states (hN : 2 ≤ N) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).Approximates U ε)
    (S : Finset (Σ n : ℕ, Matrix (Bits (Fin n) × Fin N) (Bits (Fin n) × Fin N) ℂ))
    (hS : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).rays ⊆ ↑S) :
    (N : ℝ) ^ 2 / 4 * Real.logb 2 (1 / ε) - N ≤ Real.logb 2 S.card := by
  have hserve := servesAll_of_rays (by omega) (by linarith) F hF S hS
  exact (serving_card_log hN hε0 (by linarith) _ hserve).trans
    (Real.logb_le_logb_of_le (by norm_num) (serving_card_pos _ hserve)
      (by exact_mod_cast card_image_compress_le S))

/-- The bound `2^{N² ℓ/8}` for a set of matrices that serves every unitary, for `N² ℓ ≥ 64`. -/
theorem serving_card_ge (hN : 2 ≤ N) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : 64 ≤ (N : ℝ) ^ 2 * ell ε) (S : Finset (Matrix (Fin N) (Fin N) ℂ))
    (hS : ServesAll N ε S) : (2 : ℝ) ^ (1 / 8 * (N : ℝ) ^ 2 * ell ε) ≤ S.card := by
  rw [← Real.le_logb_iff_rpow_le (by norm_num) (serving_card_pos S hS)]
  have h1 := eighth_le (one_le_ell hε0 hε1) hL
  have h2 := serving_card_log hN hε0 (by linarith) S hS
  calc 1 / 8 * (N : ℝ) ^ 2 * ell ε = (N : ℝ) ^ 2 * ell ε / 8 := by ring
    _ ≤ (N : ℝ) ^ 2 / 4 * ell ε - N := h1
    _ ≤ Real.logb 2 S.card := h2

/-- **The branch-state bound from the volume argument.** `Graded.VolumeStatement` with `c = 1/8` and
threshold `N² ℓ ≥ 64`, from Lemma 10.1. -/
theorem volumeStatement : VolumeStatement := by
  refine ⟨1 / 8, 64, by norm_num, ?_⟩
  intro N hN ε hε0 hε1 hL F hF S hS
  have hserve := servesAll_of_rays (by omega) (by linarith) F hF S hS
  exact (serving_card_ge hN hε0 hε1 hL _ hserve).trans
    (by exact_mod_cast card_image_compress_le S)

/-- The bound for serving matrices with constant `2^{-18}` for `N² ℓ ≥ 2^{21}`, the form from which
the lower bounds on the Toffoli count, the gate count and the width are derived. -/
theorem volume_serving {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε) (S : Finset (Matrix (Fin N) (Fin N) ℂ))
    (hS : ServesAll N ε S) : (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ell ε) ≤ S.card := by
  have hL0 : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ell ε := le_trans (by positivity) hL
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (serving_card_ge hN hε0 hε1 (le_trans (by norm_num) hL) S hS)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) hL0

end Graded.Paper.OutputStateCount
