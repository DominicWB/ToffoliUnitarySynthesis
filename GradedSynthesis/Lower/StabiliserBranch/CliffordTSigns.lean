import GradedSynthesis.Lower.StabiliserBranch.CliffordTBranch

/-!
# The stabiliser description of a branch with given signs (Lemma 10.2)

In Lemma 10.2 the additional input for the `j`th gate `T^{s_j}` of a portion of a branch is the magic
state `|τ_{s_j}⟩` with the sign of this gate. `branch_injection_signs` proves the lemma for every
choice of the signs, in particular for this one: since `T† = S† T`, a change of the sign of one
state is a Clifford gate on the corresponding input of `L`.

* `tauT_eq`: `|τ_±⟩ = T_± |+⟩` (Eq. (301)).
* `branch_injection_signs`: Lemma 10.2, Eqs. (303) and (304), for any signs.
-/

open Matrix

namespace Graded.Paper.Stabiliser

open Lower hiding Gate24
open GenModel DynCircGen Branch

/-- **The magic states** (Eq. (301)): `|τ_±⟩ = T_± |+⟩`, with `T₊ = T` for the sign `false` and
`T₋ = T†` for the sign `true`. -/
theorem tauT_eq (σ : Bool) :
    tauT σ = (tGate σ ()).op *ᵥ fun _ : Bits Unit => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  funext y
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · rw [tGate_op_apply, if_pos rfl, tauT, mul_comm]
  · intro x _ hx
    rw [tGate_op_apply, if_neg (Ne.symm hx), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

variable {a b t : ℕ}

/-- The power of `i` that turns the phase of `T_τ` into that of `T_σ`. -/
private def signShift (σ τ : Bool) : ZMod 4 := if σ = τ then 0 else if σ then 3 else 1

private lemma tauT_shift (σ τ x : Bool) :
    tauT σ (fun _ => x) = ipow (signShift σ τ * lift2 (bz x)) * tauT τ (fun _ => x) := by
  have h : omega8inv = -Complex.I * omega8 := by
    rw [omega8inv_eq, omega8_eq]
    linear_combination (invSqrt2 : ℂ) * Complex.I_sq
  have h' : omega8 = Complex.I * omega8inv := by
    rw [h]
    linear_combination omega8 * Complex.I_sq
  cases x
  · simp [tauT, bz, lift2_zero, ipow_zero]
  · cases σ <;> cases τ
    · simp [signShift, ipow_zero]
    · have h1 : ipow (signShift false true * lift2 (bz true)) = Complex.I := by
        rw [show signShift false true * lift2 (bz true) = 1 by decide, ipow_eq, if_neg (by decide),
          if_pos rfl]
      rw [h1]
      simp only [tauT, tPhase, if_true, Bool.false_eq_true, if_false]
      rw [h']
      ring
    · have h1 : ipow (signShift true false * lift2 (bz true)) = -Complex.I := by
        rw [show signShift true false * lift2 (bz true) = 3 by decide, ipow_eq, if_neg (by decide),
          if_neg (by decide), if_neg (by decide)]
      rw [h1]
      simp only [tauT, tPhase, if_true, Bool.false_eq_true, if_false]
      rw [h]
      ring
    · simp [signShift, ipow_zero]

private lemma isQ_sum {X J : Type*} [AddCommGroup X] (s : Finset J) (Q : J → X → ZMod 4)
    (h : ∀ j, IsQ (Q j)) : IsQ fun x => ∑ j ∈ s, Q j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQ_const (X := X) 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

/-- The path-sum state of a portion of a branch for any given signs. -/
lemma exists_pathSum_signs (p : PortionT a b) (ht : p.tCount = t) (σ : Fin t → Bool) :
    ∃ Ψ : Bits (Fin b ⊕ (Fin a ⊕ Fin t)) → ℂ, IsPS Ψ ∧ ∀ x y,
      ∑ m, Ψ (Sum.elim x (Sum.elim y m)) * tausT σ m =
        (((Real.sqrt 2)⁻¹ ^ t : ℝ) : ℂ) * p.map x y := by
  obtain ⟨τ, Ψ, hΨ, hrel⟩ := exists_pathSum_cliffordT p ht
  refine ⟨_, hΨ.phase (fun w => ∑ j, signShift (τ j) (σ j) * lift2 (w (.inr (.inr j))))
    (isQ_sum _ _ fun j => isQ_lift _ (isAff_id.apply _)), fun x y => ?_⟩
  rw [← hrel]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show tausT τ m = ipow (∑ j, signShift (τ j) (σ j) * lift2 (bz (m j))) * tausT σ m by
    rw [ipow_sum, tausT, tausT, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => tauT_shift _ _ _]
  change ipow (∑ j, signShift (τ j) (σ j) * lift2 (bz (m j))) * Ψ _ * tausT σ m = _
  ring

/-- **Lemma 10.2 (stabiliser description of a branch).** Consider a portion of a branch of a Clifford
and `T` circuit with `a` input qubits, `b` output qubits and `t` gates `T` or `T†`, whose
unnormalised linear map `K` is not zero. For all signs `σ`, in particular when `σ j` is the sign of
the `j`th of these gates, there is a linear map `L` from `q = a + t` qubits to `b` qubits, chosen
before the input, such that `L (|φ⟩ ⊗ |τ_{σ 1}⟩ ⊗ ⋯ ⊗ |τ_{σ t}⟩) = 2^{-t/2} K |φ⟩` for every input
`|φ⟩` (Eq. (303)), and the Choi vector of `L` (Eq. (304)) is proportional to a stabiliser state on
`b + q` qubits. -/
theorem branch_injection_signs (p : PortionT a b) (ht : p.tCount = t) (hp : p.map ≠ 0)
    (σ : Fin t → Bool) :
    ∃ L : Matrix (Bits (Fin b)) (Bits (Fin a ⊕ Fin t)) ℂ,
      (∀ φ : Bits (Fin a) → ℂ, L *ᵥ tensor φ (tausT σ) =
        (((Real.sqrt 2)⁻¹ ^ t : ℝ) : ℂ) • p.map *ᵥ φ) ∧
      ∃ s, IsStabiliserState s ∧ ∃ c : ℂ, c ≠ 0 ∧ choi L = c • s := by
  obtain ⟨Ψ, hΨ, hrel⟩ := exists_pathSum_signs p ht σ
  exact injection_of_pathSum hp hΨ hrel

end Graded.Paper.Stabiliser
