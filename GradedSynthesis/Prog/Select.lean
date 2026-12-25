import GradedSynthesis.Endpoint

/-!
# Algebra of coherently selected operators `selectOp`
-/

open Matrix

namespace Graded

variable {L : ℕ} {R : Type*} [Fintype R] [DecidableEq R]

private lemma sum_bits_sum' {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {M : Type*} [AddCommMonoid M] (f : Bits (A ⊕ B) → M) :
    ∑ z, f z = ∑ u : Bits A, ∑ y : Bits B, f (Sum.elim u y) := by
  rw [← (Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma selectOp_mul (A B : Bits (Fin L) → Op R) :
    selectOp A * selectOp B = selectOp fun x => A x * B x := by
  ext z z'
  rw [Matrix.mul_apply, sum_bits_sum']
  simp only [selectOp, Matrix.of_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Finset.sum_eq_single (z ∘ Sum.inl)]
  · simp only [if_true]
    by_cases h : z ∘ Sum.inl = z' ∘ Sum.inl
    · simp only [h, if_true, Matrix.mul_apply]
    · simp only [h, if_false, mul_zero, Finset.sum_const_zero]
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg (fun h => hu h.symm), zero_mul]
  · simp

lemma selectOp_one : (selectOp fun _ : Bits (Fin L) => (1 : Op R)) = 1 := by
  ext z z'
  simp only [selectOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : z = z'
  · subst h; simp
  · rw [if_neg h]
    by_cases hl : z ∘ Sum.inl = z' ∘ Sum.inl
    · rw [if_pos hl, if_neg]
      intro hr
      apply h
      funext v
      cases v with
      | inl i => exact congrFun hl i
      | inr j => exact congrFun hr j
    · rw [if_neg hl]

lemma selectOp_conjTranspose' (W : Bits (Fin L) → Op R) :
    (selectOp W)ᴴ = selectOp fun x => (W x)ᴴ := by
  ext z z'
  simp only [selectOp, conjTranspose_apply, Matrix.of_apply]
  by_cases h : z ∘ Sum.inl = z' ∘ Sum.inl
  · rw [if_pos h.symm, if_pos h, h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h, star_zero]

lemma selectOp_mem_unitaryGroup' (W : Bits (Fin L) → Op R)
    (hW : ∀ x, W x ∈ Matrix.unitaryGroup (Bits R) ℂ) :
    selectOp W ∈ Matrix.unitaryGroup (Bits (Fin L ⊕ R)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, selectOp_conjTranspose', selectOp_mul]
  rw [← selectOp_one (L := L) (R := R)]
  congr 1
  funext x
  have := (Matrix.mem_unitaryGroup_iff).1 (hW x)
  rwa [star_eq_conjTranspose] at this

/-! ### Selection over a general label wire type -/

section General

variable {Lw : Type*} [Fintype Lw] [DecidableEq Lw]

/-- `Σ_ℓ |ℓ⟩⟨ℓ| ⊗ W ℓ` for labels on an arbitrary wire type. -/
def selOpG (W : Bits Lw → Op R) : Op (Lw ⊕ R) :=
  Matrix.of fun z z' =>
    if z ∘ Sum.inl = z' ∘ Sum.inl then W (z ∘ Sum.inl) (z ∘ Sum.inr) (z' ∘ Sum.inr) else 0

lemma selectOp_eq_selOpG (W : Bits (Fin L) → Op R) : selectOp W = selOpG W := rfl

lemma selOpG_mul (A B : Bits Lw → Op R) :
    selOpG A * selOpG B = selOpG fun x => A x * B x := by
  ext z z'
  rw [Matrix.mul_apply, sum_bits_sum']
  simp only [selOpG, Matrix.of_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Finset.sum_eq_single (z ∘ Sum.inl)]
  · simp only [if_true]
    by_cases h : z ∘ Sum.inl = z' ∘ Sum.inl
    · simp only [h, if_true, Matrix.mul_apply]
    · simp only [h, if_false, mul_zero, Finset.sum_const_zero]
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg (fun h => hu h.symm), zero_mul]
  · simp

lemma selOpG_one : (selOpG fun _ : Bits Lw => (1 : Op R)) = 1 := by
  ext z z'
  simp only [selOpG, Matrix.of_apply, Matrix.one_apply]
  by_cases h : z = z'
  · subst h; simp
  · rw [if_neg h]
    by_cases hl : z ∘ Sum.inl = z' ∘ Sum.inl
    · rw [if_pos hl, if_neg]
      intro hr
      apply h
      funext v
      cases v with
      | inl i => exact congrFun hl i
      | inr j => exact congrFun hr j
    · rw [if_neg hl]

lemma selOpG_conjTranspose (W : Bits Lw → Op R) :
    (selOpG W)ᴴ = selOpG fun x => (W x)ᴴ := by
  ext z z'
  simp only [selOpG, conjTranspose_apply, Matrix.of_apply]
  by_cases h : z ∘ Sum.inl = z' ∘ Sum.inl
  · rw [if_pos h.symm, if_pos h, h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h, star_zero]

lemma selOpG_mem_unitaryGroup (W : Bits Lw → Op R)
    (hW : ∀ x, W x ∈ Matrix.unitaryGroup (Bits R) ℂ) :
    selOpG W ∈ Matrix.unitaryGroup (Bits (Lw ⊕ R)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, selOpG_conjTranspose, selOpG_mul]
  rw [← selOpG_one (Lw := Lw) (R := R)]
  congr 1
  funext x
  have := (Matrix.mem_unitaryGroup_iff).1 (hW x)
  rwa [star_eq_conjTranspose] at this

end General

end Graded
