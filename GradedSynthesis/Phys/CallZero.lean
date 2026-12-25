import GradedSynthesis.Phys.CallProvider

/-!
# Zero programs give zero bank matrices

When all coefficient matrices of the pooled children are zero, the parent bank matrix
is also zero (`CodedSpec.Fhat_eq_zero`). This property passes to the coded call provider
(`CallProvider.ofCoded_coeffc_zero`).
-/

open Matrix

namespace Graded

namespace Call

variable {C : LevelImpl}

lemma tileMat_zero (q : ℕ) {w : ℕ} (I J : ℕ) :
    Bank.tileMat q (0 : Matrix (Fin w) (Fin w) (ZMod 2)) I J = 0 := by
  ext i j
  unfold Bank.tileMat
  split_ifs <;> rfl

lemma Fhat_zero {H : ℕ} {w : Fin H → ℕ} {M R q h : ℕ} (τ : Fin h ≃ Bank.TileIdx w q)
    (m : Fin M → Fin h → Fin R × Fin R) :
    Bank.BatchW.Fhat τ m (fun _ _ => (0 : Matrix _ _ (ZMod 2))) = 0 := by
  ext p p'
  unfold Bank.BatchW.Fhat Bank.BatchW.Fhat0 Bank.BatchW.tileOf
  simp only [tileMat_zero, Matrix.zero_apply, ite_self, Finset.sum_const_zero]

lemma encVal_zero {q : ℕ} {M' : Type*} [AddCommMonoid M'] (k : Parity.Enc q) :
    Parity.encVal (fun _ : Fin q × Fin q => (0 : M')) k = 0 := by
  rcases k with p | (i | j) <;> simp [Parity.encVal]

/-- If all alternatives have zero triple matrices, the parent's bank matrix vanishes. -/
lemma CodedSpec.Fhat_eq_zero {hT : C.Triple} (S : CodedSpec C hT) (progs : Fin S.M → C.Prog)
    (h0 : ∀ α t, hT.coeffT (progs α) t = 0) : S.Fhat progs = 0 := by
  unfold CodedSpec.Fhat
  have hz : encMats hT S.q progs = fun _ _ => 0 := by
    funext g e
    unfold encMats
    have hm : (fun p : Fin S.q × Fin S.q => memberMat hT progs g p (encEv hT S.q e).1) =
        fun _ => 0 := by
      funext p
      unfold memberMat
      split_ifs
      · exact h0 _ _
      · rfl
    rw [hm]
    exact encVal_zero _
  rw [hz]
  exact Fhat_zero S.τ S.m

/-- A zero program of the child (all event matrices zero) has zero triple matrices. -/
lemma Triple.coeffT_eq_zero (hT : C.Triple) {p : C.Prog} (h0 : ∀ e, C.coeff p e = 0)
    (t : Fin hT.T) : hT.coeffT p t = 0 := by
  obtain ⟨e, he⟩ := hT.equiv.surjective (t, 0)
  have h1 := hT.coeff_eq p e
  rw [h0 e] at h1
  have ht : (hT.equiv e).1 = t := by rw [he]
  ext i j
  have h2 := congrFun (congrFun h1 (Fin.cast (hT.width_eq e).symm (Fin.cast (congrArg hT.tw ht).symm i)))
    (Fin.cast (hT.width_eq e).symm (Fin.cast (congrArg hT.tw ht).symm j))
  simp only [Matrix.zero_apply, Matrix.submatrix_apply] at h2
  subst ht
  simpa using h2.symm

/-- The internal-node provider: the coefficients of a family of zero child programs vanish. -/
lemma CallProvider.ofCoded_coeffc_zero (hT : C.Triple) (S : CodedSpec C hT)
    {z : C.Prog} (hz : ∀ e, C.coeff z e = 0) (e : Unit) :
    (CallProvider.ofCoded C hT S).coeffc (fun _ => z) e = 0 :=
  CodedSpec.Fhat_eq_zero S _ fun _ t => Triple.coeffT_eq_zero hT hz t

end Call

end Graded
