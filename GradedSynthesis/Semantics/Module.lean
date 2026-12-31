import GradedSynthesis.Semantics.Pauli
import GradedSynthesis.Semantics.Sign

/-!
# Teleportation through a coefficient-module resource (Section 6.2, fixed module)

The resource for the binary quadratic module `D_Q` on `m` qubits is the Choi state
`|Ω_Q⟩ = (I ⊗ D_Q)|Φ⟩` on registers `(r, o)`. Teleporting the live register `a` through it, with
the exact correction `(-1)^{uᵀQu} Z^v X^u Z^{(Q+Qᵀ)u}` and a final move back onto `a`, applies
`D_Q` to `a`. Every record has amplitude `2^{-m}` and there are `2^{2m}` records, independently
of the input.
-/

open Matrix

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The projector onto `o = 0`. -/
noncomputable def oZero (o : Fin m → ι) : Op ι :=
  mono id fun z => if z ∘ o = bzero then 1 else 0

lemma oZero_mul_zeroProj (r o : Fin m → ι) : oZero o * zeroProj r o = zeroProj r o := by
  unfold oZero zeroProj
  rw [mono_mul_mono]
  apply mono_congr
  · intro z
    simp only [id]
    by_cases h : z ∘ r = bzero ∧ z ∘ o = bzero
    · rw [if_pos h, if_pos h.2]; ring
    · rw [if_neg h]; ring
  · intro _ _; rfl

section Move

variable {a o : Fin m → ι} (ha : Function.Injective a) (ho : Function.Injective o)
  (hao : ∀ i j, a i ≠ o j)
include ha ho hao

omit ha ho hao in
/-- The basis map of the two moves `o → a`, `a → o`. -/
noncomputable def moveBackFn (a o : Fin m → ι) (z : Bits ι) : Bits ι :=
  regSet o (bxor (regSet a (bxor (z ∘ a) (z ∘ o)) z ∘ o) (regSet a (bxor (z ∘ a) (z ∘ o)) z ∘ a))
    (regSet a (bxor (z ∘ a) (z ∘ o)) z)

lemma listOp_moveReg : Circ.listOp (Circ.moveReg o a) = mono (moveBackFn a o) fun _ => 1 := by
  unfold Circ.moveReg
  rw [Circ.listOp_append, Circ.listOp_cxReg ho hao,
    Circ.listOp_cxReg ha (fun i j => (hao j i).symm), mono_mul_mono]
  apply mono_congr
  · intro z; simp
  · intro z _; rfl

/-- The two moves cancel the move `a → o`, on strings with `o = 0`. -/
lemma moveBack_apply (z : Bits ι) (t : Bits (Fin m)) (hz : z ∘ o = bzero) :
    moveBackFn a o (regSet o t (regSet a bzero z)) = regSet a t z := by
  set z₁ := regSet o t (regSet a bzero z) with hz₁def
  have hz₁a : z₁ ∘ a = bzero := by
    rw [hz₁def, regSet_comp_of_disjoint (fun i j => (hao j i).symm), regSet_comp ha]
  have hz₁o : z₁ ∘ o = t := regSet_comp ho _ _
  have hzo : regSet o bzero z = z := by rw [← hz]; exact regSet_self ho z
  unfold moveBackFn
  rw [hz₁a, hz₁o, bxor_zero_left]
  have hw₁o : regSet a t z₁ ∘ o = t := by rw [regSet_comp_of_disjoint hao, hz₁o]
  have hw₁a : regSet a t z₁ ∘ a = t := regSet_comp ha _ _
  rw [hw₁o, hw₁a, bxor_self, hz₁def, regSet_comm ha ho hao, regSet_regSet, regSet_regSet,
    ← regSet_comm ha ho hao, hzo]

/-- Moving the register `a` onto the zero register `o`, applying `U` there and moving back
applies `U` to `a`. -/
lemma move_conj (U : Op (Fin m)) :
    Circ.listOp (Circ.moveReg o a) * liftOp o U * moveXZ a o bzero bzero * oZero o =
      liftOp a U * oZero o := by
  rw [listOp_moveReg ha ho hao, moveXZ_zero_eq]
  ext z' z
  unfold oZero
  simp only [mul_mono_apply, id, mul_one]
  rw [mono_mul_apply]
  simp only [one_mul]
  by_cases hz : z ∘ o = bzero
  · simp only [if_pos hz, mul_one]
    rw [Finset.sum_eq_single (regSet o (z' ∘ a) (regSet a bzero z))]
    · rw [moveBack_apply ha ho hao z (z' ∘ a) hz]
      simp only [liftOp_apply ho, liftOp_apply ha]
      have hAg : AgreeOff o (regSet o (z' ∘ a) (regSet a bzero z))
          (regSet o (z ∘ a) (regSet a bzero z)) := by
        intro k hk
        rw [regSet_apply_of_not_mem _ _ _ hk, regSet_apply_of_not_mem _ _ _ hk]
      rw [if_pos hAg, regSet_comp ho, regSet_comp ho]
      by_cases h1 : z' = regSet a (z' ∘ a) z
      · rw [if_pos h1, if_pos (show AgreeOff a z' z from ((regSet_eq_iff ha _ _ _).1 h1).2)]
      · rw [if_neg h1, if_neg (show ¬ AgreeOff a z' z from
          fun h => h1 ((regSet_eq_iff ha _ _ _).2 ⟨rfl, h⟩))]
    · intro z₁ _ hz₁
      simp only [liftOp_apply ho]
      by_cases hAg : AgreeOff o z₁ (regSet o (z ∘ a) (regSet a bzero z))
      · rw [if_pos hAg]
        have hz₁eq : z₁ = regSet o (z₁ ∘ o) (regSet a bzero z) := by
          rw [regSet_eq_iff ho]
          refine ⟨rfl, fun k hk => ?_⟩
          rw [hAg k hk, regSet_apply_of_not_mem _ _ _ hk]
        have hne : z₁ ∘ o ≠ z' ∘ a := fun h => hz₁ (by rw [hz₁eq, h])
        rw [if_neg]
        intro h
        apply hne
        have hψ : moveBackFn a o z₁ = regSet a (z₁ ∘ o) z := by
          conv_lhs => rw [hz₁eq]
          exact moveBack_apply ha ho hao z (z₁ ∘ o) hz
        rw [h, hψ, regSet_comp ha]
      · rw [if_neg hAg]; simp
    · simp
  · simp [if_neg hz]

end Move

/-! ### Teleportation through a module resource -/

/-- The correction for outcome `(u, v)` of a teleportation through the module `D_Q`:
`Z^{(Q+Qᵀ)u}`, then `X^u`, then `Z^v` on `o`, and the scalar `(-1)^{uᵀQu}` via `XZXZ` on `w`. -/
noncomputable def Circ.modCorr (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (o : Fin m → ι) (w : ι)
    (u v : Bits (Fin m)) : List (Gate ι) :=
  Circ.zReg o (matVecBits (Q + Qᵀ) u) ++ Circ.xReg o u ++ Circ.zReg o v ++
    (if zquad Q u = 1 then negGadget w else [])

lemma sgn_ite_eq (a : ZMod 2) : (if a = 1 then (-1 : ℂ) else 1) = sgn a := by
  rcases zmod2_cases a with rfl | rfl <;> simp

lemma listOp_modCorr {o : Fin m → ι} (ho : Function.Injective o)
    (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (w : ι) (u v : Bits (Fin m)) :
    Circ.listOp (Circ.modCorr Q o w u v) = liftOp o (corrOp Q u v) := by
  unfold Circ.modCorr corrOp
  have hsign : Circ.listOp (if zquad Q u = 1 then negGadget w else ([] : List (Gate ι))) =
      sgn (zquad Q u) • (1 : Op ι) := by
    split_ifs with h
    · rw [negGadget_listOp, h, sgn_one]; simp
    · have h0 : zquad Q u = 0 := by
        rcases zmod2_cases (zquad Q u) with h' | h'
        · exact h'
        · exact absurd h' h
      rw [h0, sgn_zero, one_smul]; rfl
  rw [Circ.listOp_append, Circ.listOp_append, Circ.listOp_append, hsign,
    ← liftOp_zOp ho, ← liftOp_xOp ho, ← liftOp_zOp ho, liftOp_smul ho, liftOp_mul ho,
    liftOp_mul ho, Matrix.smul_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- **Teleportation through a fixed module resource.** With the resource for `D_Q` prepared on
`(r, o)`, the teleportation circuit applies `D_Q` to the register `a`; every one of the `2^{2m}`
records has amplitude `2^{-m}`. -/
theorem RecordsAre.teleportModule {a r o : Fin m → ι} (ha : Function.Injective a)
    (hr : Function.Injective r) (ho : Function.Injective o) (har : ∀ i j, a i ≠ r j)
    (hao : ∀ i j, a i ≠ o j) (hro : ∀ i j, r i ≠ o j) (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (w : ι) {K : Type*} [Fintype K] [DecidableEq K] {E : Matrix (Bits ι) K ℂ}
    (hE : zeroProj r o * E = E) :
    RecordsAre (Circ.teleport a r o (Circ.modCorr Q o w))
      (liftOp o (qOp Q) * Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * E)
      (liftOp a (qOp Q) * E) 1 (teleWeights m) := by
  have h := RecordsAre.teleport ha hr ho har hao hro (qOp Q) hE (corr := Circ.modCorr Q o w)
    (by
      intro u v
      rw [listOp_modCorr ho, moveXZ_eq ha ho hao]
      simp only [← Matrix.mul_assoc]
      rw [← liftOp_mul ho, ← liftOp_mul ho, ← Matrix.mul_assoc (corrOp Q u v * qOp Q),
        corrOp_mul])
  apply h.congr_out
  have hoE : oZero o * E = E := by
    rw [← hE, ← Matrix.mul_assoc, oZero_mul_zeroProj]
  rw [Matrix.mul_one, Matrix.mul_one]
  conv_lhs => rw [← hoE]
  conv_rhs => rw [← hoE]
  simp only [← Matrix.mul_assoc]
  rw [move_conj ha ho hao]

end Graded
