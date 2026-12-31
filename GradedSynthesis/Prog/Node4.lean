import GradedSynthesis.Prog.Four

/-!
# The node program with four scales (Section 4.4, Eq. (68))

Four selector qubits are prepared in a uniform superposition and keep their value throughout the
product. On the selector values with leading bits `11` the last two bits choose one of the
scales `2, 1+i, 1-i` with a negative sign, or the branch that flips a separate flag (it runs the
ordinary product and has zero compression); on the other twelve values the node runs at scale
one (`selBr`). Undoing the selector preparation gives (`nodeG4_block`) the clean block

`(12 B₁ - B₂ - B_{1+i} - B_{1-i}) / 16`,

where `B_λ` is the clean block of the scale-`λ` node. Transported to the data index
(`node_bridgeG`), this is

`Vᴴ 𝒢(ς [C]) W`, `ς = 2^{-(jc+1)} = s/(2D)`,

the block of Eq. (104) with `2Â = ς [C]`, for **every** family of unitary child programs and
without any small-norm hypothesis. The selector and the separate flag are not touched by the
inner reflections and failure tests of the pieces; they are tested only in the final
compression.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace Prog

open Logical

/-! ### Sums over selector values -/

lemma sum_bits_succ {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Bits (Fin (n + 1)) → M) :
    ∑ b, f b = ∑ x : Bits (Fin n), (f (Fin.cons false x) + f (Fin.cons true x)) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_comm]
  rfl

section Sel

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The four special branches (selector bits `b 0 = b 1 = 1`), read from the last two bits:
the scales `2, 1+i, 1-i` with a negative sign, and the flagged branch at scale one. -/
noncomputable def selSpecial (N : Fin 4 → Op X) : Bool → Bool → Op (Unit ⊕ X)
  | false, false => -liftOp Sum.inr (N 1)
  | false, true => -liftOp Sum.inr (N 2)
  | true, false => -liftOp Sum.inr (N 3)
  | true, true => flagFlip * liftOp Sum.inr (N 0)

/-- The branch of selector value `b`. -/
noncomputable def selBr (N : Fin 4 → Op X) (b : Bits (Fin 4)) : Op (Unit ⊕ X) :=
  if b 0 = true ∧ b 1 = true then selSpecial N (b 2) (b 3) else liftOp Sum.inr (N 0)

lemma sum_selBr (N : Fin 4 → Op X) :
    ∑ b, selBr N b = (12 : ℂ) • liftOp Sum.inr (N 0) - liftOp Sum.inr (N 1) -
      liftOp Sum.inr (N 2) - liftOp Sum.inr (N 3) + flagFlip * liftOp Sum.inr (N 0) := by
  simp only [sum_bits_succ, Finset.univ_unique, Finset.sum_singleton]
  simp only [selBr, Fin.cons_zero, Fin.cons_one, Bool.false_eq_true, false_and,
    and_false, if_false, and_self, if_true]
  have e2 : ∀ (a b c d : Bool) (x : Bits (Fin 0)),
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d x))) : Bits (Fin 4)) 2 = c := fun _ _ _ _ _ => rfl
  have e3 : ∀ (a b c d : Bool) (x : Bits (Fin 0)),
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d x))) : Bits (Fin 4)) 3 = d := fun _ _ _ _ _ => rfl
  simp only [e2, e3, selSpecial]
  module

lemma selBr_mem_unitaryGroup (N : Fin 4 → Op X)
    (hN : ∀ σ, N σ ∈ Matrix.unitaryGroup (Bits X) ℂ) (b : Bits (Fin 4)) :
    selBr N b ∈ Matrix.unitaryGroup _ ℂ := by
  have hL : ∀ σ, liftOp (Sum.inr : X → Unit ⊕ X) (N σ) ∈ Matrix.unitaryGroup _ ℂ :=
    fun σ => liftOp_mem_unitaryGroup Sum.inr_injective (hN σ)
  have hneg : ∀ M : Op (Unit ⊕ X), M ∈ Matrix.unitaryGroup _ ℂ → -M ∈ Matrix.unitaryGroup _ ℂ := by
    intro M hM
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, ← star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff).1 hM]
  unfold selBr
  split_ifs
  · cases b 2 <;> cases b 3
    · exact hneg _ (hL 1)
    · exact hneg _ (hL 2)
    · exact hneg _ (hL 3)
    · exact mul_mem (Gate.op_mem_unitaryGroup _) (hL 0)
  · exact hL 0

/-- The flagged branch has zero compression. -/
lemma flagCompress_flip_mul (M : Op X) :
    (fEmb X)ᴴ * (flagFlip * liftOp Sum.inr M) * fEmb X = 0 := by
  unfold fEmb
  rw [Matrix.mul_assoc, Matrix.mul_assoc, liftOp_mul_bemb_zeroExt Sum.inr_injective,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have := flagCompress_flip (X := X)
  unfold fEmb at this
  rw [this, Matrix.zero_mul]

/-- **The selector average**: the clean block of the sixteen-branch selection is
`(12 B₀ - B₁ - B₂ - B₃) / 16`, where `B_σ` are the clean blocks of the branches. -/
theorem sel16_block {K : Type*} [Fintype K] [DecidableEq K] (N : Fin 4 → Op X)
    (J : Matrix (Bits X) K ℂ) :
    (bemb (zeroExt (Sum.inr : (Unit ⊕ X) → Fin 4 ⊕ (Unit ⊕ X))) * (fEmb X * J))ᴴ *
        (HcG 4 (Unit ⊕ X) * selectOp (selBr N) * HcG 4 (Unit ⊕ X)) *
        (bemb (zeroExt (Sum.inr : (Unit ⊕ X) → Fin 4 ⊕ (Unit ⊕ X))) * (fEmb X * J)) =
      (1 / 16 : ℂ) • ((12 : ℂ) • (Jᴴ * N 0 * J) - Jᴴ * N 1 * J - Jᴴ * N 2 * J - Jᴴ * N 3 * J) := by
  have hs := sandwichG (P := 4) (R := Unit ⊕ X) (selBr N)
  rw [sum_selBr] at hs
  have h1 : (bemb (zeroExt (Sum.inr : (Unit ⊕ X) → Fin 4 ⊕ (Unit ⊕ X))) * (fEmb X * J))ᴴ *
        (HcG 4 (Unit ⊕ X) * selectOp (selBr N) * HcG 4 (Unit ⊕ X)) *
        (bemb (zeroExt (Sum.inr : (Unit ⊕ X) → Fin 4 ⊕ (Unit ⊕ X))) * (fEmb X * J)) =
      Jᴴ * ((fEmb X)ᴴ * ((bemb (zeroExt (Sum.inr : (Unit ⊕ X) → Fin 4 ⊕ (Unit ⊕ X))))ᴴ *
        (HcG 4 (Unit ⊕ X) * selectOp (selBr N) * HcG 4 (Unit ⊕ X)) *
        bemb (zeroExt (Sum.inr : (Unit ⊕ X) → Fin 4 ⊕ (Unit ⊕ X)))) * fEmb X) * J := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, hs]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul]
  simp only [flagCompress_lift, flagCompress_flip_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  module

end Sel

/-! ### The node program -/

variable {h j : ℕ} {CW CD : Type*} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- Wires of the node: four selector qubits, the separate flag of the zero branch, and the wires
of the product (timestamp, piece signal, graded data). -/
abbrev NW4 (h j : ℕ) (CW CD : Type*) := Fin 4 ⊕ (Unit ⊕ NW h j CW CD)

/-- **The node program**: the four-scale selection around the scale-`λ` nodes. -/
noncomputable def nodeG4 (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (Vb Wb : Op (FW h j ⊕ CD)) : Op (NW4 h j CW CD) :=
  HcG 4 (Unit ⊕ NW h j CW CD) * selectOp (selBr fun σ => nodeOp4 U σ Vb Wb) *
    HcG 4 (Unit ⊕ NW h j CW CD)

/-- The clean embedding of the node: selector, flag, timestamp, piece signal and grade zero. -/
noncomputable def J4 : Matrix (Bits (NW4 h j CW CD)) (Bits (FW h j ⊕ CD)) ℂ :=
  bemb (zeroExt (Sum.inr : (Unit ⊕ NW h j CW CD) → NW4 h j CW CD)) *
    (fEmb (NW h j CW CD) * Jn)

variable {U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}

/-- **Eq. (68) for the circuit**: the clean block of the node program is `(12 B₁ - B₂ -
B_{1+i} - B_{1-i}) / 16`, with `B_λ` the clean block of the scale-`λ` node. -/
theorem nodeG4_block (Vb Wb : Op (FW h j ⊕ CD)) :
    (J4 : Matrix (Bits (NW4 h j CW CD)) (Bits (FW h j ⊕ CD)) ℂ)ᴴ * nodeG4 U Vb Wb * J4 =
      (1 / 16 : ℂ) • ((12 : ℂ) • (Jnᴴ * nodeOp4 U 0 Vb Wb * Jn) - Jnᴴ * nodeOp4 U 1 Vb Wb * Jn -
        Jnᴴ * nodeOp4 U 2 Vb Wb * Jn - Jnᴴ * nodeOp4 U 3 Vb Wb * Jn) :=
  sel16_block _ _

lemma nodeG4_mem_unitaryGroup (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    {Vb Wb : Op (FW h j ⊕ CD)} (hV : Vb ∈ Matrix.unitaryGroup _ ℂ)
    (hW : Wb ∈ Matrix.unitaryGroup _ ℂ) :
    nodeG4 U Vb Wb ∈ Matrix.unitaryGroup (Bits (NW4 h j CW CD)) ℂ := by
  unfold nodeG4
  refine mul_mem (mul_mem HcG_mem_unitaryGroup ?_) HcG_mem_unitaryGroup
  exact selectOp_mem_unitaryGroup' _ (selBr_mem_unitaryGroup _
    fun σ => nodeOp4_mem_unitaryGroup hU σ hV hW)

/-! ### The node bridge -/

section Bridge

variable {bexp : ℕ} {hc jc : ℕ → ℕ} {sh : Sec5.Shape}
variable (enc0 : Bits (Fin bexp) ≃ Fin sh.b) (encB : ∀ k, Bits (FW (hc k) (jc k)) ≃ Fin (sh.R k))
variable {CW' : Type*} [Fintype CW'] [DecidableEq CW']

/-- **The node bridge (Eqs. (68) and (104))**: the transported clean block of the node program
is `Vᴴ 𝒢(ς [C]) W` with `ς = 2^{-(jc k + 1)}`, for every family of unitary child programs
whose clean blocks transport to the cells `C`. -/
theorem node_bridgeG (k : ℕ) {U : Bits (FW (hc k) (jc k)) → Bits (FW (hc k) (jc k)) →
      Op (CW' ⊕ DW bexp hc jc k)}
    (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW' ⊕ DW bexp hc jc k)) ℂ)
    (grp : Fin (sh.R k) → Sec2.Col (hc k)) (hgrp : ∀ p, grp (encB k p) = grpB p)
    (C : Sec5.Cell sh k → Sec5.Mat sh k)
    (hC : ∀ p r, toIx enc0 encB k (Cb U p r) = C (encB k p, encB k r))
    (V W : Sec5.Mat sh (k + 1)) :
    toIx enc0 encB (k + 1) ((J4 : Matrix (Bits (NW4 (hc k) (jc k) CW' (DW bexp hc jc k)))
        (Bits (DW bexp hc jc (k + 1))) ℂ)ᴴ *
        nodeG4 U ((toIx enc0 encB (k + 1)).symm V) ((toIx enc0 encB (k + 1)).symm W) * J4) =
      Vᴴ * Sec2.Gmap (Sec2.nodeCol grp) ((((1 / 2 : ℝ) ^ (jc k + 1) : ℝ) : ℂ) • Sec5.asm C) * W := by
  rw [nodeG4_block, map_smul, map_sub, map_sub, map_sub, map_smul]
  rw [node_bridge4 enc0 encB k hU grp hgrp C hC 0, node_bridge4 enc0 encB k hU grp hgrp C hC 1,
    node_bridge4 enc0 encB k hU grp hgrp C hC 2, node_bridge4 enc0 encB k hU grp hgrp C hC 3]
  simp only [scl, one_smul, Sec2.Gmap, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul]

end Bridge

end Prog

end Graded
