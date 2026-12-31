import GradedSynthesis.Prog.Node
import GradedSynthesis.Sec2.Node
import GradedSynthesis.Sec5.Tree
import GradedSynthesis.Semantics.Enum

/-!
# From the qubit node program to the node block `Vᴴ 𝓕(ς [C]) W`

The node block is that of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md). The data index of its tree at height `k` is
`Ix sh k = Fin (R (k-1)) × ⋯ × Fin b`. On qubits, the data wires are `DW k`: `bexp` leaf wires and,
above every level, `hc k` group bits and `jc k` intra-group bits of the block index. Given encodings
of the leaf index (`enc0 : Bits (Fin bexp) ≃ Fin b`) and of each block index
(`encB k : Bits (FW (hc k) (jc k)) ≃ Fin (R k)`), `encI k : Bits (DW k) ≃ Ix sh k` encodes the whole
data index, and `toIx k` transports a qubit operator to an `Ix`-indexed matrix.

`node_bridge`: if the colouring of the tree reads the group bits (`grp (encB p) = grpB p`) and
the qubit child blocks transport to the cell blocks `C`, then the clean block of the qubit node
program transports to `Vᴴ 𝓕(ς [C]) W` with `ς = 2^{-(jc k + 1)}`: exactly the node block
`nodeBlk` of the tree (`Sec5.Tree`), for every family of child programs.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace Prog

open Logical

/-! ### Data wires and encodings -/

section Wires

variable (bexp : ℕ) (hc jc : ℕ → ℕ)

/-- The data wires at height `k`. -/
abbrev DW : ℕ → Type
  | 0 => Fin bexp
  | k + 1 => FW (hc k) (jc k) ⊕ DW k

/-- `Fintype` instance for the data wires. -/
@[reducible] def DW.instFintype : (k : ℕ) → Fintype (DW bexp hc jc k)
  | 0 => inferInstanceAs (Fintype (Fin bexp))
  | k + 1 =>
    letI := DW.instFintype k
    inferInstanceAs (Fintype (FW (hc k) (jc k) ⊕ DW bexp hc jc k))

/-- `DecidableEq` instance for the data wires. -/
@[reducible] def DW.instDecEq : (k : ℕ) → DecidableEq (DW bexp hc jc k)
  | 0 => inferInstanceAs (DecidableEq (Fin bexp))
  | k + 1 =>
    letI := DW.instDecEq k
    inferInstanceAs (DecidableEq (FW (hc k) (jc k) ⊕ DW bexp hc jc k))

instance (k : ℕ) : Fintype (DW bexp hc jc k) := DW.instFintype bexp hc jc k
instance (k : ℕ) : DecidableEq (DW bexp hc jc k) := DW.instDecEq bexp hc jc k

/-- The explicit ranking of the data wires, by recursion on the height. -/
instance DW.instRk : (k : ℕ) → Rk (DW bexp hc jc k)
  | 0 => inferInstanceAs (Rk (Fin bexp))
  | k + 1 =>
    letI := DW.instRk k
    inferInstanceAs (Rk (FW (hc k) (jc k) ⊕ DW bexp hc jc k))

/-- The explicit enumeration of the data wires, by recursion on the height. -/
instance DW.instEnum : (k : ℕ) → Enum (DW bexp hc jc k)
  | 0 => inferInstanceAs (Enum (Fin bexp))
  | k + 1 =>
    letI := DW.instEnum k
    inferInstanceAs (Enum (FW (hc k) (jc k) ⊕ DW bexp hc jc k))

variable {bexp hc jc} {sh : Sec5.Shape}
variable (enc0 : Bits (Fin bexp) ≃ Fin sh.b) (encB : ∀ k, Bits (FW (hc k) (jc k)) ≃ Fin (sh.R k))

/-- The encoding of the data index. -/
def encI : (k : ℕ) → Bits (DW bexp hc jc k) ≃ Sec5.Ix sh k
  | 0 => enc0
  | k + 1 => (Equiv.sumArrowEquivProdArrow (FW (hc k) (jc k)) (DW bexp hc jc k) Bool).trans
      (Equiv.prodCongr (encB k) (encI k))

lemma encI_succ_apply (k : ℕ) (x : Bits (DW bexp hc jc (k + 1))) :
    encI enc0 encB (k + 1) x = (encB k (x ∘ Sum.inl), encI enc0 encB k (x ∘ Sum.inr)) := rfl

/-- Transport of a qubit operator on the data wires to the data index. -/
noncomputable def toIx (k : ℕ) : Matrix (Bits (DW bexp hc jc k)) (Bits (DW bexp hc jc k)) ℂ ≃ₐ[ℂ]
    Sec5.Mat sh k :=
  Matrix.reindexAlgEquiv ℂ ℂ (encI enc0 encB k)

lemma toIx_apply (k : ℕ) (M : Matrix (Bits (DW bexp hc jc k)) (Bits (DW bexp hc jc k)) ℂ)
    (a b : Sec5.Ix sh k) :
    toIx enc0 encB k M a b = M ((encI enc0 encB k).symm a) ((encI enc0 encB k).symm b) := rfl

lemma toIx_conjTranspose (k : ℕ) (M : Matrix (Bits (DW bexp hc jc k)) (Bits (DW bexp hc jc k)) ℂ) :
    toIx enc0 encB k Mᴴ = (toIx enc0 encB k M)ᴴ := by
  ext a b; rfl

end Wires

/-! ### The graded transport -/

section Graded

variable {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- Graded data `Bits (Unit ⊕ Y)` as `Z ⊕ Z` (grade `0` first), given `e : Bits Y ≃ Z`. -/
def EG (e : Bits Y ≃ Z) : Bits (Unit ⊕ Y) ≃ Z ⊕ Z where
  toFun x := if x (.inl ()) then .inr (e (x ∘ Sum.inr)) else .inl (e (x ∘ Sum.inr))
  invFun := Sum.elim (fun z => Sum.elim (fun _ => false) (e.symm z))
    (fun z => Sum.elim (fun _ => true) (e.symm z))
  left_inv := by
    intro x
    by_cases hx : x (.inl ()) = true
    · simp only [hx, if_true, Sum.elim_inr, Equiv.symm_apply_apply]
      funext v; rcases v with u | y
      · cases u; exact hx.symm
      · rfl
    · simp only [hx, if_false, Bool.false_eq_true, Sum.elim_inl, Equiv.symm_apply_apply]
      funext v; rcases v with u | y
      · cases u; simp at hx; exact hx.symm
      · rfl
  right_inv := by
    intro z
    rcases z with z | z
    · simp only [Sum.elim_inl, Sum.elim_comp_inr, Equiv.apply_symm_apply]; rfl
    · simp only [Sum.elim_inr, Sum.elim_comp_inr, Equiv.apply_symm_apply]; rfl

lemma EG_symm_inl (e : Bits Y ≃ Z) (z : Z) :
    (EG e).symm (.inl z) = Sum.elim (fun _ => false) (e.symm z) := rfl

lemma EG_symm_inr (e : Bits Y ≃ Z) (z : Z) :
    (EG e).symm (.inr z) = Sum.elim (fun _ => true) (e.symm z) := rfl

/-- The `01` block, read through the graded transport. -/
lemma blk01_reindex_EG (e : Bits Y ≃ Z) (M : Matrix (Bits (Unit ⊕ Y)) (Bits (Unit ⊕ Y)) ℂ) :
    Sec2.blk01 (Matrix.reindex (EG e) (EG e) M) =
      Matrix.reindex e e ((bemb fun x => Sum.elim (fun _ => false) x)ᴴ * M *
        bemb fun x => Sum.elim (fun _ => true) x) := by
  ext a b
  simp only [Sec2.blk01, Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.of_apply]
  rw [compress2_apply]
  rfl

end Graded

/-! ### The node bridge -/

section Node

variable {bexp : ℕ} {hc jc : ℕ → ℕ} {sh : Sec5.Shape}
variable (enc0 : Bits (Fin bexp) ≃ Fin sh.b) (encB : ∀ k, Bits (FW (hc k) (jc k)) ≃ Fin (sh.R k))
variable {CW : Type*} [Fintype CW] [DecidableEq CW]

/-- **The colour part of the graded array, transported**: `Y_t` corresponds to
`H(ς [C])_t` with `ς = 2^{-(j+1)}`. -/
lemma reindex_Ygr (k : ℕ) (U : Bits (FW (hc k) (jc k)) → Bits (FW (hc k) (jc k)) →
      Op (CW ⊕ DW bexp hc jc k))
    (grp : Fin (sh.R k) → Sec2.Col (hc k)) (hgrp : ∀ p, grp (encB k p) = grpB p)
    (C : Sec5.Cell sh k → Sec5.Mat sh k)
    (hC : ∀ p r, toIx enc0 encB k (Cb U p r) = C (encB k p, encB k r)) (t : Sec2.Col (hc k)) :
    Matrix.reindex (EG (encI enc0 encB (k + 1))) (EG (encI enc0 encB (k + 1))) (Ygr U t) =
      Sec2.cpart (Sec2.gcol (Sec2.nodeCol grp)) t
        (Sec2.Hd ((((1 / 2 : ℝ) ^ (jc k + 1) : ℝ) : ℂ) • Sec5.asm C)) := by
  have hCe : ∀ (i i' : Fin (sh.R k)) (x x' : Sec5.Ix sh k),
      Cb U ((encB k).symm i) ((encB k).symm i') ((encI enc0 encB k).symm x)
        ((encI enc0 encB k).symm x') = C (i, i') x x' := by
    intro i i' x x'
    have := congrArg (fun M => M x x') (hC ((encB k).symm i) ((encB k).symm i'))
    simpa [toIx_apply] using this
  have hcol : ∀ i i' : Fin (sh.R k),
      colOf ((encB k).symm i) ((encB k).symm i') = Sec2.cxor (grp i) (grp i') := by
    intro i i'
    rw [colOf, ← hgrp, ← hgrp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases a with ⟨i', x'⟩ | ⟨i', x'⟩ <;> rcases b with ⟨i, x⟩ | ⟨i, x⟩
  · -- grade 0 → grade 0
    simp only [Ygr, Matrix.of_apply, EG_symm_inl, Sec2.cpart_apply, Sec2.gcol, Sec2.Hd,
      Sec2.nodeCol, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
    split_ifs <;> simp_all
  · -- input grade 1, output grade 0
    simp only [Ygr, Matrix.of_apply, EG_symm_inl, EG_symm_inr, Sec2.cpart_apply, Sec2.gcol,
      Sec2.Hd, Sec2.nodeCol, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.smul_apply, Sec5.asm_apply, smul_eq_mul]
    have e1 : (Sum.elim (fun _ => false) ((encI enc0 encB (k + 1)).symm (i', x')) :
        Bits (DQ (hc k) (jc k) (DW bexp hc jc k))) ∘ Sum.inr ∘ Sum.inl = (encB k).symm i' := rfl
    have e2 : (Sum.elim (fun _ => true) ((encI enc0 encB (k + 1)).symm (i, x)) :
        Bits (DQ (hc k) (jc k) (DW bexp hc jc k))) ∘ Sum.inr ∘ Sum.inl = (encB k).symm i := rfl
    have e3 : (Sum.elim (fun _ => false) ((encI enc0 encB (k + 1)).symm (i', x')) :
        Bits (DQ (hc k) (jc k) (DW bexp hc jc k))) ∘ Sum.inr ∘ Sum.inr =
          (encI enc0 encB k).symm x' := rfl
    have e4 : (Sum.elim (fun _ => true) ((encI enc0 encB (k + 1)).symm (i, x)) :
        Bits (DQ (hc k) (jc k) (DW bexp hc jc k))) ∘ Sum.inr ∘ Sum.inr =
          (encI enc0 encB k).symm x := rfl
    rw [e1, e2, e3, e4, hcol, hCe]
    simp only [Sum.elim_inl, Sum.elim_inr, and_self, if_true, Bool.false_eq_true, true_and]
    split_ifs <;> push_cast <;> ring
  · -- input grade 0, output grade 1
    simp only [Ygr, Matrix.of_apply, EG_symm_inl, EG_symm_inr, Sec2.cpart_apply, Sec2.gcol,
      Sec2.Hd, Sec2.nodeCol, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Sec5.asm_apply, smul_eq_mul]
    have e1 : (Sum.elim (fun _ => true) ((encI enc0 encB (k + 1)).symm (i', x')) :
        Bits (DQ (hc k) (jc k) (DW bexp hc jc k))) ∘ Sum.inr ∘ Sum.inl = (encB k).symm i' := rfl
    have e2 : (Sum.elim (fun _ => false) ((encI enc0 encB (k + 1)).symm (i, x)) :
        Bits (DQ (hc k) (jc k) (DW bexp hc jc k))) ∘ Sum.inr ∘ Sum.inl = (encB k).symm i := rfl
    have e3 : (Sum.elim (fun _ => true) ((encI enc0 encB (k + 1)).symm (i', x')) :
        Bits (DQ (hc k) (jc k) (DW bexp hc jc k))) ∘ Sum.inr ∘ Sum.inr =
          (encI enc0 encB k).symm x' := rfl
    have e4 : (Sum.elim (fun _ => false) ((encI enc0 encB (k + 1)).symm (i, x)) :
        Bits (DQ (hc k) (jc k) (DW bexp hc jc k))) ∘ Sum.inr ∘ Sum.inr =
          (encI enc0 encB k).symm x := rfl
    rw [e1, e2, e3, e4, hcol, hCe, Sec2.cxor_comm (grp i') (grp i)]
    simp only [Sum.elim_inl, Sum.elim_inr, and_self, if_true, if_false, Bool.true_eq_false,
      false_and, and_true, true_and]
    split_ifs <;> simp [hCe, star_mul', Complex.star_def, Complex.conj_ofReal]
  · -- grade 1 → grade 1
    simp only [Ygr, Matrix.of_apply, EG_symm_inr, Sec2.cpart_apply, Sec2.gcol, Sec2.Hd,
      Sec2.nodeCol, Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    split_ifs <;> simp_all

/-- The polynomial `P` commutes with the transport. -/
lemma reindex_Pp {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (Y : Matrix m m ℂ) :
    Matrix.reindexAlgEquiv ℂ ℂ e (Sec2.Pp Y) = Sec2.Pp (Matrix.reindexAlgEquiv ℂ ℂ e Y) := by
  unfold Sec2.Pp
  simp only [map_mul, map_add, map_sub, map_one, map_smul]

/-- **The node bridge**: the transported clean block of the qubit node program is the node
block `Vᴴ 𝓕(ς [C]) W` of the tree, `ς = 2^{-(jc k + 1)}`. -/
theorem node_bridge (k : ℕ) {U : Bits (FW (hc k) (jc k)) → Bits (FW (hc k) (jc k)) →
      Op (CW ⊕ DW bexp hc jc k)}
    (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ DW bexp hc jc k)) ℂ)
    (grp : Fin (sh.R k) → Sec2.Col (hc k)) (hgrp : ∀ p, grp (encB k p) = grpB p)
    (C : Sec5.Cell sh k → Sec5.Mat sh k)
    (hC : ∀ p r, toIx enc0 encB k (Cb U p r) = C (encB k p, encB k r))
    (V W : Sec5.Mat sh (k + 1)) :
    toIx enc0 encB (k + 1) ((Jn : Matrix (Bits (NW (hc k) (jc k) CW (DW bexp hc jc k)))
        (Bits (DW bexp hc jc (k + 1))) ℂ)ᴴ *
        nodeOp U ((toIx enc0 encB (k + 1)).symm V) ((toIx enc0 encB (k + 1)).symm W) * Jn) =
      Vᴴ * Sec2.Fmap (Sec2.nodeCol grp) ((((1 / 2 : ℝ) ^ (jc k + 1) : ℝ) : ℂ) • Sec5.asm C) * W := by
  have hprod : Matrix.reindexAlgEquiv ℂ ℂ (EG (encI enc0 encB (k + 1)))
      ((Sec2.colList (hc k)).map fun t => Sec2.Pp (Ygr U t)).prod =
      Sec2.oProd (hc k) (Sec2.gcol (Sec2.nodeCol grp))
        (Sec2.Hd ((((1 / 2 : ℝ) ^ (jc k + 1) : ℝ) : ℂ) • Sec5.asm C)) := by
    rw [map_list_prod, List.map_map]
    unfold Sec2.oProd
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply]
    rw [reindex_Pp, Matrix.reindexAlgEquiv_apply, reindex_Ygr enc0 encB k U grp hgrp C hC t]
  rw [nodeOp_block hU, map_mul, map_mul, toIx_conjTranspose, map_smul]
  simp only [AlgEquiv.apply_symm_apply]
  have hb := blk01_reindex_EG (encI enc0 encB (k + 1))
    ((Sec2.colList (hc k)).map fun t => Sec2.Pp (Ygr U t)).prod
  rw [← Matrix.reindexAlgEquiv_apply (R := ℂ), hprod] at hb
  have e2 : toIx enc0 encB (k + 1) ((G0 : Matrix (Bits (DQ (hc k) (jc k) (DW bexp hc jc k)))
      (Bits (DW bexp hc jc (k + 1))) ℂ)ᴴ *
      ((Sec2.colList (hc k)).map fun t => Sec2.Pp (Ygr U t)).prod * G1) =
      Sec2.blk01 (Sec2.oProd (hc k) (Sec2.gcol (Sec2.nodeCol grp))
        (Sec2.Hd ((((1 / 2 : ℝ) ^ (jc k + 1) : ℝ) : ℂ) • Sec5.asm C))) := by
    rw [hb]; rfl
  rw [e2]
  rfl

end Node

end Prog

end Graded
