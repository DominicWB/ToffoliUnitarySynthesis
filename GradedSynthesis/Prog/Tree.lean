import GradedSynthesis.Prog.Leaf
import GradedSynthesis.Haar.Transfer

/-!
# The recursive program unitary and its clean block

For a tree of the construction with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md;
`Sec5.Data`, `Sec5.Samp`) with a qubit layout (data wires `DW`, work
wires `WW`), `progU k A ω` is the full-space logical unitary of the program `ω` compiled for
the prescribed target `A` at height `k`:

* at a leaf, the exact leaf circuit of the rounded matrix (`leafU`);
* at a node, the node program (`nodeOp`) whose children are the programs of the ordered
  cells, with the candidate's basis words.

`progU_block`: the clean block of `progU k A ω`, transported to the data index, is exactly the
actual block `Sec5.blk D k A ω` of the tree, provided every leaf of `ω` satisfies the interval
condition `∑ |n_q| ≤ 2^m` (`MassOK`). This is the circuit identity of Section 4.4 at one scale (the
clean block is `𝓕(B̂)` of Eq. (61) for every choice of realised child programs), iterated over the
tree.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace Prog

open Logical

section Wires

variable (bexp m : ℕ) (hc jc : ℕ → ℕ)

/-- The work wires at height `k`: the leaf address and flag; above every level the timestamp,
the piece signal (branches, flag, second register, child work) and the grade. -/
abbrev WW : ℕ → Type
  | 0 => LW m
  | k + 1 => Fin (hc k + 1) ⊕ (WN (hc k) (jc k) (WW k) ⊕ Unit)

/-- `Fintype` instance for the work wires. -/
@[reducible] def WW.instFintype : (k : ℕ) → Fintype (WW m hc jc k)
  | 0 => inferInstanceAs (Fintype (LW m))
  | k + 1 =>
    letI := WW.instFintype k
    inferInstanceAs (Fintype (Fin (hc k + 1) ⊕ (WN (hc k) (jc k) (WW m hc jc k) ⊕ Unit)))

/-- `DecidableEq` instance for the work wires. -/
@[reducible] def WW.instDecEq : (k : ℕ) → DecidableEq (WW m hc jc k)
  | 0 => inferInstanceAs (DecidableEq (LW m))
  | k + 1 =>
    letI := WW.instDecEq k
    inferInstanceAs (DecidableEq (Fin (hc k + 1) ⊕ (WN (hc k) (jc k) (WW m hc jc k) ⊕ Unit)))

instance (k : ℕ) : Fintype (WW m hc jc k) := WW.instFintype m hc jc k
instance (k : ℕ) : DecidableEq (WW m hc jc k) := WW.instDecEq m hc jc k

variable {bexp m hc jc}

/-- The node wires as program work ⊕ data. -/
def eN (k : ℕ) : NW (hc k) (jc k) (WW m hc jc k) (DW bexp hc jc k) ≃
    WW m hc jc (k + 1) ⊕ DW bexp hc jc (k + 1) where
  toFun := Sum.elim (fun τ => .inl (.inl τ))
    (Sum.elim (fun w => .inl (.inr (.inl w)))
      (Sum.elim (fun _ => .inl (.inr (.inr ()))) Sum.inr))
  invFun := Sum.elim (Sum.elim Sum.inl (Sum.elim (fun w => .inr (.inl w))
      (fun _ => .inr (.inr (.inl ())))))
    (fun v => .inr (.inr (.inr v)))
  left_inv := by intro x; rcases x with τ | (w | (u | v)) <;> rfl
  right_inv := by intro x; rcases x with (τ | (w | u)) | v <;> rfl

lemma eN_Jn (k : ℕ) :
    bemb (zeroExt (eN (bexp := bexp) (m := m) (hc := hc) (jc := jc) k)) * Jn =
      Jw (WW m hc jc (k + 1)) (DW bexp hc jc (k + 1)) := by
  unfold Jn Jw
  rw [bemb_mul_bemb]
  congr 1
  funext x
  rw [Function.comp_apply, zeroExt_dN, zeroExt_equiv]
  funext v
  rcases v with (τ | (w | u)) | y <;> rfl

end Wires

/-! ### The program -/

section Prog

variable {bexp m : ℕ} {hc jc : ℕ → ℕ} {sh : Sec5.Shape}
variable (enc0 : Bits (Fin bexp) ≃ Fin sh.b) (encB : ∀ k, Bits (FW (hc k) (jc k)) ≃ Fin (sh.R k))
variable (D : Sec5.Data sh)

/-- The integer coefficients of the rounded leaf matrix, on qubits. -/
noncomputable def nqOf (A : Sec5.Mat sh 0) (ω : Sec5.LQ sh → Bool) (q : LQb bexp) : ℤ :=
  ⌊Sec5.coord A (enc0 q.1, enc0 q.2.1, q.2.2) / D.g⌋ +
    if ω (enc0 q.1, enc0 q.2.1, q.2.2) then 1 else 0

/-- **The program unitary** of the sample `ω` for the prescribed target `A`. -/
noncomputable def progU : (k : ℕ) → Sec5.Mat sh k → Sec5.Samp sh k →
    Op (WW m hc jc k ⊕ DW bexp hc jc k)
  | 0, A, ω => leafU (nqOf enc0 D A ω)
  | k + 1, A, ω =>
    liftOp (eN k) (nodeOp
      (fun p r => progU k (Sec5.tgt D k A ω.1 (encB k p, encB k r)) (ω.2 (encB k p, encB k r)))
      ((toIx enc0 encB (k + 1)).symm (D.V k (Sec5.cand D k A ω.1)))
      ((toIx enc0 encB (k + 1)).symm (D.W k (Sec5.cand D k A ω.1))))

/-- Every leaf of the sample satisfies the interval condition. -/
def MassOK : (k : ℕ) → Sec5.Mat sh k → Sec5.Samp sh k → Prop
  | 0, A, ω => tot (nqOf (bexp := bexp) enc0 D A ω) ≤ 2 ^ m
  | k + 1, A, ω => ∀ c, MassOK k (Sec5.tgt D k A ω.1 c) (ω.2 c)

variable {D}

lemma toIx_symm_mem_unitaryGroup (k : ℕ) {M : Sec5.Mat sh k}
    (hM : M ∈ Matrix.unitaryGroup (Sec5.Ix sh k) ℂ) :
    (toIx enc0 encB k).symm M ∈ Matrix.unitaryGroup (Bits (DW bexp hc jc k)) ℂ := by
  have e : (toIx enc0 encB k).symm M =
      Matrix.reindex (encI enc0 encB k).symm (encI enc0 encB k).symm M := rfl
  rw [e]
  exact Tr.reindex_mem_unitaryGroup _ hM

/-- Every program unitary is unitary. -/
theorem progU_mem_unitaryGroup
    (hVW : ∀ k A, D.V k A ∈ Matrix.unitaryGroup (Sec5.Ix sh (k + 1)) ℂ ∧
      D.W k A ∈ Matrix.unitaryGroup (Sec5.Ix sh (k + 1)) ℂ) :
    ∀ (k : ℕ) (A : Sec5.Mat sh k) (ω : Sec5.Samp sh k),
      progU (m := m) enc0 encB D k A ω ∈ Matrix.unitaryGroup _ ℂ
  | 0, A, ω => leafU_mem_unitaryGroup _
  | k + 1, A, ω => by
    unfold progU
    apply liftOp_mem_unitaryGroup (eN k).injective
    exact nodeOp_mem_unitaryGroup (fun p r => progU_mem_unitaryGroup hVW k _ _)
      (toIx_symm_mem_unitaryGroup enc0 encB (k + 1) (hVW k _).1)
      (toIx_symm_mem_unitaryGroup enc0 encB (k + 1) (hVW k _).2)

/-- The leaf block transports to the rounded matrix of Section 5.4. -/
lemma toIx_roundMat (hg : D.g = (1 / 2 : ℝ) ^ m) (A : Sec5.Mat sh 0) (ω : Sec5.LQ sh → Bool) :
    toIx enc0 encB 0 (roundMat (nqOf enc0 D A ω) m) = Sec5.rnd D.g A ω := by
  ext a a'
  rw [toIx_apply]
  simp only [roundMat, Matrix.of_apply, Sec5.rnd, nqOf, encI, Equiv.apply_symm_apply,
    Sec5.coord]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Sec5.rv]
    rw [hg]
    have h2 : ((1 / 2 : ℂ) ^ m) = (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.ofReal_re, Complex.ofReal_im]
    simp only [Bool.false_eq_true, if_false]
    push_cast
    split_ifs <;> ring
  · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Sec5.rv]
    rw [hg]
    have h2 : ((1 / 2 : ℂ) ^ m) = (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.ofReal_re, Complex.ofReal_im]
    simp only [if_true]
    push_cast
    split_ifs <;> ring

/-- **The clean block of the program unitary is the actual block of the tree.** -/
theorem progU_block (Lh : ℕ) (grp : ∀ k, Fin (sh.R k) → Sec2.Col (hc k))
    (hgrp : ∀ k < Lh, ∀ p, grp k (encB k p) = grpB p)
    (hF : ∀ k < Lh, D.F k = Sec2.Fmap (Sec2.nodeCol (grp k)))
    (hς : ∀ k < Lh, D.ς (k + 1) = (1 / 2 : ℝ) ^ (jc k + 1))
    (hg : D.g = (1 / 2 : ℝ) ^ m)
    (hVW : ∀ k A, D.V k A ∈ Matrix.unitaryGroup (Sec5.Ix sh (k + 1)) ℂ ∧
      D.W k A ∈ Matrix.unitaryGroup (Sec5.Ix sh (k + 1)) ℂ) :
    ∀ (k : ℕ), k ≤ Lh → ∀ (A : Sec5.Mat sh k) (ω : Sec5.Samp sh k),
      MassOK (m := m) enc0 D k A ω →
      toIx enc0 encB k ((Jw (WW m hc jc k) (DW bexp hc jc k))ᴴ * progU enc0 encB D k A ω *
        Jw (WW m hc jc k) (DW bexp hc jc k)) = Sec5.blk D k A ω
  | 0, _, A, ω, hM => by
    show toIx enc0 encB 0 ((Jw (LW m) (Fin bexp))ᴴ * leafU (nqOf enc0 D A ω) *
      Jw (LW m) (Fin bexp)) = Sec5.rnd D.g A ω
    rw [leafU_block _ hM, toIx_roundMat enc0 encB hg]
  | k + 1, hk, A, ω, hM => by
    have hk' : k < Lh := by omega
    have hU : ∀ p r, (fun p r => progU (m := m) enc0 encB D k
        (Sec5.tgt D k A ω.1 (encB k p, encB k r)) (ω.2 (encB k p, encB k r))) p r ∈
        Matrix.unitaryGroup _ ℂ := fun p r => progU_mem_unitaryGroup enc0 encB hVW k _ _
    have hC : ∀ p r, toIx enc0 encB k (Cb (fun p r => progU (m := m) enc0 encB D k
        (Sec5.tgt D k A ω.1 (encB k p, encB k r)) (ω.2 (encB k p, encB k r))) p r) =
        (fun c => Sec5.blk D k (Sec5.tgt D k A ω.1 c) (ω.2 c)) (encB k p, encB k r) := by
      intro p r
      exact progU_block Lh grp hgrp hF hς hg hVW k (by omega) _ _ (hM _)
    show toIx enc0 encB (k + 1) ((Jw (WW m hc jc (k + 1)) (DW bexp hc jc (k + 1)))ᴴ *
      liftOp (eN k) (nodeOp _ _ _) * Jw (WW m hc jc (k + 1)) (DW bexp hc jc (k + 1))) =
      Sec5.blk D (k + 1) A ω
    rw [compress_liftOp (eN k).injective _ _ _ (eN_Jn k),
      node_bridge enc0 encB k hU (grp k) (hgrp k hk')
        (fun c => Sec5.blk D k (Sec5.tgt D k A ω.1 c) (ω.2 c)) hC,
      show Sec5.blk D (k + 1) A ω = Sec5.nodeBlk D k A ω.1
        (fun c => Sec5.blk D k (Sec5.tgt D k A ω.1 c) (ω.2 c)) from rfl,
      Sec5.nodeBlk, Sec5.bhat, hF k hk', hς k hk']

end Prog

end Prog

end Graded
