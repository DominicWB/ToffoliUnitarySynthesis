import GradedSynthesis.Tower.Tower4
import GradedSynthesis.Tower.Ident

/-!
# The four-scale tower implements the four-scale program unitary

For a fixed tree of bases `B : Round.Bases sh hc H` (`Round/Tree.lean`), a target `A` and a leaf
draw `ω : Round.Om sh H`, and **gate words for the bases** `wv : Words4 bexp nb hc jc sh` (for
every node, two gate words of length at most `nb` on its data wires):

* `progOf4 … D B A ω`: the program of the four-scale tower level `D` (child programs for the
  prescribed targets `Round.tgt al B.1 A c` of the cells, microleaf strings `Micro.encL` of the
  rounded leaves at the large leaf, the gate words `wv` of the node's bases).
* **`tower4_sem_progOf4`**: the logical unitary of the four-scale tower's program is exactly
  the four-scale program unitary `Round.progU4`, provided the words realise the bases
  (`WordsOK4`) and every leaf of the draw has unary length at most `2^{mK}` (`MassOK4` at `mK`),
  where `K = KOf bexp mK` is the microleaf program length.
* **`tower4_block`**: hence (by `Round.progU4_block`) its clean block, transported to the data
  index, is the actual block `Round.blk g al H B A ω` of Eq. (105), for unitary bases whose
  colourings read the group bits.
* **`tower4_consume`**: the consumption circuit of the top level of the tower, at a caller label
  `Lz ⊕ Lw` selecting a tree, a target, a draw and the two mode bits, implements the selection of
  `execOp (Round.progU4 …)` (forward, actual adjoint, or the identity when disabled), with the
  level's resource events and the level's cost functions; its pending resources (the coded events
  of the top level) are the root's resources.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Tower

open Node Call Prog LeafCall

section Ident4

variable {bexp m : ℕ} {hc jc : ℕ → ℕ} {sh : Sec5.Shape}
variable (enc0 : Bits (Fin bexp) ≃ Fin sh.b) (encB : ∀ k, Bits (FW (hc k) (jc k)) ≃ Fin (sh.R k))
variable (nb : ℕ)

/-- **Gate words for the bases** of the nodes of a four-scale tree: for every node at height
`k + 1`, two gate words of length at most `nb` on its data wires. -/
abbrev Words4 (bexp nb : ℕ) (hc jc : ℕ → ℕ) (sh : Sec5.Shape) : Type :=
  ∀ k, Round.Node sh hc k → {l : List (Gate (DW bexp hc jc (k + 1))) // l.length ≤ nb} ×
    {l : List (Gate (DW bexp hc jc (k + 1))) // l.length ≤ nb}

/-- **The gate words realise the bases** of every node of the tree (through the circuit's data
encoding `toIx`). -/
def WordsOK4 (wv : Words4 bexp nb hc jc sh) : (k : ℕ) → Round.Bases sh hc k → Prop
  | 0, _ => True
  | k + 1, B => Circ.listOp (wv k B.1).1.1 = (toIx enc0 encB (k + 1)).symm B.1.V ∧
      Circ.listOp (wv k B.1).2.1 = (toIx enc0 encB (k + 1)).symm B.1.W ∧
      ∀ c, WordsOK4 wv k (B.2 c)

variable (g : ℝ) (al : ℕ → ℝ) (mK : ℕ) (wv : Words4 bexp nb hc jc sh)

/-- **The program of a four-scale tower level** for the tree `B`, the target `A` and the leaf
draw `ω`. -/
noncomputable def progOf4 : {H T w : ℕ} → (D : TD (KOf bexp mK) hc jc H T w) →
    Round.Bases sh hc H → Sec5.Mat sh H → Round.Om sh H → (tower4 bexp m nb D).Prog
  | _, _, _, .leaf _ _ _, B, A, ω =>
    { kids := fun p r => Micro.encL bexp (KOf bexp mK)
        (Round.nqG enc0 g (Round.tgt al B.1 A (encB 0 p, encB 0 r)) (ω (encB 0 p, encB 0 r)))
      vw := (wv 0 B.1).1.1
      ww := (wv 0 B.1).2.1
      vw_le := (wv 0 B.1).1.2
      ww_le := (wv 0 B.1).2.2 }
  | _, _, _, .node (H := H) D _ _, B, A, ω =>
    { kids := fun p r => progOf4 D (B.2 (encB H p, encB H r))
        (Round.tgt al B.1 A (encB H p, encB H r)) (ω (encB H p, encB H r))
      vw := (wv H B.1).1.1
      ww := (wv H B.1).2.1
      vw_le := (wv H B.1).1.2
      ww_le := (wv H B.1).2.2 }

/-- **The four-scale tower implements the four-scale program unitary** `Round.progU4`, when
the gate words realise the bases and every leaf of the draw fits the microleaf length. -/
theorem tower4_sem_progOf4 : ∀ {H T w : ℕ} (D : TD (KOf bexp mK) hc jc H T w)
    (B : Round.Bases sh hc H) (A : Sec5.Mat sh H) (ω : Round.Om sh H),
    WordsOK4 enc0 encB nb wv H B → Round.MassOK4 (m := mK) enc0 g al H B A ω →
    (tower4 bexp m nb D).sem (progOf4 enc0 encB nb g al mK wv D B A ω) =
      Round.progU4 (m := m) (jc := jc) enc0 encB g al H B A ω
  | _, _, _, .leaf ah al' eAd, B, A, ω, hW, hM => by
    rw [tower4_leaf_sem]
    have hk : (fun a b => Micro.csemL bexp m (KOf bexp mK)
        ((progOf4 (m := m) enc0 encB nb g al mK wv (TD.leaf ah al' eAd) B A ω).kids a b)) =
        (fun p r => Round.progU4 (m := m) (jc := jc) enc0 encB g al 0
          (B.2 (encB 0 p, encB 0 r)) (Round.tgt al B.1 A (encB 0 p, encB 0 r))
          (ω (encB 0 p, encB 0 r))) :=
      funext fun p => funext fun r => Micro.csemL_encL _ (length_encList_le _ (hM _))
    have hv : Circ.listOp (progOf4 (m := m) enc0 encB nb g al mK wv (TD.leaf ah al' eAd) B A ω).vw =
        (toIx enc0 encB 1).symm B.1.V := hW.1
    have hw : Circ.listOp (progOf4 (m := m) enc0 encB nb g al mK wv (TD.leaf ah al' eAd) B A ω).ww =
        (toIx enc0 encB 1).symm B.1.W := hW.2.1
    rw [hk, hv, hw]
    rfl
  | _, _, _, .node (H := H) D S' hMc, B, A, ω, hW, hM => by
    rw [tower4_node_sem]
    have hk : (fun a b => (tower4 bexp m nb D).sem
        ((progOf4 (m := m) enc0 encB nb g al mK wv (TD.node D S' hMc) B A ω).kids a b)) =
        (fun p r => Round.progU4 (m := m) (jc := jc) enc0 encB g al H
          (B.2 (encB H p, encB H r)) (Round.tgt al B.1 A (encB H p, encB H r))
          (ω (encB H p, encB H r))) :=
      funext fun p => funext fun r => tower4_sem_progOf4 D _ _ _ (hW.2.2 _) (hM _)
    have hv : Circ.listOp (progOf4 (m := m) enc0 encB nb g al mK wv (TD.node D S' hMc) B A ω).vw =
        (toIx enc0 encB (H + 1)).symm B.1.V := hW.1
    have hw : Circ.listOp (progOf4 (m := m) enc0 encB nb g al mK wv (TD.node D S' hMc) B A ω).ww =
        (toIx enc0 encB (H + 1)).symm B.1.W := hW.2.1
    rw [hk, hv, hw]
    rfl

/-- **The clean block of the four-scale tower's program is the actual block** (Eqs. (69) and
(105)): transported to the data index, it is `Round.blk g al H B A ω`, for unitary bases whose
colourings read the group bits, gate words realising the bases, and a draw whose leaves fit both
their address intervals (`2^m`) and the microleaf length (`2^{mK}`). -/
theorem tower4_block (Kh : ℕ) (grp : ∀ k, Fin (sh.R k) → Sec2.Col (hc k))
    (hgrp : ∀ k < Kh, ∀ p, grp k (encB k p) = grpB p)
    (hg : g = (1 / 2 : ℝ) ^ m) (hal : ∀ k < Kh, al k = (1 / 2 : ℝ) ^ (jc k + 2))
    {H T w : ℕ} (D : TD (KOf bexp mK) hc jc H T w) (hH : H ≤ Kh)
    (B : Round.Bases sh hc H) (A : Sec5.Mat sh H) (ω : Round.Om sh H)
    (hU : Round.Uni H B) (hcol : Round.ColOK grp H B) (hW : WordsOK4 enc0 encB nb wv H B)
    (hM : Round.MassOK4 (m := m) enc0 g al H B A ω)
    (hMK : Round.MassOK4 (m := mK) enc0 g al H B A ω) :
    toIx enc0 encB H ((Logical.Jw (Round.WW4 m hc jc H) (DW bexp hc jc H))ᴴ *
      (tower4 bexp m nb D).sem (progOf4 enc0 encB nb g al mK wv D B A ω) *
      Logical.Jw (Round.WW4 m hc jc H) (DW bexp hc jc H)) = Round.blk g al H B A ω := by
  rw [tower4_sem_progOf4 enc0 encB nb g al mK wv D B A ω hW hMK]
  exact Round.progU4_block enc0 encB Kh grp hgrp hg hal H hH B A ω hU hcol hM

/-- **The top level of the four-scale tower selects the four-scale program unitaries**: at a
caller label `Lz ⊕ Lw` whose value `x` selects a tree, a target, a draw and the two mode bits
(`sel x`), the consumption circuit of the level implements the selection of
`execOp (Round.progU4 …) adj en` (forward, actual adjoint, or the identity when disabled), with
the level's resource events and cost functions. -/
noncomputable def tower4_consume {H T w : ℕ} (D : TD (KOf bexp mK) hc jc H T w)
    (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]
    (sel : Bits (Lz ⊕ Lw) →
      Round.Bases sh hc H × Sec5.Mat sh H × Round.Om sh H × Bool × Bool)
    (hW : ∀ x, WordsOK4 enc0 encB nb wv H (sel x).1)
    (hM : ∀ x, Round.MassOK4 (m := mK) enc0 g al H (sel x).1 (sel x).2.1 (sel x).2.2.1) :
    LCons (Lz ⊕ Lw) (Round.WW4 m hc jc H ⊕ DW bexp hc jc H) (tower4 bexp m nb D).Ev
      (tower4 bexp m nb D).width
      (fun x => (tower4 bexp m nb D).coeff
        (progOf4 enc0 encB nb g al mK wv D (sel x).1 (sel x).2.1 (sel x).2.2.1))
      (fun x => execOp (Round.progU4 (m := m) (jc := jc) enc0 encB g al H (sel x).1 (sel x).2.1
        (sel x).2.2.1) (sel x).2.2.2.1 (sel x).2.2.2.2)
      ((tower4 bexp m nb D).tcost (Fintype.card Lz) (Fintype.card Lw))
      ((tower4 bexp m nb D).wcost (Fintype.card Lz) (Fintype.card Lw))
      ((tower4 bexp m nb D).scost (Fintype.card Lz) (Fintype.card Lw)) :=
  ((tower4 bexp m nb D).consume Lz Lw fun x =>
      (progOf4 enc0 encB nb g al mK wv D (sel x).1 (sel x).2.1 (sel x).2.2.1,
        (sel x).2.2.2.1, (sel x).2.2.2.2)).congrM fun x => by
    show execOp ((tower4 bexp m nb D).sem _) _ _ = _
    rw [tower4_sem_progOf4 enc0 encB nb g al mK wv D _ _ _ (hW x) (hM x)]

end Ident4

end Tower

end Graded
