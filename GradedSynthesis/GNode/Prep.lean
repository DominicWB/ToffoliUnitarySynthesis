import GradedSynthesis.GNode.SCore

/-!
# The neighbour preparation of `Q_t` as gates

On the selected-child space `XQ` the preparation `prepT t = cswapOp · prepGatesQ t` is

* `prepGatesQ t`: CNOTs from the group bits of the first register into those of the second,
  `X^t` on the group bits of the second register, Hadamards on its intra-group bits;
* `cswapOp`: on grade one, the swap of the two address registers, as `h + j` Fredkin gates
  (`cswapG`, `listOp_cswapG`).

The colour `t` is read from one label wire (`cA (x wa)`), so that a time slot can execute its
colour in either direction. Costs: the colour-selected `X` layer is a lookup-controlled template
(`3h + 8` non-Clifford gates), the Fredkins cost `h + j`; everything else is Clifford.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

open Logical Prog

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-! ### The preparation gates -/

/-- The colour-independent CNOTs of the preparation. -/
def prepCXG : List (Gate (XQ h j CW CD)) := Circ.cxReg pG rG

/-- The Hadamards of the preparation. -/
def prepHG : List (Gate (XQ h j CW CD)) := Circ.hReg rI

/-- The `X` template on the group bits of the second register, keyed by the group bit. -/
def tmXG (L : List (Fin h)) : List (Gate (XQ h j CW CD) × Fin h) :=
  L.map fun i => (Gate.x (rG i), i)

lemma maskT_tmXG (L : List (Fin h)) (kv : Bits (Fin h)) :
    maskT (tmXG (j := j) (CW := CW) (CD := CD) L) kv =
      Circ.listOp ((L.filter fun i => kv i).map fun i => Gate.x (rG i)) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    show maskT (tmXG L) kv * _ = _
    rw [ih]
    by_cases hi : kv i
    · rw [if_pos hi, List.filter_cons_of_pos hi]
      rfl
    · rw [if_neg hi, List.filter_cons_of_neg hi, Matrix.mul_one]

lemma listOp_prepGatesQ (t : Fin h → Bool) :
    Circ.listOp (prepGatesQ (j := j) (CW := CW) (CD := CD) t) =
      Circ.listOp (prepHG (h := h) (j := j) (CW := CW) (CD := CD)) *
        Circ.listOp (Circ.xReg rG t) * Circ.listOp prepCXG := by
  unfold prepGatesQ prepHG prepCXG
  rw [Circ.listOp_append, Circ.listOp_append, Matrix.mul_assoc]

lemma xReg_eqG (t : Fin h → Bool) :
    Circ.xReg (rG (j := j) (CW := CW) (CD := CD)) t =
      ((List.finRange h).filter fun i => t i).map fun i => Gate.x (rG i) := rfl

lemma adjL_xsG (L : List (Fin h)) :
    S1.adjL ((L.map fun i => Gate.x (rG (j := j) (CW := CW) (CD := CD) i))) =
      (L.reverse.map fun i => Gate.x (rG i)) := by
  unfold S1.adjL
  rw [List.map_map, List.map_reverse]
  rfl

lemma cost_cxRegG {ι : Type} {m : ℕ} (c t : Fin m → ι) :
    ((Circ.cxReg c t).map Gate.cost).sum = 0 := by
  have e : (Gate.cost ∘ Circ.cnotOf ∘ fun i => (c i, t i)) = fun _ : Fin m => 0 := by
    funext i; rfl
  simp [Circ.cxReg, e]

lemma cost_hRegG {ι : Type} {m : ℕ} (r : Fin m → ι) :
    ((Circ.hReg r).map Gate.cost).sum = 0 := by
  have e : (Gate.cost ∘ Gate.h ∘ r) = fun _ : Fin m => 0 := by
    funext i; rfl
  simp [Circ.hReg, Circ.hLayer, e]

variable {Lw : Type} [Fintype Lw] [DecidableEq Lw]

/-- The colour-selected `X` layer. -/
@[irreducible] noncomputable def LFree.xLayerG (wa : Lw) (cA : Bool → Fin h → Bool) (L : List (Fin h)) :
    LFree Lw (XQ h j CW CD)
      (fun x => Circ.listOp ((L.filter fun i => cA (x wa) i).map fun i => Gate.x (rG i)))
      (3 * L.length + 8) (h + 3) (11 * L.length + 4 * h + 16) := by
  have h1 := LFree.condT (Lw := Lw) (X := XQ h j CW CD) (K := Fin h)
    (fun _ : Fin 1 => (Sum.inl wa : Lw ⊕ XQ h j CW CD)) (fun i v => cA (v 0) i) (tmXG L)
    (by
      intro p hp
      simp only [tmXG, List.mem_map] at hp
      obtain ⟨i, -, rfl⟩ := hp
      simp [Gate.wires])
    (fun x p _ r r' _ => rfl)
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · show gsub (fun _ => fun i => cA (x wa) i) (fun kv => Node.maskT (tmXG L) kv) = _
    rw [gsub_const', maskT_tmXG]
  · simp [tmXG]
    norm_num
  · simp [Fintype.card_fin]
    linarith
  · simp [tmXG, Fintype.card_fin]
    linarith

/-- **The preparation gates of a label-selected colour.** -/
@[irreducible] noncomputable def LFree.prepGQ (wa : Lw) (cA : Bool → Fin h → Bool) :
    LFree Lw (XQ h j CW CD)
      (fun x => Circ.listOp (prepGatesQ (j := j) (CW := CW) (CD := CD) (cA (x wa))))
      (3 * h + 8) (h + 3) (16 * h + j + 16) := by
  have hA := LFree.ofGatesX (Lw := Lw) (prepCXG (h := h) (j := j) (CW := CW) (CD := CD))
  have hB := LFree.xLayerG (j := j) (CW := CW) (CD := CD) wa cA (List.finRange h)
  have hC := LFree.ofGatesX (Lw := Lw) (prepHG (h := h) (j := j) (CW := CW) (CD := CD))
  have h1 := LFree.seq (LFree.seq hA hB) hC
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rw [listOp_prepGatesQ, xReg_eqG, Matrix.mul_assoc]
  · simp only [prepCXG, prepHG, cost_cxRegG, cost_hRegG, List.length_finRange]
    push_cast; linarith
  · linarith
  · simp [prepCXG, prepHG, Circ.cxReg, Circ.hReg, Circ.hLayer, List.length_finRange]
    linarith

/-- **The inverse preparation gates of a label-selected colour.** -/
@[irreducible] noncomputable def LFree.prepGQAdj (wa : Lw) (cA : Bool → Fin h → Bool) :
    LFree Lw (XQ h j CW CD)
      (fun x => (Circ.listOp (prepGatesQ (j := j) (CW := CW) (CD := CD) (cA (x wa))))ᴴ)
      (3 * h + 8) (h + 3) (16 * h + j + 16) := by
  have hA := LFree.ofGatesX (Lw := Lw)
    (S1.adjL (prepHG (h := h) (j := j) (CW := CW) (CD := CD)))
  have hB := LFree.xLayerG (j := j) (CW := CW) (CD := CD) wa cA (List.finRange h).reverse
  have hC := LFree.ofGatesX (Lw := Lw)
    (S1.adjL (prepCXG (h := h) (j := j) (CW := CW) (CD := CD)))
  have h1 := LFree.seq (LFree.seq hA hB) hC
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rw [listOp_prepGatesQ, conjTranspose_mul, conjTranspose_mul, ← S1.listOp_adjL,
      ← S1.listOp_adjL, ← S1.listOp_adjL, xReg_eqG, adjL_xsG, List.filter_reverse]
  · simp only [S1.cost_adjL, prepCXG, prepHG, cost_cxRegG, cost_hRegG, List.length_reverse,
      List.length_finRange]
    push_cast; linarith
  · linarith
  · simp [S1.adjL, prepCXG, prepHG, Circ.cxReg, Circ.hReg, Circ.hLayer, List.length_finRange]
    linarith

/-! ### The controlled swap of the address registers -/

/-- The controlled swap of the two address registers, as Fredkin gates. -/
noncomputable def cswapG : List (Gate (XQ h j CW CD)) :=
  cswapL gW ((Finset.univ.toList : List (FW h j)).map fun v => (pW v, rW v))

lemma pW_injective : Function.Injective (pW : FW h j → XQ h j CW CD) := by
  intro a b hab; simpa [pW] using hab

lemma rW_injective : Function.Injective (rW : FW h j → XQ h j CW CD) := by
  intro a b hab; simpa [rW] using hab

lemma pW_ne_rW (v v' : FW h j) : (pW v : XQ h j CW CD) ≠ rW v' := by
  simp [pW, rW]

lemma listFn_cswapG (z : Bits (XQ h j CW CD)) :
    Circ.listFn (cswapG (h := h) (j := j) (CW := CW) (CD := CD)) z = cswapFn z := by
  unfold cswapG
  rw [listFn_cswapL]
  · unfold cswapFn
    by_cases hg : z gW
    · rw [if_pos hg, if_pos hg]
      obtain ⟨h1, h2, h3⟩ := listFn_swapL pW_injective rW_injective pW_ne_rW
        (Finset.univ.toList : List (FW h j)) (Finset.nodup_toList _) z
      funext w
      rcases w with (v | c) | (u | (v | d))
      · show _ = z (pW v)
        exact h2 v (Finset.mem_toList.2 (Finset.mem_univ v))
      · rw [h3 _ (fun v _ => ⟨by simp [pW, cwW], by simp [rW, cwW]⟩)]
        rfl
      · rw [h3 _ (fun v _ => ⟨by simp [pW], by simp [rW]⟩)]
        show z gW = true
        exact hg
      · show _ = z (rW v)
        exact h1 v (Finset.mem_toList.2 (Finset.mem_univ v))
      · rw [h3 _ (fun v _ => ⟨by simp [pW, cdW], by simp [rW, cdW]⟩)]
        rfl
    · rw [if_neg hg, if_neg hg]
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨v, -, rfl⟩ := hp
    exact ⟨pW_ne_rW v v, by simp [gW, pW], by simp [gW, rW]⟩

lemma listOp_cswapG : Circ.listOp (cswapG (h := h) (j := j) (CW := CW) (CD := CD)) = cswapOp := by
  unfold cswapG
  rw [Circ.listOp_classical _ (classical_cswapL _ _), ← cswapG]
  unfold cswapOp
  congr 1
  funext z
  exact listFn_cswapG z

lemma length_cswapG :
    (cswapG (h := h) (j := j) (CW := CW) (CD := CD)).length = 3 * (h + j) := by
  unfold cswapG
  rw [length_cswapL, List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

lemma cost_cswapG :
    ((cswapG (h := h) (j := j) (CW := CW) (CD := CD)).map Gate.cost).sum = h + j := by
  unfold cswapG
  rw [cost_cswapL, List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

/-- **The controlled swap** as a resource-free step. -/
@[irreducible] noncomputable def LFree.cswapStep :
    LFree Lw (XQ h j CW CD) (fun _ => cswapOp) (h + j) 0 (3 * (h + j)) := by
  have h1 := LFree.ofGatesX (Lw := Lw) (cswapG (h := h) (j := j) (CW := CW) (CD := CD))
  rw [listOp_cswapG, cost_cswapG, length_cswapG] at h1
  exact h1.weaken (by push_cast; rfl) le_rfl (by push_cast; rfl)

/-! ### The full preparation and its inverse -/

/-- **The neighbour preparation of a label-selected colour.** -/
@[irreducible] noncomputable def LFree.prepTG (wa : Lw) (cA : Bool → Fin h → Bool) :
    LFree Lw (XQ h j CW CD) (fun x => prepT (j := j) (CW := CW) (CD := CD) (cA (x wa)))
      (4 * h + j + 8) (h + 3) (19 * h + 4 * j + 16) := by
  have h1 := LFree.seq (LFree.prepGQ (j := j) (CW := CW) (CD := CD) wa cA)
    (LFree.cswapStep (h := h) (j := j) (CW := CW) (CD := CD) (Lw := Lw))
  refine (h1.congrM fun x => rfl).weaken (by push_cast; linarith) (by linarith)
    (by push_cast; linarith)

/-- **The inverse neighbour preparation.** -/
@[irreducible] noncomputable def LFree.prepTGAdj (wa : Lw) (cA : Bool → Fin h → Bool) :
    LFree Lw (XQ h j CW CD) (fun x => (prepT (j := j) (CW := CW) (CD := CD) (cA (x wa)))ᴴ)
      (4 * h + j + 8) (h + 3) (19 * h + 4 * j + 16) := by
  have h1 := LFree.seq (LFree.cswapStep (h := h) (j := j) (CW := CW) (CD := CD) (Lw := Lw))
    (LFree.prepGQAdj (j := j) (CW := CW) (CD := CD) wa cA)
  refine (h1.congrM fun x => ?_).weaken (by push_cast; linarith) (by linarith)
    (by push_cast; linarith)
  unfold prepT
  rw [conjTranspose_mul]
  have hc : (cswapOp : Op (XQ h j CW CD))ᴴ = cswapOp :=
    mono_invol_conjTranspose cswapFn_invol
  rw [hc]

end Node

end Graded
