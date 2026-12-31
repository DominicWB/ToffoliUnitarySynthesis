import GradedSynthesis.Level.ERoot
import GradedSynthesis.Level.Call

/-!
# The root phase states: pending input and resources (Section 7.5, Eqs. (220), (228))

* `Ext.rootPrep_pend`: the root preparation of `Ext.rootPrep_mul` written as the pending input
  `Level.pendOf` of a call whose outer label is the external label `(yr, yc)` (Eq. (158)), with
  the matrices `F i j`.
* `Ext.elem_rootPrep`: the circuit is elementary.
* `Ext.tofCount_rootPrep`: exactly `2 (2^{L_r} + 2^{L_c}) w` Toffoli gates (the copies and their
  reversal).
* `Ext.length_rootPrep`, `Ext.opCount_rootPrep_le`: `2w` Hadamards on the resource, the copies
  twice, `2 · 2^{L_c} w` Hadamards on the column copies, and the rectangular linear map with
  `a = 2^{L_r} w` inputs and `b = 2^{L_c} w` outputs (Eq. (228): at most
  `9 (a b / log₂(2 + b) + b)` CNOT gates).
-/

open Matrix

namespace Graded

namespace Ext

variable {Lr Lc w : ℕ}

/-- **The root phase states as the pending input of a call** (Eqs. (158), (220)). On every input
with correct row and column indicators, clean copy registers and a clean auxiliary wire, the root
preparation acts as the pending phase state of the matrices `F i j` selected by the external label
`(i, j)` read on the wires `(yr, yc)`. -/
theorem rootPrep_pend {ι : Type} [Fintype ι] [DecidableEq ι] {yr : Fin Lr → ι} {yc : Fin Lc → ι}
    {R : Bits (Fin Lr) → ι} {C : Bits (Fin Lc) → ι} {res : Fin (w + w) → ι}
    {A : Bits (Fin Lr) × Fin w → ι} {B : Bits (Fin Lc) × Fin w → ι} {aux : ι}
    (h : RootOK yr yc R C res A B aux)
    (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2))
    {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → RootGood yr yc R C A B aux z) :
    Circ.listOp (rootPrep Fm R C res A B aux) * E =
      Level.pendOf (Fin.append yr yc) res
        (fun y => Fm (y ∘ Fin.castAdd Lc) (y ∘ Fin.natAdd Lr)) * E := by
  rw [rootPrep_mul h Fm E hE]
  rfl

section Count

variable {ι : Type*} (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2))
  (R : Bits (Fin Lr) → ι) (C : Bits (Fin Lc) → ι) (res : Fin (w + w) → ι)
  (A : Bits (Fin Lr) × Fin w → ι) (B : Bits (Fin Lc) × Fin w → ι) (aux : ι)

lemma length_rootCopies :
    (rootCopies R C res A B).length = 2 ^ Lr * w + 2 ^ Lc * w := by
  rw [rootCopies, List.length_append, copyA, copyB, length_tofList, length_tofList,
    length_univL, length_univL, card_word, card_word]

lemma tof_rootCopies :
    ((rootCopies R C res A B).map Gate.tof).sum = 2 ^ Lr * w + 2 ^ Lc * w := by
  rw [rootCopies, List.map_append, List.sum_append, copyA, copyB, tof_tofList, tof_tofList,
    length_univL, length_univL, card_word, card_word]

lemma tof_hReg' {m : ℕ} (r : Fin m → ι) : ((Circ.hReg r).map Gate.tof).sum = 0 := by
  apply List.sum_eq_zero
  intro n hn
  simp only [Circ.hReg, Circ.hLayer, List.map_map, List.mem_map] at hn
  obtain ⟨v, _, rfl⟩ := hn
  rfl

lemma length_hReg' {m : ℕ} (r : Fin m → ι) : (Circ.hReg r).length = m := by
  simp [Circ.hReg, Circ.hLayer]

lemma elem_of_mem_hReg {m : ℕ} (r : Fin m → ι) : ∀ g ∈ Circ.hReg r, g.Elem := by
  intro g hg
  simp only [Circ.hReg, Circ.hLayer, List.mem_map] at hg
  obtain ⟨v, -, rfl⟩ := hg
  trivial

lemma tof_rootMap : ((rootMap Fm A B aux).map Gate.tof).sum = 0 := by
  rw [← Circ.tofCount_ofList]
  exact Gray.tofCount_xorMap _ _ _ _ _

/-- **Toffoli count of the root preparation**: exactly `2 (2^{L_r} w + 2^{L_c} w)`, the controlled
copies and their reversal. -/
lemma tofCount_rootPrep :
    (Circ.ofList (rootPrep Fm R C res A B aux)).tofCount = 2 * (2 ^ Lr * w + 2 ^ Lc * w) := by
  rw [Circ.tofCount_ofList, rootPrep]
  simp only [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, tof_hReg',
    tof_rootCopies, tof_rootMap]
  ring

/-- The gates of the root preparation: `2w` Hadamards on the resource, the copies twice,
`2 · 2^{L_c} w` Hadamards on the column copies, and the linear map. -/
lemma length_rootPrep :
    (rootPrep Fm R C res A B aux).length =
      (w + w) + 2 * (2 ^ Lr * w + 2 ^ Lc * w) + 2 * (2 ^ Lc * w) +
        (rootMap Fm A B aux).length := by
  rw [rootPrep]
  simp only [List.length_append, List.length_reverse, length_hReg', length_rootCopies]
  ring

/-- **Operation count of the root preparation** with the asymptotic bound (Eq. (228)) of the
linear map with `a = 2^{L_r} w` inputs and `b = 2^{L_c} w` outputs. -/
lemma opCount_rootPrep_le :
    ((Circ.ofList (rootPrep Fm R C res A B aux)).opCount : ℝ) ≤
      ((w + w + 2 * (2 ^ Lr * w + 2 ^ Lc * w) + 2 * (2 ^ Lc * w) : ℕ) : ℝ) +
        9 * (((2 ^ Lr * w : ℕ) : ℝ) * ((2 ^ Lc * w : ℕ) : ℝ) /
          Real.logb 2 (2 + ((2 ^ Lc * w : ℕ) : ℝ)) + ((2 ^ Lc * w : ℕ) : ℝ)) := by
  rw [Circ.opCount_ofList, length_rootPrep]
  have hm := Gray.length_xorMap_le_logb (rootMat Fm) (A ∘ LeafCall.rIdx Lr w)
    (B ∘ LeafCall.rIdx Lc w) aux
  have e : (rootMap Fm A B aux).length =
      (Gray.xorMap (max 1 (Nat.log 2 (2 ^ Lc * w))) (rootMat Fm) (A ∘ LeafCall.rIdx Lr w)
        (B ∘ LeafCall.rIdx Lc w) aux).length := rfl
  rw [e]
  push_cast at hm ⊢
  linarith

/-- **The root preparation is elementary.** -/
lemma elem_rootPrep {yr : Fin Lr → ι} {yc : Fin Lc → ι} (h : RootOK yr yc R C res A B aux) :
    (Circ.ofList (rootPrep Fm R C res A B aux)).Elem := by
  have hcp : ∀ g ∈ rootCopies R C res A B, g.Elem := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact elem_tofList _ _ _ _ (fun p _ => ⟨h.R_res _ _, h.R_A _ _, fun e => h.A_res _ _ e.symm⟩)
        g hg
    · exact elem_tofList _ _ _ _ (fun q _ => ⟨h.C_res _ _, h.C_B _ _, fun e => h.B_res _ _ e.symm⟩)
        g hg
  apply Circ.elem_ofList
  intro g hg
  simp only [rootPrep, List.mem_append, List.mem_reverse] at hg
  rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
  · exact elem_of_mem_hReg _ g hg
  · exact hcp g hg
  · exact elem_of_mem_hReg _ g hg
  · exact (Gray.elem_of_mem_xorMap _ _ _ _ _ (fun _ => h.A_aux _) (fun _ => h.B_aux _) g hg).2.1
  · exact elem_of_mem_hReg _ g hg
  · exact hcp g hg

end Count

end Ext

end Graded
