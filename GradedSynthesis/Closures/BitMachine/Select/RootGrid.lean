import GradedSynthesis.Closures.BitMachine.Select.DfsLin
import GradedSynthesis.Closures.BitMachine.Select.ExtRead
import GradedSynthesis.Semantics.SplitLoad

/-!
# Root grid phase-state preparation (Section 7.5)

Reuses `dfsPhase` directly to prepare the selected root phase state
`selQ labRC r (fun x => Parity.blockQ (F (loB x) (hiB x))) * H_r * E`
from pre-decoded row/column one-hot indicators `er, ec`, clean copy banks `ba, bb`, and one clean
ancilla `acc`:

`rootGridPrep := Circ.hReg r ++ copyA ++ copyB ++ dfsPhase (ba ∘ eA) (bb ∘ eB) acc F_big ++ (copyA ++ copyB).reverse`

Every gate is directly `Gate.Elem`, with `2 * (2^Lr + 2^Lc) * w` Toffoli gates and length
`≤ 2 * (w + w) + 2 * (2^Lr + 2^Lc) * w + 2 * 2^Lc * w + 24 * ((2^Lr * w) * (2^Lc * w) / log₂(2 + 2^Lc * w) + 2^Lc * w)`.
-/

open Matrix

namespace Graded.Prop21

section RootGrid

variable {ι : Type*} {Lr Lc w : ℕ}

/-- Toffoli triples copying the left half of `r` into `ba` gated by row indicators `er`. -/
def rootCopyATriples (er : Bits (Fin Lr) → ι) (ba : Bits (Fin Lr) × Fin w → ι)
    (r : Fin (w + w) → ι) : List (ι × ι × ι) :=
  (allBits Lr).flatMap fun i =>
    (List.finRange w).map fun k => (er i, r (Fin.castAdd w k), ba (i, k))

/-- Toffoli triples copying the right half of `r` into `bb` gated by column indicators `ec`. -/
def rootCopyBTriples (ec : Bits (Fin Lc) → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (r : Fin (w + w) → ι) : List (ι × ι × ι) :=
  (allBits Lc).flatMap fun j =>
    (List.finRange w).map fun l => (ec j, r (Fin.natAdd w l), bb (j, l))

/-- Combined copy triples `copyA ++ copyB`. -/
def rootCopyTriples (er : Bits (Fin Lr) → ι) (ec : Bits (Fin Lc) → ι)
    (ba : Bits (Fin Lr) × Fin w → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (r : Fin (w + w) → ι) : List (ι × ι × ι) :=
  rootCopyATriples er ba r ++ rootCopyBTriples ec bb r

/-- Copy layer `copyA`. -/
def rootCopyA (er : Bits (Fin Lr) → ι) (ba : Bits (Fin Lr) × Fin w → ι)
    (r : Fin (w + w) → ι) : List (Gate ι) :=
  (rootCopyATriples er ba r).map Circ.tofOf

/-- Copy layer `copyB`. -/
def rootCopyB (ec : Bits (Fin Lc) → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (r : Fin (w + w) → ι) : List (Gate ι) :=
  (rootCopyBTriples ec bb r).map Circ.tofOf

/-- Combined copy layer `copyA ++ copyB`. -/
def rootCopy (er : Bits (Fin Lr) → ι) (ec : Bits (Fin Lc) → ι)
    (ba : Bits (Fin Lr) × Fin w → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (r : Fin (w + w) → ι) : List (Gate ι) :=
  rootCopyA er ba r ++ rootCopyB ec bb r

/-- Block-stacked bilinear matrix `F_big` of size `(2^Lr * w) × (2^Lc * w)`. -/
def rootGridMat (F : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    Matrix (Fin (2 ^ Lr * w)) (Fin (2 ^ Lc * w)) (ZMod 2) :=
  Matrix.of fun uIdx vIdx =>
    F (eOut Lr w uIdx).1 (eOut Lc w vIdx).1 (eOut Lr w uIdx).2 (eOut Lc w vIdx).2

/-- **Root grid phase-state preparation** (Section 7.5): Hadamards on `r`, gated copies
`copyA ++ copyB`, `dfsPhase` on `(ba, bb)` with ancilla `acc`, and uncomputation of the copies. -/
def rootGridPrep (er : Bits (Fin Lr) → ι) (ec : Bits (Fin Lc) → ι)
    (ba : Bits (Fin Lr) × Fin w → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (acc : ι) (r : Fin (w + w) → ι)
    (F : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2)) : List (Gate ι) :=
  Circ.hReg r ++ rootCopy er ec ba bb r ++
    dfsPhase (ba ∘ eOut Lr w) (bb ∘ eOut Lc w) acc (rootGridMat F) ++
    (rootCopy er ec ba bb r).reverse

/-- Wire distinctness assumptions for `rootGridPrep`. -/
structure RootGridWires (er : Bits (Fin Lr) → ι) (ec : Bits (Fin Lc) → ι)
    (ba : Bits (Fin Lr) × Fin w → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (acc : ι) (r : Fin (w + w) → ι) : Prop where
  hba : Function.Injective ba
  hbb : Function.Injective bb
  her_r : ∀ i t, er i ≠ r t
  hec_r : ∀ j t, ec j ≠ r t
  her_ba : ∀ i p, er i ≠ ba p
  her_bb : ∀ i q, er i ≠ bb q
  hec_ba : ∀ j p, ec j ≠ ba p
  hec_bb : ∀ j q, ec j ≠ bb q
  hr_ba : ∀ t p, r t ≠ ba p
  hr_bb : ∀ t q, r t ≠ bb q
  hba_bb : ∀ p q, ba p ≠ bb q
  hba_acc : ∀ p, ba p ≠ acc
  hbb_acc : ∀ q, bb q ≠ acc
  hr_acc : ∀ t, r t ≠ acc

/-- Input support condition for `rootGridPrep`: `er, ec` are one-hot at `loB/hiB (z ∘ labRC)` and
`ba, bb, acc` are clean. -/
def GoodRootGrid (labRC : Fin (Lr + Lc) → ι) (er : Bits (Fin Lr) → ι) (ec : Bits (Fin Lc) → ι)
    (ba : Bits (Fin Lr) × Fin w → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (acc : ι) (z : Bits ι) : Prop :=
  (∀ i, z (er i) = decide (loB (z ∘ labRC) = i)) ∧
  (∀ j, z (ec j) = decide (hiB (z ∘ labRC) = j)) ∧
  (∀ p, z (ba p) = false) ∧
  (∀ q, z (bb q) = false) ∧
  z acc = false

lemma rootCopy_eq_map (er : Bits (Fin Lr) → ι) (ec : Bits (Fin Lc) → ι)
    (ba : Bits (Fin Lr) × Fin w → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (r : Fin (w + w) → ι) :
    rootCopy er ec ba bb r = (rootCopyTriples er ec ba bb r).map Circ.tofOf := by
  simp [rootCopy, rootCopyA, rootCopyB, rootCopyTriples]

lemma rootCopy_classical [Fintype ι] [DecidableEq ι]
    (er : Bits (Fin Lr) → ι) (ec : Bits (Fin Lc) → ι)
    (ba : Bits (Fin Lr) × Fin w → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (r : Fin (w + w) → ι) :
    ∀ g ∈ rootCopy er ec ba bb r, Circ.Classical g := by
  rw [rootCopy_eq_map]
  exact Circ.xorLayer_classical _

lemma rootCopy_elem {er : Bits (Fin Lr) → ι} {ec : Bits (Fin Lc) → ι}
    {ba : Bits (Fin Lr) × Fin w → ι} {bb : Bits (Fin Lc) × Fin w → ι}
    {acc : ι} {r : Fin (w + w) → ι}
    (hw : RootGridWires er ec ba bb acc r) :
    ∀ g ∈ rootCopy er ec ba bb r, g.Elem := by
  intro g hg
  rw [rootCopy_eq_map] at hg
  simp only [rootCopyTriples, rootCopyATriples, rootCopyBTriples, List.mem_map, List.mem_append,
    List.mem_flatMap, List.mem_finRange, true_and] at hg
  obtain ⟨_, ⟨i, -, k, rfl⟩ | ⟨j, -, l, rfl⟩, rfl⟩ := hg
  · exact ⟨hw.her_r i _, hw.her_ba i _, hw.hr_ba _ _⟩
  · exact ⟨hw.hec_r j _, hw.hec_bb j _, hw.hr_bb _ _⟩

lemma rootGridPrep_elem {er : Bits (Fin Lr) → ι} {ec : Bits (Fin Lc) → ι}
    {ba : Bits (Fin Lr) × Fin w → ι} {bb : Bits (Fin Lc) × Fin w → ι}
    {acc : ι} {r : Fin (w + w) → ι}
    (hw : RootGridWires er ec ba bb acc r)
    (F : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    ∀ g ∈ rootGridPrep er ec ba bb acc r F, g.Elem := by
  intro g hg
  simp only [rootGridPrep, List.mem_append, List.mem_reverse] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · simp only [Circ.hReg, Circ.hLayer, List.mem_map] at hg
    obtain ⟨_, _, rfl⟩ := hg; trivial
  · exact rootCopy_elem hw g hg
  · exact dfsPhase_elem (rootGridMat F) (fun _ => hw.hba_acc _) (fun _ => hw.hbb_acc _) g hg
  · exact rootCopy_elem hw g hg

lemma rootCopy_frame (er : Bits (Fin Lr) → ι) (ec : Bits (Fin Lc) → ι)
    (ba : Bits (Fin Lr) × Fin w → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (r : Fin (w + w) → ι) :
    Circ.Frame (rootCopy er ec ba bb r)
      (fun v => (∃ i, er i = v) ∨ (∃ j, ec j = v) ∨ (∃ p, ba p = v) ∨
        (∃ q, bb q = v) ∨ (∃ t, r t = v)) := by
  intro g hg v hv
  rw [rootCopy_eq_map] at hg
  simp only [rootCopyTriples, rootCopyATriples, rootCopyBTriples, List.mem_map, List.mem_append,
    List.mem_flatMap, List.mem_finRange, true_and] at hg
  obtain ⟨_, ⟨i, -, k, rfl⟩ | ⟨j, -, l, rfl⟩, rfl⟩ := hg <;>
    simp only [Circ.tofOf, Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
  · rcases hv with rfl | rfl | rfl
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨(i, k), rfl⟩))
  · rcases hv with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(j, l), rfl⟩)))

lemma rootGridPrep_frame (er : Bits (Fin Lr) → ι) (ec : Bits (Fin Lc) → ι)
    (ba : Bits (Fin Lr) × Fin w → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (acc : ι) (r : Fin (w + w) → ι)
    (F : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    Circ.Frame (rootGridPrep er ec ba bb acc r F)
      (fun v => (∃ i, er i = v) ∨ (∃ j, ec j = v) ∨ (∃ p, ba p = v) ∨
        (∃ q, bb q = v) ∨ v = acc ∨ (∃ t, r t = v)) := by
  have hh : Circ.Frame (Circ.hReg r)
      (fun v => (∃ i, er i = v) ∨ (∃ j, ec j = v) ∨ (∃ p, ba p = v) ∨
        (∃ q, bb q = v) ∨ v = acc ∨ (∃ t, r t = v)) :=
    frame_mono (Parity.frame_hReg r) fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hc : Circ.Frame (rootCopy er ec ba bb r)
      (fun v => (∃ i, er i = v) ∨ (∃ j, ec j = v) ∨ (∃ p, ba p = v) ∨
        (∃ q, bb q = v) ∨ v = acc ∨ (∃ t, r t = v)) :=
    frame_mono (rootCopy_frame er ec ba bb r) fun _ h => by tauto
  have hp : Circ.Frame (dfsPhase (ba ∘ eOut Lr w) (bb ∘ eOut Lc w) acc (rootGridMat F))
      (fun v => (∃ i, er i = v) ∨ (∃ j, ec j = v) ∨ (∃ p, ba p = v) ∨
        (∃ q, bb q = v) ∨ v = acc ∨ (∃ t, r t = v)) :=
    frame_mono (dfsPhase_frame _ _ _ _) fun _ h => by
      rcases h with ⟨u, rfl⟩ | ⟨v, rfl⟩ | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  exact frame_append (frame_append (frame_append hh hc) hp) (frame_reverse hc)

private lemma listFn_rootCopy [Fintype ι] [DecidableEq ι]
    {er : Bits (Fin Lr) → ι} {ec : Bits (Fin Lc) → ι}
    {ba : Bits (Fin Lr) × Fin w → ι} {bb : Bits (Fin Lc) × Fin w → ι}
    {acc : ι} {r : Fin (w + w) → ι}
    (hw : RootGridWires er ec ba bb acc r) (z : Bits ι)
    (hba0 : ∀ p, z (ba p) = false) (hbb0 : ∀ q, z (bb q) = false) :
    (∀ i k, Circ.listFn (rootCopy er ec ba bb r) z (ba (i, k)) =
      (z (er i) && z (r (Fin.castAdd w k)))) ∧
    (∀ j l, Circ.listFn (rootCopy er ec ba bb r) z (bb (j, l)) =
      (z (ec j) && z (r (Fin.natAdd w l)))) ∧
    Circ.listFn (rootCopy er ec ba bb r) z acc = z acc := by
  have hctrl : ∀ t ∈ rootCopyTriples er ec ba bb r, ∀ t' ∈ rootCopyTriples er ec ba bb r,
      t.1 ≠ t'.2.2 ∧ t.2.1 ≠ t'.2.2 := by
    intro t ht t' ht'
    simp only [rootCopyTriples, rootCopyATriples, rootCopyBTriples, List.mem_append,
      List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ht ht'
    rcases ht with ⟨i, -, k, rfl⟩ | ⟨j, -, l, rfl⟩ <;>
      rcases ht' with ⟨i', -, k', rfl⟩ | ⟨j', -, l', rfl⟩
    · exact ⟨hw.her_ba i _, hw.hr_ba _ _⟩
    · exact ⟨hw.her_bb i _, hw.hr_bb _ _⟩
    · exact ⟨hw.hec_ba j _, hw.hr_ba _ _⟩
    · exact ⟨hw.hec_bb j _, hw.hr_bb _ _⟩
  rw [rootCopy_eq_map]
  refine ⟨fun i k => ?_, fun j l => ?_, ?_⟩
  · rw [Circ.listFn_xorLayer _ hctrl, hba0 (i, k), Bool.false_xor]
    apply bv_inj
    rw [bv_xorVal_prop, bv_and]
    simp only [rootCopyTriples, List.map_append, List.sum_append]
    have hB0 : ((rootCopyBTriples ec bb r).map fun g =>
        if g.2.2 = ba (i, k) then bv (z g.1) * bv (z g.2.1) else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      simp only [rootCopyBTriples, List.mem_map, List.mem_flatMap, List.mem_finRange,
        true_and] at hx
      obtain ⟨_, ⟨j', -, l', rfl⟩, rfl⟩ := hx
      simp [(hw.hba_bb (i, k) (j', l')).symm]
    rw [hB0, add_zero]
    simp only [rootCopyATriples, List.map_flatMap, List.map_map, Function.comp_def]
    rw [sum_flatMap_eq, sum_allBits_list]
    rw [Finset.sum_eq_single i]
    · rw [← Fin.sum_univ_def, Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        have : ba (i, k') ≠ ba (i, k) := fun h => hk' (congrArg Prod.snd (hw.hba h))
        simp [this]
      · simp
    · intro i' _ hi'
      rw [← Fin.sum_univ_def]
      apply Finset.sum_eq_zero
      intro k' _
      have : ba (i', k') ≠ ba (i, k) := fun h => hi' (congrArg Prod.fst (hw.hba h))
      simp [this]
    · simp
  · rw [Circ.listFn_xorLayer _ hctrl, hbb0 (j, l), Bool.false_xor]
    apply bv_inj
    rw [bv_xorVal_prop, bv_and]
    simp only [rootCopyTriples, List.map_append, List.sum_append]
    have hA0 : ((rootCopyATriples er ba r).map fun g =>
        if g.2.2 = bb (j, l) then bv (z g.1) * bv (z g.2.1) else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      simp only [rootCopyATriples, List.mem_map, List.mem_flatMap, List.mem_finRange,
        true_and] at hx
      obtain ⟨_, ⟨i', -, k', rfl⟩, rfl⟩ := hx
      simp [hw.hba_bb (i', k') (j, l)]
    rw [hA0, zero_add]
    simp only [rootCopyBTriples, List.map_flatMap, List.map_map, Function.comp_def]
    rw [sum_flatMap_eq, sum_allBits_list]
    rw [Finset.sum_eq_single j]
    · rw [← Fin.sum_univ_def, Finset.sum_eq_single l]
      · simp
      · intro l' _ hl'
        have : bb (j, l') ≠ bb (j, l) := fun h => hl' (congrArg Prod.snd (hw.hbb h))
        simp [this]
      · simp
    · intro j' _ hj'
      rw [← Fin.sum_univ_def]
      apply Finset.sum_eq_zero
      intro l' _
      have : bb (j', l') ≠ bb (j, l) := fun h => hj' (congrArg Prod.fst (hw.hbb h))
      simp [this]
    · simp
  · rw [Circ.listFn_xorLayer _ hctrl, xorVal_eq_false_of_ne]
    · simp
    · intro t ht h
      simp only [rootCopyTriples, rootCopyATriples, rootCopyBTriples, List.mem_append,
        List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ht
      rcases ht with ⟨i, -, k, rfl⟩ | ⟨j, -, l, rfl⟩
      · exact hw.hba_acc (i, k) h
      · exact hw.hbb_acc (j, l) h

/-- **Semantics of `rootGridPrep`:** on any input `E` supported on `GoodRootGrid`, `rootGridPrep`
prepares the selected phase state `selQ labRC r (blockQ (F (loB x) (hiB x))) * H_r * E`. -/
theorem listOp_rootGridPrep_mul [Fintype ι] [DecidableEq ι]
    {labRC : Fin (Lr + Lc) → ι} {er : Bits (Fin Lr) → ι} {ec : Bits (Fin Lc) → ι}
    {ba : Bits (Fin Lr) × Fin w → ι} {bb : Bits (Fin Lc) × Fin w → ι}
    {acc : ι} {r : Fin (w + w) → ι}
    (hw : RootGridWires er ec ba bb acc r) (hlab_r : ∀ i t, labRC i ≠ r t)
    (F : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2))
    {K : Type*} {E : Matrix (Bits ι) K ℂ}
    (hE : ∀ z k, E z k ≠ 0 → GoodRootGrid labRC er ec ba bb acc z) :
    Circ.listOp (rootGridPrep er ec ba bb acc r F) * E =
      selQ labRC r (fun x => Parity.blockQ (F (loB x) (hiB x))) *
        Circ.listOp (Circ.hReg r) * E := by
  set E1 := Circ.listOp (Circ.hReg r) * E with hE1
  -- `hReg r` preserves `GoodRootGrid`
  have hE1_good : ∀ z k, E1 z k ≠ 0 → GoodRootGrid labRC er ec ba bb acc z := by
    apply Parity.supp_listOp_mul (Parity.frame_hReg r) _ hE
    intro z z' hagree
    have hlab : z ∘ labRC = z' ∘ labRC := funext fun i =>
      hagree _ (by rintro ⟨t, ht⟩; exact hlab_r i t ht.symm)
    have her : ∀ i, z (er i) = z' (er i) := fun i =>
      hagree _ (by rintro ⟨t, ht⟩; exact hw.her_r i t ht.symm)
    have hec : ∀ j, z (ec j) = z' (ec j) := fun j =>
      hagree _ (by rintro ⟨t, ht⟩; exact hw.hec_r j t ht.symm)
    have hba : ∀ p, z (ba p) = z' (ba p) := fun p =>
      hagree _ (by rintro ⟨t, ht⟩; exact hw.hr_ba t p ht)
    have hbb : ∀ q, z (bb q) = z' (bb q) := fun q =>
      hagree _ (by rintro ⟨t, ht⟩; exact hw.hr_bb t q ht)
    have hacc : z acc = z' acc := hagree _ (by rintro ⟨t, ht⟩; exact hw.hr_acc t ht)
    simp only [GoodRootGrid, hlab, her, hec, hba, hbb, hacc]
  -- `rootCopy` preserves `z acc = false` (since `acc` is not a target of `rootCopy`)
  set E2 := Circ.listOp (rootCopy er ec ba bb r) * E1 with hE2
  have hE2_acc : ∀ z k, E2 z k ≠ 0 → z acc = false := by
    intro z k hzk
    rw [hE2, Circ.listOp_classical _ (rootCopy_classical er ec ba bb r), mono_mul_apply] at hzk
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzk
    split_ifs at hy with hzy
    · have hy1 : E1 y k ≠ 0 := right_ne_zero_of_mul hy
      have hygood := hE1_good y k hy1
      have hcopy := listFn_rootCopy hw y hygood.2.2.1 hygood.2.2.2.1
      rw [hzy, hcopy.2.2, hygood.2.2.2.2]
    · exact absurd rfl hy
  -- Expand `listOp (rootGridPrep ...)` and apply `listOp_dfsPhase_mul` + `listOp_conj_mono_id`
  have hprep_eq :
      Circ.listOp (rootGridPrep er ec ba bb acc r F) * E =
        Circ.listOp (rootCopy er ec ba bb r).reverse *
          (Circ.listOp (dfsPhase (ba ∘ eOut Lr w) (bb ∘ eOut Lc w) acc (rootGridMat F)) * E2) := by
    simp only [rootGridPrep, Circ.listOp_append, hE2, hE1, Matrix.mul_assoc]
  rw [hprep_eq]
  have hphase := listOp_dfsPhase_mul (u := ba ∘ eOut Lr w) (rootGridMat F)
    (hw.hbb.comp (eOut Lc w).injective)
    (fun i j => hw.hba_bb _ _)
    (fun i => hw.hba_acc _)
    (fun j => hw.hbb_acc _)
    hE2_acc
  rw [hphase, hE2, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Parity.listOp_conj_mono_id (rootCopy_classical er ec ba bb r)]
  rw [Matrix.mul_assoc, ← hE1]
  unfold selQ
  apply Circ.mono_id_mul_congr E1
  intro z k hzk
  obtain ⟨her, hec, hba0, hbb0, -⟩ := hE1_good z k hzk
  obtain ⟨hca, hcb, -⟩ := listFn_rootCopy hw z hba0 hbb0
  congr 1
  rw [Parity.zquad_blockQ]
  unfold Circ.zbil
  -- Expand the double sum over `eOut Lr w` and `eOut Lc w`
  have hreidx :
      (∑ uIdx : Fin (2 ^ Lr * w), ∑ vIdx : Fin (2 ^ Lc * w),
        rootGridMat F uIdx vIdx *
          bv (Circ.listFn (rootCopy er ec ba bb r) z (ba (eOut Lr w uIdx))) *
          bv (Circ.listFn (rootCopy er ec ba bb r) z (bb (eOut Lc w vIdx)))) =
      ∑ p : Bits (Fin Lr) × Fin w, ∑ q : Bits (Fin Lc) × Fin w,
        F p.1 q.1 p.2 q.2 *
          bv (Circ.listFn (rootCopy er ec ba bb r) z (ba p)) *
          bv (Circ.listFn (rootCopy er ec ba bb r) z (bb q)) := by
    have hinner : ∀ uIdx : Fin (2 ^ Lr * w),
        (∑ vIdx : Fin (2 ^ Lc * w),
          rootGridMat F uIdx vIdx *
            bv (Circ.listFn (rootCopy er ec ba bb r) z (ba (eOut Lr w uIdx))) *
            bv (Circ.listFn (rootCopy er ec ba bb r) z (bb (eOut Lc w vIdx)))) =
        ∑ q : Bits (Fin Lc) × Fin w,
          F (eOut Lr w uIdx).1 q.1 (eOut Lr w uIdx).2 q.2 *
            bv (Circ.listFn (rootCopy er ec ba bb r) z (ba (eOut Lr w uIdx))) *
            bv (Circ.listFn (rootCopy er ec ba bb r) z (bb q)) := by
      intro uIdx
      exact (eOut Lc w).sum_comp (fun q : Bits (Fin Lc) × Fin w =>
        F (eOut Lr w uIdx).1 q.1 (eOut Lr w uIdx).2 q.2 *
          bv (Circ.listFn (rootCopy er ec ba bb r) z (ba (eOut Lr w uIdx))) *
          bv (Circ.listFn (rootCopy er ec ba bb r) z (bb q)))
    simp_rw [hinner]
    exact (eOut Lr w).sum_comp (fun p : Bits (Fin Lr) × Fin w =>
      ∑ q : Bits (Fin Lc) × Fin w,
        F p.1 q.1 p.2 q.2 *
          bv (Circ.listFn (rootCopy er ec ba bb r) z (ba p)) *
          bv (Circ.listFn (rootCopy er ec ba bb r) z (bb q)))
  simp only [Function.comp_apply]
  rw [hreidx, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (loB (z ∘ labRC))]
  · apply Finset.sum_congr rfl
    intro k' _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (hiB (z ∘ labRC))]
    · apply Finset.sum_congr rfl
      intro l' _
      rw [hca, hcb, her, hec]
      simp
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro l' _
      rw [hcb, hec, decide_eq_false (Ne.symm hj)]
      simp
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro k' _
    apply Finset.sum_eq_zero
    intro q _
    rw [hca, her, decide_eq_false (Ne.symm hi)]
    simp
  · simp

lemma length_rootCopy (er : Bits (Fin Lr) → ι) (ec : Bits (Fin Lc) → ι)
    (ba : Bits (Fin Lr) × Fin w → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (r : Fin (w + w) → ι) :
    (rootCopy er ec ba bb r).length = (2 ^ Lr + 2 ^ Lc) * w := by
  simp only [rootCopy, rootCopyA, rootCopyB, rootCopyATriples, rootCopyBTriples,
    List.length_append, List.length_map, List.length_flatMap, List.length_finRange,
    List.map_const', List.sum_replicate, length_allBits, smul_eq_mul]
  ring

lemma tof_rootCopy (er : Bits (Fin Lr) → ι) (ec : Bits (Fin Lc) → ι)
    (ba : Bits (Fin Lr) × Fin w → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (r : Fin (w + w) → ι) :
    ((rootCopy er ec ba bb r).map Gate.tof).sum = (2 ^ Lr + 2 ^ Lc) * w := by
  have hmap : (rootCopy er ec ba bb r).map Gate.tof = (rootCopy er ec ba bb r).map fun _ => 1 := by
    apply List.map_congr_left
    intro g hg
    rw [rootCopy_eq_map] at hg
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hg
    rfl
  rw [hmap, List.map_const', List.sum_replicate, length_rootCopy, smul_eq_mul, mul_one]

/-- **Toffoli count bound for `rootGridPrep`.** -/
theorem tof_rootGridPrep_le (er : Bits (Fin Lr) → ι) (ec : Bits (Fin Lc) → ι)
    (ba : Bits (Fin Lr) × Fin w → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (acc : ι) (r : Fin (w + w) → ι)
    (F : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    ((rootGridPrep er ec ba bb acc r F).map Gate.tof).sum ≤ 2 * (2 ^ Lr + 2 ^ Lc) * w := by
  have hh : ((Circ.hReg r).map Gate.tof).sum = 0 := by
    apply tof_sum_eq_zero
    intro g hg
    simp only [Circ.hReg, Circ.hLayer, List.mem_map] at hg
    obtain ⟨_, _, rfl⟩ := hg
    rfl
  simp only [rootGridPrep, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    hh, tof_rootCopy, tof_dfsPhase, zero_add, add_zero]
  exact le_of_eq (by ring)

/-- **Total gate count bound for `rootGridPrep`.** -/
theorem length_rootGridPrep_le (er : Bits (Fin Lr) → ι) (ec : Bits (Fin Lc) → ι)
    (ba : Bits (Fin Lr) × Fin w → ι) (bb : Bits (Fin Lc) × Fin w → ι)
    (acc : ι) (r : Fin (w + w) → ι)
    (F : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    ((rootGridPrep er ec ba bb acc r F).length : ℝ) ≤
      2 * ((w + w : ℕ) : ℝ) +
      2 * ((2 : ℝ) ^ Lr + (2 : ℝ) ^ Lc) * (w : ℝ) +
      2 * (2 : ℝ) ^ Lc * (w : ℝ) +
      24 * ((((2 : ℝ) ^ Lr * (w : ℝ)) * ((2 : ℝ) ^ Lc * (w : ℝ))) /
        Real.logb 2 (2 + (2 : ℝ) ^ Lc * (w : ℝ)) + (2 : ℝ) ^ Lc * (w : ℝ)) := by
  have hh : (Circ.hReg r).length = w + w := by
    simp [Circ.hReg, Circ.hLayer]
  have hexact : (rootGridPrep er ec ba bb acc r F).length =
      (w + w) + 2 * (2 ^ Lr + 2 ^ Lc) * w +
        (dfsPhase (ba ∘ eOut Lr w) (bb ∘ eOut Lc w) acc (rootGridMat F)).length := by
    simp only [rootGridPrep, List.length_append, List.length_reverse, hh, length_rootCopy]
    ring
  have hphase := length_dfsPhase_real_le (ba ∘ eOut Lr w) (bb ∘ eOut Lc w) acc (rootGridMat F)
  have hexactR : ((rootGridPrep er ec ba bb acc r F).length : ℝ) =
      ((w + w : ℕ) : ℝ) + 2 * ((2 : ℝ) ^ Lr + (2 : ℝ) ^ Lc) * (w : ℝ) +
        ((dfsPhase (ba ∘ eOut Lr w) (bb ∘ eOut Lc w) acc (rootGridMat F)).length : ℝ) := by
    exact_mod_cast hexact
  have hcastA : ((2 ^ Lr * w : ℕ) : ℝ) = (2 : ℝ) ^ Lr * (w : ℝ) := by push_cast; rfl
  have hcastB : ((2 ^ Lc * w : ℕ) : ℝ) = (2 : ℝ) ^ Lc * (w : ℝ) := by push_cast; rfl
  rw [hcastA, hcastB] at hphase
  have hw0 : (0 : ℝ) ≤ ((w + w : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

end RootGrid

end Graded.Prop21

