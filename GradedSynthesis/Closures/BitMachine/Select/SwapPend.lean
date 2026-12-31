import GradedSynthesis.GNode.Route
import GradedSynthesis.Semantics.PhaseFeed
import GradedSynthesis.Parity.Frame
import GradedSynthesis.Supply.Slots

/-!
# Coherent adjoint reversal of equal-width pending phase states

Implements Section 7.2's label-controlled reversal `revSwapPend` of an array of `S × K` pending
phase states of common width `w + w`, reusing `Node.cswap` and `Node.cswapL` from
`GradedSynthesis.GNode.Route`.

* `pendOne`, `pendAll`: pending phase states `selQ lab r Q * Circ.listOp (Circ.hReg r)` matching
  `Semantics/PhaseFeed.lean` and `Supply/SlotsAll.lean`.
* `revSwapPairs`, `revSwapPend`: controlled swaps exchanging `(res i k β, res i.rev k β)` for
  `2 * i.val + 1 < S`, directly `Gate.Elem`, with `tof ≤ S * K * (w + w)` and
  `length ≤ 3 * S * K * (w + w)`.
* `listOp_revSwapPend_pendAll`: exact action on `pendAll lab res Q * E` for **arbitrary** input
  matrix `E` supported on clean resource wires (`∀ i k β, z (res i k β) = false`).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Prop21

open Parity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Pending phase states -/

/-- A single pending phase state on resource register `r`, matching `Semantics/PhaseFeed.lean` and
`Supply/SlotsAll.lean`. -/
noncomputable def pendOne {L w : ℕ} (lab : Fin L → ι) (r : Fin (w + w) → ι)
    (Q : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) : Op ι :=
  selQ lab r Q * Circ.listOp (Circ.hReg r)

/-- All `S * K` pending phase states on a resource array `res : Fin S → Fin K → Fin (w + w) → ι`. -/
noncomputable def pendAll {L S K w : ℕ} (lab : Fin L → ι)
    (res : Fin S → Fin K → Fin (w + w) → ι)
    (Q : Bits (Fin L) → Fin S → Fin K → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) : Op ι :=
  ((List.finRange S ×ˢ List.finRange K).map fun p =>
    pendOne lab (res p.1 p.2) (fun x => Q x p.1 p.2)).prod

/-- The selected diagonal phase of all `S * K` slots combined. -/
noncomputable def selAll {L S K w : ℕ} (lab : Fin L → ι)
    (res : Fin S → Fin K → Fin (w + w) → ι)
    (Q : Bits (Fin L) → Fin S → Fin K → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) : Op ι :=
  mono id fun z => sgn (∑ i : Fin S, ∑ k : Fin K, zquad (Q (z ∘ lab) i k) (z ∘ res i k))

/-- All resource wires listed in canonical product order. -/
def allResList {S K w : ℕ} (res : Fin S → Fin K → Fin (w + w) → ι) : List ι :=
  (List.finRange S ×ˢ List.finRange K).flatMap fun p => List.ofFn (res p.1 p.2)

/-- The Hadamard layer across all `S * K` resource registers. -/
noncomputable def hAll {S K w : ℕ} (res : Fin S → Fin K → Fin (w + w) → ι) : Op ι :=
  ((List.finRange S ×ˢ List.finRange K).map fun p => Circ.listOp (Circ.hReg (res p.1 p.2))).prod

lemma comm_hReg_selQ {L w : ℕ} {lab : Fin L → ι} {r₁ r₂ : Fin (w + w) → ι}
    (h12 : ∀ β₁ β₂, r₁ β₁ ≠ r₂ β₂) (hl : ∀ a β, lab a ≠ r₁ β)
    (Q : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) :
    Commute (Circ.listOp (Circ.hReg r₁)) (selQ lab r₂ Q) := by
  unfold selQ
  refine (mono_id_comm_listOp (frame_hReg r₁) ?_).symm
  intro z z' hzz
  have hlab : z ∘ lab = z' ∘ lab :=
    funext fun a => hzz _ fun ⟨β, hβ⟩ => hl a β hβ.symm
  have hr2 : z ∘ r₂ = z' ∘ r₂ :=
    funext fun β₂ => hzz _ fun ⟨β₁, hβ₁⟩ => h12 β₁ β₂ hβ₁
  simp only [hlab, hr2]

lemma pendOne_comm {L w : ℕ} {lab : Fin L → ι} {r₁ r₂ : Fin (w + w) → ι}
    (h12 : ∀ β₁ β₂, r₁ β₁ ≠ r₂ β₂) (hl₁ : ∀ a β, lab a ≠ r₁ β) (hl₂ : ∀ a β, lab a ≠ r₂ β)
    (Q₁ Q₂ : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) :
    Commute (pendOne lab r₁ Q₁) (pendOne lab r₂ Q₂) := by
  unfold pendOne
  have hSS : Commute (selQ lab r₁ Q₁) (selQ lab r₂ Q₂) := mono_id_mul_comm _ _
  have hHH : Commute (Circ.listOp (Circ.hReg r₁)) (Circ.listOp (Circ.hReg r₂)) :=
    listOp_comm_of_disjoint (frame_hReg r₁) (frame_hReg r₂)
      fun _ ⟨β₁, h₁⟩ ⟨β₂, h₂⟩ => h12 β₁ β₂ (h₁.trans h₂.symm)
  have hHS : Commute (Circ.listOp (Circ.hReg r₁)) (selQ lab r₂ Q₂) :=
    comm_hReg_selQ h12 hl₁ Q₂
  have hSH : Commute (selQ lab r₁ Q₁) (Circ.listOp (Circ.hReg r₂)) :=
    (comm_hReg_selQ (fun β₂ β₁ => (h12 β₁ β₂).symm) hl₂ Q₁).symm
  exact (hSS.mul_right hSH).mul_left (hHS.mul_right hHH)

lemma pendAll_eq_perm {L S K w : ℕ} {lab : Fin L → ι}
    {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (hlab : ∀ a i k β, lab a ≠ res i k β)
    (Q : Bits (Fin L) → Fin S → Fin K → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2))
    {l : List (Fin S × Fin K)} (hl : l.Perm (List.finRange S ×ˢ List.finRange K)) :
    (l.map fun p => pendOne lab (res p.1 p.2) (fun x => Q x p.1 p.2)).prod =
      pendAll lab res Q := by
  unfold pendAll
  refine (hl.map _).prod_eq' ?_
  have hnd : l.Nodup := hl.nodup_iff.2 ((List.nodup_finRange S).product (List.nodup_finRange K))
  refine List.Pairwise.map _ (fun p q hpq => ?_) (hnd.imp Ne.symm)
  refine pendOne_comm (fun β₁ β₂ heq => ?_) (fun a β => hlab a p.1 p.2 β)
    (fun a β => hlab a q.1 q.2 β) _ _
  have h := hres p.1 p.2 β₁ q.1 q.2 β₂ heq
  exact hpq (Prod.ext h.1 h.2.1).symm

lemma prod_map_mono_id {α : Type*} (l : List α) (θ : α → Bits ι → ZMod 2) :
    (l.map fun a => (mono id (fun z => sgn (θ a z)) : Op ι)).prod =
      mono id fun z => sgn (l.map fun a => θ a z).sum := by
  induction l with
  | nil => simp [mono_id_one]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, mono_mul_mono]
    congr 1
    funext z
    simp [sgn_add]

lemma pendAll_eq_selAll_mul_hAll {L S K w : ℕ} {lab : Fin L → ι}
    {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (hlab : ∀ a i k β, lab a ≠ res i k β)
    (Q : Bits (Fin L) → Fin S → Fin K → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) :
    pendAll lab res Q = selAll lab res Q * hAll res := by
  have hnd : (List.finRange S ×ˢ List.finRange K).Nodup :=
    (List.nodup_finRange S).product (List.nodup_finRange K)
  have hinter := Supply.prod_interleave
    (fun p : Fin S × Fin K => selQ lab (res p.1 p.2) (fun x => Q x p.1 p.2))
    (fun p : Fin S × Fin K => Circ.listOp (Circ.hReg (res p.1 p.2)))
    (List.finRange S ×ˢ List.finRange K) hnd
    (fun p _ q _ hpq => comm_hReg_selQ
      (fun β₁ β₂ heq => by
        have h := hres p.1 p.2 β₁ q.1 q.2 β₂ heq
        exact hpq (Prod.ext h.1 h.2.1))
      (fun a β => hlab a p.1 p.2 β) _)
    (1 : Op ι)
  simp only [Matrix.mul_one] at hinter
  rw [pendAll, show (fun p : Fin S × Fin K => pendOne lab (res p.1 p.2) (fun x => Q x p.1 p.2)) =
    fun p => selQ lab (res p.1 p.2) (fun x => Q x p.1 p.2) *
      Circ.listOp (Circ.hReg (res p.1 p.2)) from rfl, ← hinter, hAll]
  congr 1
  unfold selQ selAll
  rw [prod_map_mono_id]
  congr 1
  funext z
  congr 1
  rw [← List.sum_toFinset _ hnd]
  have hu : (List.finRange S ×ˢ List.finRange K).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun p =>
      List.mem_toFinset.2 (List.mem_product.2 ⟨List.mem_finRange p.1, List.mem_finRange p.2⟩)
  rw [hu, ← Finset.univ_product_univ, Finset.sum_product]

lemma hAll_eq_listOp_hLayer {S K w : ℕ} {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂) :
    hAll res = Circ.listOp (Circ.hLayer (allResList res)) := by
  have haux : ∀ l : List (Fin S × Fin K), l.Nodup →
      (l.map fun p => Circ.listOp (Circ.hReg (res p.1 p.2))).prod =
        Circ.listOp (Circ.hLayer (l.flatMap fun p => List.ofFn (res p.1 p.2))) := by
    intro l hnd
    induction l with
    | nil => simp [Circ.hLayer, Circ.listOp]
    | cons p l ih =>
      have hnd' := List.nodup_cons.1 hnd
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, ih hnd'.2]
      rw [show Circ.hLayer (List.ofFn (res p.1 p.2) ++ l.flatMap fun q => List.ofFn (res q.1 q.2)) =
        Circ.hReg (res p.1 p.2) ++ Circ.hLayer (l.flatMap fun q => List.ofFn (res q.1 q.2)) by
        simp [Circ.hReg, Circ.hLayer]]
      rw [Circ.listOp_append]
      have hfr1 : Circ.Frame (Circ.hReg (res p.1 p.2)) (fun v => ∃ β, res p.1 p.2 β = v) :=
        frame_hReg (res p.1 p.2)
      have hfr2 : Circ.Frame (Circ.hLayer (l.flatMap fun q => List.ofFn (res q.1 q.2)))
          (fun v => ∃ q ∈ l, ∃ β, res q.1 q.2 β = v) := by
        intro g hg v hv
        simp only [Circ.hLayer, List.mem_map, List.mem_flatMap, List.mem_ofFn] at hg
        obtain ⟨u, ⟨q, hq, β, rfl⟩, rfl⟩ := hg
        simp only [Gate.wires, List.mem_singleton] at hv
        exact ⟨q, hq, β, hv.symm⟩
      exact listOp_comm_of_disjoint hfr1 hfr2 fun v ⟨β₁, h₁⟩ ⟨q, hq, β₂, h₂⟩ => by
        have he := hres p.1 p.2 β₁ q.1 q.2 β₂ (h₁.trans h₂.symm)
        have : p = q := Prod.ext he.1 he.2.1
        exact hnd'.1 (this ▸ hq)
  exact haux (List.finRange S ×ˢ List.finRange K)
    ((List.nodup_finRange S).product (List.nodup_finRange K))

lemma allResList_nodup {S K w : ℕ} {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂) :
    (allResList res).Nodup := by
  unfold allResList
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => List.nodup_ofFn.2 fun β₁ β₂ h => (hres p.1 p.2 β₁ p.1 p.2 β₂ h).2.2, ?_⟩
  have hnd := (List.nodup_finRange S).product (List.nodup_finRange K)
  refine hnd.pairwise_of_forall_ne fun p _ q _ hpq => ?_
  rw [Function.onFun, List.disjoint_left]
  intro v hvp hvq
  rw [List.mem_ofFn] at hvp hvq
  obtain ⟨β₁, rfl⟩ := hvp
  obtain ⟨β₂, h2⟩ := hvq
  have h := hres q.1 q.2 β₂ p.1 p.2 β₁ h2
  exact hpq (Prod.ext h.1.symm h.2.1.symm)

lemma mem_allResList_iff {S K w : ℕ} (res : Fin S → Fin K → Fin (w + w) → ι) (v : ι) :
    v ∈ allResList res ↔ ∃ i k β, res i k β = v := by
  unfold allResList
  have hp : ∀ p : Fin S × Fin K, p ∈ List.finRange S ×ˢ List.finRange K := fun p =>
    List.mem_product.2 ⟨List.mem_finRange p.1, List.mem_finRange p.2⟩
  simp only [List.mem_flatMap, hp, true_and, List.mem_ofFn, Prod.exists]

lemma hAll_apply {S K w : ℕ} {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (z z' : Bits ι) :
    hAll res z z' =
      if (∀ v, (¬∃ i k β, res i k β = v) → z v = z' v) then
        ((List.finRange S ×ˢ List.finRange K).map fun p =>
          ((List.ofFn (res p.1 p.2)).map fun v => hadamardMat (z v) (z' v)).prod).prod
      else 0 := by
  rw [hAll_eq_listOp_hLayer hres, Circ.listOp_hLayer _ (allResList_nodup hres)]
  simp only [mem_allResList_iff]
  split_ifs with h
  · unfold allResList
    rw [List.map_flatMap, Circ.prod_flatMap']
  · rfl

/-! ### Reversal pairs and controlled swap circuit -/

/-- The index triples `(i, k, β)` in the lower half `2 * i.val + 1 < S`. -/
def lowSwapIdx (S K w : ℕ) : List (Fin S × Fin K × Fin (w + w)) :=
  List.product ((List.finRange S).filter fun i => decide (2 * i.val + 1 < S))
    (List.product (List.finRange K) (List.finRange (w + w)))

lemma mem_lowSwapIdx_iff {S K w : ℕ} (p : Fin S × Fin K × Fin (w + w)) :
    p ∈ lowSwapIdx S K w ↔ 2 * p.1.val + 1 < S := by
  rcases p with ⟨i, k, β⟩
  simp [lowSwapIdx]

/-- Swap pairs `(res i k β, res i.rev k β)` for all `i : Fin S` with `2 * i.val + 1 < S`,
`k : Fin K`, `β : Fin (w + w)`. -/
def revSwapPairs {S K w : ℕ} (res : Fin S → Fin K → Fin (w + w) → ι) : List (ι × ι) :=
  (lowSwapIdx S K w).map fun p => (res p.1 p.2.1 p.2.2, res p.1.rev p.2.1 p.2.2)

/-- Coherent adjoint reversal of the pending phase state array via `Node.cswapL`. -/
def revSwapPend {S K w : ℕ} (adj : ι) (res : Fin S → Fin K → Fin (w + w) → ι) : List (Gate ι) :=
  Node.cswapL adj (revSwapPairs res)

lemma revSwapPend_classical {S K w : ℕ} (adj : ι) (res : Fin S → Fin K → Fin (w + w) → ι) :
    ∀ g ∈ revSwapPend adj res, Circ.Classical g :=
  Node.classical_cswapL adj (revSwapPairs res)

lemma revSwapPairs_distinct {S K w : ℕ} {adj : ι} {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (hadj : ∀ i k β, adj ≠ res i k β) :
    ∀ p ∈ revSwapPairs res, p.1 ≠ p.2 ∧ adj ≠ p.1 ∧ adj ≠ p.2 := by
  intro p hp
  simp only [revSwapPairs, List.mem_map] at hp
  obtain ⟨⟨i, k, β⟩, hmem, rfl⟩ := hp
  have hi : 2 * i.val + 1 < S := (mem_lowSwapIdx_iff (i, k, β)).1 hmem
  refine ⟨?_, hadj i k β, hadj i.rev k β⟩
  intro heq
  have h1 := (hres i k β i.rev k β heq).1
  have hval := congrArg Fin.val h1
  simp only [Fin.val_rev] at hval
  omega

/-- Every gate in `revSwapPend` is directly `Gate.Elem` (no `Gate.legal` needed). -/
lemma revSwapPend_elem {S K w : ℕ} {adj : ι} {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (hadj : ∀ i k β, adj ≠ res i k β) :
    ∀ g ∈ revSwapPend adj res, g.Elem := by
  intro g hg
  simp only [revSwapPend, Node.cswapL, Node.cswap, List.mem_flatMap, List.mem_cons,
    List.mem_nil_iff, or_false] at hg
  obtain ⟨p, hp, hg⟩ := hg
  obtain ⟨h12, ha1, ha2⟩ := revSwapPairs_distinct hres hadj p hp
  rcases hg with rfl | rfl | rfl
  · exact Ne.symm h12
  · exact ⟨ha1, ha2, h12⟩
  · exact Ne.symm h12

lemma revSwapPend_frame {S K w : ℕ} (adj : ι) (res : Fin S → Fin K → Fin (w + w) → ι) :
    Circ.Frame (revSwapPend adj res) (fun v => v = adj ∨ ∃ i k β, res i k β = v) := by
  intro g hg v hv
  simp only [revSwapPend, Node.cswapL, Node.cswap, revSwapPairs, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.mem_nil_iff, or_false] at hg
  obtain ⟨_, ⟨⟨i, k, β⟩, -, rfl⟩, hg⟩ := hg
  rcases hg with rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.mem_nil_iff, or_false] at hv
  · rcases hv with rfl | rfl
    · exact Or.inr ⟨i.rev, k, β, rfl⟩
    · exact Or.inr ⟨i, k, β, rfl⟩
  · rcases hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨i, k, β, rfl⟩
    · exact Or.inr ⟨i.rev, k, β, rfl⟩
  · rcases hv with rfl | rfl
    · exact Or.inr ⟨i.rev, k, β, rfl⟩
    · exact Or.inr ⟨i, k, β, rfl⟩

private lemma length_list_product {α β : Type*} (l₁ : List α) (l₂ : List β) :
    (List.product l₁ l₂).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [List.product]
  | cons a l ih =>
    change (l₂.map (Prod.mk a) ++ List.product l l₂).length = (l.length + 1) * l₂.length
    rw [List.length_append, List.length_map, ih, Nat.add_one_mul, Nat.add_comm]

lemma length_revSwapPairs_le {S K w : ℕ} (res : Fin S → Fin K → Fin (w + w) → ι) :
    (revSwapPairs res).length ≤ S * K * (w + w) := by
  have hl : (revSwapPairs res).length =
      ((List.finRange S).filter fun i => decide (2 * i.val + 1 < S)).length * (K * (w + w)) := by
    simp only [revSwapPairs, lowSwapIdx, List.length_map, length_list_product, List.length_finRange]
  rw [hl]
  have hf := List.length_filter_le (fun i : Fin S => decide (2 * i.val + 1 < S)) (List.finRange S)
  rw [List.length_finRange] at hf
  calc ((List.finRange S).filter fun i => decide (2 * i.val + 1 < S)).length * (K * (w + w))
      ≤ S * (K * (w + w)) := Nat.mul_le_mul_right _ hf
    _ = S * K * (w + w) := by ring

lemma tof_revSwapPend_le {S K w : ℕ} (adj : ι) (res : Fin S → Fin K → Fin (w + w) → ι) :
    ((revSwapPend adj res).map Gate.tof).sum ≤ S * K * (w + w) := by
  have htof : ((revSwapPend adj res).map Gate.tof).sum = (revSwapPairs res).length := by
    have hcost := Node.cost_cswapL adj (revSwapPairs res)
    rw [← hcost]
    congr 1
    exact List.map_congr_left fun g hg => (Gate.cost_eq_tof (revSwapPend_classical adj res g hg).noT).symm
  rw [htof]
  exact length_revSwapPairs_le res

lemma length_revSwapPend_le {S K w : ℕ} (adj : ι) (res : Fin S → Fin K → Fin (w + w) → ι) :
    (revSwapPend adj res).length ≤ 3 * S * K * (w + w) := by
  rw [revSwapPend, Node.length_cswapL]
  have h := length_revSwapPairs_le res
  calc 3 * (revSwapPairs res).length ≤ 3 * (S * K * (w + w)) := Nat.mul_le_mul_left 3 h
    _ = 3 * S * K * (w + w) := by ring

/-! ### Induced permutation and exact action on `pendAll` -/

/-- Wire involution swapping `res i k β ↔ res i.rev k β` and fixing all other wires. -/
noncomputable def τRes {S K w : ℕ} (res : Fin S → Fin K → Fin (w + w) → ι) (v : ι) : ι :=
  if h : ∃ p : Fin S × Fin K × Fin (w + w), res p.1 p.2.1 p.2.2 = v then
    res (Classical.choose h).1.rev (Classical.choose h).2.1 (Classical.choose h).2.2
  else v

lemma τRes_res {S K w : ℕ} {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (i : Fin S) (k : Fin K) (β : Fin (w + w)) :
    τRes res (res i k β) = res i.rev k β := by
  have hex : ∃ p : Fin S × Fin K × Fin (w + w), res p.1 p.2.1 p.2.2 = res i k β :=
    ⟨(i, k, β), rfl⟩
  unfold τRes
  rw [dif_pos hex]
  have hsp := hres _ _ _ _ _ _ (Classical.choose_spec hex)
  rw [hsp.1, hsp.2.1, hsp.2.2]

lemma τRes_of_not {S K w : ℕ} (res : Fin S → Fin K → Fin (w + w) → ι) (v : ι)
    (hv : ¬∃ i k β, res i k β = v) :
    τRes res v = v := by
  unfold τRes
  rw [dif_neg]
  rintro ⟨⟨i, k, β⟩, hp⟩
  exact hv ⟨i, k, β, hp⟩

lemma τRes_invol {S K w : ℕ} {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (v : ι) : τRes res (τRes res v) = v := by
  by_cases hv : ∃ i k β, res i k β = v
  · obtain ⟨i, k, β, rfl⟩ := hv
    rw [τRes_res hres, τRes_res hres, Fin.rev_rev]
  · rw [τRes_of_not res v hv, τRes_of_not res v hv]

/-- The basis-state map of `revSwapPend adj res`. -/
noncomputable def σPend {S K w : ℕ} (adj : ι) (res : Fin S → Fin K → Fin (w + w) → ι)
    (z : Bits ι) : Bits ι :=
  if z adj then z ∘ τRes res else z

lemma σPend_invol {S K w : ℕ} {adj : ι} {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (hadj : ∀ i k β, adj ≠ res i k β) (z : Bits ι) :
    σPend adj res (σPend adj res z) = z := by
  have ha : τRes res adj = adj :=
    τRes_of_not res adj fun ⟨i, k, β, h⟩ => hadj i k β h.symm
  unfold σPend
  by_cases hz : z adj
  · rw [if_pos hz, if_pos (by simp [ha, hz])]
    funext v
    simp [τRes_invol hres]
  · rw [if_neg hz, if_neg hz]

lemma listFn_swap_revSwapPairs {S K w : ℕ} {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (z : Bits ι) :
    Circ.listFn (Node.swapL (revSwapPairs res)) z = z ∘ τRes res := by
  let L := lowSwapIdx S K w
  have hnd : L.Nodup :=
    ((List.nodup_finRange S).filter _).product
      ((List.nodup_finRange K).product (List.nodup_finRange (w + w)))
  have hr : Function.Injective (fun p : Fin S × Fin K × Fin (w + w) => res p.1 p.2.1 p.2.2) := by
    intro p q h
    have he := hres _ _ _ _ _ _ h
    exact Prod.ext he.1 (Prod.ext he.2.1 he.2.2)
  have hc : Function.Injective (fun p : Fin S × Fin K × Fin (w + w) => res p.1.rev p.2.1 p.2.2) := by
    intro p q h
    have he := hres _ _ _ _ _ _ h
    exact Prod.ext (Fin.rev_injective he.1) (Prod.ext he.2.1 he.2.2)
  have hLmem : ∀ p ∈ L, 2 * p.1.val + 1 < S := fun p hp => (mem_lowSwapIdx_iff p).1 hp
  -- Restrict to the subtype `LowP` where `2 * p.1.val + 1 < S` so `r` and `c` are globally disjoint.
  let LowP := {p : Fin S × Fin K × Fin (w + w) // 2 * p.1.val + 1 < S}
  let Lsub : List LowP := L.pmap (fun p hp => ⟨p, hp⟩) hLmem
  have hmap : revSwapPairs res =
      Lsub.map (fun p : LowP => (res p.1.1 p.1.2.1 p.1.2.2, res p.1.1.rev p.1.2.1 p.1.2.2)) := by
    simp [revSwapPairs, Lsub, L, List.map_pmap]
  have hsub_nd : Lsub.Nodup := hnd.pmap (fun _ _ _ _ h => congrArg Subtype.val h)
  have hr' : Function.Injective (fun p : LowP => res p.1.1 p.1.2.1 p.1.2.2) :=
    fun a b h => Subtype.ext (hr h)
  have hc' : Function.Injective (fun p : LowP => res p.1.1.rev p.1.2.1 p.1.2.2) :=
    fun a b h => Subtype.ext (hc h)
  have hrc' : ∀ a b : LowP, res a.1.1 a.1.2.1 a.1.2.2 ≠ res b.1.1.rev b.1.2.1 b.1.2.2 := by
    intro a b h
    have h1 := (hres _ _ _ _ _ _ h).1
    have hval := congrArg Fin.val h1
    simp only [Fin.val_rev] at hval
    have ha := a.2
    have hb := b.2
    omega
  rw [hmap]
  obtain ⟨h1, h2, h3⟩ := Node.listFn_swapL hr' hc' hrc' Lsub hsub_nd z
  funext v
  simp only [Function.comp_apply]
  by_cases hv : ∃ i k β, res i k β = v
  · obtain ⟨i, k, β, rfl⟩ := hv
    rw [τRes_res hres]
    by_cases hlt : 2 * i.val + 1 < S
    · have hmem : (⟨(i, k, β), hlt⟩ : LowP) ∈ Lsub := by
        rw [List.mem_pmap]
        exact ⟨(i, k, β), (mem_lowSwapIdx_iff (i, k, β)).2 hlt, rfl⟩
      exact h1 ⟨(i, k, β), hlt⟩ hmem
    · by_cases heq : 2 * i.val + 1 = S
      · have hrev : i.rev = i := by ext; simp only [Fin.val_rev]; omega
        rw [hrev]
        apply h3
        intro p _
        constructor
        · intro he
          have hv1 := congrArg Fin.val (hres _ _ _ _ _ _ he).1
          have hp := p.2
          omega
        · intro he
          have hv1 := congrArg Fin.val (hres _ _ _ _ _ _ he).1
          simp only [Fin.val_rev] at hv1
          have hp := p.2
          omega
      · have hrev_lt : 2 * i.rev.val + 1 < S := by
          simp only [Fin.val_rev]
          have hi := i.isLt
          omega
        have hmem : (⟨(i.rev, k, β), hrev_lt⟩ : LowP) ∈ Lsub := by
          rw [List.mem_pmap]
          exact ⟨(i.rev, k, β), (mem_lowSwapIdx_iff (i.rev, k, β)).2 hrev_lt, rfl⟩
        have hh := h2 ⟨(i.rev, k, β), hrev_lt⟩ hmem
        simpa only [Fin.rev_rev] using hh
  · rw [τRes_of_not res v hv]
    apply h3
    intro p _
    exact ⟨fun h => hv ⟨p.1.1, p.1.2.1, p.1.2.2, h⟩,
      fun h => hv ⟨p.1.1.rev, p.1.2.1, p.1.2.2, h⟩⟩

lemma listOp_revSwapPend {S K w : ℕ} {adj : ι} {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (hadj : ∀ i k β, adj ≠ res i k β) :
    Circ.listOp (revSwapPend adj res) = mono (σPend adj res) (fun _ => 1) := by
  rw [Circ.listOp_classical _ (revSwapPend_classical adj res)]
  congr 1
  funext z
  rw [revSwapPend, Node.listFn_cswapL adj (revSwapPairs res) (revSwapPairs_distinct hres hadj)]
  unfold σPend
  split_ifs
  · exact listFn_swap_revSwapPairs hres z
  · rfl

lemma listOp_revSwapPend_mul_eq_self {S K w : ℕ} {adj : ι}
    {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (hadj : ∀ i k β, adj ≠ res i k β) {K_in : Type*} {E : Matrix (Bits ι) K_in ℂ}
    (hE : ∀ z c, E z c ≠ 0 → ∀ i k β, z (res i k β) = false) :
    Circ.listOp (revSwapPend adj res) * E = E := by
  rw [listOp_revSwapPend hres hadj]
  have h1 : mono (σPend adj res) (fun _ => 1) * E = mono id (fun _ => 1) * E := by
    apply mono_mul_congr_supp E
    intro z c hzc
    refine ⟨?_, rfl⟩
    unfold σPend
    split_ifs
    · funext v
      simp only [Function.comp_apply, id]
      by_cases hv : ∃ i k β, res i k β = v
      · obtain ⟨i, k, β, rfl⟩ := hv
        rw [τRes_res hres, hE z c hzc i.rev k β, hE z c hzc i k β]
      · rw [τRes_of_not res v hv]
    · rfl
  rw [h1, mono_id_one, Matrix.one_mul]

private lemma listOp_revSwapPend_comm_hAll {S K w : ℕ} {adj : ι}
    {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (hadj : ∀ i k β, adj ≠ res i k β) :
    Circ.listOp (revSwapPend adj res) * hAll res =
      hAll res * Circ.listOp (revSwapPend adj res) := by
  rw [listOp_revSwapPend hres hadj]
  have hσ := σPend_invol hres hadj
  have hσ_off : ∀ (z : Bits ι) (v : ι), (¬∃ i k β, res i k β = v) → σPend adj res z v = z v := by
    intro z v hv
    unfold σPend
    split_ifs
    · exact congrArg z (τRes_of_not res v hv)
    · rfl
  have hσ_adj : ∀ z : Bits ι, σPend adj res z adj = z adj := fun z =>
    hσ_off z adj fun ⟨i, k, β, h⟩ => hadj i k β h.symm
  let eσ : Bits ι ≃ Bits ι := ⟨σPend adj res, σPend adj res, hσ, hσ⟩
  ext z z'
  have hlhs : (mono (σPend adj res) (fun _ => 1) * hAll res) z z' =
      hAll res (σPend adj res z) z' := by
    have := equiv_mono_mul_apply eσ (fun _ => 1) (hAll res) z z'
    simpa [eσ] using this
  rw [hlhs, mul_mono_apply, mul_one, hAll_apply hres, hAll_apply hres]
  have hcond : (∀ v, (¬∃ i k β, res i k β = v) → σPend adj res z v = z' v) ↔
      (∀ v, (¬∃ i k β, res i k β = v) → z v = σPend adj res z' v) := by
    constructor <;> intro h v hv
    · rw [hσ_off z' v hv, ← hσ_off z v hv]; exact h v hv
    · rw [hσ_off z v hv, ← hσ_off z' v hv]; exact h v hv
  by_cases hc : ∀ v, (¬∃ i k β, res i k β = v) → z v = σPend adj res z' v
  · rw [if_pos (hcond.2 hc), if_pos hc]
    have haeq : z adj = z' adj := by
      have h1 := hc adj fun ⟨i, k, β, h⟩ => hadj i k β h.symm
      rwa [hσ_adj] at h1
    by_cases hza : z adj
    · have hz'a : z' adj = true := haeq.symm.trans hza
      have hfac : ∀ p : Fin S × Fin K,
          ((List.ofFn (res p.1 p.2)).map fun v =>
            hadamardMat (σPend adj res z v) (z' v)).prod =
          ((List.ofFn (res p.1.rev p.2)).map fun v =>
            hadamardMat (z v) (σPend adj res z' v)).prod := by
        intro p
        simp only [List.map_ofFn, Function.comp_def]
        congr 2
        funext β
        simp only [σPend, hza, hz'a, if_true, Function.comp_apply, τRes_res hres, Fin.rev_rev]
      simp_rw [hfac]
      -- Reindex the product over `Fin S × Fin K` via `(i, k) ↦ (i.rev, k)`.
      have hperm : ((List.finRange S ×ˢ List.finRange K).map
          fun p : Fin S × Fin K => (p.1.rev, p.2)).Perm (List.finRange S ×ˢ List.finRange K) := by
        have hnd := (List.nodup_finRange S).product (List.nodup_finRange K)
        have hinj : Function.Injective (fun p : Fin S × Fin K => (p.1.rev, p.2)) := by
          intro a b h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.rev_injective h.1) h.2
        rw [List.perm_ext_iff_of_nodup (hnd.map hinj) hnd]
        intro p
        have hp : ∀ q : Fin S × Fin K, q ∈ List.finRange S ×ˢ List.finRange K := fun q =>
          List.mem_product.2 ⟨List.mem_finRange q.1, List.mem_finRange q.2⟩
        simp only [List.mem_map, hp, true_and, iff_true]
        exact ⟨(p.1.rev, p.2), by simp⟩
      have hprod := (hperm.map (fun p : Fin S × Fin K =>
        ((List.ofFn (res p.1 p.2)).map fun v => hadamardMat (z v) (σPend adj res z' v)).prod)).prod_eq
      simpa only [List.map_map, Function.comp_def] using hprod
    · have hz'a : z' adj = false := by rw [← haeq]; simpa using hza
      have hza' : z adj = false := by simpa using hza
      simp [σPend, hza', hz'a]
  · rw [if_neg (fun h => hc (hcond.1 h)), if_neg hc]

/-- **Coherent adjoint reversal on an array of pending phase states** for **arbitrary** input `E`
supported on zero resource registers (`∀ i k β, z (res i k β) = false`). -/
theorem listOp_revSwapPend_pendAll {L S K w : ℕ} {adj : ι} {lab : Fin L → ι}
    {res : Fin S → Fin K → Fin (w + w) → ι}
    (hres : ∀ i₁ k₁ β₁ i₂ k₂ β₂, res i₁ k₁ β₁ = res i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (hadj : ∀ i k β, adj ≠ res i k β) (hlab : ∀ a i k β, lab a ≠ res i k β)
    (Q : Bits (Fin L) → Fin S → Fin K → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2))
    {K_in : Type*} {E : Matrix (Bits ι) K_in ℂ}
    (hE : ∀ z c, E z c ≠ 0 → ∀ i k β, z (res i k β) = false) :
    Circ.listOp (revSwapPend adj res) * (pendAll lab res Q * E) =
      pendAll (Fin.snoc lab adj) res
        (fun x i k => Q (Fin.init x) (if x (Fin.last L) then i.rev else i) k) * E := by
  have hlab' : ∀ a i k β, (Fin.snoc lab adj : Fin (L + 1) → ι) a ≠ res i k β := by
    intro a i k β
    refine Fin.lastCases ?_ (fun b => ?_) a
    · rw [Fin.snoc_last]; exact hadj i k β
    · rw [Fin.snoc_castSucc]; exact hlab b i k β
  rw [pendAll_eq_selAll_mul_hAll hres hlab, pendAll_eq_selAll_mul_hAll hres hlab']
  -- Step 1: Conjugate `selAll` by `revSwapPend`.
  have hsel : Circ.listOp (revSwapPend adj res) * selAll lab res Q =
      selAll (Fin.snoc lab adj) res
        (fun x i k => Q (Fin.init x) (if x (Fin.last L) then i.rev else i) k) *
        Circ.listOp (revSwapPend adj res) := by
    rw [listOp_revSwapPend hres hadj]
    unfold selAll
    rw [mono_mul_mono, mono_mul_mono]
    congr 1
    funext z
    simp only [Function.comp_apply, id, one_mul, mul_one]
    congr 1
    have hσ_adj : σPend adj res z adj = z adj := by
      unfold σPend
      split_ifs
      · exact congrArg z (τRes_of_not res adj fun ⟨i, k, β, h⟩ => hadj i k β h.symm)
      · rfl
    have hσ_lab : σPend adj res z ∘ lab = z ∘ lab := by
      funext a
      simp only [Function.comp_apply]
      unfold σPend
      split_ifs
      · exact congrArg z (τRes_of_not res (lab a) fun ⟨i, k, β, h⟩ => hlab a i k β h.symm)
      · rfl
    have hinit : Fin.init (σPend adj res z ∘ Fin.snoc lab adj) = z ∘ lab := by
      funext a
      simp only [Fin.init, Function.comp_apply, Fin.snoc_castSucc]
      exact congrFun hσ_lab a
    simp only [hinit, Function.comp_apply, Fin.snoc_last, hσ_adj]
    by_cases hza : z adj
    · simp only [hza, if_true]
      rw [← (Equiv.ofBijective (Fin.rev : Fin S → Fin S)
        ⟨Fin.rev_injective, fun i => ⟨i.rev, Fin.rev_rev i⟩⟩).sum_comp]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [Equiv.ofBijective_apply, Fin.rev_rev]
      congr 1
      funext β
      simp only [Function.comp_apply, σPend, hza, if_true, τRes_res hres]
    · have hza' : z adj = false := by simpa using hza
      have hσz : σPend adj res z = z := by
        unfold σPend; simp [hza']
      simp only [hza', Bool.false_eq_true, if_false, hσz]
  -- Step 2: Commute `revSwapPend` past `hAll`, then absorb into `E`.
  calc Circ.listOp (revSwapPend adj res) * (selAll lab res Q * hAll res * E)
      = (Circ.listOp (revSwapPend adj res) * selAll lab res Q) * (hAll res * E) := by
        simp only [Matrix.mul_assoc]
    _ = selAll (Fin.snoc lab adj) res
          (fun x i k => Q (Fin.init x) (if x (Fin.last L) then i.rev else i) k) *
        ((Circ.listOp (revSwapPend adj res) * hAll res) * E) := by
        rw [hsel]; simp only [Matrix.mul_assoc]
    _ = selAll (Fin.snoc lab adj) res
          (fun x i k => Q (Fin.init x) (if x (Fin.last L) then i.rev else i) k) *
        (hAll res * (Circ.listOp (revSwapPend adj res) * E)) := by
        rw [listOp_revSwapPend_comm_hAll hres hadj]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [listOp_revSwapPend_mul_eq_self hres hadj hE]; simp only [Matrix.mul_assoc]

end Prop21

end Graded
