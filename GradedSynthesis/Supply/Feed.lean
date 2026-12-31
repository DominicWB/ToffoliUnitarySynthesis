import GradedSynthesis.Supply.Joint
import GradedSynthesis.Semantics.PhaseFeed
import GradedSynthesis.Parity.Frame

/-!
# The joint phase as the consumption of a parent phase state (Section 6.3)

The joint phase `(-1)^{Σ_{c,k} Q_{A_{c,k}(x)}(r_{c,k})}` of the supply (`Wires.jointPh`) is one
label-selected quadratic phase on all `2 nS = H (q² + 2q) (2w)` stored qubits: the block-diagonal
form `jointQ F x` over the stored registers. A parent supplies it as a pending phase state on a
register `r` of `2 nS` qubits, and the supply consumes it with `Circ.feedWith r oS corr`.

* `slot`, `oS`, `jointQ`: the stored qubits enumerated by `Fin (2 nS)`, and the joint form;
  `zquad_jointQ`: its value on the stored registers is `jointPh`, so `selQ_jointQ`:
  `selQ lab oS (jointQ F) = phOp (jointPh F)`.
* `fwd_frame`: the copies act only on the supply's own registers other than the label;
  `fwd_comm_pending`: they commute with a pending parent state on any register `r` outside these.
* `records_feed` (**the supply with an actual parent consumption**): the input carries the
  pending parent state `selQ lab r (jointQ F) · H_r` on `r`; the circuit `W.circ (feedWith r oS
  corr)` applies the destination phase of Eq. (171) with `2^{2nS}` records of amplitude
  `2^{-nS}` from `teleWeights nS`. This is `records_change` with the two embeddings
  `Ein = selQ lab r (jointQ F) · H_r · E` and `Eout = E`.
* `records_feed_ind`: the same with the corrections loaded from the label's one-hot indicators
  (`Circ.feed`).
* `records_feed_reset`: **the parent register is reset**: every basis state in the support of
  the output has `r = 0`.
* `records_states_feed`: the same with the Hadamards on the destination pairs first (Eq. (171)).

The remaining hypotheses are the wire conditions of the consumption (`FeedWires`), the parent
register lying outside the supply's registers (`hrU`), and a correction family valid on a
condition `G` that does not read the supply's registers. No packing or routing of the parent is
assumed beyond these.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Supply

open Parity

/-! ### The joint form -/

/-- Half the number of stored qubits: `nS = H (q² + 2q) w`. -/
def nS (q H w : ℕ) : ℕ := H * (q * q + (q + q)) * w

lemma card_slots (q H w : ℕ) :
    Fintype.card (Fin H × Enc q × Fin (w + w)) = nS q H w + nS q H w := by
  simp only [Fintype.card_prod, Fintype.card_fin, Enc, Fintype.card_sum, nS]
  ring

/-- The stored qubits enumerated by `Fin (2 nS)`. -/
noncomputable def slot (q H w : ℕ) : Fin (nS q H w + nS q H w) ≃ Fin H × Enc q × Fin (w + w) :=
  (Fintype.equivFinOfCardEq (card_slots q H w)).symm

namespace Wires

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L q H w : ℕ}
variable (W : Wires ι L q H w)

/-- The data register of the parent consumption: all stored qubits. -/
noncomputable def oS (i : Fin (nS q H w + nS q H w)) : ι :=
  W.sW (slot q H w i).1 (slot q H w i).2.1 (slot q H w i).2.2

/-- The form on the stored registers indexed by `(c, k, β)`. -/
def slotQ (F : Data L q H w) (x : Bits (Fin L)) (a b : Fin H × Enc q × Fin (w + w)) : ZMod 2 :=
  if a.1 = b.1 ∧ a.2.1 = b.2.1 then blockQ (encVal (fun p => F x p a.1) a.2.1) a.2.2 b.2.2 else 0

/-- **The joint quadratic form**: block diagonal over the stored registers. -/
noncomputable def jointQ (F : Data L q H w) (x : Bits (Fin L)) :
    Matrix (Fin (nS q H w + nS q H w)) (Fin (nS q H w + nS q H w)) (ZMod 2) :=
  Matrix.of fun i j => slotQ F x (slot q H w i) (slot q H w j)

lemma sum_slotQ (F : Data L q H w) (x : Bits (Fin L)) (a : Fin H × Enc q × Fin (w + w))
    (g : Fin H × Enc q × Fin (w + w) → ZMod 2) :
    ∑ b, slotQ F x a b * g b =
      ∑ β', blockQ (encVal (fun p => F x p a.1) a.2.1) a.2.2 β' * g (a.1, a.2.1, β') := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a.1]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single a.2.1]
    · refine Finset.sum_congr rfl fun β' _ => ?_
      simp [slotQ]
    · intro k' _ hk
      refine Finset.sum_eq_zero fun β' _ => ?_
      simp [slotQ, Ne.symm hk]
    · simp
  · intro c' _ hc
    refine Finset.sum_eq_zero fun kb _ => ?_
    simp [slotQ, Ne.symm hc]
  · simp

/-- **The joint form on the stored registers is the joint phase.** -/
theorem zquad_jointQ (F : Data L q H w) (z : Bits ι) :
    zquad (jointQ F (z ∘ W.lab)) (z ∘ W.oS) = W.jointPh F z := by
  unfold zquad Circ.zbil jointPh
  set X : Fin H × Enc q × Fin (w + w) → ZMod 2 := fun a => bv (z (W.sW a.1 a.2.1 a.2.2)) with hX
  have h1 : ∑ i, ∑ j, jointQ F (z ∘ W.lab) i j * bv ((z ∘ W.oS) i) * bv ((z ∘ W.oS) j) =
      ∑ a, ∑ b, slotQ F (z ∘ W.lab) a b * X a * X b := by
    rw [← (slot q H w).symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← (slot q H w).symm.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [jointQ, oS, hX]
  rw [h1]
  have h2 : ∀ a, ∑ b, slotQ F (z ∘ W.lab) a b * X a * X b =
      X a * ∑ β', blockQ (encVal (fun p => F (z ∘ W.lab) p a.1) a.2.1) a.2.2 β' *
        X (a.1, a.2.1, β') := by
    intro a
    rw [← sum_slotQ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [h2]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β' _ => ?_
  simp only [hX]
  ring

/-- **The parent's selected phase on the stored qubits is the joint phase.** -/
theorem selQ_jointQ (F : Data L q H w) :
    selQ W.lab W.oS (jointQ F) = phOp (W.jointPh F) := by
  unfold selQ phOp
  congr 1
  funext z
  rw [W.zquad_jointQ F z]

/-! ### The copies and a pending parent state -/

/-- The supply's registers other than the outer label. -/
def Own (v : ι) : Prop := ∃ a, W.e (Sum.inr a) = v

/-- **The copies act only on the supply's own registers** (not on the label). -/
lemma fwd_frame : Circ.Frame W.fwd W.Own := by
  intro g hg v hv
  simp only [fwd, flagG, copyG, List.mem_append, List.mem_flatMap] at hg
  rcases hg with (⟨i, -, hg⟩ | ⟨i, -, hg⟩) | ⟨x, -, hg⟩
  · rcases i with a | b
    · simp only [rcBlk, List.mem_map] at hg
      obtain ⟨b, -, rfl⟩ := hg
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · simp only [rcBlk, List.mem_map] at hg
      obtain ⟨a, -, rfl⟩ := hg
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  · rcases i with p | p
    · simp only [tBlk, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;>
      · simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
    · simp only [tBlk, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;>
      · simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
  · simp only [copyBlk, List.mem_map] at hg
    obtain ⟨f, hf, rfl⟩ := hg
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · obtain ⟨k, β⟩ := x.2
      rcases hk : x.2.1 with p | a | b <;> rw [hk] at hf <;>
        simp only [flags, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
        rcases hf with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- A register outside the supply's own registers. -/
def Outside {m : ℕ} (r : Fin m → ι) : Prop := ∀ i a, r i ≠ W.e (Sum.inr a)

lemma hReg_frame {m : ℕ} (r : Fin m → ι) : Circ.Frame (Circ.hReg r) fun v => ∃ i, r i = v :=
  Parity.frame_hReg r

/-- **A gate list on the supply's own registers commutes with a pending parent state** on a
register outside them. -/
theorem comm_pending {gs : List (Gate ι)} (hgs : Circ.Frame gs W.Own) {m : ℕ} {r : Fin m → ι}
    (hr : W.Outside r) (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    Circ.listOp gs * (selQ W.lab r Q * Circ.listOp (Circ.hReg r)) =
      selQ W.lab r Q * Circ.listOp (Circ.hReg r) * Circ.listOp gs := by
  have h1 : Circ.listOp gs * selQ W.lab r Q = selQ W.lab r Q * Circ.listOp gs := by
    unfold selQ
    refine (mono_id_comm_listOp hgs ?_).symm
    intro z z' hzz
    have hl : z ∘ W.lab = z' ∘ W.lab := funext fun i => hzz _ fun ⟨a, ha⟩ => by
      have := W.inj ha; simp at this
    have hr' : z ∘ r = z' ∘ r := funext fun i => hzz _ fun ⟨a, ha⟩ => hr i a ha.symm
    simp only [hl, hr']
  have h2 : Circ.listOp gs * Circ.listOp (Circ.hReg r) =
      Circ.listOp (Circ.hReg r) * Circ.listOp gs :=
    listOp_comm_of_disjoint hgs (hReg_frame r) fun v ⟨a, ha⟩ ⟨i, hi⟩ =>
      hr i a (hi.trans ha.symm)
  rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]

/-- The copies commute with a pending parent state outside the supply's own registers. -/
theorem fwd_comm_pending {m : ℕ} {r : Fin m → ι} (hr : W.Outside r)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    Circ.listOp W.fwd * (selQ W.lab r Q * Circ.listOp (Circ.hReg r)) =
      selQ W.lab r Q * Circ.listOp (Circ.hReg r) * Circ.listOp W.fwd :=
  W.comm_pending W.fwd_frame hr Q

lemma hY_frame : Circ.Frame W.hY W.Own :=
  Circ.Frame.mono W.frame_hY fun _ ⟨_, _, _, h⟩ => ⟨_, h⟩

lemma indep_outside {m : ℕ} {r : Fin m → ι} (hr : W.Outside r) {U : ι → Prop}
    (hU : ∀ v, U v → W.Own v) : Parity.Indep U fun z => z ∘ r = bzero := by
  intro z z' hzz
  have hr' : z ∘ r = z' ∘ r := funext fun i => hzz _ fun h => by
    obtain ⟨a, ha⟩ := hU _ h; exact hr i a ha.symm
  simp only [hr']

/-! ### The supply with an actual parent consumption -/

/-- **The supply with the joint phase consumed from a parent** (Eq. (171) with Eq. (160)). The input
carries the pending parent state `selQ lab r (jointQ F) · H_r` on a register `r` outside the
supply's own registers; otherwise it is clean on the routing work and stored registers, has
one-hot indicators, a clean parent register and satisfies the condition `G` of the correction.
Then the supply applies the destination phase, with the records of the consumption. -/
theorem records_feed (F : Data L q H w) {r : Fin (nS q H w + nS q H w) → ι}
    (hW : FeedWires r W.oS W.lab) (hr : W.Outside r)
    {corr : Bits (Fin (nS q H w + nS q H w)) → List (Gate ι)} {G : Bits ι → Prop}
    (hc : CorrValid corr W.lab W.oS (jointQ F) G) (hG : Parity.Indep W.Own G)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      (W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧ G z) :
    RecordsAre (W.circ (Circ.feedWith r W.oS corr))
      (selQ W.lab r (jointQ F) * Circ.listOp (Circ.hReg r) * E)
      (phOp (W.destPh F) * E) 1 (teleWeights (nS q H w)) := by
  apply W.records_change F (fun z k h => (hE z k h).1)
  have hE' : ∀ z k, (Circ.listOp W.fwd * E) z k ≠ 0 → z ∘ r = bzero ∧ G z := by
    refine supp_listOp_mul W.fwd_frame ?_ fun z k h => (hE z k h).2
    intro z z' hzz
    have h1 : (z ∘ r = bzero) = (z' ∘ r = bzero) := W.indep_outside hr (fun _ h => h) z z' hzz
    have h2 : G z = G z' := hG z z' hzz
    show (z ∘ r = bzero ∧ G z) = (z' ∘ r = bzero ∧ G z')
    rw [h1, h2]
  have h := RecordsAre.feedWith hW (jointQ F) hc hE'
  rw [selQ_jointQ] at h
  have key : Circ.listOp W.fwd * (selQ W.lab r (jointQ F) * Circ.listOp (Circ.hReg r) * E) =
      selQ W.lab r (jointQ F) * Circ.listOp (Circ.hReg r) * (Circ.listOp W.fwd * E) := by
    rw [← Matrix.mul_assoc, W.fwd_comm_pending hr, Matrix.mul_assoc]
  rw [key]
  exact h

/-- **The supply with an indicator-loaded parent consumption** (`Circ.feed`): the correction of
every outcome is loaded from the one-hot label indicators `e` into the wire `t`, outside the
supply's own registers. -/
theorem records_feed_ind (F : Data L q H w) {r : Fin (nS q H w + nS q H w) → ι}
    (hW : FeedWires r W.oS W.lab) (hr : W.Outside r) {e : Bits (Fin L) → ι} {t : ι}
    (hot : ∀ k, W.oS k ≠ t) (het : ∀ a, e a ≠ t) (heO : ∀ a b, e a ≠ W.e (Sum.inr b))
    (htO : ∀ b, t ≠ W.e (Sum.inr b))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      (W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧
        GoodInd W.lab e t z) :
    RecordsAre (W.circ (Circ.feed r W.oS e t (jointQ F)))
      (selQ W.lab r (jointQ F) * Circ.listOp (Circ.hReg r) * E)
      (phOp (W.destPh F) * E) 1 (teleWeights (nS q H w)) := by
  refine W.records_feed F hW hr (feedCorr_valid hot het) ?_ hE
  intro z z' hzz
  have hl : z ∘ W.lab = z' ∘ W.lab := funext fun i => hzz _ fun ⟨a, ha⟩ => by
    have := W.inj ha; simp at this
  have he : ∀ a, z (e a) = z' (e a) := fun a => hzz _ fun ⟨b, hb⟩ => heO a b hb.symm
  have ht : z t = z' t := hzz _ fun ⟨b, hb⟩ => htO b hb.symm
  simp only [GoodInd, he, ht, hl]

/-- **The parent register is reset**: the output of `records_feed` is supported on `r = 0`. -/
theorem records_feed_reset (F : Data L q H w) {r : Fin (nS q H w + nS q H w) → ι}
    {Kc : Type*} {E : Matrix (Bits ι) Kc ℂ} (hE : ∀ z k, E z k ≠ 0 → z ∘ r = bzero) :
    ∀ z k, (phOp (W.destPh F) * E) z k ≠ 0 → z ∘ r = bzero :=
  supp_mono_id_mul hE

/-- **The phase states (171) from a parent consumption**: Hadamards on the destination pairs, then
the supply with the joint phase consumed from the parent. -/
theorem records_states_feed (F : Data L q H w) {r : Fin (nS q H w + nS q H w) → ι}
    (hW : FeedWires r W.oS W.lab) (hr : W.Outside r)
    {corr : Bits (Fin (nS q H w + nS q H w)) → List (Gate ι)} {G : Bits ι → Prop}
    (hc : CorrValid corr W.lab W.oS (jointQ F) G) (hG : Parity.Indep W.Own G)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      (W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧ G z) :
    RecordsAre ((Circ.ofList W.hY).seq (W.circ (Circ.feedWith r W.oS corr)))
      (selQ W.lab r (jointQ F) * Circ.listOp (Circ.hReg r) * E)
      (phOp (W.destPh F) * (Circ.listOp W.hY * E)) 1 (teleWeights (nS q H w)) := by
  apply RecordsAre.ofList_seq
  have hY : Circ.listOp W.hY * (selQ W.lab r (jointQ F) * Circ.listOp (Circ.hReg r) * E) =
      selQ W.lab r (jointQ F) * Circ.listOp (Circ.hReg r) * (Circ.listOp W.hY * E) := by
    rw [← Matrix.mul_assoc, W.comm_pending W.hY_frame hr, Matrix.mul_assoc]
  rw [hY]
  refine W.records_feed F hW hr hc hG ?_
  refine supp_listOp_mul W.frame_hY ?_ hE
  intro z z' hzz
  have hU : ∀ v, (∃ c d β, W.yW c d β = v) → W.Own v := fun _ ⟨_, _, _, h⟩ => ⟨_, h⟩
  have h0 : (W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) =
      (W.Clean z' ∧ ∃ s, ∀ p, z' (W.pI p) = decide (p = s)) := W.indep_good z z' hzz
  have h1 : (z ∘ r = bzero) = (z' ∘ r = bzero) := W.indep_outside hr hU z z' hzz
  have h2 : G z = G z' := (hG.mono hU) z z' hzz
  show ((W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧ G z) =
    ((W.Clean z' ∧ ∃ s, ∀ p, z' (W.pI p) = decide (p = s)) ∧ z' ∘ r = bzero ∧ G z')
  rw [h0, h1, h2]

/-- **The phase states (171) with an indicator-loaded parent consumption** (`Circ.feed`). -/
theorem records_states_feed_ind (F : Data L q H w) {r : Fin (nS q H w + nS q H w) → ι}
    (hW : FeedWires r W.oS W.lab) (hr : W.Outside r) {e : Bits (Fin L) → ι} {t : ι}
    (hot : ∀ k, W.oS k ≠ t) (het : ∀ a, e a ≠ t) (heO : ∀ a b, e a ≠ W.e (Sum.inr b))
    (htO : ∀ b, t ≠ W.e (Sum.inr b))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      (W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧
        GoodInd W.lab e t z) :
    RecordsAre ((Circ.ofList W.hY).seq (W.circ (Circ.feed r W.oS e t (jointQ F))))
      (selQ W.lab r (jointQ F) * Circ.listOp (Circ.hReg r) * E)
      (phOp (W.destPh F) * (Circ.listOp W.hY * E)) 1 (teleWeights (nS q H w)) := by
  refine W.records_states_feed F hW hr (feedCorr_valid hot het) ?_ hE
  intro z z' hzz
  have hl : z ∘ W.lab = z' ∘ W.lab := funext fun i => hzz _ fun ⟨a, ha⟩ => by
    have := W.inj ha; simp at this
  have he : ∀ a, z (e a) = z' (e a) := fun a => hzz _ fun ⟨b, hb⟩ => heO a b hb.symm
  have ht : z t = z' t := hzz _ fun ⟨b, hb⟩ => htO b hb.symm
  simp only [GoodInd, he, ht, hl]

/-! ### Counts of the elementary circuit -/

lemma length_hY : W.hY.length = H * 3 * (w + w) := by
  unfold hY
  rw [length_flatMap_const _ _ (w + w) fun cd _ => by simp [Circ.hReg, Circ.hLayer],
    List.length_product, List.length_finRange, List.length_finRange]

lemma hY_gates : ∀ g ∈ W.hY, ∃ v, g = Gate.h v := by
  intro g hg
  simp only [hY, List.mem_flatMap, Circ.hReg, Circ.hLayer, List.mem_map] at hg
  obtain ⟨_, -, v, -, rfl⟩ := hg
  exact ⟨v, rfl⟩

lemma tof_hY : (W.hY.map Gate.tof).sum = 0 := by
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
  obtain ⟨v, rfl⟩ := W.hY_gates g hg
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma feedCorr_noT' {m : ℕ} (e : Bits (Fin L) → ι) (t : ι) (o : Fin m → ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) (s : Bits (Fin m)) :
    ∀ g ∈ Circ.feedCorr e t o Q s, g.NoT := by
  intro g hg
  simp only [Circ.feedCorr, Circ.loadBlock, Circ.parityLoad, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (⟨k, _, ((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩)⟩ | ((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩)) <;>
    trivial

/-- **Resources of the elementary supply with an indicator-loaded parent consumption**: the
`6Hw` Hadamards on the destination pairs, the flags and copies with their reversal, the consumption
of the parent state on `2nS` qubits (`2nS` CNOT gates, the measurement and reset, and the
corrections read from the `2^L` label indicators) and legalisation. The only Toffoli gates are those
of the copies; at most three operations per operation after legalisation. The computation and
erasure of the entry indicators, and the parent's preparation of its pending state, are inputs
and are counted separately. -/
theorem counts_states_feed (F : Data L q H w) (r : Fin (nS q H w + nS q H w) → ι)
    (e : Bits (Fin L) → ι) (t : ι) :
    (Circ.legal ((Circ.ofList W.hY).seq (W.circ (Circ.feed r W.oS e t (jointQ F))))).Elem ∧
      (Circ.legal ((Circ.ofList W.hY).seq
          (W.circ (Circ.feed r W.oS e t (jointQ F))))).tofCount ≤
        2 * (H * (w + w) * (3 * (q * q) + 2 * q)) ∧
      (Circ.legal ((Circ.ofList W.hY).seq
          (W.circ (Circ.feed r W.oS e t (jointQ F))))).opCount ≤
        3 * (H * 3 * (w + w) + (2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) +
          (3 * (nS q H w + nS q H w) + (nS q H w + nS q H w + 1) * (2 * 2 ^ L + 1)))) := by
  obtain ⟨hpt, hpo⟩ := counts_feed (e := e) (t := t) r W.oS (jointQ F)
  have hpN : (Circ.feed r W.oS e t (jointQ F)).NoT :=
    noT_feedWith _ _ _ fun s => feedCorr_noT' e t W.oS (jointQ F) s
  obtain ⟨ht, ho, -⟩ := W.counts (Circ.feed r W.oS e t (jointQ F))
  have hcN : (W.circ (Circ.feed r W.oS e t (jointQ F))).NoT :=
    (Circ.noT_ofList fun g hg => (W.fwd_elem g hg).noT).seq
      (hpN.seq (Circ.noT_ofList fun g hg => (W.fwd_elem g (List.mem_reverse.1 hg)).noT))
  have hYN : (Circ.ofList W.hY).NoT := Circ.noT_ofList fun g hg => by
    obtain ⟨v, rfl⟩ := W.hY_gates g hg; trivial
  refine ⟨Circ.elem_legal (hYN.seq hcN), ?_, ?_⟩
  · refine (Circ.tofCount_legal_le _).trans ?_
    rw [Circ.tofCount_seq, Circ.tofCount_ofList, W.tof_hY, ht]
    omega
  · refine (Circ.opCount_legal_le _).trans ?_
    rw [Circ.opCount_seq, Circ.opCount_ofList, W.length_hY, ho]
    omega

/-- **The records of the elementary circuit**: legalisation preserves the records of
`records_states_feed_ind`. -/
theorem records_states_feed_legal (F : Data L q H w) {r : Fin (nS q H w + nS q H w) → ι}
    (hW : FeedWires r W.oS W.lab) (hr : W.Outside r) {e : Bits (Fin L) → ι} {t : ι}
    (hot : ∀ k, W.oS k ≠ t) (het : ∀ a, e a ≠ t) (heO : ∀ a b, e a ≠ W.e (Sum.inr b))
    (htO : ∀ b, t ≠ W.e (Sum.inr b))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      (W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧
        GoodInd W.lab e t z) :
    RecordsAre (Circ.legal ((Circ.ofList W.hY).seq (W.circ (Circ.feed r W.oS e t (jointQ F)))))
      (selQ W.lab r (jointQ F) * Circ.listOp (Circ.hReg r) * E)
      (phOp (W.destPh F) * (Circ.listOp W.hY * E)) 1 (teleWeights (nS q H w)) :=
  RecordsAre.legal_iff.2 (W.records_states_feed_ind F hW hr hot het heO htO hE)

end Wires

end Supply

end Graded
