import GradedSynthesis.Supply.PackedCalls

/-!
# All `3H` pending states of the packed parent (Section 6.3)

`Supply.Wires.twin_slots` and `Supply.Wires.packed_six_on` treat two identical triples. Here the
destination phase of any `H` triples is split into the `3H` pending states, one on each slot
`(c, d)`, in any order of the slots (`Supply.Wires.slots_all`); every state carries the matrix of
its own triple, so the triples of other colours remain available. On rows where the indicated
group and entry agree with a compact label of each triple, every state may read its compact label
instead (`Supply.Wires.slots_all_compact`, `Supply.Wires.packed_slots_on`), and the records of
the packed supply then end in the product of the `3H` compact pending states
(`Supply.Wires.records_packed_slots`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Supply

open Parity Bank

namespace Wires

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L q H w : ℕ}

/-- All slots: the triples in order, the three call positions of each triple in order. -/
def allSlots (H : ℕ) : List (Fin H × Fin 3) := List.finRange H ×ˢ List.finRange 3

lemma allSlots_nodup (H : ℕ) : (allSlots H).Nodup :=
  (List.nodup_finRange H).product (List.nodup_finRange 3)

lemma mem_allSlots (cd : Fin H × Fin 3) : cd ∈ allSlots H := by
  rcases cd with ⟨c, d⟩
  exact List.mem_product.2 ⟨List.mem_finRange c, List.mem_finRange d⟩

/-- A phase that is a sum over a complete list of indices is the product of its phases. -/
lemma phOp_sum_list {α : Type*} (θ : α → Bits ι → ZMod 2) :
    ∀ l : List α, phOp (fun z => (l.map fun a => θ a z).sum) = (l.map fun a => phOp (θ a)).prod
  | [] => by simpa using phOp_zero
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [phOp_add, phOp_sum_list θ l]

section General

variable (W : Wires ι L q H w)

/-- The selected phase of triple `c` on slot `(c, d)`. -/
noncomputable def slotSG (F : Data L q H w) (cd : Fin H × Fin 3) : Op ι :=
  selQ W.labS (W.yW cd.1 cd.2) (QS fun x p => F x p cd.1)

/-- The Hadamards on slot `cd`. -/
noncomputable def slotHG (cd : Fin H × Fin 3) : Op ι := Circ.listOp (Circ.hReg (W.yW cd.1 cd.2))

/-- **The pending phase state of triple `c` on slot `(c, d)`.** -/
noncomputable def pendG (F : Data L q H w) (cd : Fin H × Fin 3) : Op ι :=
  W.slotSG F cd * W.slotHG cd

lemma slot_neG {cd cd' : Fin H × Fin 3} (h : cd ≠ cd') (β β' : Fin (w + w)) :
    W.yW cd.1 cd.2 β ≠ W.yW cd'.1 cd'.2 β' := by
  intro e
  have := W.inj e
  simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at this
  exact h (Prod.ext this.1 this.2.1)

lemma labS_ne_yWG (i : Fin (L + q * q)) (c : Fin H) (d : Fin 3) (β : Fin (w + w)) :
    W.labS i ≠ W.yW c d β := by
  unfold labS
  rcases eLab L q i with a | p
  · exact W.ne_of (by simp)
  · exact W.ne_of (by simp)

lemma comm_slotHG_slotSG (F : Data L q H w) {cd cd' : Fin H × Fin 3} (h : cd ≠ cd') :
    Commute (W.slotHG cd) (W.slotSG F cd') := by
  unfold slotHG slotSG selQ
  refine (mono_id_comm_listOp (Parity.frame_hReg _) ?_).symm
  intro z z' hzz
  have hl : z ∘ W.labS = z' ∘ W.labS := funext fun i => hzz _ fun ⟨β, hβ⟩ =>
    W.labS_ne_yWG i cd.1 cd.2 β hβ.symm
  have hy : z ∘ W.yW cd'.1 cd'.2 = z' ∘ W.yW cd'.1 cd'.2 := funext fun β' => hzz _ fun ⟨β, hβ⟩ =>
    W.slot_neG h β β' hβ
  simp only [hl, hy]

lemma comm_slotHG {cd cd' : Fin H × Fin 3} (h : cd ≠ cd') :
    Commute (W.slotHG cd) (W.slotHG cd') :=
  listOp_comm_of_disjoint (Parity.frame_hReg _) (Parity.frame_hReg _)
    fun _ ⟨β, hβ⟩ ⟨β', hβ'⟩ => W.slot_neG h β β' (hβ.trans hβ'.symm)

/-- The destination phase is the product of the selected phases of all slots, in any order. -/
lemma phOp_destPh_all (F : Data L q H w) {l : List (Fin H × Fin 3)} (hl : l.Perm (allSlots H)) :
    phOp (W.destPh F) = (l.map (W.slotSG F)).prod := by
  have e : W.destPh F = fun z =>
      ((allSlots H).map fun cd => zquad (QS (fun x p => F x p cd.1) (z ∘ W.labS))
        (z ∘ W.yW cd.1 cd.2)).sum := by
    funext z
    unfold destPh
    have h1 : ∀ c d, (∑ p, bv (z (W.pI p)) *
        zquad (blockQ (F (z ∘ W.lab) p c)) (fun β => z (W.yW c d β))) =
        zquad (QS (fun x p => F x p c) (z ∘ W.labS)) (z ∘ W.yW c d) := fun c d =>
      (W.zquad_QS (fun x p => F x p c) z _).symm
    simp only [h1]
    rw [← List.sum_toFinset _ (allSlots_nodup H)]
    have hu : (allSlots H).toFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun cd => List.mem_toFinset.2 (mem_allSlots cd)
    rw [hu, ← Finset.univ_product_univ, Finset.sum_product]
  rw [e, phOp_sum_list (fun cd z => zquad (QS (fun x p => F x p cd.1) (z ∘ W.labS))
    (z ∘ W.yW cd.1 cd.2)) (allSlots H)]
  refine (hl.symm.map _).prod_eq' ?_
  exact List.pairwise_map.2 (List.pairwise_of_forall fun a b => phOp_comm _ _)

/-- The Hadamards on all slots, in any order. -/
lemma listOp_hY_all {l : List (Fin H × Fin 3)} (hl : l.Perm (allSlots H)) :
    Circ.listOp W.hY = (l.map W.slotHG).prod := by
  unfold hY
  rw [listOp_flatMap]
  have hperm : ((allSlots H).reverse.map W.slotHG).Perm (l.map W.slotHG) :=
    ((List.reverse_perm _).trans hl.symm).map _
  refine hperm.prod_eq' ?_
  refine List.Pairwise.map _ (fun a b hab => W.comm_slotHG hab) ?_
  exact ((allSlots_nodup H).reverse).imp Ne.symm

/-- **All `3H` pending phase states** (Eq. (171) for any `H` triples): the destination phase after
the Hadamards is the product of the pending states of all slots, along any order of the slots;
the state on slot `(c, d)` carries the matrix of triple `c`. -/
theorem slots_all (F : Data L q H w) {l : List (Fin H × Fin 3)} (hl : l.Perm (allSlots H))
    {Kc : Type*} (E : Matrix (Bits ι) Kc ℂ) :
    phOp (W.destPh F) * (Circ.listOp W.hY * E) = (l.map (W.pendG F)).prod * E := by
  rw [W.phOp_destPh_all F hl, W.listOp_hY_all hl,
    prod_interleave (W.slotSG F) W.slotHG l (hl.nodup_iff.2 (allSlots_nodup H))
      (fun a _ b _ hab => W.comm_slotHG_slotSG F hab) E]
  rfl

/-- A pending state with a compact label, on supported inputs, for any triple. -/
theorem pendG_compact_on (F : Data L q H w) {A : ℕ}
    (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin A → ι) (cd : Fin H × Fin 3)
    (hb : ∀ i β, b i ≠ W.yW cd.1 cd.2 β) {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → W.Supp (fun x p => F x p cd.1) g b z) :
    W.pendG F cd * E = W.pendC g b cd * E := by
  unfold pendG pendC slotSG slotHG
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  exact W.selQ_compact_on (fun x p => F x p cd.1) g b _ _
    (supp_listOp_mul (frame_hReg _) (W.indep_supp _ g b cd.1 cd.2 hb) hE)

/-- **All `3H` pending states with compact labels.** On inputs where every triple `c` is read
from its compact label `b c` through `g c` (at the indicated entry), the product of the pending
states equals the product of the compact pending states, along any list of slots. -/
theorem slots_all_compact (F : Data L q H w) {A : ℕ}
    (g : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin H → Fin A → ι)
    (hb : ∀ c i c' d β, b c i ≠ W.yW c' d β) {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → ∀ c, W.Supp (fun x p => F x p c) (g c) (b c) z)
    (l : List (Fin H × Fin 3)) :
    (l.map (W.pendG F)).prod * E = (l.map fun cd => W.pendC (g cd.1) (b cd.1) cd).prod * E ∧
      ∀ z k, ((l.map fun cd => W.pendC (g cd.1) (b cd.1) cd).prod * E) z k ≠ 0 →
        ∀ c, W.Supp (fun x p => F x p c) (g c) (b c) z := by
  induction l with
  | nil =>
    refine ⟨rfl, fun z k hz => hE z k ?_⟩
    simpa only [List.map_nil, List.prod_nil, Matrix.one_mul] using hz
  | cons cd l ih =>
    obtain ⟨ih, hs⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
      rw [ih, W.pendG_compact_on F (g cd.1) (b cd.1) cd (fun i β => hb cd.1 i cd.1 cd.2 β) _
        fun z k hz => hs z k hz cd.1]
    · intro z k hz c
      simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc] at hz
      have hind : Indep (fun v => ∃ β, W.yW cd.1 cd.2 β = v)
          (W.Supp (fun x p => F x p c) (g c) (b c)) :=
        W.indep_supp _ (g c) (b c) cd.1 cd.2 (fun i β => hb c i cd.1 cd.2 β)
      unfold pendC selQ at hz
      rw [Matrix.mul_assoc] at hz
      exact supp_mono_id_mul (supp_listOp_mul (frame_hReg _) hind fun z k hz => hs z k hz c)
        z k hz

end General

section Packed

variable {Lx M : ℕ} (W : Wires ι (Lx + M) q H w)

/-- **The packed supply's output as `3H` compact pending states.** For any `H` triples of group
data, on rows where the indicated group and entry agree, for every triple `c`, with the compact
label `b c` through `g c`, the destination phase after the Hadamards is the product of the `3H`
compact pending states along any order of the slots. -/
theorem packed_slots_on
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    {A : ℕ} (g : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin H → Fin A → ι)
    (hb : ∀ c i c' d β, b c i ≠ W.yW c' d β) {l : List (Fin H × Fin 3)}
    (hl : l.Perm (allSlots H)) {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → ∃ (a : Fin M) (s : Fin q × Fin q),
      (∀ i, z (W.indG i) = decide (i = a)) ∧ (∀ p, z (W.pI p) = decide (p = s)) ∧
      ∀ c, G (z ∘ W.labX) a s c = g c (z ∘ b c)) :
    phOp (W.destPh (grpData G)) * (Circ.listOp W.hY * E) =
      (l.map fun cd => W.pendC (g cd.1) (b cd.1) cd).prod * E := by
  have hsupp : ∀ z k, E z k ≠ 0 → ∀ c, W.Supp (fun x p => grpData G x p c) (g c) (b c) z := by
    intro z k hz c
    obtain ⟨a, s, ha, hs, he⟩ := hE z k hz
    exact ⟨s, hs, (W.group_at G z a ha s c).trans (he c)⟩
  rw [W.slots_all (grpData G) hl E]
  exact (W.slots_all_compact (grpData G) g b hb E hsupp l).1

/-- **The records of the packed supply ending in the `3H` compact pending states**: the packed
consumption of the parent (`records_states_packed`) followed by the split of its output into the
compact pending states of all triples (`packed_slots_on`), with the records `teleWeights (R w)`
of the single packed consumption. -/
theorem records_packed_slots {H' Rb qt hb Kb : ℕ} (evE : Fin H' ≃ Fin H × Enc q)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (τ : Fin hb ≃ TileIdx (fun _ : Fin H' => w) qt) (m : Fin M → Fin hb → Fin Rb × Fin Rb)
    (hm : IsBank m) (rt : Router Rb hb) (hrt : BatchW.Tests m rt) (hqt : 0 < qt)
    {f : BatchW H' (fun _ => w) M Rb qt hb Kb (BatchW.ancN rt.k Rb) → ι} (hf : Function.Injective f)
    (hA : ∀ e i, f (BatchW.portA e i) = W.sW (evE e).1 (evE e).2 (Fin.castAdd w i))
    (hB : ∀ e i, f (BatchW.portB e i) = W.sW (evE e).1 (evE e).2 (Fin.natAdd w i))
    (hind : ∀ a, f (BatchW.ind a) = W.indG a)
    (hscr : ∀ b, (∀ e i, b ≠ BatchW.portA e i) → (∀ e i, b ≠ BatchW.portB e i) →
      (∀ a, b ≠ BatchW.ind a) → ∀ x, f b ≠ W.e x)
    {r : Fin (Rb * qt + Rb * qt) → ι} (hfr : ∀ x i, f x ≠ r i) (hr : W.Outside r)
    (hW : FeedWires r (BatchW.bankReg f) W.labX)
    {corr : Bits (Fin (Rb * qt + Rb * qt)) → List (Gate ι)} {P : Bits ι → Prop}
    (hc : CorrValid corr W.labX (BatchW.bankReg f)
      (fun u => blockQ (BatchW.Fhat τ m (bankData evE G u))) P)
    (hP : Indep (fun v => ∃ x, f x = v) P) (hPown : Indep W.Own P)
    {A : ℕ} (g : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin H → Fin A → ι)
    (hb : ∀ c i c' d β, b c i ≠ W.yW c' d β) {l : List (Fin H × Fin 3)}
    (hl : l.Perm (allSlots H))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      ((W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧ P z ∧
        BatchW.Good (z ∘ f)) ∧
      ∃ (a : Fin M) (s : Fin q × Fin q),
        (∀ i, z (W.indG i) = decide (i = a)) ∧ (∀ p, z (W.pI p) = decide (p = s)) ∧
        ∀ c, G (z ∘ W.labX) a s c = g c (z ∘ b c)) :
    RecordsAre ((Circ.ofList W.hY).seq (W.circ (packedFeed τ m rt f r corr)))
      (selQ W.labX r (fun u => blockQ (BatchW.Fhat τ m (bankData evE G u))) *
        Circ.listOp (Circ.hReg r) * E)
      ((l.map fun cd => W.pendC (g cd.1) (b cd.1) cd).prod * E) 1 (teleWeights (Rb * qt)) := by
  refine (W.records_states_packed evE G τ m hm rt hrt hqt hf hA hB hind hscr hfr hr hW hc hP hPown
    fun z k hz => (hE z k hz).1).congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one]
  exact W.packed_slots_on G g b hb hl E fun z k hz => (hE z k hz).2

end Packed

end Wires

end Supply

end Graded
