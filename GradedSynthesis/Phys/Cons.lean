import GradedSynthesis.Phys.LabelFn
import GradedSynthesis.Phys.TopLayout
import GradedSynthesis.Desc.Lang

/-!
# Label-first consumers

A level that calls lower levels is assembled from steps on the persistent wires `Lw ⊕ X` (label
wires first, the remaining persistent wires `X`). Every step has a logical operator of the form
`selOpG M` (`M x : Op X` for every label value `x`), so products of steps are selections of
pointwise products.

* `LCons Lw X Ev w F M tc wc sc`: a consumer of resources for the events `Ev` (widths `w`,
  coefficients `F x` selected by the label) with explicit non-Clifford cost, width and
  description size (the circuit is the semantics of a description of size `≤ sc`,
  `Describes`);
* `LFree Lw X M tc wc sc`: a resource-free step on clean ancillas.

Composition: `LCons.seq`, `LCons.pre`, `LCons.post`, `LFree.seq`; transport along injective maps
of the remaining wires (`LCons.mapX`, `LFree.mapX`); reindexing of events (`LCons.reidx`);
sequences indexed by `Fin n` (`LCons.ofFn`).
-/

open Matrix

namespace Graded

namespace Node

/-! ### The two kinds of steps -/

/-! `LCons` and `LFree` are structures (data) declared in `Phys/LevelImpl.lean`. -/

variable {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
variable {Ev : Type} [Fintype Ev] [DecidableEq Ev] {w : Ev → ℕ}
  {F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)}

/-! ### Congruences -/

@[irreducible] noncomputable def LCons.weaken {M : Bits Lw → Op X} {tc wc sc tc' wc' sc' : ℝ}
    (h : LCons Lw X Ev w F M tc wc sc)
    (ht : tc ≤ tc') (hw : wc ≤ wc') (hs : sc ≤ sc') : LCons Lw X Ev w F M tc' wc' sc' := by
  obtain ⟨T, i1, i2, lay, c, hc, h1, h2, h3⟩ := h
  exact ⟨T, i1, i2, lay, c, hc, h1.trans ht, h2.trans (by linarith), h3.mono hs⟩

@[irreducible] noncomputable def LCons.congrM {M M' : Bits Lw → Op X} {tc wc sc : ℝ} (h : LCons Lw X Ev w F M tc wc sc)
    (hM : ∀ x, M x = M' x) : LCons Lw X Ev w F M' tc wc sc := by
  rw [show M' = M from funext fun x => (hM x).symm]
  exact h

@[irreducible] noncomputable def LCons.congrF {F' : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)}
    {M : Bits Lw → Op X} {tc wc sc : ℝ} (h : LCons Lw X Ev w F M tc wc sc) (hF : F = F') :
    LCons Lw X Ev w F' M tc wc sc := hF ▸ h

@[irreducible] noncomputable def LFree.weaken {M : Bits Lw → Op X} {tc wc sc tc' wc' sc' : ℝ} (h : LFree Lw X M tc wc sc)
    (ht : tc ≤ tc') (hw : wc ≤ wc') (hs : sc ≤ sc') : LFree Lw X M tc' wc' sc' := by
  obtain ⟨T, i1, i2, c, hc, h1, h2, h3⟩ := h
  exact ⟨T, i1, i2, c, hc, h1.trans ht, h2.trans hw, h3.mono hs⟩

@[irreducible] noncomputable def LFree.congrM {M M' : Bits Lw → Op X} {tc wc sc : ℝ} (h : LFree Lw X M tc wc sc)
    (hM : ∀ x, M x = M' x) : LFree Lw X M' tc wc sc := by
  rw [show M' = M from funext fun x => (hM x).symm]
  exact h

/-! ### Sequencing -/

lemma sum_four_mul_sum {EvA EvB : Type} [Fintype EvA] [Fintype EvB] (wA : EvA → ℕ)
    (wB : EvB → ℕ) :
    (∑ e : EvA ⊕ EvB, (4 * (Sum.elim wA wB e : ℕ) : ℝ)) =
      (∑ e, (4 * wA e : ℝ)) + ∑ e, (4 * wB e : ℝ) := by
  rw [Fintype.sum_sum_type]
  rfl

/-- **Two consumers in sequence.** -/
@[irreducible] noncomputable def LCons.seq {EvA EvB : Type} [Fintype EvA] [DecidableEq EvA] [Fintype EvB]
    [DecidableEq EvB] {wA : EvA → ℕ} {wB : EvB → ℕ}
    {FA : Bits Lw → ∀ e, Matrix (Fin (wA e)) (Fin (wA e)) (ZMod 2)}
    {FB : Bits Lw → ∀ e, Matrix (Fin (wB e)) (Fin (wB e)) (ZMod 2)}
    {MA MB : Bits Lw → Op X} {ta wa sa tb wb sb : ℝ}
    (hA : LCons Lw X EvA wA FA MA ta wa sa) (hB : LCons Lw X EvB wB FB MB tb wb sb) :
    LCons Lw X (EvA ⊕ EvB) (Sum.elim wA wB) (ResLayoutG.sumF FA FB) (fun x => MB x * MA x)
      (ta + tb) (wa + wb) (sa + sb) := by
  obtain ⟨TA, _, _, layA, cA, hcA, htA, hwA, hdA⟩ := hA
  obtain ⟨TB, _, _, layB, cB, hcB, htB, hwB, hdB⟩ := hB
  have hT := Transfers.seq_res Sum.inl layA layB FA FB hcA hcB (fun x => selOpG_labP MA x)
  rw [selOpG_mul] at hT
  refine ⟨TA ⊕ TB, inferInstance, inferInstance, layA.sum layB, _, hT, ?_, ?_,
    (hdA.map _).seq (hdB.map _)⟩
  · simp only [Circ.tcount_seq, Circ.tcount_map]
    push_cast
    linarith
  · rw [sum_four_mul_sum, Fintype.card_sum]
    push_cast
    linarith

/-- **A resource-free step before a consumer.** -/
@[irreducible] noncomputable def LCons.pre {M₀ M : Bits Lw → Op X} {t₀ w₀ s₀ tc wc sc : ℝ}
    (h₀ : LFree Lw X M₀ t₀ w₀ s₀) (h : LCons Lw X Ev w F M tc wc sc) :
    LCons Lw X Ev w F (fun x => M x * M₀ x) (t₀ + tc) (w₀ + wc) (s₀ + sc) := by
  obtain ⟨TA, _, _, cA, hcA, htA, hwA, hdA⟩ := h₀
  obtain ⟨TB, _, _, layB, cB, hcB, htB, hwB, hdB⟩ := h
  have hT := Transfers.pre_res Sum.inl layB F hcA (fun x => selOpG_labP M₀ x) hcB
  rw [selOpG_mul] at hT
  refine ⟨TA ⊕ TB, inferInstance, inferInstance, layB.mapT Sum.inr Sum.inr_injective, _, hT, ?_,
    ?_, (hdA.map _).seq (hdB.map _)⟩
  · simp only [Circ.tcount_seq, Circ.tcount_map]
    push_cast
    linarith
  · rw [Fintype.card_sum]
    push_cast
    linarith

/-- **A resource-free step after a consumer.** -/
@[irreducible] noncomputable def LCons.post {M M₁ : Bits Lw → Op X} {tc wc sc t₁ w₁ s₁ : ℝ}
    (h : LCons Lw X Ev w F M tc wc sc) (h₁ : LFree Lw X M₁ t₁ w₁ s₁) :
    LCons Lw X Ev w F (fun x => M₁ x * M x) (tc + t₁) (wc + w₁) (sc + s₁) := by
  obtain ⟨TA, _, _, layA, cA, hcA, htA, hwA, hdA⟩ := h
  obtain ⟨TB, _, _, cB, hcB, htB, hwB, hdB⟩ := h₁
  have hT := Transfers.post_res Sum.inl layA F hcA hcB
  rw [selOpG_mul] at hT
  refine ⟨TA ⊕ TB, inferInstance, inferInstance, layA.mapT Sum.inl Sum.inl_injective, _, hT, ?_,
    ?_, (hdA.map _).seq (hdB.map _)⟩
  · simp only [Circ.tcount_seq, Circ.tcount_map]
    push_cast
    linarith
  · rw [Fintype.card_sum]
    push_cast
    linarith

/-- **Two resource-free steps in sequence.** -/
@[irreducible] noncomputable def LFree.seq {MA MB : Bits Lw → Op X} {ta wa sa tb wb sb : ℝ} (hA : LFree Lw X MA ta wa sa)
    (hB : LFree Lw X MB tb wb sb) :
    LFree Lw X (fun x => MB x * MA x) (ta + tb) (wa + wb) (sa + sb) := by
  obtain ⟨TA, _, _, cA, hcA, htA, hwA, hdA⟩ := hA
  obtain ⟨TB, _, _, cB, hcB, htB, hwB, hdB⟩ := hB
  refine ⟨TA ⊕ TB, inferInstance, inferInstance,
    (cA.map (Sum.map id Sum.inl)).seq (cB.map (Sum.map id Sum.inr)), ?_, ?_, ?_,
    (hdA.map _).seq (hdB.map _)⟩
  · have h1 := Transfers.map
      (injective_mapInl : Function.Injective (Sum.map id Sum.inl : (Lw ⊕ X) ⊕ TA →
        (Lw ⊕ X) ⊕ (TA ⊕ TB))) hcA
    have h2 := Transfers.map
      (injective_mapInr : Function.Injective (Sum.map id Sum.inr : (Lw ⊕ X) ⊕ TB →
        (Lw ⊕ X) ⊕ (TA ⊕ TB))) hcB
    rw [ResLayoutG.cleanEmb_map Sum.inl Sum.inl_injective] at h1
    rw [ResLayoutG.cleanEmb_map Sum.inr Sum.inr_injective] at h2
    have := Transfers.seq h1 h2
    rwa [selOpG_mul] at this
  · simp only [Circ.tcount_seq, Circ.tcount_map]
    push_cast
    linarith
  · rw [Fintype.card_sum]
    push_cast
    linarith

/-- The empty step. -/
@[irreducible] noncomputable def LFree.one : LFree Lw X (fun _ => 1) 0 0 0 := by
  refine ⟨Empty, inferInstance, inferInstance, Circ.stop, ?_, by simp [Circ.tcount], by simp,
    Describes.stop⟩
  apply TransfersW.stop_one
  rw [selOpG_one, Matrix.mul_one]

/-! ### Resource-free steps from gate lists -/

/-- A gate list on the persistent wires whose operator is a label-first selection. -/
@[irreducible] noncomputable def LFree.ofGates (gs : List (Gate (Lw ⊕ X))) {M : Bits Lw → Op X}
    (hM : Circ.listOp gs = selOpG M) :
    LFree Lw X M ((gs.map Gate.cost).sum : ℝ) 0 gs.length := by
  refine ⟨Empty, inferInstance, inferInstance, Circ.ofList (gs.map (Gate.map Sum.inl)), ?_, ?_,
    by simp, by simpa using Describes.ofList (gs.map (Gate.map Sum.inl))⟩
  · have := transfers_persistent (T := Empty) gs
    rwa [hM] at this
  · rw [Circ.tcount_ofList, List.map_map]
    have : (Gate.cost ∘ Gate.map (Sum.inl : Lw ⊕ X → (Lw ⊕ X) ⊕ Empty)) = Gate.cost := by
      funext g; exact Gate.cost_map _ g
    rw [this]

/-- A gate list on the remaining wires only. -/
@[irreducible] noncomputable def LFree.ofGatesX (gs : List (Gate X)) :
    LFree Lw X (fun _ => Circ.listOp gs) ((gs.map Gate.cost).sum : ℝ) 0 gs.length := by
  have h := LFree.ofGates (Lw := Lw) (gs.map (Gate.map Sum.inr)) (M := fun _ => Circ.listOp gs)
    (by rw [Circ.listOp_map Sum.inr_injective, selOpG_const])
  rw [List.map_map, List.length_map] at h
  have : (Gate.cost ∘ Gate.map (Sum.inr : X → Lw ⊕ X)) = Gate.cost := by
    funext g; exact Gate.cost_map _ g
  rwa [this] at h


/-! ### Transport along maps of the remaining wires -/

/-- **Spectator wires**: a consumer on `Lw ⊕ X'` placed along an injective `g : X' → X`. -/
@[irreducible] noncomputable def LCons.mapX {X' : Type} [Fintype X'] [DecidableEq X'] (g : X' → X)
    (hg : Function.Injective g) {M : Bits Lw → Op X'} {tc wc sc : ℝ}
    (h : LCons Lw X' Ev w F M tc wc sc) :
    LCons Lw X Ev w F (fun x => liftOp g (M x)) tc wc sc := by
  obtain ⟨T, _, _, lay, c, hc, ht, hw, hd⟩ := h
  have hf : Function.Injective (Sum.map id g : Lw ⊕ X' → Lw ⊕ X) :=
    Sum.map_injective.2 ⟨Function.injective_id, hg⟩
  have h1 := Transfers.spectator_res (Sum.map id g) hf Sum.inl lay F hc
  rw [liftOp_sumMap_selOpG hg] at h1
  refine ⟨T, inferInstance, inferInstance, lay, _, h1, ?_, hw, hd.map _⟩
  rw [Circ.tcount_map]
  exact ht

/-- Spectator wires for resource-free steps. -/
@[irreducible] noncomputable def LFree.mapX {X' : Type} [Fintype X'] [DecidableEq X'] (g : X' → X)
    (hg : Function.Injective g) {M : Bits Lw → Op X'} {tc wc sc : ℝ}
    (h : LFree Lw X' M tc wc sc) :
    LFree Lw X (fun x => liftOp g (M x)) tc wc sc := by
  obtain ⟨T, _, _, c, hc, ht, hw, hd⟩ := h
  have hf : Function.Injective (Sum.map id g : Lw ⊕ X' → Lw ⊕ X) :=
    Sum.map_injective.2 ⟨Function.injective_id, hg⟩
  have hc' : Transfers c ((1 : Op ((Lw ⊕ X') ⊕ T)) * cleanEmb (Lw ⊕ X') T)
      (cleanEmb (Lw ⊕ X') T) (selOpG M) := by rwa [Matrix.one_mul]
  have h1 := Transfers.spectator (Sum.map id g) hf hc'
  rw [liftOp_one (Sum.map_injective.2 ⟨hf, Function.injective_id⟩), Matrix.one_mul,
    liftOp_sumMap_selOpG hg] at h1
  refine ⟨T, inferInstance, inferInstance, _, h1, ?_, hw, hd.map _⟩
  rw [Circ.tcount_map]
  exact ht

/-! ### Relabelling the label wires -/

omit [Fintype X] [DecidableEq X] in
/-- Transport of a selection along an equivalence of its label wires. -/
lemma liftOp_sumMapL_selOpG {Lw' : Type} [Fintype Lw'] [DecidableEq Lw'] [Fintype X]
    [DecidableEq X] (e : Lw ≃ Lw') (N : Bits Lw → Op X) :
    liftOp (Sum.map e id) (selOpG N) = selOpG fun x : Bits Lw' => N (x ∘ e) := by
  have hF : Function.Injective (Sum.map e id : Lw ⊕ X → Lw' ⊕ X) :=
    Sum.map_injective.2 ⟨e.injective, Function.injective_id⟩
  have hS : Function.Surjective (Sum.map e id : Lw ⊕ X → Lw' ⊕ X) := by
    rintro (a | a)
    · exact ⟨.inl (e.symm a), by simp⟩
    · exact ⟨.inr a, rfl⟩
  ext z z'
  rw [liftOp_apply hF]
  have hag : AgreeOff (Sum.map e id) z z' := by
    intro v hv
    exact absurd (hS v) hv
  rw [if_pos hag]
  simp only [selOpG, Matrix.of_apply]
  have e1 : ∀ y : Bits (Lw' ⊕ X), (y ∘ Sum.map e id) ∘ Sum.inl = (y ∘ Sum.inl) ∘ e :=
    fun y => rfl
  have e2 : ∀ y : Bits (Lw' ⊕ X), (y ∘ Sum.map e id) ∘ Sum.inr = y ∘ Sum.inr := fun y => rfl
  rw [e1, e1, e2, e2]
  by_cases h : z ∘ Sum.inl = z' ∘ Sum.inl
  · rw [if_pos (by rw [h]), if_pos h]
  · rw [if_neg (fun h' => h ?_), if_neg h]
    funext v
    have := congrFun h' (e.symm v)
    simpa using this

/-- **Relabelling** a consumer along an equivalence of its label wires. -/
@[irreducible] noncomputable def LCons.relabel {Lw' : Type} [Fintype Lw'] [DecidableEq Lw'] (e : Lw ≃ Lw')
    {M : Bits Lw → Op X} {tc wc sc : ℝ} (h : LCons Lw X Ev w F M tc wc sc) :
    LCons Lw' X Ev w (fun x => F (x ∘ e)) (fun x => M (x ∘ e)) tc wc sc := by
  obtain ⟨T, _, _, lay, c, hc, ht, hw, hd⟩ := h
  have hf : Function.Injective (Sum.map e id : Lw ⊕ X → Lw' ⊕ X) :=
    Sum.map_injective.2 ⟨e.injective, Function.injective_id⟩
  have h1 := Transfers.spectator_res (Sum.map e (id : X → X)) hf
    (Sum.inl : Lw → Lw ⊕ X) lay F hc
  rw [liftOp_sumMapL_selOpG] at h1
  refine ⟨T, inferInstance, inferInstance, lay,
    c.map (Sum.map (Sum.map e (id : X → X)) (id : T → T)), ?_, ?_, hw, hd.map _⟩
  · have e1 : lay.resEmb (Sum.map e (id : X → X) ∘ (Sum.inl : Lw → Lw ⊕ X)) F =
        lay.resEmb (Sum.inl : Lw' → Lw' ⊕ X) (fun x => F (x ∘ e)) := rfl
    rwa [e1] at h1
  · rw [Circ.tcount_map]
    exact ht

/-- Relabelling a resource-free step along an equivalence of its label wires. -/
@[irreducible] noncomputable def LFree.relabel {Lw' : Type} [Fintype Lw'] [DecidableEq Lw'] (e : Lw ≃ Lw')
    {M : Bits Lw → Op X} {tc wc sc : ℝ} (h : LFree Lw X M tc wc sc) :
    LFree Lw' X (fun x => M (x ∘ e)) tc wc sc := by
  obtain ⟨T, _, _, c, hc, ht, hw, hd⟩ := h
  have hf : Function.Injective (Sum.map e id : Lw ⊕ X → Lw' ⊕ X) :=
    Sum.map_injective.2 ⟨e.injective, Function.injective_id⟩
  have hc' : Transfers c ((1 : Op ((Lw ⊕ X) ⊕ T)) * cleanEmb (Lw ⊕ X) T)
      (cleanEmb (Lw ⊕ X) T) (selOpG M) := by rwa [Matrix.one_mul]
  have h1 := Transfers.spectator (Sum.map e (id : X → X)) hf hc'
  rw [liftOp_one (Sum.map_injective.2 ⟨hf, Function.injective_id⟩), Matrix.one_mul,
    liftOp_sumMapL_selOpG] at h1
  refine ⟨T, inferInstance, inferInstance,
    c.map (Sum.map (Sum.map e (id : X → X)) (id : T → T)), h1, ?_, hw, hd.map _⟩
  rw [Circ.tcount_map]
  exact ht

/-! ### Reindexing events -/

/-- Reindexing the events along an equivalence whose widths agree. -/
@[irreducible] noncomputable def LCons.reidx {Ev' : Type} [Fintype Ev'] [DecidableEq Ev'] {w' : Ev' → ℕ} (e : Ev' ≃ Ev)
    (hw : ∀ f, w' f = w (e f)) {M : Bits Lw → Op X} {tc wc sc : ℝ}
    (h : LCons Lw X Ev w F M tc wc sc) :
    LCons Lw X Ev' w' (ResLayoutG.castF e hw F) M tc wc sc := by
  obtain ⟨T, _, _, lay, c, hc, ht, hwd, hd⟩ := h
  refine ⟨T, inferInstance, inferInstance, lay.reidx e w' hw, c, ?_, ht, ?_, hd⟩
  · rw [ResLayoutG.resEmb_reidx]
    exact hc
  · have : (∑ f, (4 * w' f : ℝ)) = ∑ e, (4 * w e : ℝ) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hw]
    linarith

/-! ### Sequences indexed by `Fin n` -/

/-- The time-ordered product: `f 0` acts first. -/
def tprod {α : Type*} [Monoid α] : (n : ℕ) → (Fin n → α) → α
  | 0, _ => 1
  | n + 1, f => tprod n (fun i => f i.succ) * f 0

lemma tprod_zero {α : Type*} [Monoid α] (f : Fin 0 → α) : tprod 0 f = 1 := rfl

lemma tprod_succ {α : Type*} [Monoid α] (n : ℕ) (f : Fin (n + 1) → α) :
    tprod (n + 1) f = tprod n (fun i => f i.succ) * f 0 := rfl

/-- Splitting `Fin (n+1) × E` into the first slot and the rest. -/
def finSuccProd (n : ℕ) (E : Type) : Fin (n + 1) × E ≃ E ⊕ (Fin n × E) where
  toFun p := Fin.cases (motive := fun _ => E ⊕ (Fin n × E)) (Sum.inl p.2)
    (fun j => Sum.inr (j, p.2)) p.1
  invFun s := Sum.elim (fun e => ((0 : Fin (n + 1)), e)) (fun q => (q.1.succ, q.2)) s
  left_inv := by
    rintro ⟨i, e⟩
    cases i using Fin.cases <;> rfl
  right_inv := by
    rintro (e | ⟨j, e⟩) <;> rfl

lemma finSuccProd_zero (n : ℕ) (E : Type) (e : E) :
    finSuccProd n E ((0 : Fin (n + 1)), e) = Sum.inl e := rfl

lemma finSuccProd_succ (n : ℕ) (E : Type) (j : Fin n) (e : E) :
    finSuccProd n E (j.succ, e) = Sum.inr (j, e) := rfl

/-- The width compatibility of `finSuccProd`. -/
lemma finSuccProd_w {E : Type} (n : ℕ) (w : E → ℕ) (p : Fin (n + 1) × E) :
    w p.2 = Sum.elim w (fun q : Fin n × E => w q.2) (finSuccProd n E p) := by
  obtain ⟨i, e⟩ := p
  cases i using Fin.cases <;> rfl

/-- **Consing a step to a sequence** (events `Fin (n+1) × E`). -/
@[irreducible] noncomputable def LCons.cons {E : Type} [Fintype E] [DecidableEq E] {wE : E → ℕ} {n : ℕ}
    {F₀ : Bits Lw → ∀ e, Matrix (Fin (wE e)) (Fin (wE e)) (ZMod 2)}
    {FR : Bits Lw → ∀ p : Fin n × E, Matrix (Fin (wE p.2)) (Fin (wE p.2)) (ZMod 2)}
    {M₀ MR : Bits Lw → Op X} {t₀ w₀ s₀ tR wR sR : ℝ}
    (h₀ : LCons Lw X E wE F₀ M₀ t₀ w₀ s₀)
    (hR : LCons Lw X (Fin n × E) (fun p => wE p.2) FR MR tR wR sR) :
    LCons Lw X (Fin (n + 1) × E) (fun p => wE p.2)
      (fun x p => Fin.cases (motive := fun i => Matrix (Fin (wE p.2)) (Fin (wE p.2)) (ZMod 2))
        (F₀ x p.2) (fun j => FR x (j, p.2)) p.1)
      (fun x => MR x * M₀ x) (t₀ + tR) (w₀ + wR) (s₀ + sR) := by
  have h := (LCons.seq h₀ hR).reidx (finSuccProd n E) (finSuccProd_w n wE)
  refine h.congrF ?_
  funext x p
  obtain ⟨i, e⟩ := p
  cases i using Fin.cases
  · ext a b
    simp only [ResLayoutG.castF, Matrix.submatrix_apply]
    rfl
  · ext a b
    simp only [ResLayoutG.castF, Matrix.submatrix_apply]
    rfl

/-- **A sequence of steps indexed by `Fin n`**, all with the same event type. -/
@[irreducible] noncomputable def LCons.ofFn {E : Type} [Fintype E] [DecidableEq E] {wE : E → ℕ} :
    ∀ (n : ℕ) (F : Fin n → Bits Lw → ∀ e, Matrix (Fin (wE e)) (Fin (wE e)) (ZMod 2))
      (M : Fin n → Bits Lw → Op X) (tc wc sc : Fin n → ℝ),
      (∀ i, LCons Lw X E wE (F i) (M i) (tc i) (wc i) (sc i)) →
      LCons Lw X (Fin n × E) (fun p => wE p.2) (fun x p => F p.1 x p.2)
        (fun x => tprod n fun i => M i x) (∑ i, tc i) (∑ i, wc i) (∑ i, sc i)
  | 0, F, M, tc, wc, sc, _ => by
    refine ⟨Empty, inferInstance, inferInstance,
      ⟨fun p _ => p.1.elim0, fun p _ => p.1.elim0, fun p => by
        rcases p with ⟨p, _⟩ | ⟨p, _⟩ <;> exact p.1.elim0⟩, Circ.stop, ?_, by simp [Circ.tcount],
      by simp, by simpa using (Describes.stop : Describes (Circ.stop : Circ ((Lw ⊕ X) ⊕ Empty)) 0)⟩
    apply TransfersW.stop_one
    show _ = cleanEmb (Lw ⊕ X) Empty * selOpG (fun _ : Bits Lw => (1 : Op X))
    rw [selOpG_one, Matrix.mul_one]
    unfold ResLayoutG.resEmb ResLayoutG.selMod ResLayoutG.bellGates
    have h1 : (Finset.univ.toList : List (Fin 0 × E)) = [] := by
      rw [Finset.toList_eq_nil, Finset.univ_eq_empty]
    rw [h1]
    simp only [List.flatMap_nil, Circ.listOp, Matrix.mul_one, Finset.univ_eq_empty,
      Finset.sum_empty, sgn]
    simp only [if_true]
    rw [mono_id_one, Matrix.one_mul]
  | n + 1, F, M, tc, wc, sc, h => by
    have hR := LCons.ofFn n (fun i => F i.succ) (fun i => M i.succ) (fun i => tc i.succ)
      (fun i => wc i.succ) (fun i => sc i.succ) (fun i => h i.succ)
    have hc := LCons.cons (h 0) hR
    rw [Fin.sum_univ_succ tc, Fin.sum_univ_succ wc, Fin.sum_univ_succ sc]
    refine (hc.congrM fun x => rfl).congrF ?_
    funext x p
    obtain ⟨i, e⟩ := p
    cases i using Fin.cases <;> rfl

end Node

end Graded
