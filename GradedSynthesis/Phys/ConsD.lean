import GradedSynthesis.Phys.Wrap

/-!
# Label-first consumers as data

The structures `LCons` and `LFree` carry circuit data, so
every consumer and every resource-free step of the construction is an explicit definition, and
`LCons.toD`, `LFree.toD` below are the identity on fields (no choice).

* `LConsD`, `LFreeD`: the structures (temporaries, layout, circuit, and the four
  properties as fields); `LConsD.toLCons`, `LCons.toD`, `LFree.toD`: conversions by fields.
* The consumer algebra on data, with the circuits of `Phys/Cons.lean` and `Phys/Wrap.lean`:
  `LConsD.weaken`, `congrM`, `congrF`, `seq`, `pre`, `post`, `mapX`, `relabel`, `reidx`, `cons`,
  `ofFn`, `computedR`, `computedL`.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Node

/-! ### The structures -/

/-- **A label-first consumer as data** (`LCons` with its witness). -/
structure LConsD (Lw X Ev : Type) [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
    [Fintype Ev] [DecidableEq Ev] (w : Ev → ℕ)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (M : Bits Lw → Op X)
    (tc wc sc : ℝ) : Type 1 where
  T : Type
  fT : Fintype T
  dT : DecidableEq T
  lay : ResLayoutG T Ev w
  c : Circ ((Lw ⊕ X) ⊕ T)
  tr : Transfers c (lay.resEmb Sum.inl F) (cleanEmb (Lw ⊕ X) T) (selOpG M)
  ht : (c.tcount : ℝ) ≤ tc
  hw : (Fintype.card T : ℝ) ≤ wc + ∑ e, (4 * w e : ℝ)
  hd : Describes c sc

attribute [instance] LConsD.fT LConsD.dT

/-- **A resource-free step as data** (`LFree` with its witness). -/
structure LFreeD (Lw X : Type) [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
    (M : Bits Lw → Op X) (tc wc sc : ℝ) : Type 1 where
  T : Type
  fT : Fintype T
  dT : DecidableEq T
  c : Circ ((Lw ⊕ X) ⊕ T)
  tr : Transfers c (cleanEmb (Lw ⊕ X) T) (cleanEmb (Lw ⊕ X) T) (selOpG M)
  ht : (c.tcount : ℝ) ≤ tc
  hw : (Fintype.card T : ℝ) ≤ wc
  hd : Describes c sc

attribute [instance] LFreeD.fT LFreeD.dT

variable {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
variable {Ev : Type} [Fintype Ev] [DecidableEq Ev] {w : Ev → ℕ}
  {F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)}

/-- The statement of a consumer datum. -/
def LConsD.toLCons {M : Bits Lw → Op X} {tc wc sc : ℝ} (d : LConsD Lw X Ev w F M tc wc sc) :
    LCons Lw X Ev w F M tc wc sc :=
  ⟨d.T, d.fT, d.dT, d.lay, d.c, d.tr, d.ht, d.hw, d.hd⟩

/-- The statement of a resource-free datum. -/
def LFreeD.toLFree {M : Bits Lw → Op X} {tc wc sc : ℝ} (d : LFreeD Lw X M tc wc sc) :
    LFree Lw X M tc wc sc :=
  ⟨d.T, d.fT, d.dT, d.c, d.tr, d.ht, d.hw, d.hd⟩

lemma LCons.nonempty {M : Bits Lw → Op X} {tc wc sc : ℝ} (h : LCons Lw X Ev w F M tc wc sc) :
    Nonempty (LConsD Lw X Ev w F M tc wc sc) := by
  obtain ⟨T, i1, i2, lay, c, hc, h1, h2, h3⟩ := h
  exact ⟨⟨T, i1, i2, lay, c, hc, h1, h2, h3⟩⟩

lemma LFree.nonempty {M : Bits Lw → Op X} {tc wc sc : ℝ} (h : LFree Lw X M tc wc sc) :
    Nonempty (LFreeD Lw X M tc wc sc) := by
  obtain ⟨T, i1, i2, c, hc, h1, h2, h3⟩ := h
  exact ⟨⟨T, i1, i2, c, hc, h1, h2, h3⟩⟩

/-- **A consumer as a datum of this file**; the conversion is the identity on fields. -/
def LCons.toD {M : Bits Lw → Op X} {tc wc sc : ℝ}
    (h : LCons Lw X Ev w F M tc wc sc) : LConsD Lw X Ev w F M tc wc sc :=
  ⟨h.T, h.fT, h.dT, h.lay, h.c, h.tr, h.ht, h.hw, h.hd⟩

/-- A resource-free step as a datum of this file (the identity on fields). -/
def LFree.toD {M : Bits Lw → Op X} {tc wc sc : ℝ} (h : LFree Lw X M tc wc sc) :
    LFreeD Lw X M tc wc sc :=
  ⟨h.T, h.fT, h.dT, h.c, h.tr, h.ht, h.hw, h.hd⟩

/-! ### Congruences -/

/-- Weakening the bounds (same circuit). -/
noncomputable def LConsD.weaken {M : Bits Lw → Op X} {tc wc sc tc' wc' sc' : ℝ}
    (h : LConsD Lw X Ev w F M tc wc sc)
    (ht : tc ≤ tc') (hw : wc ≤ wc') (hs : sc ≤ sc') : LConsD Lw X Ev w F M tc' wc' sc' :=
  ⟨h.T, h.fT, h.dT, h.lay, h.c, h.tr, h.ht.trans ht, h.hw.trans (by linarith), h.hd.mono hs⟩

/-- Rewriting the logical operator (same circuit). -/
noncomputable def LConsD.congrM {M M' : Bits Lw → Op X} {tc wc sc : ℝ}
    (h : LConsD Lw X Ev w F M tc wc sc) (hM : ∀ x, M x = M' x) : LConsD Lw X Ev w F M' tc wc sc :=
  ⟨h.T, h.fT, h.dT, h.lay, h.c,
    by rw [show M' = M from funext fun x => (hM x).symm]; exact h.tr, h.ht, h.hw, h.hd⟩

/-- Rewriting the coefficients (same circuit). -/
noncomputable def LConsD.congrF {F' : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)}
    {M : Bits Lw → Op X} {tc wc sc : ℝ} (h : LConsD Lw X Ev w F M tc wc sc) (hF : F = F') :
    LConsD Lw X Ev w F' M tc wc sc :=
  ⟨h.T, h.fT, h.dT, h.lay, h.c, by rw [← hF]; exact h.tr, h.ht, h.hw, h.hd⟩

lemma LConsD.congrM_c {M M' : Bits Lw → Op X} {tc wc sc : ℝ}
    (h : LConsD Lw X Ev w F M tc wc sc) (hM : ∀ x, M x = M' x) : (h.congrM hM).c = h.c := rfl

lemma LConsD.weaken_c {M : Bits Lw → Op X} {tc wc sc tc' wc' sc' : ℝ}
    (h : LConsD Lw X Ev w F M tc wc sc) (ht : tc ≤ tc') (hw : wc ≤ wc') (hs : sc ≤ sc') :
    (h.weaken ht hw hs).c = h.c := rfl

/-! ### Sequencing -/

/-- **Two consumers in sequence** (the circuit of `LCons.seq`). -/
noncomputable def LConsD.seq {EvA EvB : Type} [Fintype EvA] [DecidableEq EvA] [Fintype EvB]
    [DecidableEq EvB] {wA : EvA → ℕ} {wB : EvB → ℕ}
    {FA : Bits Lw → ∀ e, Matrix (Fin (wA e)) (Fin (wA e)) (ZMod 2)}
    {FB : Bits Lw → ∀ e, Matrix (Fin (wB e)) (Fin (wB e)) (ZMod 2)}
    {MA MB : Bits Lw → Op X} {ta wa sa tb wb sb : ℝ}
    (hA : LConsD Lw X EvA wA FA MA ta wa sa) (hB : LConsD Lw X EvB wB FB MB tb wb sb) :
    LConsD Lw X (EvA ⊕ EvB) (Sum.elim wA wB) (ResLayoutG.sumF FA FB) (fun x => MB x * MA x)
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

/-- **A resource-free step before a consumer** (the step is chosen from its statement). -/
noncomputable def LConsD.pre {M₀ M : Bits Lw → Op X} {t₀ w₀ s₀ tc wc sc : ℝ}
    (h₀ : LFree Lw X M₀ t₀ w₀ s₀) (h : LConsD Lw X Ev w F M tc wc sc) :
    LConsD Lw X Ev w F (fun x => M x * M₀ x) (t₀ + tc) (w₀ + wc) (s₀ + sc) := by
  obtain ⟨TA, _, _, cA, hcA, htA, hwA, hdA⟩ := LFree.toD h₀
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

/-- **A resource-free step after a consumer** (the step is chosen from its statement). -/
noncomputable def LConsD.post {M M₁ : Bits Lw → Op X} {tc wc sc t₁ w₁ s₁ : ℝ}
    (h : LConsD Lw X Ev w F M tc wc sc) (h₁ : LFree Lw X M₁ t₁ w₁ s₁) :
    LConsD Lw X Ev w F (fun x => M₁ x * M x) (tc + t₁) (wc + w₁) (sc + s₁) := by
  obtain ⟨TA, _, _, layA, cA, hcA, htA, hwA, hdA⟩ := h
  obtain ⟨TB, _, _, cB, hcB, htB, hwB, hdB⟩ := LFree.toD h₁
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

/-! ### Transport along maps of the remaining wires -/

/-- **Spectator wires** (the circuit of `LCons.mapX`). -/
noncomputable def LConsD.mapX {X' : Type} [Fintype X'] [DecidableEq X'] (g : X' → X)
    (hg : Function.Injective g) {M : Bits Lw → Op X'} {tc wc sc : ℝ}
    (h : LConsD Lw X' Ev w F M tc wc sc) :
    LConsD Lw X Ev w F (fun x => liftOp g (M x)) tc wc sc := by
  obtain ⟨T, _, _, lay, c, hc, ht, hw, hd⟩ := h
  have hf : Function.Injective (Sum.map id g : Lw ⊕ X' → Lw ⊕ X) :=
    Sum.map_injective.2 ⟨Function.injective_id, hg⟩
  have h1 := Transfers.spectator_res (Sum.map id g) hf Sum.inl lay F hc
  rw [liftOp_sumMap_selOpG hg] at h1
  refine ⟨T, inferInstance, inferInstance, lay, _, h1, ?_, hw, hd.map _⟩
  rw [Circ.tcount_map]
  exact ht

/-! ### Relabelling the label wires -/

/-- **Relabelling** a consumer along an equivalence of its label wires. -/
noncomputable def LConsD.relabel {Lw' : Type} [Fintype Lw'] [DecidableEq Lw'] (e : Lw ≃ Lw')
    {M : Bits Lw → Op X} {tc wc sc : ℝ} (h : LConsD Lw X Ev w F M tc wc sc) :
    LConsD Lw' X Ev w (fun x => F (x ∘ e)) (fun x => M (x ∘ e)) tc wc sc := by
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

/-! ### Reindexing events -/

/-- Reindexing the events (same circuit). -/
noncomputable def LConsD.reidx {Ev' : Type} [Fintype Ev'] [DecidableEq Ev'] {w' : Ev' → ℕ}
    (e : Ev' ≃ Ev) (hw : ∀ f, w' f = w (e f)) {M : Bits Lw → Op X} {tc wc sc : ℝ}
    (h : LConsD Lw X Ev w F M tc wc sc) :
    LConsD Lw X Ev' w' (ResLayoutG.castF e hw F) M tc wc sc := by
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

/-- **Consing a step to a sequence** (events `Fin (n+1) × E`). -/
noncomputable def LConsD.cons {E : Type} [Fintype E] [DecidableEq E] {wE : E → ℕ} {n : ℕ}
    {F₀ : Bits Lw → ∀ e, Matrix (Fin (wE e)) (Fin (wE e)) (ZMod 2)}
    {FR : Bits Lw → ∀ p : Fin n × E, Matrix (Fin (wE p.2)) (Fin (wE p.2)) (ZMod 2)}
    {M₀ MR : Bits Lw → Op X} {t₀ w₀ s₀ tR wR sR : ℝ}
    (h₀ : LConsD Lw X E wE F₀ M₀ t₀ w₀ s₀)
    (hR : LConsD Lw X (Fin n × E) (fun p => wE p.2) FR MR tR wR sR) :
    LConsD Lw X (Fin (n + 1) × E) (fun p => wE p.2)
      (fun x p => Fin.cases (motive := fun _ => Matrix (Fin (wE p.2)) (Fin (wE p.2)) (ZMod 2))
        (F₀ x p.2) (fun j => FR x (j, p.2)) p.1)
      (fun x => MR x * M₀ x) (t₀ + tR) (w₀ + wR) (s₀ + sR) :=
  ((LConsD.seq h₀ hR).reidx (finSuccProd n E) (finSuccProd_w n wE)).congrF (by
    funext x p
    obtain ⟨i, e⟩ := p
    cases i using Fin.cases
    · ext a b
      simp only [ResLayoutG.castF, Matrix.submatrix_apply]
      rfl
    · ext a b
      simp only [ResLayoutG.castF, Matrix.submatrix_apply]
      rfl)

/-- **A sequence of steps indexed by `Fin n`** (the circuit of `LCons.ofFn`). -/
noncomputable def LConsD.ofFn {E : Type} [Fintype E] [DecidableEq E] {wE : E → ℕ} :
    ∀ (n : ℕ) (F : Fin n → Bits Lw → ∀ e, Matrix (Fin (wE e)) (Fin (wE e)) (ZMod 2))
      (M : Fin n → Bits Lw → Op X) (tc wc sc : Fin n → ℝ),
      (∀ i, LConsD Lw X E wE (F i) (M i) (tc i) (wc i) (sc i)) →
      LConsD Lw X (Fin n × E) (fun p => wE p.2) (fun x p => F p.1 x p.2)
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
  | n + 1, F, M, tc, wc, sc, h =>
    let hR := LConsD.ofFn n (fun i => F i.succ) (fun i => M i.succ) (fun i => tc i.succ)
      (fun i => wc i.succ) (fun i => sc i.succ) (fun i => h i.succ)
    let hc := LConsD.cons (h 0) hR
    have e1 : tc 0 + ∑ i : Fin n, tc i.succ = ∑ i, tc i := (Fin.sum_univ_succ tc).symm
    have e2 : wc 0 + ∑ i : Fin n, wc i.succ = ∑ i, wc i := (Fin.sum_univ_succ wc).symm
    have e3 : sc 0 + ∑ i : Fin n, sc i.succ = ∑ i, sc i := (Fin.sum_univ_succ sc).symm
    ((hc.congrM fun x => rfl).congrF (by
      funext x p
      obtain ⟨i, e⟩ := p
      cases i using Fin.cases <;> rfl)).weaken e1.le e2.le e3.le

/-! ### Computed wires -/

variable {K S : Type} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]

/-- **Computed wires joining the remaining wires** (the circuit of `LCons.computedR`). -/
noncomputable def LConsD.computedR (comp : List (Gate ((Lw ⊕ X) ⊕ (K ⊕ S))))
    (hcl : ∀ g ∈ comp, Circ.Classical g) (g : Bits Lw → Bits X → Bits K)
    (hP : ∀ (z : Bits ((Lw ⊕ X) ⊕ (K ⊕ S))) (v : Lw ⊕ X), Circ.listFn comp z (.inl v) = z (.inl v))
    (hK : ∀ y : Bits (Lw ⊕ X), Circ.listFn comp (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (g (y ∘ Sum.inl) (y ∘ Sum.inr)) fun _ => false))
    {F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)}
    {W : Bits Lw → Bits K → Op X} {tc wc sc : ℝ}
    (h : LConsD Lw (K ⊕ X) Ev w F (fun x => selOpG (W x)) tc wc sc)
    (hW : ∀ x k r r', W x k r r' ≠ 0 → g x r = g x r') :
    LConsD Lw X Ev w F (fun x => Matrix.of fun r r' => W x (g x r) r r')
      (tc + 2 * ((comp.map Gate.cost).sum : ℝ)) (wc + Fintype.card K + Fintype.card S)
      (sc + 2 * comp.length) := by
  obtain ⟨T, _, _, lay, c, hc, ht, hwd, hd⟩ := h
  set g' : Bits (Lw ⊕ X) → Bits K := fun y => g (y ∘ Sum.inl) (y ∘ Sum.inr) with hg'
  -- step A: the computation
  have hA : Transfers (Circ.ofList (comp.map (Gate.map (psiW (T := T)))))
      ((lay.mapT (Sum.inr : T → (K ⊕ S) ⊕ T) Sum.inr_injective).resEmb (Sum.inl : Lw → Lw ⊕ X) F)
      (bemb (zeroExt (phiR (S := S) (T := T))) * lay.resEmb (Sum.inl : Lw → Lw ⊕ (K ⊕ X)) F *
        bemb (loadR g)) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, resEmb_mapT_inr_eq, phiR_resEmb]
    simp only [← Matrix.mul_assoc]
    rw [listOp_comp_psi comp hcl, mono_perm_comm_mono_id]
    · rw [Matrix.mul_assoc (mono id _), ← listOp_comp_psi comp hcl, Circ.listOp_map psiW_injective,
        liftOp_comm psiW_injective (Sum.inr_injective.comp Sum.inr_injective)
          (by rintro (a | a) b <;> simp [psiW])]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Circ.listOp_map psiW_injective,
        comp_mul_clean comp hcl g' (fun y => hK y), ← Matrix.mul_assoc]
    · intro z
      congr 1
      · funext l
        show Function.extend psiW _ z (Sum.inl (Sum.inl l)) = z (Sum.inl (Sum.inl l))
        rw [extend_psi_inl, hP]
        rfl
      · funext t
        show Function.extend psiW _ z (Sum.inr (Sum.inr t)) = z (Sum.inr (Sum.inr t))
        rw [extend_psi_inr_inr]
  -- step B: the consumer on the loaded wires
  have hB := TransfersW.mul_right (Transfers.map (phiR_injective (S := S)) hc)
    (N := bemb (loadR g)) (N' := bemb (loadR g))
    (Y := selOpG fun x => Matrix.of fun r r' => W x (g x r) r r') (compatR g W hW)
  -- step C: the uncomputation
  have hC : Transfers (Circ.ofList (comp.reverse.map (Gate.map (psiW (T := T)))))
      (bemb (zeroExt (phiR (S := S) (T := T))) * cleanEmb (Lw ⊕ (K ⊕ X)) T * bemb (loadR g))
      (cleanEmb (Lw ⊕ X) ((K ⊕ S) ⊕ T)) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, phiR_clean_load g]
    exact uncomp_mul_loaded comp hcl g' (fun y => hK y)
  have hAll := Transfers.seq hA (Transfers.seq hB hC)
  rw [Matrix.one_mul, Matrix.mul_one] at hAll
  refine ⟨(K ⊕ S) ⊕ T, inferInstance, inferInstance,
    lay.mapT (Sum.inr : T → (K ⊕ S) ⊕ T) Sum.inr_injective, _, hAll, ?_, ?_,
    ((Describes.ofList _).seq ((hd.map _).seq (Describes.ofList _))).mono ?_⟩
  · simp only [Circ.tcount_seq, Circ.tcount_map, Circ.tcount_ofList, List.map_map]
    have e1 : (Gate.cost ∘ Gate.map (psiW (Lw := Lw) (X := X) (K := K) (S := S) (T := T))) =
        Gate.cost := by
      funext g; exact Gate.cost_map _ g
    rw [e1, List.map_reverse, List.sum_reverse]
    push_cast
    linarith
  · rw [Fintype.card_sum, Fintype.card_sum]
    push_cast
    linarith
  · simp only [List.length_map, List.length_reverse]
    linarith

/-- **Computed wires joining the label** (the circuit of `LCons.computedL`). -/
noncomputable def LConsD.computedL (comp : List (Gate ((Lw ⊕ X) ⊕ (K ⊕ S))))
    (hcl : ∀ g ∈ comp, Circ.Classical g) (g : Bits Lw → Bits K)
    (hP : ∀ (z : Bits ((Lw ⊕ X) ⊕ (K ⊕ S))) (v : Lw ⊕ X), Circ.listFn comp z (.inl v) = z (.inl v))
    (hK : ∀ y : Bits (Lw ⊕ X), Circ.listFn comp (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (g (y ∘ Sum.inl)) fun _ => false))
    {F' : Bits (Lw ⊕ K) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)}
    {M' : Bits (Lw ⊕ K) → Op X} {tc wc sc : ℝ}
    (h : LConsD (Lw ⊕ K) X Ev w F' M' tc wc sc) :
    LConsD Lw X Ev w (fun x => F' (Sum.elim x (g x))) (fun x => M' (Sum.elim x (g x)))
      (tc + 2 * ((comp.map Gate.cost).sum : ℝ)) (wc + Fintype.card K + Fintype.card S)
      (sc + 2 * comp.length) := by
  obtain ⟨T, _, _, lay, c, hc, ht, hwd, hd⟩ := h
  set g' : Bits (Lw ⊕ X) → Bits K := fun y => g (y ∘ Sum.inl) with hg'
  -- step A: the computation
  have hA : Transfers (Circ.ofList (comp.map (Gate.map (psiW (T := T)))))
      ((lay.mapT (Sum.inr : T → (K ⊕ S) ⊕ T) Sum.inr_injective).resEmb (Sum.inl : Lw → Lw ⊕ X)
        (fun x => F' (Sum.elim x (g x))))
      (bemb (zeroExt (phiL (S := S) (T := T))) *
        lay.resEmb (Sum.inl : Lw ⊕ K → (Lw ⊕ K) ⊕ X) F' * bemb (loadL g)) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, resEmb_mapT_inr_eq, phiL_resEmb]
    simp only [← Matrix.mul_assoc]
    rw [listOp_comp_psi comp hcl, mono_perm_comm_mono_id]
    · rw [Matrix.mul_assoc (mono id _), ← listOp_comp_psi comp hcl, Circ.listOp_map psiW_injective,
        liftOp_comm psiW_injective (Sum.inr_injective.comp Sum.inr_injective)
          (by rintro (a | a) b <;> simp [psiW])]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Circ.listOp_map psiW_injective,
        comp_mul_clean comp hcl g' (fun y => hK y)]
      simp only [Matrix.mul_assoc]
      symm
      apply mono_id_mul_congr_supp
      intro z y hne
      rw [Matrix.mul_apply] at hne
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 : liftOp (Sum.inr ∘ Sum.inr : T → (Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T))
          (Circ.listOp lay.bellT) z u ≠ 0 := left_ne_zero_of_mul hu
      have h2 : (bemb fun y => loaded (S := S) (T := T) (g' y) y) u y ≠ 0 :=
        right_ne_zero_of_mul hu
      rw [bemb_apply] at h2
      have hu' : u = loaded (S := S) (T := T) (g' y) y := by
        by_contra hc'; exact h2 (if_neg hc')
      rw [liftOp_apply (Sum.inr_injective.comp Sum.inr_injective)] at h1
      have hag : AgreeOff (Sum.inr ∘ Sum.inr : T → (Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)) z u := by
        by_contra hc'; exact h1 (if_neg hc')
      have hl : ∀ l, z (.inl (.inl l)) = y (.inl l) := by
        intro l
        rw [hag (.inl (.inl l)) (by rintro ⟨t, ht⟩; cases ht), hu']
        rfl
      have hk : ∀ k, z (.inr (.inl (.inl k))) = g (y ∘ Sum.inl) k := by
        intro k
        rw [hag (.inr (.inl (.inl k))) (by rintro ⟨t, ht⟩; cases ht), hu']
        rfl
      have hzl : z ∘ Sum.inl ∘ Sum.inl = y ∘ Sum.inl := funext hl
      congr 1
      funext v
      rcases v with l | k
      · rfl
      · show z (.inr (.inl (.inl k))) = g (z ∘ Sum.inl ∘ Sum.inl) k
        rw [hk, hzl]
    · intro z
      congr 1
      · funext l
        show Function.extend psiW _ z (Sum.inl (Sum.inl l)) = z (Sum.inl (Sum.inl l))
        rw [extend_psi_inl, hP]
        rfl
      · funext t
        show Function.extend psiW _ z (Sum.inr (Sum.inr t)) = z (Sum.inr (Sum.inr t))
        rw [extend_psi_inr_inr]
  -- step B: the consumer on the loaded wires
  have hB := TransfersW.mul_right (Transfers.map (phiL_injective (S := S)) hc)
    (N := bemb (loadL g)) (N' := bemb (loadL g))
    (Y := selOpG fun x => M' (Sum.elim x (g x))) (compatL g M')
  -- step C: the uncomputation
  have hC : Transfers (Circ.ofList (comp.reverse.map (Gate.map (psiW (T := T)))))
      (bemb (zeroExt (phiL (S := S) (T := T))) * cleanEmb ((Lw ⊕ K) ⊕ X) T * bemb (loadL g))
      (cleanEmb (Lw ⊕ X) ((K ⊕ S) ⊕ T)) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, phiL_clean_load g]
    exact uncomp_mul_loaded comp hcl g' (fun y => hK y)
  have hAll := Transfers.seq hA (Transfers.seq hB hC)
  rw [Matrix.one_mul, Matrix.mul_one] at hAll
  refine ⟨(K ⊕ S) ⊕ T, inferInstance, inferInstance,
    lay.mapT (Sum.inr : T → (K ⊕ S) ⊕ T) Sum.inr_injective, _, hAll, ?_, ?_,
    ((Describes.ofList _).seq ((hd.map _).seq (Describes.ofList _))).mono ?_⟩
  · simp only [Circ.tcount_seq, Circ.tcount_map, Circ.tcount_ofList, List.map_map]
    have e1 : (Gate.cost ∘ Gate.map (psiW (Lw := Lw) (X := X) (K := K) (S := S) (T := T))) =
        Gate.cost := by
      funext g; exact Gate.cost_map _ g
    rw [e1, List.map_reverse, List.sum_reverse]
    push_cast
    linarith
  · rw [Fintype.card_sum, Fintype.card_sum]
    push_cast
    linarith
  · simp only [List.length_map, List.length_reverse]
    linarith

end Node

end Graded
