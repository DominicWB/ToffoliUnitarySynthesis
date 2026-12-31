import GradedSynthesis.Supply.Feed

/-!
# Two triples of identical data: six slots for three calls (Section 6.3)

For one terminal colour the supply runs with two triples (`H = 2`) that carry the same data,
`F x p c = f x p` (`twin f`). The selection label is the outer label together with the entry
indicators (`labS`, on `L + q²` wires), and the selected matrix is
`QS f (x, P) = Σ_p P_p · blockQ (f x p)`; on one-hot indicators of the entry `s` it is the matrix
of the phase state (157) of `f x s`.

* `zquad_QS`, `destPh_twin`: the destination phase is the sum of the six phases `Q_{QS f}(y_{c,d})`.
* `twin_slots`: **the supply's output is six pending phase states** of the same label-selected
  matrix on the six distinct `2w`-qubit slots `yW c d`, in the nested form
  `P₀₀ (P₁₀ (P₀₁ (P₁₁ (P₀₂ (P₁₂ E)))))` with `P_{cd} = selQ labS (yW c d) (QS f) · H_{yW c d}`
  (`pendS`): call `d` consumes the pair `(0, d), (1, d)`.
* `records_twin`, `records_twin_feed`: the supply's records with this output, for any measured
  joint phase and for the joint phase consumed from a parent.
* `three_calls`: **three calls, each consuming its pair, after any supplier of the six slots.**
  The record list is the supplier's list refined by the three calls' lists; the pending states of
  the later calls are preserved, the coherent labels and data are arbitrary, and the three calls
  may differ (so the leaf addresses and modes may change between calls). The hypotheses are
  explicit: each call's own record theorem for its admissible inputs (`hcall`), the commutation of
  each call's output operator with the pending states of the later calls (`hc01`, `hc02`, `hc12`),
  and admissibility of the three intermediate inputs (`hA₀`, `hA₁`, `hA₂`).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Supply

open Parity

/-! ### The selection label and the selected matrix -/

/-- The selection label: the outer label and the entry indicators, as `Fin (L + q²)`. -/
def eLab (L q : ℕ) : Fin (L + q * q) ≃ Fin L ⊕ (Fin q × Fin q) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- The matrix of the selected entry: `QS f (x, P) = Σ_p P_p · blockQ (f x p)`. -/
noncomputable def QS {L q w : ℕ} (f : Bits (Fin L) → Fin q × Fin q → Matrix (Fin w) (Fin w) (ZMod 2))
    (xs : Bits (Fin (L + q * q))) : Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2) :=
  ∑ p, bv (xs ((eLab L q).symm (Sum.inr p))) •
    blockQ (f (fun a => xs ((eLab L q).symm (Sum.inl a))) p)

lemma zquad_sum_smul {m : ℕ} {α : Type*} [Fintype α] (c : α → ZMod 2)
    (M : α → Matrix (Fin m) (Fin m) (ZMod 2)) (y : Bits (Fin m)) :
    zquad (∑ p, c p • M p) y = ∑ p, c p * zquad (M p) y := by
  calc zquad (∑ p, c p • M p) y = ∑ i, ∑ j, ∑ p, c p * (M p i j * bv (y i) * bv (y j)) := by
        unfold zquad Circ.zbil
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.sum_apply, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
    _ = ∑ i, ∑ p, ∑ j, c p * (M p i j * bv (y i) * bv (y j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ j, c p * (M p i j * bv (y i) * bv (y j)) := Finset.sum_comm
    _ = ∑ p, c p * zquad (M p) y := by
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold zquad Circ.zbil
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

/-- Two triples with the same matrices. -/
def twin {L q w : ℕ} (f : Bits (Fin L) → Fin q × Fin q → Matrix (Fin w) (Fin w) (ZMod 2)) :
    Data L q 2 w :=
  fun x p _ => f x p

/-- The six slots, in the order of the three calls. -/
def slots : List (Fin 2 × Fin 3) := [(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2)]

lemma slots_perm : ((List.finRange 2 ×ˢ List.finRange 3).reverse).Perm slots := by decide

lemma slots_nodup : (List.finRange 2 ×ˢ List.finRange 3).reverse.Nodup := by decide

/-! ### Interleaving commuting factors -/

section Interleave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If every `L a` commutes with every `S b` for `b ≠ a`, then
`(Π S)(Π L) E = Π (S L) E` along a list without repetition. -/
lemma prod_interleave {α : Type*} (S L : α → Op ι) :
    ∀ (l : List α), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a ≠ b → Commute (L a) (S b)) →
      ∀ {K : Type*} (E : Matrix (Bits ι) K ℂ),
        (l.map S).prod * ((l.map L).prod * E) = (l.map fun a => S a * L a).prod * E
  | [], _, _, _, E => by simp
  | a :: l, hl, hc, _, E => by
    have hl' := (List.nodup_cons.1 hl)
    have hcom : Commute (L a) (l.map S).prod := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact hc a List.mem_cons_self b (List.mem_cons_of_mem _ hb) fun h => hl'.1 (h ▸ hb)
    have ih := prod_interleave S L l hl'.2 (fun x hx y hy => hc x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) E
    simp only [List.map_cons, List.prod_cons]
    calc S a * (l.map S).prod * (L a * (l.map L).prod * E)
        = S a * (((l.map S).prod * L a) * ((l.map L).prod * E)) := by
          simp only [Matrix.mul_assoc]
      _ = S a * ((L a * (l.map S).prod) * ((l.map L).prod * E)) := by rw [hcom.eq]
      _ = (S a * L a) * ((l.map S).prod * ((l.map L).prod * E)) := by
          simp only [Matrix.mul_assoc]
      _ = (S a * L a) * ((l.map fun a => S a * L a).prod * E) := by rw [ih]
      _ = _ := by simp only [Matrix.mul_assoc]

lemma listOp_flatMap {α : Type*} (l : List α) (g : α → List (Gate ι)) :
    Circ.listOp (l.flatMap g) = (l.reverse.map fun a => Circ.listOp (g a)).prod := by
  induction l with
  | nil => simp [Circ.listOp]
  | cons a l ih =>
    rw [List.flatMap_cons, Circ.listOp_append, ih, List.reverse_cons, List.map_append,
      List.prod_append]
    simp

end Interleave

namespace Wires

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L q H w : ℕ}

/-! ### The selection label on the wires -/

section Label

variable (W : Wires ι L q H w)

/-- The selection label on the wires: the outer label, then the entry indicators. -/
def labS (i : Fin (L + q * q)) : ι := Sum.elim W.lab W.pI (eLab L q i)

lemma labS_inl (z : Bits ι) :
    (fun a => (z ∘ W.labS) ((eLab L q).symm (Sum.inl a))) = z ∘ W.lab := by
  funext a; simp [labS]

lemma labS_inr (z : Bits ι) (p : Fin q × Fin q) :
    (z ∘ W.labS) ((eLab L q).symm (Sum.inr p)) = z (W.pI p) := by
  simp [labS]

/-- **The selected matrix on the selection label**: `Q_{QS f}(y) = Σ_p P_p Q_{f x p}(y)`. -/
theorem zquad_QS (f : Bits (Fin L) → Fin q × Fin q → Matrix (Fin w) (Fin w) (ZMod 2))
    (z : Bits ι) (y : Bits (Fin (w + w))) :
    zquad (QS f (z ∘ W.labS)) y = ∑ p, bv (z (W.pI p)) * zquad (blockQ (f (z ∘ W.lab) p)) y := by
  unfold QS
  rw [zquad_sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [W.labS_inr, W.labS_inl]

end Label

/-! ### Six slots -/

section Twin

variable (W : Wires ι L q 2 w)
variable (f : Bits (Fin L) → Fin q × Fin q → Matrix (Fin w) (Fin w) (ZMod 2))

/-- **The destination phase of two triples of identical data** is the sum of the six phases of
the selected matrix on the six slots. -/
theorem destPh_twin (z : Bits ι) :
    W.destPh (twin f) z =
      ∑ c : Fin 2, ∑ d : Fin 3, zquad (QS f (z ∘ W.labS)) (fun β => z (W.yW c d β)) := by
  unfold destPh twin
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [W.zquad_QS]

/-- The selected phase on slot `(c, d)`. -/
noncomputable def slotS (cd : Fin 2 × Fin 3) : Op ι := selQ W.labS (W.yW cd.1 cd.2) (QS f)

/-- The Hadamards on slot `(c, d)`. -/
noncomputable def slotH (cd : Fin 2 × Fin 3) : Op ι := Circ.listOp (Circ.hReg (W.yW cd.1 cd.2))

/-- **The pending phase state on slot `(c, d)`**: `selQ labS (yW c d) (QS f) · H_{yW c d}`. -/
noncomputable def pendS (cd : Fin 2 × Fin 3) : Op ι := W.slotS f cd * W.slotH cd

lemma slot_ne {cd cd' : Fin 2 × Fin 3} (h : cd ≠ cd') (β β' : Fin (w + w)) :
    W.yW cd.1 cd.2 β ≠ W.yW cd'.1 cd'.2 β' := by
  intro e
  have := W.inj e
  simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at this
  exact h (Prod.ext this.1 this.2.1)

lemma labS_ne_yW (i : Fin (L + q * q)) (c : Fin 2) (d : Fin 3) (β : Fin (w + w)) :
    W.labS i ≠ W.yW c d β := by
  unfold labS
  rcases eLab L q i with a | p
  · exact W.ne_of (by simp)
  · exact W.ne_of (by simp)

lemma comm_slotH_slotS {cd cd' : Fin 2 × Fin 3} (h : cd ≠ cd') :
    Commute (W.slotH cd) (W.slotS f cd') := by
  unfold slotH slotS selQ
  refine (mono_id_comm_listOp (Parity.frame_hReg _) ?_).symm
  intro z z' hzz
  have hl : z ∘ W.labS = z' ∘ W.labS := funext fun i => hzz _ fun ⟨β, hβ⟩ =>
    W.labS_ne_yW i cd.1 cd.2 β hβ.symm
  have hy : z ∘ W.yW cd'.1 cd'.2 = z' ∘ W.yW cd'.1 cd'.2 := funext fun β' => hzz _ fun ⟨β, hβ⟩ =>
    W.slot_ne h β β' hβ
  simp only [hl, hy]

lemma comm_slotH {cd cd' : Fin 2 × Fin 3} (h : cd ≠ cd') :
    Commute (W.slotH cd) (W.slotH cd') :=
  listOp_comm_of_disjoint (Parity.frame_hReg _) (Parity.frame_hReg _)
    fun _ ⟨β, hβ⟩ ⟨β', hβ'⟩ => W.slot_ne h β β' (hβ.trans hβ'.symm)

lemma phOp_destPh_twin : phOp (W.destPh (twin f)) = (slots.map (W.slotS f)).prod := by
  have e : W.destPh (twin f) = fun z =>
      zquad (QS f (z ∘ W.labS)) (z ∘ W.yW 0 0) + (zquad (QS f (z ∘ W.labS)) (z ∘ W.yW 1 0) +
      (zquad (QS f (z ∘ W.labS)) (z ∘ W.yW 0 1) + (zquad (QS f (z ∘ W.labS)) (z ∘ W.yW 1 1) +
      (zquad (QS f (z ∘ W.labS)) (z ∘ W.yW 0 2) + zquad (QS f (z ∘ W.labS)) (z ∘ W.yW 1 2))))) := by
    funext z
    rw [W.destPh_twin f z, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Function.comp_def]
    ring
  rw [e, phOp_add, phOp_add, phOp_add, phOp_add, phOp_add]
  simp only [slots, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
    slotS, selQ, phOp]

lemma listOp_hY_twin : Circ.listOp W.hY = (slots.map W.slotH).prod := by
  unfold hY
  rw [listOp_flatMap]
  have hperm := slots_perm.map (fun cd => Circ.listOp (Circ.hReg (W.yW cd.1 cd.2)))
  refine hperm.prod_eq' ?_
  refine List.Pairwise.map _ (fun a b hab => W.comm_slotH hab) ?_
  exact slots_nodup.imp id

/-- **Six pending phase states** (Eq. (170) for two triples of identical data): the destination
phase after the Hadamards is the nested product of the six pending phase states of the selected
matrix, one on each slot; call `d` uses the pair `(0, d), (1, d)`. -/
theorem twin_slots {Kc : Type*} (E : Matrix (Bits ι) Kc ℂ) :
    phOp (W.destPh (twin f)) * (Circ.listOp W.hY * E) =
      W.pendS f (0, 0) * (W.pendS f (1, 0) * (W.pendS f (0, 1) * (W.pendS f (1, 1) *
        (W.pendS f (0, 2) * (W.pendS f (1, 2) * E))))) := by
  rw [W.phOp_destPh_twin f, W.listOp_hY_twin,
    prod_interleave (W.slotS f) W.slotH slots (by decide)
      (fun a _ b _ hab => W.comm_slotH_slotS f hab) E]
  simp only [slots, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
    pendS, Matrix.mul_assoc]

/-- **The supply's records with six slots**, for any measured implementation of the joint
phase. -/
theorem records_twin {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s))
    {ph : Circ ι} {γ : List ℝ}
    (hph : RecordsAre ph (Circ.listOp W.fwd * (Circ.listOp W.hY * E))
      (phOp (W.jointPh (twin f)) * (Circ.listOp W.fwd * (Circ.listOp W.hY * E))) 1 γ) :
    RecordsAre ((Circ.ofList W.hY).seq (W.circ ph)) E
      (W.pendS f (0, 0) * (W.pendS f (1, 0) * (W.pendS f (0, 1) * (W.pendS f (1, 1) *
        (W.pendS f (0, 2) * (W.pendS f (1, 2) * E)))))) 1 γ := by
  rw [← W.twin_slots f E]
  exact W.records_states (twin f) hE hph

/-- **The supply's records with six slots**, with the joint phase consumed from a parent. -/
theorem records_twin_feed {r : Fin (nS q 2 w + nS q 2 w) → ι}
    (hW : FeedWires r W.oS W.lab) (hr : W.Outside r)
    {corr : Bits (Fin (nS q 2 w + nS q 2 w)) → List (Gate ι)} {G : Bits ι → Prop}
    (hc : CorrValid corr W.lab W.oS (jointQ (twin f)) G) (hG : Parity.Indep W.Own G)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      (W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧ G z) :
    RecordsAre ((Circ.ofList W.hY).seq (W.circ (Circ.feedWith r W.oS corr)))
      (selQ W.lab r (jointQ (twin f)) * Circ.listOp (Circ.hReg r) * E)
      (W.pendS f (0, 0) * (W.pendS f (1, 0) * (W.pendS f (0, 1) * (W.pendS f (1, 1) *
        (W.pendS f (0, 2) * (W.pendS f (1, 2) * E)))))) 1 (teleWeights (nS q 2 w)) := by
  rw [← W.twin_slots f E]
  exact W.records_states_feed (twin f) hW hr hc hG hE

end Twin

end Wires

/-! ### Three calls -/

section Calls

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Three calls after a supplier of six slots.** The supplier leaves the pending states
`P (c, d)` in the nested order of the calls. Call `d` consumes `P (0, d)` and `P (1, d)` and applies
`S d`, with record weights `δ d`, on every admissible input. If each `S d` commutes with the
pending states of the later calls and the three intermediate inputs are admissible, the composed
circuit applies `S 2 · S 1 · S 0`, and its record list is the supplier's list refined by the
three calls' lists. -/
theorem three_calls {Kc K₀ : Type*} [Fintype Kc] [DecidableEq Kc] [Fintype K₀]
    {sup : Circ ι} {E₀ : Matrix (Bits ι) K₀ ℂ} {V : Matrix Kc K₀ ℂ} {γ : List ℝ}
    (P : Fin 2 × Fin 3 → Op ι) {E : Matrix (Bits ι) Kc ℂ}
    (hs : RecordsAre sup E₀ (P (0, 0) * (P (1, 0) * (P (0, 1) * (P (1, 1) *
      (P (0, 2) * (P (1, 2) * E)))))) V γ)
    (call : Fin 3 → Circ ι) (S : Fin 3 → Op ι) (δ : Fin 3 → List ℝ)
    (Adm : Fin 3 → Matrix (Bits ι) Kc ℂ → Prop)
    (hcall : ∀ d X, Adm d X →
      RecordsAre (call d) (P (0, d) * (P (1, d) * X)) (S d * X) (1 : Matrix Kc Kc ℂ) (δ d))
    (hc01 : ∀ c, Commute (S 0) (P (c, 1))) (hc02 : ∀ c, Commute (S 0) (P (c, 2)))
    (hc12 : ∀ c, Commute (S 1) (P (c, 2)))
    (hA₀ : Adm 0 (P (0, 1) * (P (1, 1) * (P (0, 2) * (P (1, 2) * E)))))
    (hA₁ : Adm 1 (P (0, 2) * (P (1, 2) * (S 0 * E))))
    (hA₂ : Adm 2 (S 1 * (S 0 * E))) :
    RecordsAre (((sup.seq (call 0)).seq (call 1)).seq (call 2)) E₀ (S 2 * (S 1 * (S 0 * E)))
      ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * V)))
      (((γ.flatMap fun g => (δ 0).map (· * g)).flatMap fun g => (δ 1).map (· * g)).flatMap
        fun g => (δ 2).map (· * g)) := by
  have h0 := hs.seq (hcall 0 _ hA₀)
  have hX : Commute (S 0) (P (0, 1) * (P (1, 1) * (P (0, 2) * P (1, 2)))) :=
    (hc01 0).mul_right ((hc01 1).mul_right ((hc02 0).mul_right (hc02 1)))
  have e1 : S 0 * (P (0, 1) * (P (1, 1) * (P (0, 2) * (P (1, 2) * E)))) =
      P (0, 1) * (P (1, 1) * (P (0, 2) * (P (1, 2) * (S 0 * E)))) := by
    calc S 0 * (P (0, 1) * (P (1, 1) * (P (0, 2) * (P (1, 2) * E))))
        = (S 0 * (P (0, 1) * (P (1, 1) * (P (0, 2) * P (1, 2))))) * E := by
          simp only [Matrix.mul_assoc]
      _ = ((P (0, 1) * (P (1, 1) * (P (0, 2) * P (1, 2)))) * S 0) * E := by rw [hX.eq]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e1] at h0
  have h1 := h0.seq (hcall 1 _ hA₁)
  have hY : Commute (S 1) (P (0, 2) * P (1, 2)) := (hc12 0).mul_right (hc12 1)
  have e2 : S 1 * (P (0, 2) * (P (1, 2) * (S 0 * E))) =
      P (0, 2) * (P (1, 2) * (S 1 * (S 0 * E))) := by
    calc S 1 * (P (0, 2) * (P (1, 2) * (S 0 * E))) = (S 1 * (P (0, 2) * P (1, 2))) * (S 0 * E) := by
          simp only [Matrix.mul_assoc]
      _ = ((P (0, 2) * P (1, 2)) * S 1) * (S 0 * E) := by rw [hY.eq]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e2] at h1
  exact h1.seq (hcall 2 _ hA₂)

end Calls

end Supply

end Graded
