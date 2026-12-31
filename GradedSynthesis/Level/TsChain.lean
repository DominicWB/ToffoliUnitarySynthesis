import GradedSynthesis.Level.NodeWrap
import GradedSynthesis.Colour.TsCirc
import GradedSynthesis.Colour.ChainX

/-!
# The timestamped product of a chain of time slots

Time slot `i` of a node (Section 4.4, Eq. (D2)) runs the controlled timestamp transposition
before its piece when enabled in the adjoint direction, the piece, and the transposition after
it when enabled in the forward direction (`Node.stepEG`). With the transposition circuits of
`TsCirc.tsC` around the circuit of each slot:

* `tsC_mul_clean`: on rows with clean ancillas, the transposition circuit is the register-local
  operator `tsSwap κ` on the node's wires, with `κ = kap t₁` in the adjoint direction and
  `κ = kap t₀` forward, when its condition holds.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Level

open Prog Node Logical Colour TsCirc

variable {ι : Type} [Fintype ι] [DecidableEq ι] {h j : ℕ} {CW CD : Type} [Fintype CW]
  [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD]

/-- The timestamp transposition of a slot in the mode `(a, e)`, under the condition `P`. -/
noncomputable def tsOp (t₀ t₁ : Fin h → Bool) (P : Bool → Bool → Bool) (a e : Bool) :
    Op (NW h j CW CD) :=
  if P a e then tsSwap (kap (if a then t₁ else t₀)) else 1

section Ts

variable {q : NW h j CW CD → ι} (hq : Function.Injective q) {wa we : ι}
  {anc : Fin (h + Fintype.card (WN h j CW) + 2) → ι}
  (hD : Disj (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) wa we anc)
include hq hD

/-- **The transposition circuit on rows with clean ancillas.** -/
theorem tsC_mul_clean (t₀ t₁ : Fin h → Bool) (P : Bool → Bool → Bool) {Kc : Type*}
    (Y : Matrix (Bits ι) Kc ℂ) (hY : ∀ z k, Y z k ≠ 0 → ∀ i, z (anc i) = false) :
    Circ.listOp (tsC (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) wa we anc t₀ t₁ P) * Y =
      blk q (fun z => tsOp t₀ t₁ P (z wa) (z we)) * Y := by
  have e1 : (fun z : Bits ι => (tsOp t₀ t₁ P (z wa) (z we) : Op (NW h j CW CD))) =
      fun z => mono (if P (z wa) (z we) then tsSwapFn (kap (if z wa then t₁ else t₀)) else id)
        (fun _ => 1) := by
    funext z
    unfold tsOp
    by_cases hP : P (z wa) (z we) = true
    · rw [if_pos hP, if_pos hP]; rfl
    · rw [if_neg hP, if_neg hP]; exact (mono_id_one (α := Bits (NW h j CW CD))).symm
  rw [listOp_tsC, e1, blk_mono hq]
  refine mono_mul_congr_rows fun z k hz => ⟨?_, rfl⟩
  have hc := hY z k hz
  unfold nestP
  rw [eq_extend_iff hq]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [listFn_tsC_emb hq hD z hc]
    by_cases hP : P (z wa) (z we) = true
    · simp only [hP, if_true]
    · simp only [hP, Bool.false_eq_true, if_false, id]
  · exact listFn_tsC_of_not_ts hD z v fun i hi => hv ⟨_, hi⟩

end Ts

/-! ### One time slot -/

/-- The step of a time slot in the mode of the mode wires: the transposition for the direction's
colour around the piece `B z a` of that colour (`Node.stepEG`). -/
noncomputable def stepF (t₀ t₁ : Fin h → Bool) (B : Bits ι → Bool → Op (WN h j CW ⊕ DQ h j CD))
    (wa we : ι) (z : Bits ι) : Op (NW h j CW CD) :=
  stepEG (kap (if z wa then t₁ else t₀)) (B z (z wa)) (z wa) (z we)

lemma stepF_eq (t₀ t₁ : Fin h → Bool) (B : Bits ι → Bool → Op (WN h j CW ⊕ DQ h j CD))
    (wa we : ι) (z : Bits ι) :
    (stepF t₀ t₁ B wa we z : Op (NW h j CW CD)) =
      tsOp t₀ t₁ (fun a e => e && !a) (z wa) (z we) *
        onSys (execOp (B z (z wa)) (z wa) (z we)) * tsOp t₀ t₁ (fun a e => e && a) (z wa) (z we) :=
  rfl

/-- The circuit of a time slot: the transposition before, the slot's circuit `c`, the
transposition after. -/
noncomputable def tsMember (q : NW h j CW CD → ι) (wa we : ι)
    (anc : Fin (h + Fintype.card (WN h j CW) + 2) → ι) (t₀ t₁ : Fin h → Bool) (c : Circ ι) :
    Circ ι :=
  (Circ.ofList (tsC (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) wa we anc t₀ t₁ fun a e => e && a)).seq
    (c.seq (Circ.ofList (tsC (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) wa we anc t₀ t₁
      fun a e => e && !a)))

section Member

variable {q : NW h j CW CD → ι} (hq : Function.Injective q) {wa we : ι}
  (hwa : ∀ x, q x ≠ wa) (hwe : ∀ x, q x ≠ we)
  {anc : Fin (h + Fintype.card (WN h j CW) + 2) → ι}
  (hD : Disj (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) wa we anc) (hqa : ∀ i x, anc i ≠ q x)
include hq hwa hwe hD hqa

/-- **One time slot**: if the slot's circuit `c` takes its pending input `S` to the piece of the
direction's colour on every input whose rows satisfy `Adm`, which does not read the node's wires,
and `S` keeps the ancillas clean and commutes with the transposition before, then the slot takes
`S` to its step on every such input with clean ancillas. -/
theorem records_tsMember (t₀ t₁ : Fin h → Bool) (B : Bits ι → Bool → Op (WN h j CW ⊕ DQ h j CD))
    (hB : ReadsOff q B) {Kc : Type*} [Fintype Kc] [DecidableEq Kc] (c : Circ ι) (S : Op ι)
    (Adm : Bits ι → Prop) (γ : List ℝ)
    (hc : ∀ X : Matrix (Bits ι) Kc ℂ, (∀ z k, X z k ≠ 0 → Adm z) →
      RecordsAre c (S * X) (blk q (fun z => onSys (execOp (B z (z wa)) (z wa) (z we))) * X) 1 γ)
    (hAdm : Parity.Indep (fun v => ∃ x, q x = v) Adm)
    (hSanc : ∀ X : Matrix (Bits ι) Kc ℂ, (∀ z k, X z k ≠ 0 → ∀ i, z (anc i) = false) →
      ∀ z k, (S * X) z k ≠ 0 → ∀ i, z (anc i) = false)
    (hS : Commute S (blk q (fun z => tsOp t₀ t₁ (fun a e => e && a) (z wa) (z we))))
    (E : Matrix (Bits ι) Kc ℂ) (hE : ∀ z k, E z k ≠ 0 → Adm z ∧ ∀ i, z (anc i) = false) :
    RecordsAre (tsMember q wa we anc t₀ t₁ c) (S * E) (blk q (stepF t₀ t₁ B wa we) * E) 1 γ := by
  have hra := readsOff_wire (r := q) hwa
  have hre := readsOff_wire (r := q) hwe
  set Tpre := blk q (fun z => (tsOp t₀ t₁ (fun a e => e && a) (z wa) (z we) : Op (NW h j CW CD)))
    with hTpre
  set Tpost := blk q (fun z =>
    (tsOp t₀ t₁ (fun a e => e && !a) (z wa) (z we) : Op (NW h j CW CD))) with hTpost
  set O := blk q (fun z => onSys (execOp (B z (z wa)) (z wa) (z we))) with hO
  have hanc : Parity.Indep (fun v => ∃ x, q x = v) (fun z : Bits ι => ∀ i, z (anc i) = false) := by
    intro z z' hzz
    have e : ∀ i, z (anc i) = z' (anc i) := fun i =>
      hzz _ fun ⟨x, hx⟩ => hqa i x hx.symm
    simp only [e]
  have hEa : ∀ z k, E z k ≠ 0 → ∀ i, z (anc i) = false := fun z k hz => (hE z k hz).2
  have h1 : Circ.listOp (tsC (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) wa we anc t₀ t₁
      fun a e => e && a) * (S * E) = S * (Tpre * E) := by
    rw [tsC_mul_clean hq hD _ _ _ _ (hSanc E hEa), ← Matrix.mul_assoc, ← hS.eq, Matrix.mul_assoc]
  have hX : ∀ z k, (Tpre * E) z k ≠ 0 → Adm z :=
    Supply.supp_mul_of_pres (pres_blk q _) hAdm fun z k hz => (hE z k hz).1
  have hXa : ∀ z k, (O * (Tpre * E)) z k ≠ 0 → ∀ i, z (anc i) = false :=
    Supply.supp_mul_of_pres (pres_blk q _) hanc
      (Supply.supp_mul_of_pres (pres_blk q _) hanc hEa)
  have r := Parity.RecordsAre.seq_ofList (gs := tsC (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) wa we
    anc t₀ t₁ fun a e => e && !a) (hc _ hX)
  rw [tsC_mul_clean hq hD _ _ _ _ hXa] at r
  unfold tsMember
  refine RecordsAre.ofList_seq ?_
  rw [h1]
  refine r.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one, hO, hTpre, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_assoc, ← blk_mul3 hq]
  · rfl
  · intro z v
    have e1 : Function.extend q v z wa = z wa := hra z v
    have e2 : Function.extend q v z we = z we := hre z v
    simp only [e1, e2]
  · intro z v
    have e1 : Function.extend q v z wa = z wa := hra z v
    have e2 : Function.extend q v z we = z we := hre z v
    show onSys (execOp (B _ _) _ _) = onSys (execOp (B _ _) _ _)
    rw [e1, e2, hB z v]

end Member


/-! ### The product of the slots -/

lemma readsOff_tprod {Q : Type*} [Fintype Q] [DecidableEq Q] {q : Q → ι} {s : ℕ}
    {f : Fin s → Bits ι → Op Q} (hf : ∀ i, ReadsOff q (f i)) :
    ReadsOff q (fun z => tprod s fun i => f i z) := by
  intro z v
  show tprod s (fun i => f i _) = tprod s (fun i => f i z)
  simp only [hf _ z v]

/-- **A product of register-local operators**, the first slot acting first. -/
lemma blk_tprod {Q : Type*} [Fintype Q] [DecidableEq Q] {q : Q → ι} (hq : Function.Injective q) :
    ∀ (s : ℕ) (f : Fin s → Bits ι → Op Q), (∀ i, ReadsOff q (f i)) →
      ((List.finRange s).map fun i => blk q (f i)).reverse.prod =
        blk q (fun z => tprod s fun i => f i z)
  | 0, f, _ => by
    simp only [List.finRange_zero, List.map_nil, List.reverse_nil, List.prod_nil, Node.tprod_zero]
    rw [← liftOp_eq_blk hq, liftOp_one hq]
  | s + 1, f, hf => by
    rw [List.finRange_succ, List.map_cons, List.map_map, List.reverse_cons, List.prod_append,
      List.prod_singleton]
    have ih := blk_tprod hq s (fun i => f i.succ) (fun i => hf i.succ)
    simp only [Function.comp_def] at ih ⊢
    rw [ih, blk_mul_blk hq (readsOff_tprod fun i => hf i.succ)]
    rfl

/-! ### The chain of time slots -/

section Chain

variable {q : NW h j CW CD → ι} (hq : Function.Injective q) {wa we : ι}
  (hwa : ∀ x, q x ≠ wa) (hwe : ∀ x, q x ≠ we)
  {anc : Fin (h + Fintype.card (WN h j CW) + 2) → ι}
  (hD : Disj (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) wa we anc) (hqa : ∀ i x, anc i ≠ q x)
include hq hwa hwe hD hqa

/-- **The timestamped chain of time slots.** Slot `i` consumes its pending input `S i` and applies
the piece of its direction's colour (`t₀ i` forward, `t₁ i` in the adjoint) on inputs whose rows
satisfy `Adm i`, with the records `teleWeights a`. The pending inputs change only the wires
`U i`, which hold no ancilla and which the conditions of the other slots do not read; the
conditions do not read the node's wires; every pending input keeps the ancillas clean, commutes
with its slot's first transposition and with the steps of the other slots. Then the slots, run
in order with their transpositions, take the product of the pending inputs to the product of the
steps, slot `0` first, with the records `teleWeights (a s)`. -/
theorem records_tsChain {s : ℕ} (t₀ t₁ : Fin s → Fin h → Bool)
    (B : Fin s → Bits ι → Bool → Op (WN h j CW ⊕ DQ h j CD)) (hB : ∀ i, ReadsOff q (B i))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] (c : Fin s → Circ ι) (S : Fin s → Op ι)
    (Adm : Fin s → Bits ι → Prop) (U : Fin s → ι → Prop) (a : ℕ)
    (hc : ∀ i (X : Matrix (Bits ι) Kc ℂ), (∀ z k, X z k ≠ 0 → Adm i z) →
      RecordsAre (c i) (S i * X)
        (blk q (fun z => onSys (execOp (B i z (z wa)) (z wa) (z we))) * X) 1 (teleWeights a))
    (hAdm : ∀ i, Parity.Indep (fun v => ∃ x, q x = v) (Adm i))
    (hSU : ∀ i, Supply.Pres (S i) (U i))
    (hSA : ∀ i, Parity.Indep (fun v => ∃ i', i' ≠ i ∧ U i' v) (Adm i))
    (hUa : ∀ i v k, U i v → v ≠ anc k)
    (hSanc : ∀ i (X : Matrix (Bits ι) Kc ℂ), (∀ z k, X z k ≠ 0 → ∀ m, z (anc m) = false) →
      ∀ z k, (S i * X) z k ≠ 0 → ∀ m, z (anc m) = false)
    (hS : ∀ i, Commute (S i) (blk q (fun z => tsOp (t₀ i) (t₁ i) (fun a e => e && a) (z wa) (z we))))
    (hOS : ∀ i i', i ≠ i' → Commute (blk q (stepF (t₀ i) (t₁ i) (B i) wa we)) (S i'))
    (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → (∀ i, Adm i z) ∧ ∀ m, z (anc m) = false) :
    RecordsAre (chainX (fun i => tsMember q wa we anc (t₀ i) (t₁ i) (c i)) (List.finRange s))
      (((List.finRange s).map S).prod * E)
      (blk q (fun z => tprod s fun i => stepF (t₀ i) (t₁ i) (B i) wa we z) * E) 1
      (teleWeights (a * s)) := by
  have hanc : Parity.Indep (fun v => ∃ x, q x = v) (fun z : Bits ι => ∀ m, z (anc m) = false) := by
    intro z z' hzz
    have e : ∀ m, z (anc m) = z' (anc m) := fun m => hzz _ fun ⟨x, hx⟩ => hqa m x hx.symm
    simp only [e]
  have hra := readsOff_wire (r := q) hwa
  have hre := readsOff_wire (r := q) hwe
  have hstep : ∀ i, ReadsOff q (stepF (t₀ i) (t₁ i) (B i) wa we : Bits ι → Op (NW h j CW CD)) := by
    intro i z v
    have e1 : Function.extend q v z wa = z wa := hra z v
    have e2 : Function.extend q v z we = z we := hre z v
    unfold stepF
    rw [e1, e2, hB i z v]
  have h := records_chainX (fun i => tsMember q wa we anc (t₀ i) (t₁ i) (c i)) S
    (fun i => blk q (stepF (t₀ i) (t₁ i) (B i) wa we)) (fun i z => Adm i z ∧ ∀ m, z (anc m) = false)
    U (fun _ v => ∃ x, q x = v) a hSU (fun i => pres_blk q _)
    (fun i z z' hzz => by
      have e : ∀ m, z (anc m) = z' (anc m) := fun m =>
        hzz _ fun ⟨i', _, hu⟩ => hUa i' _ m hu rfl
      simp only [hSA i z z' hzz, e])
    (fun i z z' hzz => by
      have hzz' : ∀ v, (¬∃ x, q x = v) → z v = z' v := fun v hv =>
        hzz v fun ⟨_, _, hx⟩ => hv hx
      simp only [hAdm i z z' hzz', hanc z z' hzz'])
    hOS
    (fun i E hE => records_tsMember hq hwa hwe hD hqa (t₀ i) (t₁ i) (B i) (hB i) (c i) (S i)
      (Adm i) _ (hc i) (hAdm i) (hSanc i) (hS i) E hE)
    (List.finRange s) (List.nodup_finRange s) E
    (fun z k hz i _ => ⟨(hE z k hz).1 i, (hE z k hz).2⟩)
  rw [List.length_finRange, blk_tprod hq s _ hstep] at h
  exact h

end Chain

/-- **The steps of the time slots are the timestamped product** of the node's pieces in the mode
of the mode wires, slot `i` with colour `cs[i]` forward and `cs[i.rev]` in the adjoint. -/
lemma tprod_stepF (cs : List (Fin h → Bool)) (U : Bits ι → Bits (FW h j) → Bits (FW h j) →
    Op (CW ⊕ CD)) (σ : Bits ι → Fin 4) (wa we : ι) (z : Bits ι) :
    (tprod cs.length fun i => stepF (cs.get i) (cs.get i.rev)
        (fun z a => pieceW4 (U z) (if a then cs.get i.rev else cs.get i) (σ z)) wa we z) =
      execOp (tsProd (tsListG4 cs (U z) (σ z))) (z wa) (z we) := by
  rw [execOp_tsListG4_eq]
  refine congrArg _ (funext fun i => ?_)
  unfold stepF colAtG
  cases z wa <;> rfl

end Level

end Graded
