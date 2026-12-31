import GradedSynthesis.Gen.InvBase
import GradedSynthesis.Gen.LvlShift
import GradedSynthesis.Gen.ColTs

/-!
# The description of the time slots of an invocation (Sections 4.2–4.4, 6 and 7)

Time slot `i` of an invocation runs, in the mode of the invocation, the timestamp transposition,
the colour circuit of the slot (`Level.colourSG`: the selected grade-one shift, the three
elementary calls `CWg.callDE`, the shift again) placed on the invocation's wires, and the
transposition again (`Level.tsMember`); the core of the invocation is the chain of its time slots
(`Level.coreI`, `Colour.chainX`). An elementary call `d` is the legalised gate list `preC t d`,
the call circuit of the child placed by `CWg.callG ro ad d`, and the legalised gate list
`postC t d`; the child call circuit is described by a description of its own (from the child
generator).

This file gives the counted descriptions, generic in the colour operation (an abstract call `c`
and a numbering `F` of the colour's wires computed on their ranks):

* `callR`, `colourR`, `slotR`, **`slotR_val`**: the elementary calls, the elementary colour circuit
  and the colour circuit of a slot, from counted descriptions `chP d` of the child call relabelled
  by `F ∘ callG ro ad d`;
* `pAndR`, `pAndNotR`: the conditions `e ∧ a` and `e ∧ ¬a` of the timestamp transpositions on
  the ranks of `Bool`; `tsR`, **`tsR_val`**: a time slot (`tsMember`);
* `coreR`, **`coreR_val`**: the chain of the time slots `0, …, n − 1`;
* the conditions `Prg.FeedOK` and `Prg.WireBound` of these descriptions from those of the child
  descriptions.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Gen

namespace InvG

open Exec Graded.Level

/-! ### The colour circuit of a time slot -/

/-- **The counted elementary call `d`** (`CWg.callDE`): the legalised gates before the call, the
description `chP d` of the placed child call, the legalised gates after it. -/
def callR (O : CWgO) (wR : ℕ → Cnt ℕ) (tR : ℕ → Cnt Bool) (chP : ℕ → Cnt (Prg CRule ℕ))
    (d : ℕ) : Cnt (Prg CRule ℕ) := do
  let pre ← Gen.Level.CWg.preLegalR O wR tR d
  let ch ← chP d
  let post ← Gen.Level.CWg.postLegalR O wR tR d
  pure (.seq (.seq (.gates pre) ch) (.gates post))

/-- **The counted elementary colour circuit** (`Level.colourGE`): the three elementary calls in
turn. -/
def colourR (O : CWgO) (wR : ℕ → Cnt ℕ) (tR : ℕ → Cnt Bool) (chP : ℕ → Cnt (Prg CRule ℕ)) :
    Cnt (Prg CRule ℕ) := do
  let a ← callR O wR tR chP 0
  let b ← callR O wR tR chP 1
  let c ← callR O wR tR chP 2
  pure (.seq (.seq (.seq (.gates []) a) b) c)

/-- **The counted colour circuit of a time slot** (`Level.colourSG`): the selected grade-one
shift (selecting wire of rank `kr`, shift `δR`), the elementary colour circuit of the physical
colour `tR`, and the shift again. -/
def slotR (O : CWgO) (wR : ℕ → Cnt ℕ) (kr : ℕ) (δR tR : ℕ → Cnt Bool)
    (chP : ℕ → Cnt (Prg CRule ℕ)) : Cnt (Prg CRule ℕ) := do
  let sh ← Gen.Level.CWg.shGR O wR kr δR
  let col ← colourR O wR tR chP
  pure (.seq (.gates sh) (.seq col (.gates sh)))

/-- The bit `i` of the shift `t ⊕ t'`, from the counted colours. -/
def gxR (tR t'R : ℕ → Cnt Bool) (i : ℕ) : Cnt Bool := do
  let a ← tR i
  let b ← t'R i
  bxorC a b

lemma gxR_val {h : ℕ} (t t' : Fin h → Bool) (tR t'R : ℕ → Cnt Bool)
    (ht : ∀ i : Fin h, (tR i).val = t i) (ht' : ∀ i : Fin h, (t'R i).val = t' i) (i : Fin h) :
    (gxR tR t'R i).val = Prog.gx t t' i := by
  simp only [gxR, val_bind, bxorC_val, ht, ht', Prog.gx]

section Slot

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] [Rk Ro] {h j : ℕ} {Rc : Type} [Fintype Rc]
  [DecidableEq Rc] {Li : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Rk CW] [Fintype CD]
  [DecidableEq CD] [Rk CD] {U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)}
  (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j) (c : Call Rc Li (CW ⊕ CD) U)
  [iSc : Rk c.Sc]
  (F : CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW) → ℕ) (hF : Function.Injective F)
  (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = F v)
  (t : Fin h → Bool) (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i)
  (chP : ℕ → Cnt (Prg CRule ℕ))

variable (Ro h j) in
/-- The offsets of the colour wires of the call `c`. -/
abbrev cwO (c : Call Rc Li (CW ⊕ CD) U) [Rk c.Sc] : CWgO :=
  CWgO.ofN (CWgN.of Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW))

include hF hw ht in
lemma callR_val (hch : ∀ d : Fin 3,
      Prg.circ CRule.sem (chP d).val = c.circ.map (F ∘ CWg.callG (n1 := 23) (n2 := 2 * h)
        (n3 := nWg h j CW) ro ad d)) (d : Fin 3) :
    Prg.circ CRule.sem (callR (cwO Ro h j c) wR tR chP d).val = (CWg.callDE ro ad c t d).map F := by
  have e1 := Gen.Level.CWg.preLegalR_val Ro h j CW CD c.Sc c.nb c.w F hF wR hw t tR ht d
  have e2 := Gen.Level.CWg.postLegalR_val Ro h j CW CD c.Sc c.nb c.w F hF wR hw t tR ht d
  simp only [callR, val_bind, val_pure, circ_seq, circ_gates, cwO, e1, e2, hch d]
  rw [CWg.callDE, Circ.map_seq, Circ.map_seq, Circ.legal_ofList, Circ.legal_ofList,
    Circ.map_ofList, Circ.map_ofList, Circ.map_map]

include hF hw ht in
lemma colourR_val (hch : ∀ d : Fin 3,
      Prg.circ CRule.sem (chP d).val = c.circ.map (F ∘ CWg.callG (n1 := 23) (n2 := 2 * h)
        (n3 := nWg h j CW) ro ad d)) :
    Prg.circ CRule.sem (colourR (cwO Ro h j c) wR tR chP).val = (colourGE ro ad c t).map F := by
  have e0 := callR_val ro ad c F hF wR hw t tR ht chP hch 0
  have e1 := callR_val ro ad c F hF wR hw t tR ht chP hch 1
  have e2 := callR_val ro ad c F hF wR hw t tR ht chP hch 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
  simp only [colourR, val_bind, val_pure, circ_seq, circ_gates, e0, e1, e2, colourGE,
    Circ.map_seq]
  rfl

include hF hw ht in
/-- **The counted colour circuit of a time slot expands to the colour circuit relabelled**, for
an injective numbering `F` of the colour's wires computed on their ranks by `wR`, the colours
`t`, `t'` computed by `tR`, the shift `t ⊕ t'` by `δR`, and child descriptions `chP d` that
expand to the child call placed by `callG ro ad d` and relabelled by `F`. -/
theorem slotR_val (t' : Fin h → Bool) (k : Ro ⊕ Fin 2) (δR : ℕ → Cnt Bool)
    (hδ : ∀ i : Fin h, (δR i).val = Prog.gx t t' i)
    (hch : ∀ d : Fin 3,
      Prg.circ CRule.sem (chP d).val = c.circ.map (F ∘ CWg.callG (n1 := 23) (n2 := 2 * h)
        (n3 := nWg h j CW) ro ad d)) :
    Prg.circ CRule.sem (slotR (cwO Ro h j c) wR (Rk.rk k) δR tR chP).val =
      (colourSG ro ad c t t' k).map F := by
  have hs := Gen.Level.CWg.shGR_val Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW) F wR hw k
    (Prog.gx t t') δR hδ
  have hc := colourR_val ro ad c F hF wR hw t tR ht chP hch
  simp only [slotR, val_bind, val_pure, circ_seq, circ_gates, cwO, hs, colourSG, Circ.map_seq,
    Circ.map_ofList]
  rw [hc]

lemma feedOK_slotR (O : CWgO) (kr : ℕ) (δR : ℕ → Cnt Bool)
    (hch : ∀ d : Fin 3, Prg.FeedOK (chP d).val) :
    Prg.FeedOK (slotR O wR kr δR tR chP).val := by
  simp only [slotR, colourR, callR, val_bind, val_pure, feedOK_seq, feedOK_gates, true_and,
    and_true]
  exact ⟨⟨hch 0, hch 1⟩, hch 2⟩

include hF hw ht in
lemma callR_val_eq (d : Fin 3) :
    (callR (cwO Ro h j c) wR tR chP d).val =
      .seq (.seq (.gates (((CWg.preC Ro h j CW CD c.Sc c.nb c.w t d).flatMap Gate.legal).map
        (Gate.map F))) (chP d).val)
        (.gates (((CWg.postC Ro h j CW CD c.Sc c.nb c.w t d).flatMap Gate.legal).map
          (Gate.map F))) := by
  have e1 := Gen.Level.CWg.preLegalR_val Ro h j CW CD c.Sc c.nb c.w F hF wR hw t tR ht d
  have e2 := Gen.Level.CWg.postLegalR_val Ro h j CW CD c.Sc c.nb c.w F hF wR hw t tR ht d
  simp only [callR, val_bind, val_pure, cwO, e1, e2]

include hF hw ht in
/-- **The wires of the colour circuit of a slot are below `B`** when the numbering and the child
descriptions are. -/
lemma wireBound_slotR (t' : Fin h → Bool) (k : Ro ⊕ Fin 2) (δR : ℕ → Cnt Bool)
    (hδ : ∀ i : Fin h, (δR i).val = Prog.gx t t' i) {B : ℕ} (hFB : ∀ v, F v < B)
    (hch : ∀ d : Fin 3, Prg.WireBound B (chP d).val) :
    Prg.WireBound B (slotR (cwO Ro h j c) wR (Rk.rk k) δR tR chP).val := by
  have hs := Gen.Level.CWg.shGR_val Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW) F wR hw k
    (Prog.gx t t') δR hδ
  have e0 := callR_val_eq c F hF wR hw t tR ht chP 0
  have e1 := callR_val_eq c F hF wR hw t tR ht chP 1
  have e2 := callR_val_eq c F hF wR hw t tR ht chP 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
  simp only [slotR, colourR, val_bind, val_pure, cwO, hs, e0, e1, e2, wireBound_seq]
  exact ⟨wireBound_gates_map F hFB _, ⟨⟨⟨⟨fun g hg => by simp at hg,
    ⟨wireBound_gates_map F hFB _, hch 0⟩, wireBound_gates_map F hFB _⟩,
    ⟨wireBound_gates_map F hFB _, hch 1⟩, wireBound_gates_map F hFB _⟩,
    ⟨wireBound_gates_map F hFB _, hch 2⟩, wireBound_gates_map F hFB _⟩,
    wireBound_gates_map F hFB _⟩⟩

end Slot

section SlotAny

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] [Rk Ro] {h j : ℕ} {CW CD : Type} [Fintype CW]
  [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD] [Rk CD] (Sc : Type) [Rk Sc] (nb wr : ℕ)
  (F : CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) → ℕ)
  (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = F v)
  (t : Fin h → Bool) (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i)
  (chP : ℕ → Cnt (Prg CRule ℕ))

lemma legalListR_val' (l : List (Gate ℕ)) :
    (Gen.Level.CWg.legalListR l).val = l.flatMap Gate.legal := flatMapC_legalR_val l

include hw ht in
/-- The value of the counted elementary call `d` for an arbitrary (not necessarily injective)
numbering of the colour's wires: the gate lists relabelled, then legalised. -/
lemma callR_val_eq' (d : Fin 3) :
    (callR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) wR tR chP d).val =
      .seq (.seq (.gates (((CWg.preC Ro h j CW CD Sc nb wr t d).map (Gate.map F)).flatMap
        Gate.legal)) (chP d).val)
        (.gates (((CWg.postC Ro h j CW CD Sc nb wr t d).map (Gate.map F)).flatMap
          Gate.legal)) := by
  have e1 := Gen.Level.CWg.preCR_val Ro h j CW CD Sc nb wr F wR hw t tR ht d
  have e2 := Gen.Level.CWg.postCR_val Ro h j CW CD Sc nb wr F wR hw t tR ht d
  simp only [callR, Gen.Level.CWg.preLegalR, Gen.Level.CWg.postLegalR, val_bind, val_pure,
    e1, e2, legalListR_val']

include hw ht in
/-- **The wires of the colour circuit of a slot are below `B`** when the numbering of the colour's
wires and the child descriptions are (for any numbering, not necessarily injective). -/
lemma wireBound_slotR' (t' : Fin h → Bool) (k : Ro ⊕ Fin 2) (δR : ℕ → Cnt Bool)
    (hδ : ∀ i : Fin h, (δR i).val = Prog.gx t t' i) {B : ℕ} (hFB : ∀ v, F v < B)
    (hch : ∀ d : Fin 3, Prg.WireBound B (chP d).val) :
    Prg.WireBound B (slotR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) wR
      (Rk.rk k) δR tR chP).val := by
  have hs := Gen.Level.CWg.shGR_val Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) F wR hw k
    (Prog.gx t t') δR hδ
  have e0 := callR_val_eq' Sc nb wr F wR hw t tR ht chP 0
  have e1 := callR_val_eq' Sc nb wr F wR hw t tR ht chP 1
  have e2 := callR_val_eq' Sc nb wr F wR hw t tR ht chP 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
  simp only [slotR, colourR, val_bind, val_pure, hs, e0, e1, e2, wireBound_seq]
  exact ⟨wireBound_gates_map F hFB _, ⟨⟨⟨⟨fun g hg => by simp at hg,
    ⟨wireBound_gates_legal F hFB _, hch 0⟩, wireBound_gates_legal F hFB _⟩,
    ⟨wireBound_gates_legal F hFB _, hch 1⟩, wireBound_gates_legal F hFB _⟩,
    ⟨wireBound_gates_legal F hFB _, hch 2⟩, wireBound_gates_legal F hFB _⟩,
    wireBound_gates_map F hFB _⟩⟩

end SlotAny

lemma repFree_slotR (O : CWgO) (wR : ℕ → Cnt ℕ) (kr : ℕ) (δR tR : ℕ → Cnt Bool)
    (chP : ℕ → Cnt (Prg CRule ℕ)) (hch : ∀ d : Fin 3, Prg.RepFree (chP d).val) :
    Prg.RepFree (slotR O wR kr δR tR chP).val := by
  simp only [slotR, colourR, callR, val_bind, val_pure]
  exact ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, hch 0⟩, trivial⟩, ⟨trivial, hch 1⟩, trivial⟩,
    ⟨trivial, hch 2⟩, trivial⟩, trivial⟩

/-! ### The time slots and the core -/

/-- The condition `e ∧ a` on the ranks of `Bool`. -/
def pAndR (a e : ℕ) : Cnt Bool := do
  let x ← eqN a 1
  let y ← eqN e 1
  pure (y && x)

/-- The condition `e ∧ ¬a` on the ranks of `Bool`. -/
def pAndNotR (a e : ℕ) : Cnt Bool := do
  let x ← eqN a 1
  let y ← eqN e 1
  pure (y && !x)

lemma pAndR_val (a e : Bool) :
    (pAndR (Rk.rk a : Fin 2) (Rk.rk e : Fin 2)).val = (e && a) := by
  cases a <;> cases e <;> rfl

lemma pAndNotR_val (a e : Bool) :
    (pAndNotR (Rk.rk a : Fin 2) (Rk.rk e : Fin 2)).val = (e && !a) := by
  cases a <;> cases e <;> rfl

lemma pAndR_cost_le {Z : ℕ} {a e : ℕ} (ha : a ≤ 1) (he : e ≤ 1) (hZ : 2 ≤ Z) :
    (pAndR a e).cost ≤ 2 * cB Z := by
  have h4 : 4 ≤ 2 ^ Z := by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
    omega
  simp only [pAndR, cost_bind, eqN_cost, cost_pure]
  have := cN_le_cB (Z := Z) (a := a) (b := 1) (by omega) (by omega)
  have := cN_le_cB (Z := Z) (a := e) (b := 1) (by omega) (by omega)
  omega

lemma pAndNotR_cost_le {Z : ℕ} {a e : ℕ} (ha : a ≤ 1) (he : e ≤ 1) (hZ : 2 ≤ Z) :
    (pAndNotR a e).cost ≤ 2 * cB Z := by
  have h4 : 4 ≤ 2 ^ Z := by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
    omega
  simp only [pAndNotR, cost_bind, eqN_cost, cost_pure]
  have := cN_le_cB (Z := Z) (a := a) (b := 1) (by omega) (by omega)
  have := cN_le_cB (Z := Z) (a := e) (b := 1) (by omega) (by omega)
  omega

/-- **The counted time slot** (`Level.tsMember`): the timestamp transposition enabled in the
adjoint (`e ∧ a`), the slot's description, the transposition enabled forward (`e ∧ ¬a`). The
timestamp, work and ancilla wires are numbered by `tsN`, `wkN`, `ancN`, the colours by `t0R`,
`t1R`. -/
def tsR (n nw : ℕ) (tsN wkN : ℕ → Cnt ℕ) (wa we : ℕ) (ancN : ℕ → Cnt ℕ)
    (t0R t1R : ℕ → Cnt Bool) (body : Cnt (Prg CRule ℕ)) : Cnt (Prg CRule ℕ) := do
  let pre ← TsCirc.tsCR n nw tsN wkN wa we ancN t0R t1R pAndR
  let b ← body
  let post ← TsCirc.tsCR n nw tsN wkN wa we ancN t0R t1R pAndNotR
  pure (.seq (.gates pre) (.seq b (.gates post)))

section Ts

variable {ι : Type} [Fintype ι] [DecidableEq ι] {h j : ℕ} {CW CD : Type} [Fintype CW]
  [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD] (f : ι → ℕ)
  (q : Prog.NW h j CW CD → ι) (wa we : ι) (anc : Fin (h + Fintype.card (Prog.WN h j CW) + 2) → ι)
  (t₀ t₁ : Fin h → Bool) (tsN wkN ancN : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool)
  (hts : ∀ i : Fin (h + 1), (tsN i).val = f (q (Sum.inl i)))
  (hwk : ∀ w : Prog.WN h j CW, (wkN (Rk.rk w)).val = f (q (Sum.inr (Sum.inl w))))
  (hanc : ∀ k : Fin (h + Fintype.card (Prog.WN h j CW) + 2), (ancN k).val = f (anc k))
  (ht0 : ∀ i : Fin h, (t0R i).val = t₀ i) (ht1 : ∀ i : Fin h, (t1R i).val = t₁ i)
  (body : Cnt (Prg CRule ℕ))
include hts hwk hanc ht0 ht1

lemma tsR_val_eq :
    (tsR h (Fintype.card (Prog.WN h j CW)) tsN wkN (f wa) (f we) ancN t0R t1R body).val =
      .seq (.gates ((TsCirc.tsC (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) wa we anc t₀ t₁
        fun a e => e && a).map (Gate.map f))) (.seq body.val
        (.gates ((TsCirc.tsC (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) wa we anc t₀ t₁
          fun a e => e && !a).map (Gate.map f)))) := by
  have e1 := TsCirc.tsCR_val f (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) wa we anc t₀ t₁
    (fun a e => e && a) tsN wkN ancN t0R t1R pAndR hts hwk hanc ht0 ht1 pAndR_val rfl
  have e2 := TsCirc.tsCR_val f (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) wa we anc t₀ t₁
    (fun a e => e && !a) tsN wkN ancN t0R t1R pAndNotR hts hwk hanc ht0 ht1 pAndNotR_val rfl
  simp only [tsR, val_bind, val_pure, e1, e2]

/-- **The counted time slot expands to the time slot relabelled** (`Level.tsMember`). -/
theorem tsR_val (c : Circ ι) (hb : Prg.circ CRule.sem body.val = c.map f) :
    Prg.circ CRule.sem
      (tsR h (Fintype.card (Prog.WN h j CW)) tsN wkN (f wa) (f we) ancN t0R t1R body).val =
      (Level.tsMember q wa we anc t₀ t₁ c).map f := by
  rw [tsR_val_eq f q wa we anc t₀ t₁ tsN wkN ancN t0R t1R hts hwk hanc ht0 ht1]
  simp only [circ_seq, circ_gates_map, hb, Level.tsMember, Circ.map_seq]

lemma feedOK_tsR (hb : Prg.FeedOK body.val) :
    Prg.FeedOK
      (tsR h (Fintype.card (Prog.WN h j CW)) tsN wkN (f wa) (f we) ancN t0R t1R body).val := by
  rw [tsR_val_eq f q wa we anc t₀ t₁ tsN wkN ancN t0R t1R hts hwk hanc ht0 ht1]
  exact ⟨trivial, hb, trivial⟩

lemma wireBound_tsR {B : ℕ} (hf : ∀ v, f v < B) (hb : Prg.WireBound B body.val) :
    Prg.WireBound B
      (tsR h (Fintype.card (Prog.WN h j CW)) tsN wkN (f wa) (f we) ancN t0R t1R body).val := by
  rw [tsR_val_eq f q wa we anc t₀ t₁ tsN wkN ancN t0R t1R hts hwk hanc ht0 ht1]
  exact ⟨wireBound_gates_map f hf _, hb, wireBound_gates_map f hf _⟩

end Ts

/-- **The counted core**: the chain of the counted time slots `0, …, n − 1`. -/
def coreR (n : ℕ) (G : ℕ → Cnt (Prg CRule ℕ)) : Cnt (Prg CRule ℕ) := do
  let rs ← Gen.rangeC n
  chainP G rs

lemma coreR_val_eq (n : ℕ) (G : ℕ → Cnt (Prg CRule ℕ)) :
    (coreR n G).val = chainD ((List.finRange n).map fun i : Fin n => (G i).val) := by
  simp only [coreR, val_bind, rangeC_val', chainP_val, chainD_range]

/-- **The counted core expands to the chain of the time slots relabelled.** -/
theorem coreR_val {ι : Type} [DecidableEq ι] (f : ι → ℕ) (n : ℕ) (c : Fin n → Circ ι)
    (G : ℕ → Cnt (Prg CRule ℕ)) (hG : ∀ i : Fin n, Prg.circ CRule.sem (G i).val = (c i).map f) :
    Prg.circ CRule.sem (coreR n G).val = (Colour.chainX c (List.finRange n)).map f := by
  rw [coreR_val_eq]
  exact circ_chainD f c (fun i : Fin n => (G i).val) (List.finRange n) fun i _ => hG i

lemma feedOK_coreR (n : ℕ) (G : ℕ → Cnt (Prg CRule ℕ))
    (hG : ∀ i : Fin n, Prg.FeedOK (G i).val) : Prg.FeedOK (coreR n G).val := by
  rw [coreR_val_eq]
  refine feedOK_chainD _ fun a ha => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact hG i

lemma repFree_tsR (n nw : ℕ) (tsN wkN : ℕ → Cnt ℕ) (wa we : ℕ) (ancN : ℕ → Cnt ℕ)
    (t0R t1R : ℕ → Cnt Bool) (body : Cnt (Prg CRule ℕ)) (hb : Prg.RepFree body.val) :
    Prg.RepFree (tsR n nw tsN wkN wa we ancN t0R t1R body).val := by
  simp only [tsR, val_bind, val_pure]
  exact ⟨trivial, hb, trivial⟩

lemma repFree_chainD : ∀ l : List (Prg CRule ℕ), (∀ a ∈ l, Prg.RepFree a) →
    Prg.RepFree (chainD l)
  | [], _ => trivial
  | a :: l, h =>
    ⟨h a List.mem_cons_self, repFree_chainD l fun b hb => h b (List.mem_cons_of_mem a hb)⟩

lemma repFree_coreR (n : ℕ) (G : ℕ → Cnt (Prg CRule ℕ))
    (hG : ∀ i : Fin n, Prg.RepFree (G i).val) : Prg.RepFree (coreR n G).val := by
  rw [coreR_val_eq]
  refine repFree_chainD _ fun a ha => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact hG i

lemma wireBound_coreR (n : ℕ) (G : ℕ → Cnt (Prg CRule ℕ)) {B : ℕ}
    (hG : ∀ i : Fin n, Prg.WireBound B (G i).val) : Prg.WireBound B (coreR n G).val := by
  rw [coreR_val_eq]
  refine wireBound_chainD B _ fun a ha => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact hG i

end InvG

end Gen

end Graded
