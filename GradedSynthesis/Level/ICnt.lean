import GradedSynthesis.Level.IInv
import GradedSynthesis.Level.USupplyCounts
import GradedSynthesis.Level.LfCount

/-!
# The resources of an invocation at height `h + 1`

The circuit `invC` of an invocation at height `h + 1` (Sections 7.3–7.5) with arbitrary
child calls `cs i` and arbitrary word circuits `w₁`, `w₂`: in the mode of its direction and enable
(two CNOTs before and after), it prepares the indicators of the full child label, runs the packed
supply with its corrections and the conditional reversal of the bundles, the node wrapper around
the two words and the timestamped product of its `s = 2^{hcL l h}` time slots, and erases the
indicators. Each time slot is the colour circuit of three child calls between the two grade-one
shifts, inside two timestamp transpositions.

* `noT_invC`: no `T` gates when the child calls and the words have none.
* `tofCount_invC_le`: at most `locT + T(w₁) + T(w₂) + s (3 T_c + slotT l h)` Toffoli gates on every
  record, when every child call has at most `T_c`; `locT` collects the indicator preparation
  twice (`prepT`, Eq. (220)), the supply stage (`supT`: decoders, flag reads, bank scatters and
  the corrections of the consumed phase state), the controlled swaps of the reversal (`revT`) and
  the `21` Toffoli gates of the node wrapper; `slotT` collects, per time slot, the two timestamp
  transpositions, the two grade-one shifts and the `gatesC` gates around the three calls.
* `opCount_invC_le`: the same for the operations (`locO`, `slotO`), with the reads in the exact
  form of `Gray.blockLen` (`Lf.corrLen`, Eq. (227) before its asymptotic bound).
* `card_IW`: the wires of an invocation are `locW` plus the scratch shared by its child calls.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank Colour Node Logical TsCirc

/-! ### General circuits -/

section Gen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The enable computation adds no Toffoli gate. -/
lemma tofCount_modeC (md : Fin 2 → ι) (en : ι) (body : Circ ι) :
    (modeC md en body).tofCount = body.tofCount := by
  simp [modeC, enG, Circ.tofCount_ofList, Gate.tof]

/-- The enable computation adds four CNOT gates. -/
lemma opCount_modeC (md : Fin 2 → ι) (en : ι) (body : Circ ι) :
    (modeC md en body).opCount = body.opCount + 4 := by
  simp [modeC, enG]
  omega

lemma noT_modeC (md : Fin 2 → ι) (en : ι) {body : Circ ι} (hb : body.NoT) :
    (modeC md en body).NoT := by
  have he : (Circ.ofList (enG md en)).NoT :=
    Circ.noT_ofList fun g hg => (classical_enG g hg).noT
  exact he.seq (hb.seq he)

variable {α : Type}

lemma tofCount_chainX (c : α → Circ ι) :
    ∀ l : List α, (chainX c l).tofCount = (l.map fun i => (c i).tofCount).sum
  | [] => rfl
  | i :: l => by simp [chainX, tofCount_chainX c l]

lemma opCount_chainX (c : α → Circ ι) :
    ∀ l : List α, (chainX c l).opCount = (l.map fun i => (c i).opCount).sum
  | [] => rfl
  | i :: l => by simp [chainX, opCount_chainX c l]

lemma noT_chainX (c : α → Circ ι) (hc : ∀ i, (c i).NoT) : ∀ l : List α, (chainX c l).NoT
  | [] => trivial
  | i :: l => (hc i).seq (noT_chainX c hc l)

/-- A chain of members with at most `B` Toffoli gates each has at most `|l| B`. -/
lemma tofCount_chainX_le (c : α → Circ ι) {B : ℕ} (hc : ∀ i, (c i).tofCount ≤ B) (l : List α) :
    (chainX c l).tofCount ≤ l.length * B := by
  rw [tofCount_chainX]
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith [hc i]

/-- A chain of members with at most `B` operations each has at most `|l| B`. -/
lemma opCount_chainX_le (c : α → Circ ι) {B : ℕ} (hc : ∀ i, (c i).opCount ≤ B) (l : List α) :
    (chainX c l).opCount ≤ l.length * B := by
  rw [opCount_chainX]
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith [hc i]

end Gen

/-! ### The node wrapper -/

section NodeGen

variable {h j : ℕ} {CW CD ι : Type} [Fintype CW] [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD]
  [Fintype ι] [DecidableEq ι]

lemma tof_hSel (L : NodeLay h j CW CD ι) : (L.hSel.map Gate.tof).sum = 0 := by
  apply List.sum_eq_zero
  intro n hn
  simp only [NodeLay.hSel, Circ.hLayer, List.map_map, List.mem_map, Function.comp_apply] at hn
  obtain ⟨w, -, rfl⟩ := hn
  rfl

lemma length_hSel (L : NodeLay h j CW CD ι) : L.hSel.length = 4 := by
  simp [NodeLay.hSel, Circ.hLayer, coinW]

lemma noT_hSel (L : NodeLay h j CW CD ι) : ∀ g ∈ L.hSel, g.NoT := by
  intro g hg
  simp only [NodeLay.hSel, Circ.hLayer, List.map_map, List.mem_map, Function.comp_apply] at hg
  obtain ⟨w, -, rfl⟩ := hg
  trivial

lemma noT_grPre' (wa we gw : ι) (an : Fin 2 → ι) : ∀ g ∈ grPre wa we gw an, g.NoT := by
  intro g hg
  simp only [grPre, grPh, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

lemma noT_grPost' (wa we gw : ι) (an : Fin 2 → ι) : ∀ g ∈ grPost wa we gw an, g.NoT := by
  intro g hg
  simp only [grPost, grPh, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

lemma noT_sfG' (sel : Fin 4 → ι) (we fl : ι) (an : Fin 5 → ι) : ∀ g ∈ sfG sel we fl an, g.NoT := by
  intro g hg
  simp only [sfG, sfPre, sfMid, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    trivial

/-- **The Toffoli gates of the node wrapper**: the two grade steps (`5` each) and the signs and
flag (`11`), besides the words and the product. -/
lemma tofCount_nodeC (L : NodeLay h j CW CD ι) (core w₁ w₂ : Circ ι) :
    (L.nodeC core w₁ w₂).tofCount = 21 + w₁.tofCount + core.tofCount + w₂.tofCount := by
  simp only [NodeLay.nodeC, Circ.tofCount_seq, Circ.tofCount_ofList, List.map_append,
    List.sum_append, tof_hSel, NodeLay.gPreG, NodeLay.gPostG, NodeLay.sfL, tof_grPre, tof_grPost,
    tof_sfG]
  omega

/-- **The gates of the node wrapper**: the selector Hadamards twice (`4` each), the two grade
steps (`10` each) and the signs and flag (`14`), besides the words and the product. -/
lemma opCount_nodeC (L : NodeLay h j CW CD ι) (core w₁ w₂ : Circ ι) :
    (L.nodeC core w₁ w₂).opCount = 42 + w₁.opCount + core.opCount + w₂.opCount := by
  simp only [NodeLay.nodeC, Circ.opCount_seq, Circ.opCount_ofList, List.length_append,
    length_hSel, NodeLay.gPreG, NodeLay.gPostG, NodeLay.sfL, length_grPre, length_grPost,
    length_sfG]
  omega

lemma noT_nodeC (L : NodeLay h j CW CD ι) {core w₁ w₂ : Circ ι} (hc : core.NoT) (h₁ : w₁.NoT)
    (h₂ : w₂.NoT) : (L.nodeC core w₁ w₂).NoT := by
  unfold NodeLay.nodeC
  refine (Circ.noT_ofList (noT_hSel L)).seq (h₁.seq ((Circ.noT_ofList ?_).seq (hc.seq
    ((Circ.noT_ofList ?_).seq (h₂.seq (Circ.noT_ofList ?_))))))
  · exact noT_grPre' _ _ _ _
  · exact noT_grPost' _ _ _ _
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact noT_sfG' _ _ _ _ g hg
    · exact noT_hSel L g hg

end NodeGen

/-! ### The timestamp transpositions -/

section TsGen

variable {h j : ℕ} {CW CD ι : Type} [Fintype CW] [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD]
  [Fintype ι] [DecidableEq ι]

/-- A member of the timestamped chain: the slot and two transpositions of at most
`2 (h + |WN|) + 6` Toffoli gates each. -/
lemma tofCount_tsMember_le (q : NW h j CW CD → ι) (wa we : ι)
    (anc : Fin (h + Fintype.card (WN h j CW) + 2) → ι) (t₀ t₁ : Fin h → Bool) (c : Circ ι) :
    (tsMember q wa we anc t₀ t₁ c).tofCount ≤
      c.tofCount + 2 * (2 * (h + Fintype.card (WN h j CW)) + 6) := by
  have h1 := tofCount_tsC_le (ts := q ∘ Sum.inl) (wk := q ∘ Sum.inr ∘ Sum.inl) (wa := wa)
    (we := we) (anc := anc) (t₀ := t₀) (t₁ := t₁) (P := fun a e => e && a)
  have h2 := tofCount_tsC_le (ts := q ∘ Sum.inl) (wk := q ∘ Sum.inr ∘ Sum.inl) (wa := wa)
    (we := we) (anc := anc) (t₀ := t₀) (t₁ := t₁) (P := fun a e => e && !a)
  unfold tsMember
  simp only [Circ.tofCount_seq]
  omega

/-- A member of the timestamped chain: the slot and two transpositions of at most
`8 (h + |WN|) + 14` gates each. -/
lemma opCount_tsMember_le (q : NW h j CW CD → ι) (wa we : ι)
    (anc : Fin (h + Fintype.card (WN h j CW) + 2) → ι) (t₀ t₁ : Fin h → Bool) (c : Circ ι) :
    (tsMember q wa we anc t₀ t₁ c).opCount ≤
      c.opCount + 2 * (8 * (h + Fintype.card (WN h j CW)) + 14) := by
  have h1 := opCount_tsC_le (ts := q ∘ Sum.inl) (wk := q ∘ Sum.inr ∘ Sum.inl) (wa := wa)
    (we := we) (anc := anc) (t₀ := t₀) (t₁ := t₁) (P := fun a e => e && a)
  have h2 := opCount_tsC_le (ts := q ∘ Sum.inl) (wk := q ∘ Sum.inr ∘ Sum.inl) (wa := wa)
    (we := we) (anc := anc) (t₀ := t₀) (t₁ := t₁) (P := fun a e => e && !a)
  unfold tsMember
  simp only [Circ.opCount_seq]
  omega

lemma noT_tsMember (q : NW h j CW CD → ι) (wa we : ι)
    (anc : Fin (h + Fintype.card (WN h j CW) + 2) → ι) (t₀ t₁ : Fin h → Bool) {c : Circ ι}
    (hc : c.NoT) : (tsMember q wa we anc t₀ t₁ c).NoT := by
  unfold tsMember
  exact (Circ.noT_ofList fun g hg => (classical_tsC g hg).noT).seq
    (hc.seq (Circ.noT_ofList fun g hg => (classical_tsC g hg).noT))

end TsGen

/-! ### The colour circuit of a time slot with an arbitrary call circuit -/

section SlotGen

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {Rc : Type} [Fintype Rc]
  [DecidableEq Rc] {Li : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Rk CW] [Fintype CD]
  [DecidableEq CD] {U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)}

lemma noT_callDE (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U) (hc : c.circ.NoT) (t : Fin h → Bool) (d : Fin 3) :
    (CWg.callDE ro ad c t d).NoT := by
  unfold CWg.callDE
  exact ((Circ.elem_legal (Circ.noT_ofList (CWg.noT_preC t d))).noT.seq (hc.map _)).seq
    (Circ.elem_legal (Circ.noT_ofList (CWg.noT_postC t d))).noT

/-- The colour circuit of a time slot has no `T` gates when its call circuit has none. -/
lemma noT_colourSG (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U) (hc : c.circ.NoT) (t t' : Fin h → Bool) (k : Ro ⊕ Fin 2) :
    (colourSG ro ad c t t' k).NoT := by
  have hs : (Circ.ofList (CWg.shG Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW) k
      (gx t t'))).NoT := Circ.noT_ofList fun g hg => (CWg.shG_elem k _ g hg).noT
  unfold colourSG colourGE
  have h0 : (Circ.stop.seq (CWg.callDE ro ad c t 0)).NoT :=
    Circ.NoT.seq (c := Circ.stop) trivial (noT_callDE ro ad c hc t 0)
  exact hs.seq (((h0.seq (noT_callDE ro ad c hc t 1)).seq (noT_callDE ro ad c hc t 2)).seq hs)

/-- **The Toffoli gates of a time slot**, for any call circuit: the two grade-one shifts (`h`
each), the three calls and the `gatesC` gates around them (as `colourSG_counts`, without assuming
an elementary call circuit). -/
lemma tofCount_colourSG_le (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U) (t t' : Fin h → Bool) (k : Ro ⊕ Fin 2) :
    (colourSG ro ad c t t' k).tofCount ≤
      2 * h + (3 * c.circ.tofCount + gatesC h j (nWg h j CW)) := by
  have hl := CWg.length_prepost_le (Ro := Ro) (j := j) (CW := CW) (CD := CD) (Sc := c.Sc)
    (nb := c.nb) (wr := c.w) t
  have ht := CWg.tof_shG_le (Ro := Ro) (j := j) (CW := CW) (CD := CD) (Sc := c.Sc) (nb := c.nb)
    (wr := c.w) k (gx t t')
  have h0 := CWg.tofCount_callDE ro ad c t 0
  have h1 := CWg.tofCount_callDE ro ad c t 1
  have h2 := CWg.tofCount_callDE ro ad c t 2
  have t0 : (Circ.stop : Circ (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW))).tofCount =
    0 := rfl
  unfold colourSG colourGE
  simp only [Circ.tofCount_seq, Circ.tofCount_ofList, t0]
  omega

/-- **The operations of a time slot**, for any call circuit. -/
lemma opCount_colourSG_le (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U) (t t' : Fin h → Bool) (k : Ro ⊕ Fin 2) :
    (colourSG ro ad c t t' k).opCount ≤
      2 * h + (3 * c.circ.opCount + 3 * gatesC h j (nWg h j CW)) := by
  have hl := CWg.length_prepost_le (Ro := Ro) (j := j) (CW := CW) (CD := CD) (Sc := c.Sc)
    (nb := c.nb) (wr := c.w) t
  have hn := CWg.length_shG_le (Ro := Ro) (j := j) (CW := CW) (CD := CD) (Sc := c.Sc)
    (nb := c.nb) (wr := c.w) k (gx t t')
  have h0 := CWg.opCount_callDE ro ad c t 0
  have h1 := CWg.opCount_callDE ro ad c t 1
  have h2 := CWg.opCount_callDE ro ad c t 2
  have o0 : (Circ.stop : Circ (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW))).opCount =
    0 := rfl
  unfold colourSG colourGE
  simp only [Circ.opCount_seq, Circ.opCount_ofList, o0]
  omega

end SlotGen

/-! ### The resource functions -/

section Defs

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ)

/-- **The Toffoli gates of the indicator preparation** (Eq. (220)): the decoder of the full child
label (`2^{L'} − 1`, `L' = Lch P h Li`) and the combined indicators (`2^{L_r} 2^{L'}`). -/
def prepT : ℕ := (2 ^ Lch P h Li - 1) + 2 ^ Lr * 2 ^ Lch P h Li

/-- The gates of the indicator preparation: `2^{L' + 1} − 1 + 2^{L_r} 2^{L'}`. -/
def prepO : ℕ := (2 ^ (Lch P h Li + 1) - 1) + 2 ^ Lr * 2 ^ Lch P h Li

/-- **The Toffoli gates of the supply stage** (`USup.counts_pSupG`): the decoders of the group and
entry registers in both directions, the flag reads of the copies, the two scatters of the bank
preparation in both directions, and the correction of the consumed phase state (a read of
`2^{L_c} k` Toffoli gates and its reversal, `k = kr (h + 1)`). -/
def supT : ℕ :=
  2 * ((2 ^ P.gI h - 1) + (2 ^ P.kI h - 1)) +
    (2 * (Hn l h * (P.wid h + P.wid h) * (3 * ((P.sp h).q * (P.sp h).q) + 2 * (P.sp h).q)) +
      (2 * (2 * (P.wid h * (2 * ((P.sp h).rt.k * 2 ^ (P.sp h).rt.k) + 3 * (P.sp h).Rb))) +
        2 * (2 ^ Lc * P.kr (h + 1))))

/-- **The operations of the supply stage** (`USup.counts_pSupG`), with the correction bounded
uniformly in the table by `Lf.corrLen` (two reads with `a = 2^{L_r} 2^{L_i}` inputs and
`b = 2^{L_c} k` outputs, Eq. (227)). -/
def supO : ℕ :=
  2 * ((2 ^ (P.gI h + 1) - 1) + (2 ^ (P.kI h + 1) - 1)) +
    (Hn l h * 3 * (P.wid h + P.wid h) +
      2 * (6 * ((P.sp h).q * (P.sp h).q) +
        Hn l h * (P.wid h + P.wid h) * (3 * ((P.sp h).q * (P.sp h).q) + 2 * (P.sp h).q)) +
      (2 * (2 * (nEv (P.sp h).q (Hn l h) * P.wid h) +
          2 * (P.wid h * (2 * nEv (P.sp h).q (Hn l h) + 6 * ((P.sp h).rt.k * 2 ^ (P.sp h).rt.k) +
            3 * (P.sp h).Rb))) +
        2 * (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb * (P.sp h).M) +
        (3 * ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) + Lf.corrLen Lr Lc Li (P.kr (h + 1)))))

/-- **The controlled swaps of the conditional reversal of the bundles**: `⌊s/2⌋ · B · 3 · 2w`
(`RRev.counts_revG_bundle`). -/
def revT : ℕ := 2 ^ hcL l h / 2 * nbOf h * (3 * (P.wid h + P.wid h))

/-- **The local Toffoli gates of an invocation at height `h + 1`**: the indicator preparation
and its erasure, the supply stage, the reversal of the bundles and the `21` Toffoli gates of the
node wrapper (grade steps, signs and flag). -/
def locT : ℕ := 2 * prepT P h Lr Li + supT P h Lc + revT P h + 21

/-- **The local operations of an invocation at height `h + 1`**: the indicator preparation and
its erasure, the supply stage, the reversal of the bundles (three gates per swap), the `42` gates
of the node wrapper and the `4` CNOT gates of the enable. -/
def locO : ℕ := 2 * prepO P h Lr Li + supO P h Lr Lc Li + 3 * revT P h + 46

/-- **The Toffoli overhead of one time slot**: the two timestamp transpositions, the two
grade-one shifts and the `gatesC` gates around the three calls. -/
noncomputable def slotT (l h : ℕ) : ℕ :=
  2 * (2 * (hcL l h + nWg (hcL l h) (jcL l h) (CWt l h)) + 6) +
    (2 * hcL l h + gatesC (hcL l h) (jcL l h) (nWg (hcL l h) (jcL l h) (CWt l h)))

/-- **The operation overhead of one time slot.** -/
noncomputable def slotO (l h : ℕ) : ℕ :=
  2 * (8 * (hcL l h + nWg (hcL l h) (jcL l h) (CWt l h)) + 14) +
    (2 * hcL l h + 3 * gatesC (hcL l h) (jcL l h) (nWg (hcL l h) (jcL l h) (CWt l h)))

/-- **The wires of an invocation besides the scratch of its child calls**: the read-only region
(outer label, row, column and combined indicators, read scratch of `kr (h + 1)`-bit words), the
inner label, the mode wires, the persistent wires, the resource register, and the scratch: the
enable, the internal and combined indicators of the full child label, the read scratch of the
child calls and of the seed loads, the word registers, the supply's registers, the ancillas of
the node wrapper and of the timestamp transpositions, and the shared registers of the slots. -/
noncomputable def locW : ℕ :=
  (Lr + Lc + Li) + (2 ^ Lr + 2 ^ Lc + 2 ^ Lr * 2 ^ Li) +
    (2 ^ Lc * P.kr (h + 1) + P.kr (h + 1) + 1) + P.Lin (h + 1) + 2 + Fintype.card (CXh l (h + 1)) +
    (P.wid (h + 1) + P.wid (h + 1)) +
    (1 + 2 ^ Lch P h Li + 2 ^ Lr * 2 ^ Lch P h Li + (2 ^ Lc * P.kr h + (P.kr h + 1)) +
      (2 ^ Lc * rS l h + 1) + (2 + (rS l h + Fintype.card (SwT l h))) + Fintype.card (SupS P h) +
      7 + Fintype.card (TsA l h) + Fintype.card (PieceR l h))

end Defs

/-! ### The wires -/

section Wires

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- **The wires of an invocation at height `h + 1`**: `locW` and the scratch of the child calls. -/
theorem card_IW : Fintype.card (IW P h Lr Lc Li Scc) = locW P h Lr Lc Li + Fintype.card Scc := by
  have hn : nbOf (h + 1) = 1 := rfl
  simp only [IW, Plan.CW, CallW, ScN, ScR, ScW, ScL, locW, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_unit, hn]
  ring

end Wires

/-! ### The components of an invocation -/

section Slot

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

lemma noT_slotC (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (i : Fin (2 ^ hcL l h)) (c : Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hc : P.CallRec hl (childDesc P hl h Lr Lc Li desc i) c (teleWeights (P.A h))) (hcT : c.NoT) :
    (slotC P hl h Lr Lc Li Scc hh desc i c hc).NoT := by
  unfold slotC
  exact (noT_colourSG _ _ (mkCallT P hl h Lr Lc Li Scc hh desc i c hc) hcT _ _ _).map _

lemma tofCount_slotC_le (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (i : Fin (2 ^ hcL l h)) (c : Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hc : P.CallRec hl (childDesc P hl h Lr Lc Li desc i) c (teleWeights (P.A h))) :
    (slotC P hl h Lr Lc Li Scc hh desc i c hc).tofCount ≤
      2 * hcL l h + (3 * c.tofCount +
        gatesC (hcL l h) (jcL l h) (nWg (hcL l h) (jcL l h) (CWt l h))) := by
  unfold slotC
  rw [Circ.tofCount_map]
  exact tofCount_colourSG_le _ _ _ _ _ _

lemma opCount_slotC_le (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (i : Fin (2 ^ hcL l h)) (c : Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hc : P.CallRec hl (childDesc P hl h Lr Lc Li desc i) c (teleWeights (P.A h))) :
    (slotC P hl h Lr Lc Li Scc hh desc i c hc).opCount ≤
      2 * hcL l h + (3 * c.opCount +
        3 * gatesC (hcL l h) (jcL l h) (nWg (hcL l h) (jcL l h) (CWt l h))) := by
  unfold slotC
  rw [Circ.opCount_map]
  exact opCount_colourSG_le _ _ _ _ _ _

/-- The timestamped product has no `T` gates when the child calls have none. -/
lemma noT_coreI (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (hT : ∀ i, (cs i).NoT) : (coreI P hl h Lr Lc Li Scc hh desc cs hcs).NoT := by
  unfold coreI
  exact noT_chainX _ (fun i => noT_tsMember _ _ _ _ _ _
    (noT_slotC P hl h Lr Lc Li Scc hh desc i (cs i) (hcs i) (hT i))) _

/-- **The Toffoli gates of the timestamped product**: `s (3 T_c + slotT)` for child calls with at
most `T_c` Toffoli gates, `s = 2^{hcL l h}` time slots. -/
lemma tofCount_coreI_le (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    {Tc : ℕ} (hT : ∀ i, (cs i).tofCount ≤ Tc) :
    (coreI P hl h Lr Lc Li Scc hh desc cs hcs).tofCount ≤ 2 ^ hcL l h * (3 * Tc + slotT l h) := by
  unfold coreI
  refine (tofCount_chainX_le _ (fun i => ?_) _).trans (by rw [List.length_finRange])
  refine (tofCount_tsMember_le _ _ _ _ _ _ _).trans ?_
  have h1 := tofCount_slotC_le P hl h Lr Lc Li Scc hh desc i (cs i) (hcs i)
  have h2 := hT i
  have e : Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) = nWg (hcL l h) (jcL l h) (CWt l h) :=
    rfl
  rw [e]
  unfold slotT
  omega

/-- **The operations of the timestamped product**: `s (3 O_c + slotO)` for child calls with at
most `O_c` operations. -/
lemma opCount_coreI_le (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    {Oc : ℕ} (hO : ∀ i, (cs i).opCount ≤ Oc) :
    (coreI P hl h Lr Lc Li Scc hh desc cs hcs).opCount ≤ 2 ^ hcL l h * (3 * Oc + slotO l h) := by
  unfold coreI
  refine (opCount_chainX_le _ (fun i => ?_) _).trans (by rw [List.length_finRange])
  refine (opCount_tsMember_le _ _ _ _ _ _ _).trans ?_
  have h1 := opCount_slotC_le P hl h Lr Lc Li Scc hh desc i (cs i) (hcs i)
  have h2 := hO i
  have e : Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) = nWg (hcL l h) (jcL l h) (CWt l h) :=
    rfl
  rw [e]
  unfold slotO
  omega

end Slot

section Sup

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

lemma noT_corrI (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (s : Bits (Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h))) :
    ∀ g ∈ corrI P hl h Lr Lc Li Scc desc s, g.NoT := by
  intro g hg
  simp only [corrI, Circ.wordCorr, Ext.corrLoad, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact (Ext.extRead_classical _ _ _ _ _ _ g hg).noT
  · simp only [Circ.wordApply, List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨k, -, rfl⟩ | rfl <;> trivial
  · exact (Ext.extRead_classical _ _ _ _ _ _ g hg).noT

/-- The Toffoli gates of a correction of the supply: `2 · 2^{L_c} kr (h + 1)`. -/
lemma tof_corrI (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (s : Bits (Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h))) :
    ((corrI P hl h Lr Lc Li Scc desc s).map Gate.tof).sum = 2 * (2 ^ Lc * P.kr (h + 1)) := by
  rw [← Circ.tofCount_ofList]
  exact Ext.tofCount_extCorr _ _ _ _ _ _ _ _ s

/-- The gates of a correction of the supply, uniform in the table. -/
lemma length_corrI_le (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (s : Bits (Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h))) :
    (corrI P hl h Lr Lc Li Scc desc s).length ≤ Lf.corrLen Lr Lc Li (P.kr (h + 1)) := by
  change _ ≤ Lf.corrLen Lr Lc Li ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h + 1)
  unfold corrI Lf.corrLen
  rw [length_wordCorr, Ext.corrLoad]
  have := Ext.length_extRead_le (Ext.corrTab (QI P hl h Lr Lc Li desc) s)
    (fun p => (CallW.ro (RoC.iG p) : IW P h Lr Lc Li Scc)) (fun c => CallW.ro (RoC.iC c))
    (wdI P h Lr Lc Li Scc) (CallW.ro RoC.ax)
    (Fin.append (tgC P h Lr Lc Li Scc) fun _ : Fin 1 => tgC₀ P h Lr Lc Li Scc)
  omega

lemma tofCount_revI :
    (Circ.ofList (RRev.revG (ulay P h Lr Lc Li Scc).W.yW (RRev.revTG (hHn h))
      (waW P h Lr Lc Li Scc))).tofCount = revT P h := by
  rw [Circ.tofCount_ofList, RRev.tof_revG, RRev.card_lowRev]
  rfl

lemma opCount_revI :
    (Circ.ofList (RRev.revG (ulay P h Lr Lc Li Scc).W.yW (RRev.revTG (hHn h))
      (waW P h Lr Lc Li Scc))).opCount = 3 * revT P h := by
  rw [Circ.opCount_ofList, RRev.length_revG, RRev.card_lowRev]
  rfl

lemma noT_supI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    (supI P hl h Lr Lc Li Scc desc).NoT := by
  unfold supI
  exact (USup.noT_pSupG _ _ _ _ _ _ _ (noT_corrI P hl h Lr Lc Li Scc desc)).seq
    (Circ.noT_ofList fun g hg => (RRev.classical_revG _ g hg).noT)

/-- **The Toffoli gates of the supply stage**: `supT + revT`. -/
lemma tofCount_supI_le (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    (supI P hl h Lr Lc Li Scc desc).tofCount ≤ supT P h Lc + revT P h := by
  unfold supI
  rw [Circ.tofCount_seq, tofCount_revI]
  have := (USup.counts_pSupG (P.sp h).rt (ulay P h Lr Lc Li Scc) (P.wid_pos h) (P.sp h).encG
    (P.sp h).enc (P.sp h).m' (corrI P hl h Lr Lc Li Scc desc)
    (fun s => length_corrI_le P hl h Lr Lc Li Scc desc s)
    (fun s => (tof_corrI P hl h Lr Lc Li Scc desc s).le)).1
  unfold supT
  omega

/-- **The operations of the supply stage**: `supO + 3 revT`. -/
lemma opCount_supI_le (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    (supI P hl h Lr Lc Li Scc desc).opCount ≤ supO P h Lr Lc Li + 3 * revT P h := by
  unfold supI
  rw [Circ.opCount_seq, opCount_revI]
  have := (USup.counts_pSupG (P.sp h).rt (ulay P h Lr Lc Li Scc) (P.wid_pos h) (P.sp h).encG
    (P.sp h).enc (P.sp h).m' (corrI P hl h Lr Lc Li Scc desc)
    (fun s => length_corrI_le P hl h Lr Lc Li Scc desc s)
    (fun s => (tof_corrI P hl h Lr Lc Li Scc desc s).le)).2
  unfold supO
  omega

end Sup

section Prep

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

lemma tofCount_prepI : (Circ.ofList (prepI P h Lr Lc Li Scc)).tofCount = prepT P h Lr Li :=
  Ext.tofCount_gPrep _ _ _ _

lemma tofCount_prepI_rev :
    (Circ.ofList (prepI P h Lr Lc Li Scc).reverse).tofCount = prepT P h Lr Li := by
  rw [Circ.tofCount_ofList, List.map_reverse, List.sum_reverse, ← Circ.tofCount_ofList]
  exact tofCount_prepI P h Lr Lc Li Scc

lemma opCount_prepI : (Circ.ofList (prepI P h Lr Lc Li Scc)).opCount = prepO P h Lr Li :=
  Ext.opCount_gPrep _ _ _ _

lemma opCount_prepI_rev :
    (Circ.ofList (prepI P h Lr Lc Li Scc).reverse).opCount = prepO P h Lr Li := by
  rw [Circ.opCount_ofList, List.length_reverse, ← Circ.opCount_ofList]
  exact opCount_prepI P h Lr Lc Li Scc

lemma noT_prepI : (Circ.ofList (prepI P h Lr Lc Li Scc)).NoT :=
  Circ.noT_ofList fun g hg => (prepI_classical P h Lr Lc Li Scc g hg).noT

lemma noT_prepI_rev : (Circ.ofList (prepI P h Lr Lc Li Scc).reverse).NoT :=
  Circ.noT_ofList fun g hg => (prepI_classical P h Lr Lc Li Scc g (List.mem_reverse.1 hg)).noT

end Prep

/-! ### The invocation -/

section Inv

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- **An invocation has no `T` gates** when its child calls and its words have none. -/
theorem noT_invC (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (w₁ w₂ : Circ (IW P h Lr Lc Li Scc)) (hT : ∀ i, (cs i).NoT) (h₁ : w₁.NoT) (h₂ : w₂.NoT) :
    (invC P hl h Lr Lc Li Scc hh desc cs hcs w₁ w₂).NoT := by
  unfold invC bodyI
  exact noT_modeC _ _ ((noT_prepI P h Lr Lc Li Scc).seq ((noT_supI P hl h Lr Lc Li Scc desc).seq
    ((noT_nodeC _ (noT_coreI P hl h Lr Lc Li Scc hh desc cs hcs hT) h₁ h₂).seq
      (noT_prepI_rev P h Lr Lc Li Scc))))

/-- **The Toffoli count of an invocation at height `h + 1`**: for child calls with at most `T_c`
Toffoli gates on every record, at most `locT + T(w₁) + T(w₂) + s (3 T_c + slotT)`,
`s = 2^{hcL l h}`. -/
theorem tofCount_invC_le (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (w₁ w₂ : Circ (IW P h Lr Lc Li Scc)) {Tc : ℕ} (hT : ∀ i, (cs i).tofCount ≤ Tc) :
    (invC P hl h Lr Lc Li Scc hh desc cs hcs w₁ w₂).tofCount ≤
      locT P h Lr Lc Li + w₁.tofCount + w₂.tofCount + 2 ^ hcL l h * (3 * Tc + slotT l h) := by
  unfold invC bodyI
  rw [tofCount_modeC]
  simp only [Circ.tofCount_seq, tofCount_nodeC]
  have h3 := tofCount_prepI P h Lr Lc Li Scc
  have h4 := tofCount_prepI_rev P h Lr Lc Li Scc
  have h1 := tofCount_supI_le P hl h Lr Lc Li Scc desc
  have h2 := tofCount_coreI_le P hl h Lr Lc Li Scc hh desc cs hcs hT
  unfold locT
  omega

/-- **The operation count of an invocation at height `h + 1`**: for child calls with at most
`O_c` operations on every record, at most `locO + O(w₁) + O(w₂) + s (3 O_c + slotO)`. -/
theorem opCount_invC_le (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (w₁ w₂ : Circ (IW P h Lr Lc Li Scc)) {Oc : ℕ} (hO : ∀ i, (cs i).opCount ≤ Oc) :
    (invC P hl h Lr Lc Li Scc hh desc cs hcs w₁ w₂).opCount ≤
      locO P h Lr Lc Li + w₁.opCount + w₂.opCount + 2 ^ hcL l h * (3 * Oc + slotO l h) := by
  unfold invC bodyI
  rw [opCount_modeC]
  simp only [Circ.opCount_seq, opCount_nodeC]
  have h3 := opCount_prepI P h Lr Lc Li Scc
  have h4 := opCount_prepI_rev P h Lr Lc Li Scc
  have h1 := opCount_supI_le P hl h Lr Lc Li Scc desc
  have h2 := opCount_coreI_le P hl h Lr Lc Li Scc hh desc cs hcs hO
  unfold locO
  omega

end Inv

end Level

end Graded
