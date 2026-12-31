import GradedSynthesis.Colour.MidT
import GradedSynthesis.GNode.ColTest

/-!
# The enabled direction-selected child at the last internal level

On the wires of one colour operation (`Colour/Layout.lean`), the selection `selT U t` of
Section 4.1, controlled by a computed enable, is one
selected leaf call between classical gate lists:

1. the colour test: a Boolean program (`colQ`, `2h` gates) loads `e = qe ∧ colour(p, r) = t`
   from the enable `qe` and the group bits of the two address registers into a fresh wire;
2. the call's mode wires receive `(e ∧ g, e ∧ ¬g)` (`muG`), `g` the grade, so that the call
   applies `U_{pr}` on grade one, `U_{pr}ᴴ` on grade zero and the identity when `e` is false;
3. the selected leaf call;
4. the mode wires are erased, the grade is flipped by `e`, and the colour test is uncomputed.

All gates are `X`, CNOT or Toffoli. `child_nf`: on inputs whose computed wires and mode wires are
clean, the steps around the call's operator act as the normal form
`mono (togC t) 1 * blk qL (Achild t f V)`: the grade flipped where `e` holds, and on the child
wires `U` or `Uᴴ` of the word `f x (p, r)` selected by the label and the address.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog SelLeaf Micro.SLP Node

/-! ### The colour test as a Boolean program -/

section ColQ

variable (h : ℕ) (t : Fin h → Bool)

/-- Bit `i` of the colour as a function of a natural index. -/
def tN (i : ℕ) : Bool := if hi : i < h then t ⟨i, hi⟩ else false

/-- The accumulator signals of the `AND` chain. -/
def accQ : ℕ → ℕ
  | 0 => 0
  | b + 1 => 2 * h + 1 + h + b

/-- **The colour-test gates**: `h` comparisons `[p_i ⊕ r_i = t_i]` and the `AND` chain from the
enable. -/
def colQGates : List G :=
  (List.range h).map (fun i => (⟨1 + i, 1 + h + i, !(tN h t i), true, true, false⟩ : G)) ++
    (List.range h).map (fun i => gAnd (accQ h i) (2 * h + 1 + i))

lemma length_colQGates : (colQGates h t).length = 2 * h := by
  simp [colQGates]; ring

lemma accQ_lt (b : ℕ) : accQ h b < 2 * h + 1 + h + b := by
  cases b with
  | zero => simp [accQ]
  | succ b => simp only [accQ]; omega

/-- **The colour test on its signals.** -/
lemma colQ_val (e : ℕ → Bool) :
    ∀ b ≤ h, val (2 * h + 1) (colQGates h t) e (accQ h b) =
      (e 0 && decide (∀ i < b, xor (e (1 + i)) (e (1 + h + i)) = tN h t i)) := by
  set V := val (2 * h + 1) (colQGates h t) e with hV
  have hc := consC_val (2 * h + 1) (colQGates h t) e
  rw [← hV, colQGates, consC_append] at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [List.length_map, List.length_range] at h2
  have hVe : ∀ i < 2 * h + 1, V i = e i := fun i hi => val_of_lt _ _ hi
  have hY : ∀ i < h, V (2 * h + 1 + i) = decide (xor (e (1 + i)) (e (1 + h + i)) = tN h t i) := by
    intro i hi
    have := h1 i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, evq_of_lt V (by simp only; omega) (by simp only; omega)]
    unfold BGate.eval
    simp only
    rw [hVe (1 + i) (by omega), hVe (1 + h + i) (by omega)]
    cases e (1 + i) <;> cases e (1 + h + i) <;> cases tN h t i <;> rfl
  have hC : ∀ i < h, V (2 * h + 1 + h + i) = (V (accQ h i) && V (2 * h + 1 + i)) := by
    intro i hi
    have := h2 i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, evq_gAnd V (accQ_lt h i) (by omega)]
  intro b
  induction b with
  | zero =>
    intro _
    show V 0 = _
    rw [hVe 0 (by omega)]
    simp
  | succ b ih =>
    intro hb
    show V (2 * h + 1 + h + b) = _
    rw [hC b (by omega), ih (by omega), hY b (by omega)]
    have : decide (∀ i < b + 1, xor (e (1 + i)) (e (1 + h + i)) = tN h t i) =
        (decide (∀ i < b, xor (e (1 + i)) (e (1 + h + i)) = tN h t i) &&
          decide (xor (e (1 + b)) (e (1 + h + b)) = tN h t b)) := by
      by_cases hp : ∀ i < b, xor (e (1 + i)) (e (1 + h + i)) = tN h t i
      · by_cases hq : xor (e (1 + b)) (e (1 + h + b)) = tN h t b
        · rw [decide_eq_true (fun i hi => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
            · exact hp i hi
            · subst hi; exact hq), decide_eq_true hp, decide_eq_true hq]; rfl
        · rw [decide_eq_false (fun hh => hq (hh b (by omega))), decide_eq_false hq]; simp
      · rw [decide_eq_false (fun hh => hp (fun i hi => hh i (by omega))), decide_eq_false hp]
        simp
    rw [this, Bool.and_assoc]

/-- **The colour-test program**: inputs `qe`, then the group bits of `p` and of `r`. -/
def colQ : BProg (Fin (2 * h + 1)) (colQGates h t).length (Fin 1) :=
  toBProg (2 * h + 1) (colQGates h t) (fun _ => accQ h h) (fun _ => by
    rw [length_colQGates]
    cases h with
    | zero => simp [accQ]
    | succ b => simp only [accQ]; omega)

/-- The inputs of the colour test in signal order. -/
def eIQ : Fin 1 ⊕ (Fin h ⊕ Fin h) ≃ Fin (2 * h + 1) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by ring)))

lemma val_eIQ_e : (eIQ h (.inl 0)).val = 0 := rfl

lemma val_eIQ_p (i : Fin h) : (eIQ h (.inr (.inl i))).val = 1 + i := rfl

lemma val_eIQ_r (i : Fin h) : (eIQ h (.inr (.inr i))).val = 1 + (h + i) := rfl

lemma extX_eIQ (v : Bits (Fin 1 ⊕ (Fin h ⊕ Fin h))) (c : Fin 1 ⊕ (Fin h ⊕ Fin h)) :
    extX (v ∘ (eIQ h).symm) (eIQ h c).val = v c := by
  unfold extX
  rw [dif_pos (eIQ h c).isLt]
  simp

/-- **The colour test on its inputs**: `qe ∧ p ⊕ r = t` on the group bits. -/
theorem colQ_eval_inp (v : Bits (Fin 1 ⊕ (Fin h ⊕ Fin h))) (o : Fin 1) :
    (colQ h t).eval (v ∘ (eIQ h).symm) o =
      (v (.inl 0) && decide (gx (v ∘ Sum.inr ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inr) = t)) := by
  rw [colQ, toBProg_eval, colQ_val h t _ h le_rfl]
  have e0 : extX (v ∘ (eIQ h).symm) 0 = v (.inl 0) := by
    have := extX_eIQ h v (.inl 0); rwa [val_eIQ_e] at this
  have ep : ∀ i : Fin h, extX (v ∘ (eIQ h).symm) (1 + i) = v (.inr (.inl i)) := by
    intro i; have := extX_eIQ h v (.inr (.inl i)); rwa [val_eIQ_p] at this
  have er : ∀ i : Fin h, extX (v ∘ (eIQ h).symm) (1 + h + i) = v (.inr (.inr i)) := by
    intro i; have := extX_eIQ h v (.inr (.inr i))
    rw [val_eIQ_r] at this; rwa [← Nat.add_assoc] at this
  rw [e0]
  congr 1
  apply decide_eq_decide.2
  constructor
  · intro hh
    funext i
    have := hh i i.isLt
    rw [ep i, er i] at this
    simpa [gx, tN, i.isLt] using this
  · intro hh i hi
    rw [ep ⟨i, hi⟩, er ⟨i, hi⟩]
    have := congrFun hh ⟨i, hi⟩
    simpa [gx, tN, hi] using this

lemma colQ_andCount : (colQ h t).andCount ≤ 2 * h :=
  (BProg.andCount_le _).trans (length_colQGates h t).le

end ColQ

/-! ### Boolean programs placed on a wire set -/

section Place

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I K' : Type} [Fintype I] [DecidableEq I]
  [Fintype K'] [DecidableEq K'] [Enum K'] {ng : ℕ}

/-- **A Boolean program placed on a wire set**: inputs `inp`, outputs and work wires `outw`. -/
noncomputable def ploadC (inp : I → ι) (outw : K' ⊕ Fin ng → ι) (B : BProg I ng K') :
    List (Gate ι) :=
  (bloadI (id : I → I) B).map (Gate.map (Sum.elim inp outw))

lemma ploadC_classical (inp : I → ι) (outw : K' ⊕ Fin ng → ι) (B : BProg I ng K') :
    ∀ g ∈ ploadC inp outw B, Circ.Classical g := by
  intro g hg
  simp only [ploadC, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have := bloadI_classical id B g₀ hg₀
  cases g₀ <;> exact this

lemma ploadC_frame (inp : I → ι) (outw : K' ⊕ Fin ng → ι) (B : BProg I ng K') :
    Circ.Frame (ploadC inp outw B) (fun w => ∃ u, Sum.elim inp outw u = w) := by
  intro g hg w hw
  simp only [ploadC, List.mem_map] at hg
  obtain ⟨g₀, _, rfl⟩ := hg
  cases g₀ <;> simp only [Gate.map, Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    first
    | (obtain rfl := hw; exact ⟨_, rfl⟩)
    | (rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩)
    | (rcases hw with rfl | rfl | rfl <;> exact ⟨_, rfl⟩)

/-- **On clean outputs and work wires the placed program writes its value.** -/
lemma listFn_ploadC {inp : I → ι} {outw : K' ⊕ Fin ng → ι}
    (hg : Function.Injective (Sum.elim inp outw)) (B : BProg I ng K') (z : Bits ι)
    (hz : ∀ v, z (outw v) = false) :
    Circ.listFn (ploadC inp outw B) z =
      Function.extend (Sum.elim inp outw)
        (Sum.elim (z ∘ inp) (Sum.elim (B.eval (z ∘ inp)) fun _ => false)) z := by
  unfold ploadC
  rw [listFn_map hg]
  have e : z ∘ Sum.elim inp outw = Sum.elim (z ∘ inp) fun _ => false := by
    funext u; rcases u with u | u
    · rfl
    · exact hz u
  rw [e, bloadI_clean Function.injective_id]
  rfl

lemma ploadC_apply_out {inp : I → ι} {outw : K' ⊕ Fin ng → ι}
    (hg : Function.Injective (Sum.elim inp outw)) (B : BProg I ng K') (z : Bits ι)
    (hz : ∀ v, z (outw v) = false) (k : K') :
    Circ.listFn (ploadC inp outw B) z (outw (.inl k)) = B.eval (z ∘ inp) k := by
  rw [listFn_ploadC hg B z hz, show outw (.inl k) = Sum.elim inp outw (.inr (.inl k)) from rfl,
    hg.extend_apply]
  rfl

lemma ploadC_apply_work {inp : I → ι} {outw : K' ⊕ Fin ng → ι}
    (hg : Function.Injective (Sum.elim inp outw)) (B : BProg I ng K') (z : Bits ι)
    (hz : ∀ v, z (outw v) = false) (a : Fin ng) :
    Circ.listFn (ploadC inp outw B) z (outw (.inr a)) = false := by
  rw [listFn_ploadC hg B z hz, show outw (.inr a) = Sum.elim inp outw (.inr (.inr a)) from rfl,
    hg.extend_apply]
  rfl

lemma ploadC_apply_of_not_out {inp : I → ι} {outw : K' ⊕ Fin ng → ι}
    (hg : Function.Injective (Sum.elim inp outw)) (B : BProg I ng K') (z : Bits ι)
    (hz : ∀ v, z (outw v) = false) {w : ι} (hw : ∀ v, outw v ≠ w) :
    Circ.listFn (ploadC inp outw B) z w = z w := by
  rw [listFn_ploadC hg B z hz]
  by_cases h : ∃ u, Sum.elim inp outw u = w
  · obtain ⟨u, rfl⟩ := h
    rcases u with i | v
    · rw [hg.extend_apply]; rfl
    · exact absurd rfl (hw v)
  · rw [Function.extend_apply' _ _ _ h]

end Place

/-! ### A gate list commutes with flips outside its frame -/

lemma listFn_xFun_comm {ι : Type} [Fintype ι] [DecidableEq ι] {gs : List (Gate ι)} {U : ι → Prop}
    (hfr : Circ.Frame gs U) {w : ι} (hw : ¬U w) (z : Bits ι) :
    Circ.listFn gs (xFun w z) = xFun w (Circ.listFn gs z) := by
  funext v
  by_cases hv : v = w
  · subst hv
    rw [Circ.listFn_apply_of_frame hfr _ v hw, xFun_self, xFun_self,
      Circ.listFn_apply_of_frame hfr _ v hw]
  · unfold xFun
    rw [Function.update_of_ne hv]
    by_cases hU : U v
    · exact Circ.listFn_congr_of_frame hfr _ _ (fun u hu => by
        rw [Function.update_of_ne (fun h => hw (by rw [← h]; exact hu))]) v hU
    · rw [Circ.listFn_apply_of_frame hfr _ v hU, Circ.listFn_apply_of_frame hfr _ v hU,
        Function.update_of_ne hv]

lemma listFn_condX_comm {ι : Type} [Fintype ι] [DecidableEq ι] {gs : List (Gate ι)} {U : ι → Prop}
    (hfr : Circ.Frame gs U) {w : ι} (hw : ¬U w) (c : Bool) (z : Bits ι) :
    Circ.listFn gs (condX c w z) = condX c w (Circ.listFn gs z) := by
  cases c
  · rfl
  · exact listFn_xFun_comm hfr hw z

/-! ### The steps of the enabled child -/

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C] {n1 n3 : ℕ}

section Steps

variable (bexp m K L h j C n1 n3)

/-- The computed enable of the call (output of the colour test). -/
def enC : CWr bexp m K L h j C n1 (2 * h) n3 := l2C bexp m K L h j C n1 (2 * h) n3 (.inl 0)

/-- The enable of the single call of `Q_t` (output `0` of the branch controls). -/
def qeC : CWr bexp m K L h j C n1 (2 * h) n3 := l1C bexp m K L h j C n1 (2 * h) n3 (.inl 0)

/-- The inputs of the colour test: the enable `qe`, the group bits of `p` and of `r`. -/
def inpCol : Fin (2 * h + 1) → CWr bexp m K L h j C n1 (2 * h) n3 :=
  (Sum.elim (fun _ => qeC bexp m K L h j C n1 n3)
    (Sum.elim (fun i => pC bexp m K L h j C n1 (2 * h) n3 (.inl i))
      (fun i => rC bexp m K L h j C n1 (2 * h) n3 (.inl i)))) ∘ (eIQ h).symm

/-- The outputs and work wires of the colour test. -/
def l2W (t : Fin h → Bool) : Fin 1 ⊕ Fin (colQGates h t).length →
    CWr bexp m K L h j C n1 (2 * h) n3 :=
  fun v => l2C bexp m K L h j C n1 (2 * h) n3 (Sum.map id (finCongr (length_colQGates h t)) v)

/-- **The colour test**, loaded into its register. -/
noncomputable def colL (t : Fin h → Bool) : List (Gate (CWr bexp m K L h j C n1 (2 * h) n3)) :=
  ploadC (inpCol bexp m K L h j C n1 n3) (l2W bexp m K L h j C n1 n3 t) (colQ h t)

/-- **The mode wires of the call**: `(e ∧ g, e ∧ ¬g)` from the computed enable and the grade. -/
def muG : List (Gate (CWr bexp m K L h j C n1 (2 * h) n3)) :=
  [Gate.toffoli (enC bexp m K L h j C n1 n3) (gC bexp m K L h j C n1 (2 * h) n3)
      (muC bexp m K L h j C n1 (2 * h) n3 0),
    Gate.x (gC bexp m K L h j C n1 (2 * h) n3),
    Gate.toffoli (enC bexp m K L h j C n1 n3) (gC bexp m K L h j C n1 (2 * h) n3)
      (muC bexp m K L h j C n1 (2 * h) n3 1),
    Gate.x (gC bexp m K L h j C n1 (2 * h) n3)]

/-- The grade flip where the call is enabled. -/
def flipG : List (Gate (CWr bexp m K L h j C n1 (2 * h) n3)) :=
  [Gate.cnot (enC bexp m K L h j C n1 n3) (gC bexp m K L h j C n1 (2 * h) n3)]

/-- The gates before the call of the child. -/
noncomputable def childPre (t : Fin h → Bool) : List (Gate (CWr bexp m K L h j C n1 (2 * h) n3)) :=
  colL bexp m K L h j C n1 n3 t ++ muG bexp m K L h j C n1 n3

/-- The gates after the call of the child. -/
noncomputable def childPost (t : Fin h → Bool) : List (Gate (CWr bexp m K L h j C n1 (2 * h) n3)) :=
  (muG bexp m K L h j C n1 n3).reverse ++ flipG bexp m K L h j C n1 n3 ++
    (colL bexp m K L h j C n1 n3 t).reverse

/-- The first address register `p` read on the colour wires. -/
def pV (z : Bits (CWr bexp m K L h j C n1 (2 * h) n3)) : Bits (FW h j) :=
  fun v => z (pC bexp m K L h j C n1 (2 * h) n3 v)

/-- The second address register `r` read on the colour wires. -/
def rV (z : Bits (CWr bexp m K L h j C n1 (2 * h) n3)) : Bits (FW h j) :=
  fun v => z (rC bexp m K L h j C n1 (2 * h) n3 v)

/-- The selected leaf operator of a call on the colour wires: the word of the label and the
compact address (split into its high and low parts by `eA`) in the mode of the mode wires. -/
noncomputable def leafA (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) (z : Bits (CWr bexp m K L h j C n1 (2 * h) n3)) :
    Op (Micro.QL bexp m) :=
  modeOp (V (f (labV bexp m K L h j C n1 (2 * h) n3 z)
      (LeafCall.adrHi (eA h j bexp) (addrC (pV bexp m K L h j C n1 n3 z)
        (rV bexp m K L h j C n1 n3 z)))
      (LeafCall.adrLo (eA h j bexp) (addrC (pV bexp m K L h j C n1 n3 z)
        (rV bexp m K L h j C n1 n3 z)))))
    (fun i => z (muC bexp m K L h j C n1 (2 * h) n3 i))

/-- The child family of a table and a word semantics: the table pulled back from the compact
address to the pair `(p, r)`. -/
noncomputable def famU (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) (lb : Bits (Fin L)) (p r : Bits (FW h j)) :
    Op (LW m ⊕ Fin bexp) :=
  V (f lb (LeafCall.adrHi (eA h j bexp) (addrC p r)) (LeafCall.adrLo (eA h j bexp) (addrC p r)))

/-- Reading the compact address wires. -/
lemma read_adC (z : Bits (CWr bexp m K L h j C n1 (2 * h) n3)) (x : LeafCall.AdG h j) :
    z (adC (bexp := bexp) (m := m) (K := K) (L := L) (C := C) (n1 := n1) (n2 := 2 * h) (n3 := n3)
      x) = addrC (pV bexp m K L h j C n1 n3 z) (rV bexp m K L h j C n1 n3 z) x := by
  rcases x with v | u <;> rfl

/-- The grade flip of the child where it is enabled. -/
def togC (t : Fin h → Bool) (z : Bits (CWr bexp m K L h j C n1 (2 * h) n3)) :
    Bits (CWr bexp m K L h j C n1 (2 * h) n3) :=
  condX (z (qeC bexp m K L h j C n1 n3) && colY t (yOf bexp m K L h j C n1 (2 * h) n3 z))
    (gC bexp m K L h j C n1 (2 * h) n3) z

/-- The child operator where it is enabled. -/
noncomputable def achild (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) (z : Bits (CWr bexp m K L h j C n1 (2 * h) n3)) :
    Op (LW m ⊕ Fin bexp) :=
  AQ (famU bexp m K L h j f V (labV bexp m K L h j C n1 (2 * h) n3 z)) t
    (z (qeC bexp m K L h j C n1 n3)) (yOf bexp m K L h j C n1 (2 * h) n3 z)

end Steps

/-! ### Distinctness of the wires -/

lemma inpCol_l2_injective (t : Fin h → Bool) :
    Function.Injective (Sum.elim (inpCol bexp m K L h j C n1 n3)
      (l2W bexp m K L h j C n1 n3 t)) := by
  have hin : Function.Injective (inpCol bexp m K L h j C n1 n3) := by
    unfold inpCol
    refine Function.Injective.comp ?_ (eIQ h).symm.injective
    rintro (u | (u | u)) (v | (v | v)) hab <;> simp_all [qeC, l1C, pC, rC, nodC]
    exact Subsingleton.elim (α := Fin 1) _ _
  rintro (a | a) (b | b) hab
  · rw [hin hab]
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpCol, Function.comp_apply] at hab
    generalize (eIQ h).symm a = u at hab
    rcases u with u | (u | u) <;> rcases b with b | b <;>
      simp [qeC, l1C, pC, rC, nodC, l2W, l2C] at hab
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpCol, Function.comp_apply] at hab
    generalize (eIQ h).symm b = u at hab
    rcases u with u | (u | u) <;> rcases a with a | a <;>
      simp [qeC, l1C, pC, rC, nodC, l2W, l2C] at hab
  · simp only [Sum.elim_inr] at hab
    rcases a with a | a <;> rcases b with b | b <;> simp_all [l2W, l2C]

/-! ### The call on the colour wires -/

/-- **The selected leaf call on the colour wires** is the selected word's mode on the child
wires, read from the label, the two address registers and the mode wires. -/
lemma liftOp_callC_selOp (d : Fin 3)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) :
    liftOp (callC (n1 := n1) (n2 := 2 * h) (n3 := n3) d)
        (selOp L (hiA h j bexp) (loA h j bexp) C f V :
          Op (SW bexp m K L (hiA h j bexp) (loA h j bexp) C)) =
      blk (qL bexp m K L h j C n1 (2 * h) n3) (leafA bexp m K L h j C n1 n3 f V) := by
  have e : (selOp L (hiA h j bexp) (loA h j bexp) C f V :
      Op (SW bexp m K L (hiA h j bexp) (loA h j bexp) C)) =
      blk qW (fun z => modeOp (V (f (z ∘ (W false).lab) (z ∘ (W false).hi) (z ∘ (W false).lo)))
        (z ∘ modeW)) := rfl
  rw [e, liftOp_blk (callC_injective d)]
  congr 1
  · funext v
    rcases v with w | x <;> rfl
  · funext z
    have hhi : (fun a => z (callC (n1 := n1) (n2 := 2 * h) (n3 := n3) d ((W false).hi a))) =
        LeafCall.adrHi (eA h j bexp) (addrC (pV bexp m K L h j C n1 n3 z)
          (rV bexp m K L h j C n1 n3 z)) :=
      funext fun a => read_adC bexp m K L h j C n1 n3 z _
    have hlo : (fun a => z (callC (n1 := n1) (n2 := 2 * h) (n3 := n3) d ((W false).lo a))) =
        LeafCall.adrLo (eA h j bexp) (addrC (pV bexp m K L h j C n1 n3 z)
          (rV bexp m K L h j C n1 n3 z)) :=
      funext fun a => read_adC bexp m K L h j C n1 n3 z _
    show modeOp (V (f _ (fun a => z (callC (n1 := n1) (n2 := 2 * h) (n3 := n3) d ((W false).hi a)))
      (fun a => z (callC (n1 := n1) (n2 := 2 * h) (n3 := n3) d ((W false).lo a))))) _ = _
    rw [hhi, hlo]
    rfl

/-! ### The enabled child in normal form -/

section ChildNF

lemma muG_classical : ∀ g ∈ muG bexp m K L h j C n1 n3, Circ.Classical g := by
  intro g hg
  simp only [muG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> trivial

lemma flipG_classical : ∀ g ∈ flipG bexp m K L h j C n1 n3, Circ.Classical g := by
  intro g hg
  simp only [flipG, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg; trivial

lemma colL_classical (t : Fin h → Bool) :
    ∀ g ∈ colL bexp m K L h j C n1 n3 t, Circ.Classical g := ploadC_classical _ _ _

/-- The wires of the colour test are not child wires. -/
lemma colL_frame (t : Fin h → Bool) :
    Circ.Frame (colL bexp m K L h j C n1 n3 t)
      (fun w => ¬∃ a, qL bexp m K L h j C n1 (2 * h) n3 a = w) := by
  refine (ploadC_frame _ _ _).mono ?_
  rintro w ⟨u, rfl⟩ ⟨a, ha⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpCol, Function.comp_apply] at ha
    generalize (eIQ h).symm u = x at ha
    rcases a with a | a <;> rcases x with x | (x | x) <;>
      simp [qL, cwC, cdC, nodC, qeC, l1C, pC, rC] at ha
  · rcases a with a | a <;> rcases u with u | u <;> simp [qL, cwC, cdC, nodC, l2W, l2C] at ha

lemma muG_frame : Circ.Frame (muG bexp m K L h j C n1 n3)
    (fun w => ¬∃ a, qL bexp m K L h j C n1 (2 * h) n3 a = w) := by
  intro g hg w hw ⟨a, ha⟩
  simp only [muG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    rcases hw with rfl | rfl | rfl <;> rcases a with a | a <;>
    simp [qL, cwC, cdC, nodC, enC, l2C, gC, muC] at ha

lemma flipG_frame : Circ.Frame (flipG bexp m K L h j C n1 n3)
    (fun w => ¬∃ a, qL bexp m K L h j C n1 (2 * h) n3 a = w) := by
  intro g hg w hw ⟨a, ha⟩
  simp only [flipG, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> rcases a with a | a <;> simp [qL, cwC, cdC, nodC, enC, l2C, gC] at ha

lemma muC_ne_enC (i : Fin 2) : muC bexp m K L h j C n1 (2 * h) n3 i ≠ enC bexp m K L h j C n1 n3 := by
  simp [muC, enC, l2C]

lemma muC_ne_gC (i : Fin 2) : muC bexp m K L h j C n1 (2 * h) n3 i ≠ gC bexp m K L h j C n1 (2 * h) n3 := by
  simp [muC, gC, nodC]

lemma enC_ne_gC : enC bexp m K L h j C n1 n3 ≠ gC bexp m K L h j C n1 (2 * h) n3 := by
  simp [enC, gC, nodC, l2C]

lemma listFn_muG_mu0 (y : Bits (CWr bexp m K L h j C n1 (2 * h) n3)) :
    Circ.listFn (muG bexp m K L h j C n1 n3) y (muC bexp m K L h j C n1 (2 * h) n3 0) =
      xor (y (muC bexp m K L h j C n1 (2 * h) n3 0))
        (y (enC bexp m K L h j C n1 n3) && y (gC bexp m K L h j C n1 (2 * h) n3)) := by
  have h01 : muC bexp m K L h j C n1 (2 * h) n3 0 ≠ muC bexp m K L h j C n1 (2 * h) n3 1 := by
    simp [muC]
  simp only [muG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
    tofFun, xFun]
  simp [Function.update, muC_ne_gC, h01, Ne.symm (muC_ne_enC _), Ne.symm (muC_ne_gC _)]

lemma listFn_muG_mu1 (y : Bits (CWr bexp m K L h j C n1 (2 * h) n3)) :
    Circ.listFn (muG bexp m K L h j C n1 n3) y (muC bexp m K L h j C n1 (2 * h) n3 1) =
      xor (y (muC bexp m K L h j C n1 (2 * h) n3 1))
        (y (enC bexp m K L h j C n1 n3) && !y (gC bexp m K L h j C n1 (2 * h) n3)) := by
  have h01 : muC bexp m K L h j C n1 (2 * h) n3 0 ≠ muC bexp m K L h j C n1 (2 * h) n3 1 := by
    simp [muC]
  simp only [muG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
    tofFun, xFun]
  simp [Function.update, muC_ne_gC, enC_ne_gC, Ne.symm (muC_ne_enC _), Ne.symm (muC_ne_gC _),
    Ne.symm h01]

lemma listFn_muG_other (y : Bits (CWr bexp m K L h j C n1 (2 * h) n3))
    (w : CWr bexp m K L h j C n1 (2 * h) n3) (h0 : w ≠ muC bexp m K L h j C n1 (2 * h) n3 0)
    (h1 : w ≠ muC bexp m K L h j C n1 (2 * h) n3 1) :
    Circ.listFn (muG bexp m K L h j C n1 n3) y w = y w := by
  simp only [muG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
    tofFun, xFun]
  by_cases hg : w = gC bexp m K L h j C n1 (2 * h) n3
  · subst hg
    simp [Function.update, Ne.symm (muC_ne_enC _), Ne.symm (muC_ne_gC _)]
  · simp [Function.update, Ne.symm (muC_ne_enC _), Ne.symm (muC_ne_gC _), h0, h1, hg]

lemma listFn_flipG (y : Bits (CWr bexp m K L h j C n1 (2 * h) n3)) :
    Circ.listFn (flipG bexp m K L h j C n1 n3) y =
      condX (y (enC bexp m K L h j C n1 n3)) (gC bexp m K L h j C n1 (2 * h) n3) y := by
  simp only [flipG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
    cnotFun, if_neg enC_ne_gC]
  cases hy : y (enC bexp m K L h j C n1 n3)
  · simp [condX]
  · simp [condX, xFun]

/-- The value of the colour test on clean outputs. -/
lemma listFn_colL_en (t : Fin h → Bool) (z : Bits (CWr bexp m K L h j C n1 (2 * h) n3))
    (hz : ∀ v, z (l2C bexp m K L h j C n1 (2 * h) n3 v) = false) :
    Circ.listFn (colL bexp m K L h j C n1 n3 t) z (enC bexp m K L h j C n1 n3) =
      (z (qeC bexp m K L h j C n1 n3) &&
        colY t (yOf bexp m K L h j C n1 (2 * h) n3 z)) := by
  have hz' : ∀ v, z (l2W bexp m K L h j C n1 n3 t v) = false := fun v => hz _
  have e := ploadC_apply_out (inpCol_l2_injective t) (colQ h t) z hz' 0
  have e2 : z ∘ inpCol bexp m K L h j C n1 n3 =
      (z ∘ Sum.elim (fun _ => qeC bexp m K L h j C n1 n3)
        (Sum.elim (fun i => pC bexp m K L h j C n1 (2 * h) n3 (.inl i))
          (fun i => rC bexp m K L h j C n1 (2 * h) n3 (.inl i)))) ∘ (eIQ h).symm := rfl
  rw [e2, colQ_eval_inp] at e
  exact e

lemma colL_frame_inp (t : Fin h → Bool) :
    Circ.Frame (colL bexp m K L h j C n1 n3 t)
      (fun w => ∃ u, Sum.elim (inpCol bexp m K L h j C n1 n3) (l2W bexp m K L h j C n1 n3 t) u = w) :=
  ploadC_frame _ _ _

lemma gC_not_colL (t : Fin h → Bool) :
    ¬∃ u, Sum.elim (inpCol bexp m K L h j C n1 n3) (l2W bexp m K L h j C n1 n3 t) u =
      gC bexp m K L h j C n1 (2 * h) n3 := by
  rintro ⟨u, hu⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpCol, Function.comp_apply] at hu
    generalize (eIQ h).symm u = x at hu
    rcases x with x | (x | x) <;> simp [qeC, l1C, pC, rC, gC, nodC] at hu
  · simp [l2W, l2C, gC, nodC] at hu

/-- Wires that the colour test does not write keep their values. -/
lemma listFn_colL_off (t : Fin h → Bool) (z : Bits (CWr bexp m K L h j C n1 (2 * h) n3))
    (hz : ∀ v, z (l2C bexp m K L h j C n1 (2 * h) n3 v) = false)
    (w : CWr bexp m K L h j C n1 (2 * h) n3) (hw : ∀ v, l2C bexp m K L h j C n1 (2 * h) n3 v ≠ w) :
    Circ.listFn (colL bexp m K L h j C n1 n3 t) z w = z w :=
  ploadC_apply_of_not_out (inpCol_l2_injective t) (colQ h t) z (fun _ => hz _)
    (fun _ => hw _)

/-- **The enabled child in normal form**: on inputs with a clean colour-test register and clean
mode wires, the colour test, the mode wires, the selected leaf call, the erasure of the mode
wires, the grade flip and the uncomputation of the colour test act as the grade flip where the
call is enabled and the child operator `U_{pr}` or `U_{pr}ᴴ` of the label's family. -/
theorem child_nf (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) {Kc : Type*}
    (X : Matrix (Bits (CWr bexp m K L h j C n1 (2 * h) n3)) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → (∀ v, z (l2C bexp m K L h j C n1 (2 * h) n3 v) = false) ∧
      ∀ i, z (muC bexp m K L h j C n1 (2 * h) n3 i) = false) :
    Circ.listOp (childPost bexp m K L h j C n1 n3 t) *
        (blk (qL bexp m K L h j C n1 (2 * h) n3) (leafA bexp m K L h j C n1 n3 f V) *
          (Circ.listOp (childPre bexp m K L h j C n1 n3 t) * X)) =
      mono (togC bexp m K L h j C n1 n3 t) (fun _ => 1) *
        (blk (qL bexp m K L h j C n1 (2 * h) n3) (achild bexp m K L h j C n1 n3 t f V) * X) := by
  have hq := qL_injective (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
    (n1 := n1) (n2 := 2 * h) (n3 := n3)
  have hclPre : ∀ g ∈ childPre bexp m K L h j C n1 n3 t, Circ.Classical g := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact colL_classical t g hg
    · exact muG_classical g hg
  have hclPost : ∀ g ∈ childPost bexp m K L h j C n1 n3 t, Circ.Classical g := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · rcases List.mem_append.1 hg with hg | hg
      · exact muG_classical g (List.mem_reverse.1 hg)
      · exact flipG_classical g hg
    · exact colL_classical t g (List.mem_reverse.1 hg)
  have hfrPre : Circ.Frame (childPre bexp m K L h j C n1 n3 t)
      (fun w => ¬∃ a, qL bexp m K L h j C n1 (2 * h) n3 a = w) :=
    (colL_frame t).append muG_frame
  have hfrPost : Circ.Frame (childPost bexp m K L h j C n1 n3 t)
      (fun w => ¬∃ a, qL bexp m K L h j C n1 (2 * h) n3 a = w) :=
    (muG_frame.reverse.append flipG_frame).append (colL_frame t).reverse
  rw [Circ.listOp_classical _ hclPre, Circ.listOp_classical _ hclPost,
    ← Matrix.mul_assoc (blk _ _), blk_mul_mono hq (offQ_listFn _ hfrPre) (readsOff_const _),
    Matrix.mul_assoc, ← Matrix.mul_assoc (mono _ _), mono_mul_mono]
  have hcond : ReadsOff (qL bexp m K L h j C n1 (2 * h) n3)
      (fun z => z (qeC bexp m K L h j C n1 n3) && colY t (yOf bexp m K L h j C n1 (2 * h) n3 z)) := by
    intro z v
    show (Function.extend _ v z _ && _) = _
    rw [yOf_extend_qL, colY_extend, extend_apply_off]
    rintro ⟨a, ha⟩
    rcases a with a | a <;> simp [qL, cwC, cdC, nodC, qeC, l1C] at ha
  have hgq : ¬∃ a, qL bexp m K L h j C n1 (2 * h) n3 a = gC bexp m K L h j C n1 (2 * h) n3 := by
    rintro ⟨a, ha⟩
    rcases a with a | a <;> simp [qL, cwC, cdC, nodC, gC] at ha
  refine nf_mul_eq hq ((offQ_listFn _ hfrPost).comp (offQ_listFn _ hfrPre))
    (offQ_condX hgq hcond) (fun z v => rfl) (readsOff_const _) X _ hX ?_
  rintro z ⟨hl2, hmu⟩
  set y1 := Circ.listFn (colL bexp m K L h j C n1 n3 t) z with hy1
  have hen : y1 (enC bexp m K L h j C n1 n3) =
      (z (qeC bexp m K L h j C n1 n3) && colY t (yOf bexp m K L h j C n1 (2 * h) n3 z)) :=
    listFn_colL_en t z hl2
  have hoff : ∀ w, (∀ v, l2C bexp m K L h j C n1 (2 * h) n3 v ≠ w) → y1 w = z w :=
    fun w hw => listFn_colL_off t z hl2 w hw
  refine ⟨?_, by simp, ?_⟩
  · -- the permutation
    show Circ.listFn (childPost bexp m K L h j C n1 n3 t)
      (Circ.listFn (childPre bexp m K L h j C n1 n3 t) z) = _
    simp only [childPre, childPost, Circ.listFn_append, Function.comp_apply]
    rw [← hy1, Circ.listFn_reverse_apply, listFn_flipG, hen,
      listFn_condX_comm (colL_frame_inp t).reverse (gC_not_colL t), hy1,
      Circ.listFn_reverse_apply]
  · -- the child operator
    show leafA bexp m K L h j C n1 n3 f V
      (Circ.listFn (childPre bexp m K L h j C n1 n3 t) z) = _
    simp only [childPre, Circ.listFn_append, Function.comp_apply]
    rw [← hy1]
    have hlab : labV bexp m K L h j C n1 (2 * h) n3
        (Circ.listFn (muG bexp m K L h j C n1 n3) y1) = labV bexp m K L h j C n1 (2 * h) n3 z := by
      funext i
      show Circ.listFn _ y1 _ = z _
      rw [listFn_muG_other _ _ (by simp [labC, muC]) (by simp [labC, muC]), hoff _ (by simp [labC, l2C])]
    have hp : pV bexp m K L h j C n1 n3 (Circ.listFn (muG bexp m K L h j C n1 n3) y1) =
        pV bexp m K L h j C n1 n3 z := by
      funext v
      show Circ.listFn _ y1 _ = z _
      rw [listFn_muG_other _ _ (by simp [pC, muC, nodC]) (by simp [pC, muC, nodC]),
        hoff _ (by simp [pC, l2C, nodC])]
    have hr : rV bexp m K L h j C n1 n3 (Circ.listFn (muG bexp m K L h j C n1 n3) y1) =
        rV bexp m K L h j C n1 n3 z := by
      funext v
      show Circ.listFn _ y1 _ = z _
      rw [listFn_muG_other _ _ (by simp [rC, muC, nodC]) (by simp [rC, muC, nodC]),
        hoff _ (by simp [rC, l2C, nodC])]
    have hg : y1 (gC bexp m K L h j C n1 (2 * h) n3) = z (gC bexp m K L h j C n1 (2 * h) n3) :=
      hoff _ (by simp [gC, l2C, nodC])
    have hm0 : y1 (muC bexp m K L h j C n1 (2 * h) n3 0) = false := by
      rw [hoff _ (by simp [muC, l2C]), hmu 0]
    have hm1 : y1 (muC bexp m K L h j C n1 (2 * h) n3 1) = false := by
      rw [hoff _ (by simp [muC, l2C]), hmu 1]
    unfold leafA
    rw [hlab, hp, hr]
    have hm0' : Circ.listFn (muG bexp m K L h j C n1 n3) y1 (muC bexp m K L h j C n1 (2 * h) n3 0) =
        ((z (qeC bexp m K L h j C n1 n3) && colY t (yOf bexp m K L h j C n1 (2 * h) n3 z)) &&
          z (gC bexp m K L h j C n1 (2 * h) n3)) := by
      rw [listFn_muG_mu0, hm0, hen, hg, Bool.false_xor]
    have hm1' : Circ.listFn (muG bexp m K L h j C n1 n3) y1 (muC bexp m K L h j C n1 (2 * h) n3 1) =
        ((z (qeC bexp m K L h j C n1 n3) && colY t (yOf bexp m K L h j C n1 (2 * h) n3 z)) &&
          !z (gC bexp m K L h j C n1 (2 * h) n3)) := by
      rw [listFn_muG_mu1, hm1, hen, hg, Bool.false_xor]
    have hmu' : (fun i => Circ.listFn (muG bexp m K L h j C n1 n3) y1
        (muC bexp m K L h j C n1 (2 * h) n3 i)) =
        ![(z (qeC bexp m K L h j C n1 n3) && colY t (yOf bexp m K L h j C n1 (2 * h) n3 z)) &&
            z (gC bexp m K L h j C n1 (2 * h) n3),
          (z (qeC bexp m K L h j C n1 n3) && colY t (yOf bexp m K L h j C n1 (2 * h) n3 z)) &&
            !z (gC bexp m K L h j C n1 (2 * h) n3)] := by
      funext i
      fin_cases i
      · exact hm0'
      · exact hm1'
    rw [hmu']
    have hcol : colourQ t (yOf bexp m K L h j C n1 (2 * h) n3 z ∘ Sum.inr) =
        colY t (yOf bexp m K L h j C n1 (2 * h) n3 z) := rfl
    have hgz : (yOf bexp m K L h j C n1 (2 * h) n3 z ∘ Sum.inr) gW =
        z (gC bexp m K L h j C n1 (2 * h) n3) := rfl
    unfold achild AQ selA famU modeOp
    rw [hcol, hgz]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    generalize z (qeC bexp m K L h j C n1 n3) = a
    generalize colY t (yOf bexp m K L h j C n1 (2 * h) n3 z) = b
    generalize z (gC bexp m K L h j C n1 (2 * h) n3) = c
    cases a <;> cases b <;> cases c <;> simp <;> rfl

end ChildNF

end Colour

end Graded
