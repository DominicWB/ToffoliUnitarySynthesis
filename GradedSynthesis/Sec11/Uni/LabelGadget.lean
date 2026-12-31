import GradedSynthesis.Semantics.Classical
import GradedSynthesis.Sec11.Uni.Coins
import Mathlib.Tactic

/-!
# The label computation of the first-one selector (reversible part)

This gadget belongs to the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md); (docs/CUBIC_CONSTRUCTION.md); Section 9.2 obtains the same weights with two reused coins.

On the wires `W = (label ⊕ (coins ⊕ Q)) ⊕ scratch` the gate list `gadget` computes the
first-one position `q(s)` of the coin string `s` and XORs its binary representation into the
label register, returning the scratch register exactly to `0`:

* an `X` sets `t₀ = 1`; a Toffoli AND-ladder on the negated coins writes
  `t_{j} = [s₀ = ⋯ = s_{j-1} = 0]` into the scratch;
* CNOT parities write the first-one flags `t_j ⊕ t_{j+1} = [q(s) = j]` (for `j < P`) and
  `t_P = [q(s) = P]` into the label bits where the binary digit of `j` is one; exactly one of
  these flags is `1`, namely `j = q(s)`;
* the ladder is reversed.

The non-Clifford cost is `O(P)`: the copy layer is Clifford, so writing the binary label needs no
`P log P` Toffoli charge.
-/

open Matrix

namespace Graded

namespace LabelGadget

open Circ

/-! ### XOR layers of CNOT gates -/

/-- A CNOT from a pair `(c, τ)`. -/
def cnotOf {ι : Type*} (g : ι × ι) : Gate ι := Gate.cnot g.1 g.2

/-- The total XOR written into `v` by a list of CNOT pairs. -/
def xorValC {ι : Type*} [DecidableEq ι] (gs : List (ι × ι)) (z : Bits ι) (v : ι) : Bool :=
  gs.foldr (fun g acc => if g.2 = v then xor (z g.1) acc else acc) false

lemma cnotLayer_classical {ι : Type*} (gs : List (ι × ι)) : ∀ g ∈ gs.map cnotOf, Classical g := by
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨t, _, rfl⟩ := hg
  trivial

lemma xorValC_congr {ι : Type*} [DecidableEq ι] (gs : List (ι × ι)) (z z' : Bits ι) (v : ι)
    (h : ∀ g ∈ gs, z g.1 = z' g.1) : xorValC gs z v = xorValC gs z' v := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [xorValC, List.foldr_cons] at ih ⊢
    rw [ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')), h g List.mem_cons_self]

/-- A layer of CNOTs whose controls are never targets XORs the controls into the targets. -/
lemma listFn_cnotLayer {ι : Type*} [Fintype ι] [DecidableEq ι] (gs : List (ι × ι))
    (hctrl : ∀ g ∈ gs, ∀ g' ∈ gs, g.1 ≠ g'.2) (z : Bits ι) (v : ι) :
    listFn (gs.map cnotOf) z v = xor (z v) (xorValC gs z v) := by
  induction gs generalizing z with
  | nil => simp [xorValC]
  | cons g gs ih =>
    simp only [List.map_cons, listFn_cons, Function.comp_apply]
    have hg := hctrl g List.mem_cons_self g List.mem_cons_self
    rw [ih (fun a ha b hb => hctrl a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    have hfn : (cnotOf g).fn z = Function.update z g.2 (xor (z g.2) (z g.1)) := by
      simp [cnotOf, Gate.fn, cnotFun, hg]
    rw [hfn]
    have hrest : xorValC gs (Function.update z g.2 (xor (z g.2) (z g.1))) v = xorValC gs z v := by
      apply xorValC_congr
      intro g' hg'
      exact Function.update_of_ne (hctrl g' (List.mem_cons_of_mem _ hg') g List.mem_cons_self) _ _
    rw [hrest]
    simp only [xorValC, List.foldr_cons]
    by_cases hv : g.2 = v
    · subst hv
      simp only [Function.update_self, if_true]
      simp [Bool.xor_assoc]
    · rw [Function.update_of_ne (Ne.symm hv), if_neg hv]

variable (P L : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q]

/-- The persistent wires seen by the label gadget: label, coins and the remaining wires `Q`. -/
abbrev Mid := Fin L ⊕ (Fin P ⊕ Q)

/-- All wires of the label gadget: `Mid` and the scratch `t₀, …, t_P`. -/
abbrev W := Mid P L Q ⊕ Fin (P + 1)

variable {P L Q}

/-- Coin wire `i`. -/
def coinW (i : Fin P) : W P L Q := .inl (.inr (.inl i))
/-- Label wire `l`. -/
def labW (l : Fin L) : W P L Q := .inl (.inl l)
/-- Scratch wire `t_j`. -/
def scrW (j : Fin (P + 1)) : W P L Q := .inr j

variable (P L Q)

/-- The coin wires in order. -/
def coinList : List (W P L Q) := (List.finRange P).map coinW
/-- The ladder ancillas `t₁, …, t_P`. -/
def ancList : List (W P L Q) := (List.finRange P).map fun i => scrW i.succ

/-- The forward computation of the prefix indicators. -/
def fwd : List (Gate (W P L Q)) :=
  [Gate.x (scrW 0)] ++ (coinList P L Q).map Gate.x ++
    andChain (scrW 0) (coinList P L Q) (ancList P L Q) ++ (coinList P L Q).map Gate.x

variable {P L Q}

/-- The CNOT pairs writing the first-one flag of position `j` into label bit `i`:
`t_j, t_{j+1}` for `j < P`, and `t_P` for `j = P`. -/
def pairsFor (i : Fin L) (j : Fin (P + 1)) : List (W P L Q × W P L Q) :=
  if h : (j : ℕ) < P then [(scrW j, labW i), (scrW ⟨(j : ℕ) + 1, by omega⟩, labW i)]
  else [(scrW j, labW i)]

variable (P L Q)

/-- The pairs for label bit `i`: all positions `j` whose binary digit `i` is one. -/
def copyPairsFor (i : Fin L) : List (W P L Q × W P L Q) :=
  ((List.finRange (P + 1)).filter fun (j : Fin (P + 1)) => Nat.testBit (j : ℕ) (i : ℕ)).flatMap
    (pairsFor i)

/-- The copy layer: CNOT parities of the first-one flags into the label bits. -/
def copyPairs : List (W P L Q × W P L Q) := (List.finRange L).flatMap (copyPairsFor P L Q)

/-- The label gadget. -/
def gadget : List (Gate (W P L Q)) :=
  fwd P L Q ++ (copyPairs P L Q).map cnotOf ++ (fwd P L Q).reverse

variable {P L Q}

/-- The coin string carried by a `Mid` basis state. -/
def coins (y : Bits (Mid P L Q)) : Fin P → Bool := fun i => y (.inr (.inl i))

/-- The logical action: XOR the binary representation of `q(s)` into the label. -/
def labelXor (y : Bits (Mid P L Q)) : Bits (Mid P L Q)
  | .inl l => xor (y (.inl l)) (Nat.testBit (firstOne P (coins y)) l)
  | .inr p => y (.inr p)

/-! ### Elementary wire facts -/

lemma coinW_injective : Function.Injective (coinW : Fin P → W P L Q) := by
  intro a b h; simpa [coinW] using h

lemma scrW_injective : Function.Injective (scrW : Fin (P + 1) → W P L Q) := by
  intro a b h; simpa [scrW] using h

lemma labW_injective : Function.Injective (labW : Fin L → W P L Q) := by
  intro a b h; simpa [labW] using h

lemma coinList_nodup : (coinList P L Q).Nodup :=
  (List.nodup_finRange P).map coinW_injective

lemma ancList_nodup : (ancList P L Q).Nodup :=
  (List.nodup_finRange P).map (scrW_injective.comp (Fin.succ_injective P))

lemma mem_coinList {v : W P L Q} : v ∈ coinList P L Q ↔ ∃ i, v = coinW i := by
  simp [coinList, eq_comm]

lemma mem_ancList {v : W P L Q} : v ∈ ancList P L Q ↔ ∃ i : Fin P, v = scrW i.succ := by
  simp [ancList, eq_comm]

/-- `X` on each wire of a duplicate-free list negates exactly those wires. -/
lemma listFn_xList_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (ws : List ι) (hnd : ws.Nodup)
    (z : Bits ι) (v : ι) (hv : v ∈ ws) : listFn (ws.map Gate.x) z v = !(z v) := by
  induction ws generalizing z with
  | nil => simp at hv
  | cons w ws ih =>
    have hw : w ∉ ws := (List.nodup_cons.1 hnd).1
    simp only [List.map_cons, listFn_cons, Function.comp_apply]
    by_cases hvw : v = w
    · subst hvw
      rw [listFn_apply_of_frame (U := fun u => u ∈ ws) _ _ _ hw]
      · simp [Gate.fn, xFun]
      · intro g hg u hu
        simp only [List.mem_map] at hg
        obtain ⟨u', hu', rfl⟩ := hg
        simp [Gate.wires] at hu; rw [hu]; exact hu'
    · rw [ih (List.nodup_cons.1 hnd).2 _ (by simpa [hvw] using hv)]
      simp [Gate.fn, xFun, Function.update_of_ne hvw]

lemma listFn_xList_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (ws : List ι)
    (z : Bits ι) (v : ι) (hv : v ∉ ws) : listFn (ws.map Gate.x) z v = z v := by
  apply listFn_apply_of_frame (U := fun u => u ∈ ws) _ _ _ hv
  intro g hg u hu
  simp only [List.mem_map] at hg
  obtain ⟨u', hu', rfl⟩ := hg
  simp [Gate.wires] at hu; rw [hu]; exact hu'

/-! ### The forward computation -/

lemma zeroExt_inl_apply_inl (y : Bits (Mid P L Q)) (m : Mid P L Q) :
    zeroExt (Sum.inl : Mid P L Q → W P L Q) y (.inl m) = y m :=
  zeroExt_apply_image Sum.inl_injective y m

lemma zeroExt_inl_apply_inr (y : Bits (Mid P L Q)) (j : Fin (P + 1)) :
    zeroExt (Sum.inl : Mid P L Q → W P L Q) y (.inr j) = false :=
  zeroExt_apply_of_not_mem y _ (by rintro ⟨a, ha⟩; cases ha)

lemma scrW_not_mem_coinList (j : Fin (P + 1)) : scrW j ∉ coinList P L Q := by
  intro h; rw [mem_coinList] at h; obtain ⟨i, hi⟩ := h; cases hi

lemma inl_not_mem_ancList (m : Mid P L Q) : (Sum.inl m : W P L Q) ∉ ancList P L Q := by
  intro h; rw [mem_ancList] at h; obtain ⟨i, hi⟩ := h; cases hi

lemma scrW_zero_not_mem_ancList : scrW 0 ∉ ancList P L Q := by
  intro h; rw [mem_ancList] at h; obtain ⟨i, hi⟩ := h
  simp [scrW] at hi
  exact Fin.succ_ne_zero i hi.symm

/-- After `fwd`, every `Mid` wire is unchanged. -/
lemma fwd_apply_inl (y : Bits (Mid P L Q)) (m : Mid P L Q) :
    listFn (fwd P L Q) (zeroExt Sum.inl y) (.inl m) = y m := by
  simp only [fwd, listFn_append, Function.comp_apply]
  by_cases hm : (Sum.inl m : W P L Q) ∈ coinList P L Q
  · rw [listFn_xList_mem _ coinList_nodup _ _ hm,
      andChain_apply_of_not_mem _ _ _ _ _ (inl_not_mem_ancList m),
      listFn_xList_mem _ coinList_nodup _ _ hm]
    simp only [listFn_cons, listFn_nil, Function.comp_apply, id, Gate.fn, xFun]
    rw [Function.update_of_ne (by simp [scrW]), zeroExt_inl_apply_inl]
    simp
  · rw [listFn_xList_not_mem _ _ _ hm,
      andChain_apply_of_not_mem _ _ _ _ _ (inl_not_mem_ancList m),
      listFn_xList_not_mem _ _ _ hm]
    simp only [listFn_cons, listFn_nil, Function.comp_apply, id, Gate.fn, xFun]
    rw [Function.update_of_ne (by simp [scrW]), zeroExt_inl_apply_inl]

/-- After `fwd`, the scratch holds the prefix indicators `t_j = [s₀ = ⋯ = s_{j-1} = 0]`. -/
lemma fwd_apply_scr (y : Bits (Mid P L Q)) (j : Fin (P + 1)) :
    listFn (fwd P L Q) (zeroExt Sum.inl y) (scrW j) =
      decide (∀ i : Fin P, (i : ℕ) < j → coins y i = false) := by
  set z := zeroExt (Sum.inl : Mid P L Q → W P L Q) y with hz
  simp only [fwd, listFn_append, Function.comp_apply]
  rw [listFn_xList_not_mem _ _ _ (scrW_not_mem_coinList j)]
  -- the state before the ladder
  set zA := listFn [Gate.x (scrW 0)] z with hzA
  have hA0 : zA (scrW 0) = true := by
    simp [hzA, Gate.fn, xFun, hz, scrW, zeroExt_inl_apply_inr]
  have hAo : ∀ w, w ≠ scrW 0 → zA w = z w := by
    intro w hw
    simp only [hzA, listFn_cons, listFn_nil, Function.comp_apply, id, Gate.fn, xFun]
    rw [Function.update_of_ne hw]
  set zB := listFn ((coinList P L Q).map Gate.x) zA with hzB
  cases j using Fin.cases with
  | zero =>
    rw [andChain_apply_of_not_mem _ _ _ _ _ scrW_zero_not_mem_ancList, hzB,
      listFn_xList_not_mem _ _ _ (scrW_not_mem_coinList 0), hA0]
    simp
  | succ j =>
    have hlen : (coinList P L Q).length = (ancList P L Q).length := by
      simp [coinList, ancList]
    have hws : ∀ w ∈ coinList P L Q, w ∉ ancList P L Q := by
      intro w hw; rw [mem_coinList] at hw; obtain ⟨i, rfl⟩ := hw
      exact inl_not_mem_ancList _
    have hzB0 : ∀ a ∈ ancList P L Q, zB a = false := by
      intro a ha
      rw [mem_ancList] at ha; obtain ⟨i, rfl⟩ := ha
      rw [hzB, listFn_xList_not_mem _ _ _ (scrW_not_mem_coinList _),
        hAo _ (by simp [scrW]), hz]
      exact zeroExt_inl_apply_inr y _
    have hjlt : (j : ℕ) < (ancList P L Q).length := by simp [ancList]
    have key := andChain_apply_ancilla (scrW 0) (coinList P L Q) (ancList P L Q) hlen
      scrW_zero_not_mem_ancList hws ancList_nodup zB hzB0 j hjlt
    have hget : (ancList P L Q).get ⟨j, hjlt⟩ = scrW j.succ := by
      simp [ancList]
    rw [hget] at key
    rw [key]
    have hB0 : zB (scrW 0) = true := by
      rw [hzB, listFn_xList_not_mem _ _ _ (scrW_not_mem_coinList 0), hA0]
    rw [hB0, Bool.true_and]
    have hBc : ∀ i : Fin P, zB (coinW i) = !(coins y i) := by
      intro i
      rw [hzB, listFn_xList_mem _ coinList_nodup _ _ (by rw [mem_coinList]; exact ⟨i, rfl⟩),
        hAo _ (by simp [coinW, scrW]), hz,
        show (coinW i : W P L Q) = Sum.inl (Sum.inr (Sum.inl i)) from rfl, zeroExt_inl_apply_inl]
      rfl
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
    constructor
    · intro h i hi
      rw [Fin.val_succ] at hi
      have hmem : coinW i ∈ (coinList P L Q).take (j + 1) := by
        rw [List.mem_take_iff_getElem]
        refine ⟨i, by simp [coinList]; omega, ?_⟩
        simp [coinList]
      have := h _ hmem
      rw [hBc] at this
      simpa using this
    · intro h w hw
      rw [List.mem_take_iff_getElem] at hw
      obtain ⟨n, hn, rfl⟩ := hw
      have hn' : n < P := by simp [coinList] at hn; omega
      have heq : (coinList P L Q)[n] = coinW ⟨n, hn'⟩ := by simp [coinList]
      rw [heq, hBc]
      have := h ⟨n, hn'⟩ (by simp at hn ⊢; omega)
      simp [this]


/-! ### The copy layer -/

lemma xorValC_append {ι : Type*} [DecidableEq ι] (a b : List (ι × ι)) (z : Bits ι) (v : ι) :
    xorValC (a ++ b) z v = xor (xorValC a z v) (xorValC b z v) := by
  induction a with
  | nil => simp [xorValC]
  | cons g a ih =>
    simp only [List.cons_append, xorValC, List.foldr_cons] at ih ⊢
    rw [ih]
    split_ifs <;> simp [Bool.xor_assoc]

lemma xorValC_flatMap {ι α : Type*} [DecidableEq ι] (l : List α) (f : α → List (ι × ι))
    (z : Bits ι) (v : ι) :
    xorValC (l.flatMap f) z v = l.foldr (fun x acc => xor (xorValC (f x) z v) acc) false := by
  induction l with
  | nil => simp [xorValC]
  | cons x l ih => rw [List.flatMap_cons, xorValC_append, ih, List.foldr_cons]

lemma xorValC_of_targets_ne {ι : Type*} [DecidableEq ι] (gs : List (ι × ι)) (z : Bits ι) (v : ι)
    (h : ∀ g ∈ gs, g.2 ≠ v) : xorValC gs z v = false := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [xorValC, List.foldr_cons] at ih ⊢
    rw [if_neg (h g List.mem_cons_self),
      ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]

/-- A XOR-fold in which only one (listed) element can contribute. -/
lemma foldr_xor_single {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup) (g : α → Bool)
    (a : α) (ha : a ∈ l) (h : ∀ x ∈ l, x ≠ a → g x = false) :
    l.foldr (fun x acc => xor (g x) acc) false = g a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.foldr_cons]
    have hx : x ∉ l := (List.nodup_cons.1 hnd).1
    by_cases hxa : x = a
    · subst hxa
      have hrest : l.foldr (fun x acc => xor (g x) acc) false = false := by
        have : ∀ l' : List α, (∀ y ∈ l', g y = false) →
            l'.foldr (fun x acc => xor (g x) acc) false = false := by
          intro l' hl'
          induction l' with
          | nil => rfl
          | cons y l' ih' =>
            rw [List.foldr_cons, hl' y List.mem_cons_self,
              ih' (fun y' hy' => hl' y' (List.mem_cons_of_mem _ hy'))]
            rfl
        apply this
        intro y hy
        exact h y (List.mem_cons_of_mem _ hy) (fun hya => hx (hya ▸ hy))
      rw [hrest, Bool.xor_false]
    · rw [h x List.mem_cons_self hxa, Bool.false_xor]
      exact ih (List.nodup_cons.1 hnd).2 ((List.mem_cons.1 ha).resolve_left (fun h' => hxa h'.symm))
        (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A one-hot XOR-fold. -/
lemma foldr_xor_onehot {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup) (a : α) :
    l.foldr (fun x acc => xor (decide (a = x)) acc) false = decide (a ∈ l) := by
  by_cases ha : a ∈ l
  · rw [foldr_xor_single l hnd (fun x => decide (a = x)) a ha]
    · simp [ha]
    · intro x _ hxa; simp [Ne.symm hxa]
  · rw [decide_eq_false ha]
    have : ∀ x ∈ l, decide (a = x) = false := by
      intro x hx; simp only [decide_eq_false_iff_not]; rintro rfl; exact ha hx
    clear hnd ha
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.foldr_cons, this x List.mem_cons_self,
        ih (fun y hy => this y (List.mem_cons_of_mem _ hy))]
      rfl

lemma labW_ne_scrW (l : Fin L) (j : Fin (P + 1)) : (labW l : W P L Q) ≠ scrW j := by
  simp [labW, scrW]

/-- The first-one flag read by the pairs of position `j` is `[q(s) = j]`. -/
lemma pairsFor_xor (y : Bits (Mid P L Q)) (l : Fin L) (j : Fin (P + 1)) :
    xorValC (pairsFor l j) (listFn (fwd P L Q) (zeroExt Sum.inl y)) (labW l) =
      decide (firstOne P (coins y) = j) := by
  unfold pairsFor
  by_cases hj : (j : ℕ) < P
  · rw [dif_pos hj]
    simp only [xorValC, List.foldr_cons, List.foldr_nil, if_true, Bool.xor_false]
    rw [fwd_apply_scr, fwd_apply_scr]
    simp only [Fin.val_mk]
    set A := decide (∀ i : Fin P, (i : ℕ) < j → coins y i = false) with hA
    set c := coins y ⟨j, hj⟩ with hc
    have hB : decide (∀ i : Fin P, (i : ℕ) < (j : ℕ) + 1 → coins y i = false) = (A && !c) := by
      rw [hA, hc, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true']
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h ⟨j, hj⟩ (by simp)⟩
      · rintro ⟨h1, h2⟩ i hi
        by_cases hij : (i : ℕ) < j
        · exact h1 i hij
        · have : i = ⟨j, hj⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
          rw [this]; exact h2
    rw [hB]
    have hq : decide (firstOne P (coins y) = j) = (A && c) := by
      rw [hA, hc, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_iff, firstOne_eq_iff]
      constructor
      · rintro ⟨-, h2, h3⟩; exact ⟨h2, h3 hj⟩
      · rintro ⟨h2, h3⟩; exact ⟨by omega, h2, fun _ => h3⟩
    rw [hq]
    cases A <;> cases c <;> rfl
  · rw [dif_neg hj]
    have hjP : j = Fin.last P := by
      ext; simp only [Fin.val_last]; have := j.isLt; omega
    subst hjP
    simp only [xorValC, List.foldr_cons, List.foldr_nil, if_true, Bool.xor_false]
    rw [fwd_apply_scr]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, firstOne_eq_iff]
    simp only [Fin.val_last]
    constructor
    · intro h; exact ⟨le_refl _, fun i hi => h i hi, fun h => absurd h (lt_irrefl _)⟩
    · rintro ⟨-, h, -⟩; exact h

lemma mem_copyPairs_target (g : W P L Q × W P L Q) (hg : g ∈ copyPairs P L Q) :
    ∃ l, g.2 = labW l := by
  unfold copyPairs copyPairsFor at hg
  simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and] at hg
  obtain ⟨i, j, -, hg⟩ := hg
  unfold pairsFor at hg
  split_ifs at hg <;> simp at hg <;> rcases hg with rfl | rfl <;> exact ⟨i, rfl⟩

lemma mem_copyPairs_ctrl (g : W P L Q × W P L Q) (hg : g ∈ copyPairs P L Q) :
    ∃ j, g.1 = scrW j := by
  unfold copyPairs copyPairsFor at hg
  simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and] at hg
  obtain ⟨i, j, -, hg⟩ := hg
  unfold pairsFor at hg
  split_ifs at hg <;> simp at hg <;> rcases hg with rfl | rfl <;> exact ⟨_, rfl⟩

/-- The copy layer XORs the binary digits of `q(s)` into the label. -/
lemma xorValC_copy_labW (y : Bits (Mid P L Q)) (l : Fin L) :
    xorValC (copyPairs P L Q) (listFn (fwd P L Q) (zeroExt Sum.inl y)) (labW l) =
      Nat.testBit (firstOne P (coins y)) l := by
  unfold copyPairs
  rw [xorValC_flatMap]
  rw [foldr_xor_single (List.finRange L) (List.nodup_finRange L)
    (fun i => xorValC (copyPairsFor P L Q i) (listFn (fwd P L Q) (zeroExt Sum.inl y)) (labW l))
    l (List.mem_finRange l)]
  · unfold copyPairsFor
    rw [xorValC_flatMap]
    simp_rw [pairsFor_xor y l]
    have hq : firstOne P (coins y) < P + 1 := Nat.lt_succ_of_le (firstOne_le P _)
    have e : ∀ j : Fin (P + 1), decide (firstOne P (coins y) = j) =
        decide ((⟨firstOne P (coins y), hq⟩ : Fin (P + 1)) = j) := by
      intro j; congr 1; apply propext; constructor
      · intro h; exact Fin.ext h
      · intro h; exact congrArg Fin.val h
    simp_rw [e]
    rw [foldr_xor_onehot _ ((List.nodup_finRange _).filter _)]
    simp
  · intro i _ hil
    apply xorValC_of_targets_ne
    intro g hg
    unfold copyPairsFor at hg
    simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and] at hg
    obtain ⟨j, -, hg⟩ := hg
    unfold pairsFor at hg
    split_ifs at hg <;> simp at hg <;> rcases hg with rfl | rfl <;>
      exact fun h => hil (labW_injective h)

lemma xorValC_copy_of_not_labW (y : Bits (Mid P L Q)) (v : W P L Q) (hv : ∀ l, v ≠ labW l) :
    xorValC (copyPairs P L Q) (listFn (fwd P L Q) (zeroExt Sum.inl y)) v = false := by
  apply xorValC_of_targets_ne
  intro g hg h
  obtain ⟨l, hl⟩ := mem_copyPairs_target g hg
  exact hv l (h ▸ hl)

/-! ### Frames and the full gadget -/

/-- The wires that are not label wires. -/
def NonLabel (v : W P L Q) : Prop := ∀ l, v ≠ labW l

lemma frame_andChain {ι : Type*} [Fintype ι] [DecidableEq ι] (U : ι → Prop) (prev : ι)
    (ws as : List ι) (hp : U prev) (hws : ∀ w ∈ ws, U w) (has : ∀ a ∈ as, U a) :
    Frame (andChain prev ws as) U := by
  induction ws generalizing prev as with
  | nil => cases as <;> intro g hg <;> simp [andChain] at hg
  | cons w ws ih =>
    cases as with
    | nil => intro g hg; simp [andChain] at hg
    | cons a as =>
      intro g hg
      simp only [andChain, List.mem_cons] at hg
      rcases hg with rfl | hg
      · intro u hu
        simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hp
        · exact hws _ List.mem_cons_self
        · exact has _ List.mem_cons_self
      · exact ih a as (has _ List.mem_cons_self) (fun u hu => hws u (List.mem_cons_of_mem _ hu))
          (fun u hu => has u (List.mem_cons_of_mem _ hu)) g hg

lemma frame_xList {ι : Type*} [Fintype ι] [DecidableEq ι] (U : ι → Prop) (ws : List ι)
    (h : ∀ w ∈ ws, U w) : Frame (ws.map Gate.x) U := by
  intro g hg u hu
  simp only [List.mem_map] at hg
  obtain ⟨w, hw, rfl⟩ := hg
  simp only [Gate.wires, List.mem_singleton] at hu
  rw [hu]; exact h w hw

lemma coinW_nonLabel (i : Fin P) : NonLabel (coinW i : W P L Q) := by
  intro l; simp [coinW, labW]

lemma scrW_nonLabel (j : Fin (P + 1)) : NonLabel (scrW j : W P L Q) := by
  intro l; simp [scrW, labW]

lemma frame_fwd : Frame (fwd P L Q) NonLabel := by
  have hc : ∀ w ∈ coinList P L Q, NonLabel w := by
    intro w hw; rw [mem_coinList] at hw; obtain ⟨i, rfl⟩ := hw; exact coinW_nonLabel i
  have ha : ∀ w ∈ ancList P L Q, NonLabel w := by
    intro w hw; rw [mem_ancList] at hw; obtain ⟨i, rfl⟩ := hw; exact scrW_nonLabel _
  unfold fwd
  refine Frame.append (Frame.append (Frame.append ?_ (frame_xList _ _ hc))
    (frame_andChain _ _ _ _ (scrW_nonLabel 0) hc ha)) (frame_xList _ _ hc)
  intro g hg u hu
  simp only [List.mem_singleton] at hg
  subst hg
  simp only [Gate.wires, List.mem_singleton] at hu
  rw [hu]; exact scrW_nonLabel 0

lemma copy_ctrl_ok : ∀ g ∈ copyPairs P L Q, ∀ g' ∈ copyPairs P L Q, g.1 ≠ g'.2 := by
  intro g hg g' hg'
  obtain ⟨j, hj⟩ := mem_copyPairs_ctrl g hg
  obtain ⟨l, hl⟩ := mem_copyPairs_target g' hg'
  rw [hj, hl]; exact (labW_ne_scrW l j).symm

/-- **The label gadget.** On inputs with clean scratch, it XORs the binary digits of the
first-one position of the coins into the label and returns the scratch to `0`. -/
theorem gadget_apply (y : Bits (Mid P L Q)) :
    listFn (gadget P L Q) (zeroExt Sum.inl y) = zeroExt Sum.inl (labelXor y) := by
  set z := zeroExt (Sum.inl : Mid P L Q → W P L Q) y with hz
  unfold gadget
  rw [listFn_append, listFn_append]
  funext v
  simp only [Function.comp_apply]
  set z1 := listFn (fwd P L Q) z with hz1
  set z2 := listFn ((copyPairs P L Q).map cnotOf) z1 with hz2
  have hz2v : ∀ w, z2 w = xor (z1 w) (xorValC (copyPairs P L Q) z1 w) :=
    fun w => listFn_cnotLayer _ copy_ctrl_ok z1 w
  by_cases hv : NonLabel v
  · -- non-label wires are restored
    have hagree : ∀ w, NonLabel w → z2 w = z1 w := by
      intro w hw
      rw [hz2v, xorValC_copy_of_not_labW y w hw, Bool.xor_false]
    rw [listFn_congr_of_frame (Frame.reverse frame_fwd) z2 z1 hagree v hv,
      hz1, listFn_reverse_apply]
    rcases v with m | j
    · rcases m with l | p
      · exact absurd rfl (hv l)
      · rw [hz, zeroExt_inl_apply_inl, zeroExt_inl_apply_inl]
        rfl
    · rw [hz, zeroExt_inl_apply_inr, zeroExt_inl_apply_inr]
  · -- label wires carry the XOR
    have : ∃ l, v = labW l := by
      by_contra h; exact hv (fun l hl => h ⟨l, hl⟩)
    obtain ⟨l, rfl⟩ := this
    rw [listFn_apply_of_frame (Frame.reverse frame_fwd) _ _ hv, hz2v,
      xorValC_copy_labW y l]
    rw [show (labW l : W P L Q) = Sum.inl (Sum.inl l) from rfl, hz1, fwd_apply_inl,
      zeroExt_inl_apply_inl]
    rfl

lemma gadget_classical : ∀ g ∈ gadget P L Q, Classical g := by
  have hfwd : ∀ g ∈ fwd P L Q, Classical g := by
    intro g hg
    simp only [fwd, List.mem_append, List.mem_singleton, List.mem_map] at hg
    rcases hg with ((rfl | ⟨w, -, rfl⟩) | hg) | ⟨w, -, rfl⟩
    · trivial
    · trivial
    · exact andChain_classical _ _ _ g hg
    · trivial
  intro g hg
  simp only [gadget, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact hfwd g hg
  · exact cnotLayer_classical _ g hg
  · exact hfwd g hg

/-- The label gadget as a circuit implements the classical label update exactly. -/
theorem gadget_implements :
    Implements (ofList (gadget P L Q)) (bemb (zeroExt (Sum.inl : Mid P L Q → W P L Q)))
      (mono labelXor fun _ => 1) := by
  apply implements_of_recs (recs_ofList _)
  rw [listOp_classical _ gadget_classical]
  unfold bemb
  rw [mono_mul_mono, mono_mul_mono]
  congr 1
  funext y; exact gadget_apply y

lemma length_fwd : (fwd P L Q).length = 3 * P + 1 := by
  simp [fwd, coinList, ancList, length_andChain _ _ _ (by simp : ((List.finRange P).map
    (coinW : Fin P → W P L Q)).length = ((List.finRange P).map fun i => (scrW i.succ :
    W P L Q)).length)]
  ring

lemma cost_cnotLayer (gs : List (W P L Q × W P L Q)) : ((gs.map cnotOf).map Gate.cost).sum = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; rfl

/-- Non-Clifford cost of the label gadget: `O(P)`. -/
lemma tcount_gadget : (ofList (gadget P L Q)).tcount ≤ 6 * P + 2 := by
  rw [tcount_ofList]
  have hle : ∀ gs : List (Gate (W P L Q)), (gs.map Gate.cost).sum ≤ gs.length := by
    intro gs
    have : ∀ g : Gate (W P L Q), g.cost ≤ 1 := by intro g; cases g <;> simp [Gate.cost]
    calc (gs.map Gate.cost).sum ≤ (gs.map fun _ => 1).sum := List.sum_le_sum (fun g _ => this g)
      _ = gs.length := by simp
  simp only [gadget, List.map_append, List.sum_append, cost_cnotLayer]
  have h1 := hle (fwd P L Q)
  have h2 := hle (fwd P L Q).reverse
  rw [List.length_reverse, length_fwd] at h2
  rw [length_fwd] at h1
  omega

end LabelGadget

end Graded
