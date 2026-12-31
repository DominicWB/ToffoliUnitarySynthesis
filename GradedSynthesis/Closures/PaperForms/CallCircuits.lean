import GradedSynthesis.Closures.PaperForms.ConsumedStates
import GradedSynthesis.Closures.PaperForms.LinearMaps
import GradedSynthesis.Closures.LevelControls.LevelControls

/-!
# The calls of the recursive circuits (Lemmas 7.1 and 7.4)

One predicate describes a circuit of the recursion with all its calls.

* `Splits I O K c ws m n b a`: the circuit `c` splits into gate lists, consumptions of phase states
  and calls in `K`. From one and the same decomposition one reads the ordered list `ws` of the
  widths of the phase states, the number `m` of calls, a bound `n` on the operations apart from the
  binary linear maps, the number `b` of output bits of these maps, which read qubits in `I` and
  write to qubits in `O`, and a bound `a` on the indicators of the calls.
* `IsCall P hl h desc c n b a`: the circuit `c` is a call at height `h` for the selection `desc`
  of programs. It satisfies the contract `CallRec` on its records, all its linear maps read from
  one set of indicator qubits, and it splits into its smaller calls, each of which is a call at
  the next height for the programs that `desc` selects there, in the same sense
  (`SmallerCall`, `isCall_succ`). So every call in the tree, down to the leaf calls, is a part of
  the circuit that applies its selected program, its adjoint or the identity.
* `Placed cs L`: a call to one of the circuits `cs i`, placed on the qubits of the larger circuit.
* `IsConstructed P hl h desc c A`: the circuit `c` is the recursive circuit of the construction
  itself, at height `h` for the selection `desc`: `leafC` for a leaf call, and `invC` applied to
  constructed circuits at height `h + 1`. The number `A` counts the indicators that it computes,
  with all its smaller calls. `IsConstructedTop` is the same for the circuit `directInvC` of
  Lemma 7.1. The bounds are proved for these circuits.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded.Paper.ControlledPrograms

open Level Level.Controls Prog Round Depth Supply Bank Colour SingleProgram

/-- **A placed child circuit**: one of the circuits `cs i`, moved to the qubits of the larger
circuit by an injective map, with the list of widths `L`. -/
def Placed {α κ ι : Type*} (cs : α → Circ κ) (L : List ℕ) : Circ ι → List ℕ → Prop :=
  fun d vs => vs = L ∧ ∃ i, ∃ f : κ → ι, Function.Injective f ∧ d = (cs i).map f

lemma Placed.legal {α κ ι : Type*} [DecidableEq κ] [DecidableEq ι] {cs : α → Circ κ} {L : List ℕ}
    {d : Circ ι} {vs : List ℕ} (h : Placed cs L d vs) :
    Placed (fun i => (cs i).legal) L d.legal vs := by
  obtain ⟨rfl, i, g, hg, rfl⟩ := h
  exact ⟨rfl, i, g, hg, Circ.legal_map hg _⟩

/-! ### One decomposition for all the numbers -/

section Splits

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {I O : Set ι}
  {I' O' : Set κ} {K K' : Circ ι → List ℕ → ℕ → ℕ → ℕ → Prop}

/-- **A circuit split into its parts.** `Splits I O K c ws m n b a` holds when `c` is built, one
part after another, from gate lists, consumptions of phase states and `m` calls, a call being a
circuit `d` with `K d vs n b a`. On every measurement record

* the widths of the phase states consumed, in the order of consumption, form the list `ws`;
* the binary linear maps, which read qubits in `I` and write to qubits in `O` outside the calls,
  have `b` output bits altogether, and there are at most `n` other operations (`CostApart`);
* `a` is an upper bound for the sum, over the calls, of the numbers of qubits that their linear maps
  read. The indicators that the decoders compute are counted by `indicatorCount`.

The numbers of a call are those that `K` assigns to it. As for `Consumes`, that the registers hold
phase states and that the corrections are right is not part of this predicate. The contract
`CallRec` of a call gives its action as a whole on every record; it does not describe the state of
the qubits at each consumption inside the call. -/
inductive Splits (I O : Set ι) (K : Circ ι → List ℕ → ℕ → ℕ → ℕ → Prop) :
    Circ ι → List ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  /-- A gate list with its linear maps. -/
  | part {gs : List (Gate ι)} {n b : ℕ} (h : CostApart I O (.ofList gs) n b) :
      Splits I O K (.ofList gs) [] 0 n b 0
  /-- The consumption of one phase state of width `w`: `2w` CNOT gates, `2w` measurements with
  resets, and the correction for the outcome. -/
  | state {w : ℕ} (hw : 0 < w) (r o : Fin (w + w) → ι) (corr : Bits (Fin (w + w)) → List (Gate ι))
      (hr : Function.Injective r) (hro : ∀ i j, r i ≠ o j) {n b : ℕ}
      (h : ∀ s, CostApart I O (.ofList (corr s)) n b) :
      Splits I O K (.feedWith r o corr) [w] 0 (3 * (w + w) + n) b 0
  /-- One circuit after another: the lists are appended and the numbers add up. -/
  | seq {c d : Circ ι} {ws vs : List ℕ} {m m' n n' b b' a a' : ℕ} (hc : Splits I O K c ws m n b a)
      (hd : Splits I O K d vs m' n' b' a') :
      Splits I O K (c.seq d) (ws ++ vs) (m + m') (n + n') (b + b') (a + a')
  /-- One call. -/
  | call {c : Circ ι} {ws : List ℕ} {n b a : ℕ} (h : K c ws n b a) : Splits I O K c ws 1 n b a
  /-- The numbers of operations and of indicators are upper bounds. -/
  | more {c : Circ ι} {ws : List ℕ} {m n n' b a a' : ℕ} (h : Splits I O K c ws m n b a)
      (hn : n ≤ n') (ha : a ≤ a') : Splits I O K c ws m n' b a'

namespace Splits

variable {c d : Circ ι} {ws vs : List ℕ} {m m' n n' b b' a a' : ℕ}

/-- Equal lists and numbers, and larger bounds. -/
lemma mono (h : Splits I O K c ws m n b a) (hws : ws = vs) (hm : m = m') (hn : n ≤ n')
    (hb : b = b') (ha : a ≤ a') : Splits I O K c vs m' n' b' a' := by
  subst hws hm hb
  exact h.more hn ha

/-- A gate list without linear maps. -/
lemma gates (gs : List (Gate ι)) : Splits I O K (Circ.ofList gs) [] 0 gs.length 0 0 :=
  part (CostApart.gates gs)

/-- The empty circuit. -/
lemma stop : Splits I O K .stop [] 0 0 0 0 := part (gs := []) CostApart.stop

/-- A gate list written in elementary gates. -/
lemma legalGates (gs : List (Gate ι)) :
    Splits I O K (Circ.ofList gs).legal [] 0 (3 * gs.length) 0 0 := by
  have h := (CostApart.gates (I := I) (O := O) gs).legal
  rw [Circ.legal_ofList] at h ⊢
  exact part h

/-- The list of widths and the number of calls alone. -/
lemma consumes {K' : Circ ι → List ℕ → Prop} (hK : ∀ d vs n b a, K d vs n b a → K' d vs)
    (h : Splits I O K c ws m n b a) : Consumes K' c ws m := by
  induction h with
  | part _ => exact .gates _
  | state hw r o corr hr hro _ => exact .state hw r o corr hr hro
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | call h => exact .call (hK _ _ _ _ _ h)
  | more _ _ _ ih => exact ih

/-- The operations and the output bits of the whole circuit, its calls included. -/
lemma costApart {A B : Set ι} (hI : I ⊆ A) (hO : O ⊆ B)
    (hK : ∀ d vs n b a, K d vs n b a → CostApart A B d n b) (h : Splits I O K c ws m n b a) :
    CostApart A B c n b := by
  induction h with
  | part h => exact h.subset hI hO
  | state hw r o corr hr hro h => exact .feedWith r o corr fun s => (h s).subset hI hO
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | call h => exact hK _ _ _ _ _ h
  | more _ hn _ ih => exact ih.more hn

/-- A relabelling of the qubits by an injective map keeps the decomposition. -/
lemma map {K' : Circ κ → List ℕ → ℕ → ℕ → ℕ → Prop} {f : ι → κ} (hf : Function.Injective f)
    (hI : ∀ v ∈ I, f v ∈ I') (hO : ∀ v ∈ O, f v ∈ O')
    (hK : ∀ d vs n b a, K d vs n b a → K' (d.map f) vs n b a) (h : Splits I O K c ws m n b a) :
    Splits I' O' K' (c.map f) ws m n b a := by
  induction h with
  | part h =>
    have h' := h.map hf hI hO
    rw [Circ.map_ofList] at h' ⊢
    exact part h'
  | state hw r o corr hr hro h =>
    rw [Circ.map_feedWith]
    refine state hw _ _ _ (hf.comp hr) (fun i j e => hro i j (hf e)) fun s => ?_
    have h' := (h s).map hf hI hO
    rwa [Circ.map_ofList] at h'
  | seq _ _ ih₁ ih₂ => rw [Circ.map_seq]; exact ih₁.seq ih₂
  | call h => exact call (hK _ _ _ _ _ h)
  | more _ hn ha ih => exact ih.more hn ha

/-- Rewriting the gates in the elementary gate set keeps the decomposition, with at most three
times as many operations. -/
lemma legal (hK : ∀ d vs n b a, K d vs n b a → K' d.legal vs (3 * n) b a)
    (h : Splits I O K c ws m n b a) : Splits I O K' c.legal ws m (3 * n) b a := by
  induction h with
  | part h =>
    have h' := h.legal
    rw [Circ.legal_ofList] at h' ⊢
    exact part h'
  | state hw r o corr hr hro h =>
    rw [Circ.legal_feedWith _ _ _ fun i => (hro i i).symm]
    have h' := state (I := I) (O := O) (K := K') hw r o (fun s => (corr s).flatMap Gate.legal) hr
      hro fun s => Circ.legal_ofList (corr s) ▸ (h s).legal
    exact h'.more (by omega) le_rfl
  | seq _ _ ih₁ ih₂ =>
    rw [Circ.legal_seq]
    exact (ih₁.seq ih₂).more (by omega) le_rfl
  | call h => exact call (hK _ _ _ _ _ h)
  | more _ hn ha ih => exact ih.more (by omega) ha

end Splits

end Splits

/-! ### The qubits of a call -/

section Qubits

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Sc : Type)

/-- **The qubits of a call that its linear maps may use**: the temporary qubits of the call and the
indicators and lookup registers that it is given with its label. The data and persistent work
qubits, the label, the control qubits and the register of the phase state given to the call are not
among them; the registers of the phase states that the call prepares for its smaller calls are
temporary qubits and are included. -/
def workQubits : Set (P.CW h Lr Lc Li Sc) :=
  {v | (∃ s, v = CallW.sc s) ∨ ∃ r, v = CallW.ro (Sum.inr r)}

/-- The data and persistent work qubits of a call are not used by its linear maps. -/
lemma per_notMem_workQubits (x) :
    (CallW.per x : P.CW h Lr Lc Li Sc) ∉ workQubits P h Lr Lc Li Sc := by
  rintro (⟨s, e⟩ | ⟨r, e⟩) <;> simp [CallW.per, CallW.sc, CallW.ro] at e

/-- **The indicators that a call is given** with its label, and the auxiliary qubit of its
lookups. The indicators have been computed by the circuit that makes the call, and the auxiliary
qubit is a clean qubit of that circuit which all its calls reuse. -/
def givenIndicators : Set (P.CW h Lr Lc Li Sc) :=
  {v | v = CallW.ro RoC.ax ∨ ∃ p, v = CallW.ro (RoC.iG p)}

lemma givenIndicators_subset : givenIndicators P h Lr Lc Li Sc ⊆ workQubits P h Lr Lc Li Sc := by
  rintro v (rfl | ⟨p, rfl⟩)
  · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

/-- **The number of qubits that the linear maps of a call at height `h + 1` read**, its smaller
calls not included: the indicators of the label that it is given, those of the full label of its
smaller calls, which it computes, those of the groups for the routing settings, and three auxiliary
qubits: one for its corrections, one for its changes of basis and one that its smaller calls use for
their lookups. -/
def mapInputs : ℕ := 2 ^ Lr * 2 ^ Li + 2 ^ Lr * 2 ^ Lch P h Li + (P.sp h).M + 3

end Qubits

/-! ### Calls with all their smaller calls -/

/-- **A call at height `h`** for the selection `desc` of programs, with all its smaller calls. On
the circuit `c` it states

* the contract `CallRec`: on every measurement record, `c` consumes the phase states of its label
  and applies the selected program, its adjoint or the identity, as its control qubits say, with
  the same factor;
* at height `0`, a leaf call: `c` consumes two phase states of width `w_k`, makes no calls, and its
  linear maps read only the indicators that it is given and the auxiliary qubit that it is given
  for its lookups (`givenIndicators`);
* at height `h + 1`: `c` splits into the consumption of one phase state of width `P.wid (h + 1)`,
  local parts and `callCount l h` calls. All linear maps in its local parts read from one set `I`
  of at most `mapInputs P h L_r L_i` qubits, and `I` and the outputs lie in `workQubits`, which
  contains no data or persistent work qubit. Every smaller call is a circuit `d'` on its own
  qubits, placed by an injective map `f` that puts the indicators and the auxiliary qubit given to
  `d'` on qubits of `I` and the work qubits of `d'` on work qubits, and `d'` is a call at height
  `h` for the programs that `desc` selects for one of the colours `i`.

The numbers are totals over the whole tree of calls: `n` bounds the operations apart from the
linear maps, `b` is the number of output bits of these maps, and `a` bounds the sum of the numbers
of qubits `|I|` over all calls that are not leaf calls.

This predicate states what the calls do and what they cost. That the circuit is the one of the
construction is stated by `IsConstructed`. -/
def IsCall {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) : ∀ (h : ℕ) {Lr Lc Li : ℕ}
    (_ : P.DescF (F := F) h Lr Lc Li) {Sc : Type} [Fintype Sc] [DecidableEq Sc]
    (_ : Circ (P.CW h Lr Lc Li Sc)) (_ _ _ : ℕ), Prop
  | 0, Lr, Lc, Li, desc, Sc, _, _, c, n, b, a =>
    P.CallRec hl desc c (teleWeights (P.A 0)) ∧
      Splits (givenIndicators P 0 Lr Lc Li Sc) (workQubits P 0 Lr Lc Li Sc)
        (fun _ _ _ _ _ => False) c (childWidthList P 0) 0 n b a
  | h + 1, Lr, Lc, Li, desc, Sc, _, _, c, n, b, a =>
    P.CallRec hl desc c (teleWeights (P.A (h + 1))) ∧
      ∃ (I : Finset (P.CW (h + 1) Lr Lc Li Sc)) (a' : ℕ), I.card ≤ mapInputs P h Lr Li ∧
        (I : Set (P.CW (h + 1) Lr Lc Li Sc)) ⊆ workQubits P (h + 1) Lr Lc Li Sc ∧ I.card + a' ≤ a ∧
        Splits I (workQubits P (h + 1) Lr Lc Li Sc)
          (fun d vs n b a => vs = childWidthList P h ∧
            ∃ (i : Fin (2 ^ hcL l h)) (Sc' : Type) (_ : Fintype Sc') (_ : DecidableEq Sc')
              (d' : Circ (P.CW h Lr Lc (Lch P h Li) Sc'))
              (f : P.CW h Lr Lc (Lch P h Li) Sc' → P.CW (h + 1) Lr Lc Li Sc),
              Function.Injective f ∧
                (∀ v ∈ givenIndicators P h Lr Lc (Lch P h Li) Sc', f v ∈ I) ∧
                (∀ v ∈ workQubits P h Lr Lc (Lch P h Li) Sc',
                  f v ∈ workQubits P (h + 1) Lr Lc Li Sc) ∧ d = d'.map f ∧
                IsCall P hl h (childDesc P hl h Lr Lc Li desc i) d' n b a)
          c (childWidthList P (h + 1)) (callCount l h) n b a'

/-- **A smaller call** of a circuit at height `h + 1` with the selection `desc`: a call at height
`h`, with all its smaller calls, for the programs that `desc` selects for one of the colours `i`,
placed by an injective map that puts its given indicators and its auxiliary qubit on qubits of `I`
and its work qubits on work qubits. The contract of the smaller call has an input condition: clean
temporary qubits and the indicators of its label. This predicate does not say that the condition
holds when the call is reached. It is part of the proof that the whole circuit has the right action
(`callRec_invC`, `records_directInvC`). -/
def SmallerCall {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h : ℕ) {Lr Lc Li : ℕ}
    (desc : P.DescF (F := F) (h + 1) Lr Lc Li) {Sc : Type} (I : Set (P.CW (h + 1) Lr Lc Li Sc)) :
    Circ (P.CW (h + 1) Lr Lc Li Sc) → List ℕ → ℕ → ℕ → ℕ → Prop :=
  fun d vs n b a => vs = childWidthList P h ∧
    ∃ (i : Fin (2 ^ hcL l h)) (Sc' : Type) (_ : Fintype Sc') (_ : DecidableEq Sc')
      (d' : Circ (P.CW h Lr Lc (Lch P h Li) Sc'))
      (f : P.CW h Lr Lc (Lch P h Li) Sc' → P.CW (h + 1) Lr Lc Li Sc),
      Function.Injective f ∧ (∀ v ∈ givenIndicators P h Lr Lc (Lch P h Li) Sc', f v ∈ I) ∧
        (∀ v ∈ workQubits P h Lr Lc (Lch P h Li) Sc', f v ∈ workQubits P (h + 1) Lr Lc Li Sc) ∧
        d = d'.map f ∧ IsCall P hl h (childDesc P hl h Lr Lc Li desc i) d' n b a

section Calls

variable {l : ℕ} {P : Plan l} {F : SeedFamily l} {hl : 4095 ≤ l}

/-- The definition of a call at height `h + 1` in terms of its smaller calls. -/
lemma isCall_succ {h Lr Lc Li : ℕ} {desc : P.DescF (F := F) (h + 1) Lr Lc Li} {Sc : Type}
    [Fintype Sc] [DecidableEq Sc] {c : Circ (P.CW (h + 1) Lr Lc Li Sc)} {n b a : ℕ} :
    IsCall P hl (h + 1) desc c n b a ↔ P.CallRec hl desc c (teleWeights (P.A (h + 1))) ∧
      ∃ (I : Finset (P.CW (h + 1) Lr Lc Li Sc)) (a' : ℕ), I.card ≤ mapInputs P h Lr Li ∧
        (I : Set (P.CW (h + 1) Lr Lc Li Sc)) ⊆ workQubits P (h + 1) Lr Lc Li Sc ∧ I.card + a' ≤ a ∧
        Splits I (workQubits P (h + 1) Lr Lc Li Sc) (SmallerCall P hl h desc I) c
          (childWidthList P (h + 1)) (callCount l h) n b a' := Iff.rfl

/-- Every call satisfies the contract on its records. -/
lemma IsCall.callRec {h Lr Lc Li : ℕ} {desc : P.DescF (F := F) h Lr Lc Li} {Sc : Type}
    [Fintype Sc] [DecidableEq Sc] {c : Circ (P.CW h Lr Lc Li Sc)} {n b a : ℕ}
    (hc : IsCall P hl h desc c n b a) : P.CallRec hl desc c (teleWeights (P.A h)) := by
  cases h with
  | zero => exact hc.1
  | succ h => exact hc.1

/-- With all its calls written out, a call consumes its list of widths. -/
lemma IsCall.writeOut : ∀ {h Lr Lc Li : ℕ} {desc : P.DescF (F := F) h Lr Lc Li} {Sc : Type}
    [Fintype Sc] [DecidableEq Sc] {c : Circ (P.CW h Lr Lc Li Sc)} {n b a : ℕ},
    IsCall P hl h desc c n b a → Consumes NoCalls c (childWidthList P h) 0
  | 0, _, _, _, _, _, _, _, _, _, _, _, hc => hc.2.consumes fun _ _ _ _ _ h => h
  | h + 1, _, _, _, _, _, _, _, _, _, _, _, hc => by
    obtain ⟨-, I, a', -, -, -, hs⟩ := isCall_succ.1 hc
    refine Consumes.writeOut (fun _ _ h => h) (hs.consumes fun d vs n b a hd => ?_)
    obtain ⟨rfl, i, Sc', _, _, d', f, hf, -, -, rfl, hd'⟩ := hd
    exact Consumes.map hf (fun _ _ h => h) hd'.writeOut

lemma Placed.writeOut {h Lr Lc Li : ℕ} {α ι : Type*} [DecidableEq ι]
    {desc : α → P.DescF (F := F) h Lr Lc Li} {Sc : Type} [Fintype Sc] [DecidableEq Sc]
    {cs : α → Circ (P.CW h Lr Lc Li Sc)} {n b a : ℕ}
    (hcs : ∀ i, IsCall P hl h (desc i) (cs i) n b a)
    {d : Circ ι} {vs : List ℕ} (hd : Placed cs (childWidthList P h) d vs) :
    Consumes NoCalls d vs 0 := by
  obtain ⟨rfl, i, f, hf, rfl⟩ := hd
  exact Consumes.map hf (fun _ _ h => h) (hcs i).writeOut

/-- **The operations apart from the linear maps, and the output bits of these maps**, in a call with
all its smaller calls. Everywhere in the tree the linear maps read and write only work qubits, so a
gate on a data or persistent work qubit is counted as an operation. For a list of gates this is
`CostApart.outside_le`. -/
lemma IsCall.costApart : ∀ {h Lr Lc Li : ℕ} {desc : P.DescF (F := F) h Lr Lc Li} {Sc : Type}
    [Fintype Sc] [DecidableEq Sc] {c : Circ (P.CW h Lr Lc Li Sc)} {n b a : ℕ},
    IsCall P hl h desc c n b a →
      CostApart (workQubits P h Lr Lc Li Sc) (workQubits P h Lr Lc Li Sc) c n b
  | 0, _, _, _, _, _, _, _, _, _, _, _, hc =>
    hc.2.costApart (givenIndicators_subset ..) subset_rfl fun _ _ _ _ _ h => h.elim
  | h + 1, _, _, _, _, _, _, _, _, _, _, _, hc => by
    obtain ⟨-, I, a', -, hI, -, hs⟩ := isCall_succ.1 hc
    refine hs.costApart hI subset_rfl fun d vs n b a hd => ?_
    obtain ⟨rfl, i, Sc', _, _, d', f, hf, -, hw, rfl, hd'⟩ := hd
    exact hd'.costApart.map hf hw hw

lemma SmallerCall.costApart {h Lr Lc Li : ℕ} {desc : P.DescF (F := F) (h + 1) Lr Lc Li} {Sc : Type}
    [Fintype Sc] [DecidableEq Sc] {I : Set (P.CW (h + 1) Lr Lc Li Sc)}
    {d : Circ (P.CW (h + 1) Lr Lc Li Sc)} {vs : List ℕ} {n b a : ℕ}
    (hd : SmallerCall P hl h desc I d vs n b a) :
    CostApart (workQubits P (h + 1) Lr Lc Li Sc) (workQubits P (h + 1) Lr Lc Li Sc) d n b := by
  obtain ⟨rfl, i, Sc', _, _, d', f, hf, -, hw, rfl, hd'⟩ := hd
  exact hd'.costApart.map hf hw hw

/-- **Written in elementary gates**, a call is a call with all its smaller calls. -/
lemma IsCall.legal : ∀ {h Lr Lc Li : ℕ} {desc : P.DescF (F := F) h Lr Lc Li} {Sc : Type}
    [Fintype Sc] [DecidableEq Sc] {c : Circ (P.CW h Lr Lc Li Sc)} {n b a : ℕ},
    IsCall P hl h desc c n b a → IsCall P hl h desc c.legal (3 * n) b a
  | 0, _, _, _, _, _, _, _, _, _, _, _, hc =>
    ⟨fun E hE => RecordsAre.legal_iff.2 (hc.1 E hE), hc.2.legal fun _ _ _ _ _ h => h⟩
  | h + 1, _, _, _, _, _, _, _, _, _, _, _, hc => by
    obtain ⟨hr, I, a', hI, hI', ha, hs⟩ := isCall_succ.1 hc
    refine isCall_succ.2 ⟨fun E hE => RecordsAre.legal_iff.2 (hr E hE), I, a', hI, hI', ha,
      hs.legal fun d vs n b a hd => ?_⟩
    obtain ⟨rfl, i, Sc', _, _, d', f, hf, hfI, hw, rfl, hd'⟩ := hd
    exact ⟨rfl, i, Sc', _, _, d'.legal, f, hf, hfI, hw, Circ.legal_map hf _, hd'.legal⟩

lemma SmallerCall.legal {h Lr Lc Li : ℕ} {desc : P.DescF (F := F) (h + 1) Lr Lc Li} {Sc : Type}
    [DecidableEq Sc] {I : Set (P.CW (h + 1) Lr Lc Li Sc)}
    {d : Circ (P.CW (h + 1) Lr Lc Li Sc)} {vs : List ℕ} {n b a : ℕ}
    (hd : SmallerCall P hl h desc I d vs n b a) :
    SmallerCall P hl h desc I d.legal vs (3 * n) b a := by
  obtain ⟨rfl, i, Sc', _, _, d', f, hf, hfI, hw, rfl, hd'⟩ := hd
  exact ⟨rfl, i, Sc', _, _, d'.legal, f, hf, hfI, hw, Circ.legal_map hf _, hd'.legal⟩

end Calls

/-! ### The circuits of the construction -/

section Construction

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- **The indicators that one call at height `h + 1` computes**, padding included: one qubit for
every value of the full label of its smaller calls, and one for every pair of a row and such a
value. They are the qubits that the gate list `prepI` sets (`prepI_computes`). -/
noncomputable def callIndicators : Finset (IW P h Lr Lc Li Scc) :=
  Finset.univ.image (eW' P h Lr Lc Li Scc) ∪ Finset.univ.image (gW' P h Lr Lc Li Scc)

/-- **The number of indicators that one call computes**, padding included. -/
theorem card_callIndicators :
    (callIndicators P h Lr Lc Li Scc).card = 2 ^ Lch P h Li + 2 ^ Lr * 2 ^ Lch P h Li := by
  have hP := prepOK_I P h Lr Lc Li Scc
  rw [callIndicators, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hP.e_inj,
    Finset.card_image_of_injective _ hP.g_inj]
  · simp [Bits]
  · refine Finset.disjoint_left.2 fun v h1 h2 => ?_
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h2
    exact hP.e_g b p hp.symm

/-- **The decoder circuit of a call.** From zero qubits the gate list `prepI`, with which the
circuits `invC` and `directInvC` begin, computes the indicators `[x' = b]` for all values `b` of the
label `x'` of the smaller calls (`yiCh`), and the products of these indicators with those of the
rows. It changes no other qubit. Of the control settings, `x'` contains only the direction, which is
all that the tables depend on. Whether a call is enabled is not part of `x'`: this is passed to the
call on its control qubits. -/
theorem prepI_computes (z : Bits (IW P h Lr Lc Li Scc))
    (hz : ∀ v ∈ callIndicators P h Lr Lc Li Scc, z v = false) :
    (∀ b, Circ.listFn (prepI P h Lr Lc Li Scc) z (eW' P h Lr Lc Li Scc b) =
      decide (z ∘ yiCh P h Lr Lc Li Scc = b)) ∧
    (∀ a b, Circ.listFn (prepI P h Lr Lc Li Scc) z (gW' P h Lr Lc Li Scc (a, b)) =
      (z (CallW.ro (RoC.iR a)) && decide (z ∘ yiCh P h Lr Lc Li Scc = b))) ∧
    ∀ v ∉ callIndicators P h Lr Lc Li Scc, Circ.listFn (prepI P h Lr Lc Li Scc) z v = z v := by
  have he : ∀ b, eW' P h Lr Lc Li Scc b ∈ callIndicators P h Lr Lc Li Scc := fun b =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  have hg : ∀ p, gW' P h Lr Lc Li Scc p ∈ callIndicators P h Lr Lc Li Scc := fun p =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  obtain ⟨h1, h2, h3⟩ := Ext.listFn_gPrep (prepOK_I P h Lr Lc Li Scc) z (fun b => hz _ (he b))
    fun p => hz _ (hg p)
  exact ⟨h1, h2, fun v hv => h3 v (fun b e => hv (e ▸ he b)) fun p e => hv (e ▸ hg p)⟩

/-- **The reversal of the phase states** for the adjoint, the part `revG_I` of the circuit
`directInvC`: `revT P h` controlled swaps, all with the same control qubit. -/
theorem revG_I_controlled_swaps : ∃ pairs : List (IW P h Lr Lc Li Scc × IW P h Lr Lc Li Scc),
    revG_I P h Lr Lc Li Scc = Node.cswapL (waW P h Lr Lc Li Scc) pairs ∧
      pairs.length = revT P h := by
  refine ⟨RRev.pairsG _ _, rfl, ?_⟩
  rw [RRev.length_pairsG, RRev.card_lowRev]
  rfl

/-- **The parts of the circuit of Lemma 7.1**, in their order: the control qubits, the indicators,
the reversal of the phase states, the changes of basis `w₁` and `w₂` around the product `coreI` over
the colours, which contains the calls, and the inverses of the first two parts. -/
theorem directInvC_parts {F : SeedFamily l} (hl : 4095 ≤ l) (hh : h ≤ P.top)
    (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (w₁ w₂ : Circ (IW P h Lr Lc Li Scc)) :
    directInvC P hl h Lr Lc Li Scc hh desc cs hcs w₁ w₂ =
      modeC CallW.md (enW P h Lr Lc Li Scc)
        ((Circ.ofList (prepI P h Lr Lc Li Scc)).seq
          ((Circ.ofList (revG_I P h Lr Lc Li Scc)).seq
            (((nlI P h Lr Lc Li Scc).nodeC (coreI P hl h Lr Lc Li Scc hh desc cs hcs) w₁ w₂).seq
              (Circ.ofList (prepI P h Lr Lc Li Scc).reverse)))) := rfl

/-- **The recursive circuit of the construction.** `IsConstructed P hl h desc c A` says that `c` is
the circuit of the construction itself for a call at height `h` and the selection `desc` of
programs:

* at height `0` it is the leaf call `leafC`;
* at height `h + 1` it is `invC`, the circuit of a call with the changes of basis `wordI`, applied
  to circuits `cs i` of the construction for the programs that `desc` selects for the colours `i`.

So at every height the circuit is fixed by the selection, up to the order in which the temporary
qubits of the smaller calls are listed. No other circuit satisfies this predicate, in particular no
circuit with additional gates.

The number `A` counts the indicators of the labels that the decoders `prepI` compute in `c`,
padding included: at height `h + 1` those of the call itself (`callIndicators`) and those of its
smaller calls, three for every colour. A leaf call computes none of them and uses those that it is
given. -/
inductive IsConstructed {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) :
    ∀ (h : ℕ) {Lr Lc Li : ℕ} (_ : P.DescF (F := walshFam l) h Lr Lc Li) {Sc : Type}
      [Fintype Sc] [DecidableEq Sc] (_ : Circ (P.CW h Lr Lc Li Sc)) (_ : ℕ), Prop
  /-- The leaf call. -/
  | leaf {Lr Lc Li : ℕ} (desc : P.DescF (F := walshFam l) 0 Lr Lc Li) :
      IsConstructed P hl 0 desc (P.leafC desc) 0
  /-- The call at height `h + 1` with its smaller calls. -/
  | call {h Lr Lc Li : ℕ} {Scc : Type} [Fintype Scc] [DecidableEq Scc] [Rk Scc] (hh : h ≤ P.top)
      (hk : h ≤ kk l) (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
      (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc)) (A : Fin (2 ^ hcL l h) → ℕ)
      (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
      (hc : ∀ i, IsConstructed P hl h (childDesc P hl h Lr Lc Li desc i) (cs i) (A i)) :
      IsConstructed P hl (h + 1) desc
        (invC P hl h Lr Lc Li Scc hh desc cs hcs (wordI P hl h hk Lr Lc Li Scc desc 0)
          (wordI P hl h hk Lr Lc Li Scc desc 1))
        ((callIndicators P h Lr Lc Li Scc).card + ∑ i, 3 * A i)

/-- **The circuit of Lemma 7.1 is the circuit of the construction itself.** The circuits `cs i` are
the recursive circuits of the construction (`IsConstructed`) for the programs that `desc` selects
for the colours, and `c` is the circuit `directInvC` with the calls to them and the changes of basis
`wordI`, all written in elementary gates (`Circ.legal`). The parts of `directInvC` are listed in
`directInvC_parts`. The number `A` counts the indicators that the decoders compute in `c`, its own
and those of all its smaller calls. -/
def IsConstructedTop {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) {Lr Lc Li : ℕ}
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) {Scc : Type} [Fintype Scc] [DecidableEq Scc]
    [Rk Scc] (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (c : Circ (IW P h Lr Lc Li Scc)) (A : ℕ) : Prop :=
  ∃ (hh : h ≤ P.top) (hk : h ≤ kk l)
    (cs₀ : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc)) (A₀ : Fin (2 ^ hcL l h) → ℕ)
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs₀ i) (teleWeights (P.A h))),
    (∀ i, IsConstructed P hl h (childDesc P hl h Lr Lc Li desc i) (cs₀ i) (A₀ i)) ∧
      (∀ i, cs i = (cs₀ i).legal) ∧
      c = (directInvC P hl h Lr Lc Li Scc hh desc cs₀ hcs (wordI P hl h hk Lr Lc Li Scc desc 0)
        (wordI P hl h hk Lr Lc Li Scc desc 1)).legal ∧
      A = (callIndicators P h Lr Lc Li Scc).card + ∑ i, 3 * A₀ i

end Construction

end Graded.Paper.ControlledPrograms
