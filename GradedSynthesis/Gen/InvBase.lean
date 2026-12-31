import GradedSynthesis.Gen.CallRec
import GradedSynthesis.Gen.CallRecCost
import GradedSynthesis.Gen.BasicReg

/-!
# Building blocks of the description of an invocation (Section 7; Theorem 2.2)

The description (`Gen.Prg CRule ℕ`) of an invocation at height `h + 1` mirrors its circuit
`Level.invC` (Sections 7.2–7.5): every gate list of the circuit becomes a gate block, every
sequence a sequence, the chain of the time slots (`Colour.chainX`) a chain of sequences, and the
consumption of the packed phase state (Eq. (159)) one consumption node `Prg.feed` whose correction
rule is `CRule.ofAbs` (Gen/CRule.lean). This file collects the generic pieces:

* `circ_seq`, `circ_gates`, `circ_gates_map`: the expansion of sequences and gate blocks;
* `chainD`, **`circ_chainD`**: the description of a chain of circuits, and `chainP`, the counted
  chain over the ranks `0, …, n − 1` (`chainP_val`, `chainP_cost`);
* `forC_ofFn`, `forC_rk`: counted loops computing the wire lists `List.ofFn (f ∘ x)` and the
  lists of a family in the order of the ranks (the layout of `CRule.ofAbs`);
* `qTab`: the table of quadratic forms in the layout of `CRule.ofAbs`; `ruleR`, **`ruleR_val`**:
  the counted correction rule of a consumption; `feedR`, **`feedR_val`**: the counted consumption
  node, which expands to the consumption `Circ.feedWith` relabelled (`CRule.circ_feed_ofAbs`);
* the conditions of the descriptions on the shapes used here: `Prg.FeedOK` (registers of the
  length of the rule, data and resource registers disjoint wire by wire), `Prg.WireBound` (all
  wires below a bound) and the size `Prg.size`.
-/

namespace Graded

namespace Gen

namespace InvG

open Exec

/-! ### Sequences and gate blocks -/

@[simp] lemma circ_seq (a b : Prg CRule ℕ) :
    Prg.circ CRule.sem (.seq a b) = (Prg.circ CRule.sem a).seq (Prg.circ CRule.sem b) := rfl

@[simp] lemma circ_gates (l : List (Gate ℕ)) :
    Prg.circ CRule.sem (.gates l) = Circ.ofList l := rfl

/-- A gate block of relabelled gates expands to the relabelled gate list. -/
lemma circ_gates_map {ι : Type} [DecidableEq ι] (f : ι → ℕ) (l : List (Gate ι)) :
    Prg.circ CRule.sem (.gates (l.map (Gate.map f))) = (Circ.ofList l).map f :=
  (Circ.map_ofList f l).symm

@[simp] lemma feedOK_seq (a b : Prg CRule ℕ) :
    Prg.FeedOK (.seq a b) ↔ Prg.FeedOK a ∧ Prg.FeedOK b := Iff.rfl

@[simp] lemma feedOK_gates (l : List (Gate ℕ)) : Prg.FeedOK (.gates l) := trivial

@[simp] lemma wireBound_seq (B : ℕ) (a b : Prg CRule ℕ) :
    Prg.WireBound B (.seq a b) ↔ Prg.WireBound B a ∧ Prg.WireBound B b := Iff.rfl

@[simp] lemma size_seq (a b : Prg CRule ℕ) :
    Prg.size CRule.sem (.seq a b) = Prg.size CRule.sem a + Prg.size CRule.sem b + 1 := rfl

@[simp] lemma size_gates (l : List (Gate ℕ)) :
    Prg.size CRule.sem (.gates l) = l.length + 1 := rfl

/-- The wires of a relabelled gate are values of the relabelling. -/
lemma wires_map {ι : Type} (f : ι → ℕ) (g : Gate ι) : (g.map f).wires = g.wires.map f := by
  cases g <;> rfl

/-- **A gate block of relabelled gates has its wires below `B`** when the relabelling does. -/
lemma wireBound_gates_map {ι : Type} (f : ι → ℕ) {B : ℕ} (hf : ∀ v, f v < B)
    (l : List (Gate ι)) : Prg.WireBound B (.gates (l.map (Gate.map f))) := by
  intro g hg v hv
  obtain ⟨g₀, -, rfl⟩ := List.mem_map.1 hg
  rw [wires_map] at hv
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
  exact hf w

/-- **The elementary form of a gate acts on wires of the gate.** -/
lemma wires_legal {ι : Type} [DecidableEq ι] (x : Gate ι) :
    ∀ y ∈ x.legal, ∀ v ∈ y.wires, v ∈ x.wires := by
  intro y hy v hv
  cases x with
  | cz a b =>
    simp only [Gate.legal] at hy
    split_ifs at hy
    · simp only [List.mem_singleton] at hy
      subst hy
      simp_all [Gate.wires]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> simp_all [Gate.wires]
  | cnot c t =>
    simp only [Gate.legal] at hy
    split_ifs at hy
    · simp at hy
    · simp only [List.mem_singleton] at hy
      subst hy
      exact hv
  | toffoli c₁ c₂ t =>
    simp only [Gate.legal] at hy
    split_ifs at hy
    · simp at hy
    · simp only [List.mem_singleton] at hy
      subst hy
      simp_all [Gate.wires]
    · simp only [List.mem_singleton] at hy
      subst hy
      exact hv
  | _ =>
    simp only [Gate.legal, List.mem_singleton] at hy
    subst hy
    exact hv

/-- **A gate block of legalised relabelled gates has its wires below `B`** when the relabelling
does (legalisation acts on the wires of the gates). -/
lemma wireBound_gates_legal {ι : Type} (G : ι → ℕ) {B : ℕ} (hG : ∀ v, G v < B)
    (l : List (Gate ι)) :
    Prg.WireBound B (.gates ((l.map (Gate.map G)).flatMap Gate.legal)) := by
  intro g hg v hv
  obtain ⟨g', hg', hgl⟩ := List.mem_flatMap.1 hg
  exact wireBound_gates_map G hG l g' hg' v (wires_legal g' g hgl v hv)

@[simp] lemma repFree_seq' (a b : Prg CRule ℕ) :
    Prg.RepFree (.seq a b) ↔ Prg.RepFree a ∧ Prg.RepFree b := Iff.rfl

/-! ### Chains -/

/-- **The description of a chain**: the descriptions one after another, then the empty block. -/
def chainD : List (Prg CRule ℕ) → Prg CRule ℕ
  | [] => .gates []
  | a :: l => .seq a (chainD l)

/-- **A chain of descriptions expands to the chain of circuits** (`Colour.chainX`). -/
theorem circ_chainD {ι α : Type} [DecidableEq ι] (f : ι → ℕ) (c : α → Circ ι)
    (D : α → Prg CRule ℕ) :
    ∀ cs : List α, (∀ i ∈ cs, Prg.circ CRule.sem (D i) = (c i).map f) →
      Prg.circ CRule.sem (chainD (cs.map D)) = (Colour.chainX c cs).map f
  | [], _ => rfl
  | i :: cs, h => by
    rw [List.map_cons, chainD, circ_seq, Colour.chainX, Circ.map_seq,
      h i List.mem_cons_self, circ_chainD f c D cs fun j hj => h j (List.mem_cons_of_mem i hj)]

lemma feedOK_chainD : ∀ l : List (Prg CRule ℕ), (∀ a ∈ l, Prg.FeedOK a) → Prg.FeedOK (chainD l)
  | [], _ => trivial
  | a :: l, h =>
    ⟨h a List.mem_cons_self, feedOK_chainD l fun b hb => h b (List.mem_cons_of_mem a hb)⟩

lemma wireBound_chainD (B : ℕ) :
    ∀ l : List (Prg CRule ℕ), (∀ a ∈ l, Prg.WireBound B a) → Prg.WireBound B (chainD l)
  | [], _ => fun g hg => by simp at hg
  | a :: l, h =>
    ⟨h a List.mem_cons_self, wireBound_chainD B l fun b hb => h b (List.mem_cons_of_mem a hb)⟩

lemma size_chainD : ∀ l : List (Prg CRule ℕ),
    Prg.size CRule.sem (chainD l) = (l.map (Prg.size CRule.sem)).sum + l.length + 1
  | [] => rfl
  | a :: l => by
    rw [chainD, size_seq, size_chainD l, List.map_cons, List.sum_cons, List.length_cons]
    ring

/-- **The counted chain**: the counted descriptions of the ranks of `rs`, one after another. -/
def chainP (G : ℕ → Cnt (Prg CRule ℕ)) : List ℕ → Cnt (Prg CRule ℕ)
  | [] => do
    tick 1
    pure (.gates [])
  | r :: rs => do
    let a ← G r
    let b ← chainP G rs
    tick 1
    pure (.seq a b)

lemma chainP_val (G : ℕ → Cnt (Prg CRule ℕ)) :
    ∀ rs, (chainP G rs).val = chainD (rs.map fun r => (G r).val)
  | [] => rfl
  | r :: rs => by
    simp only [chainP, val_bind, val_pure, List.map_cons, chainD, chainP_val G rs]

lemma chainP_cost (G : ℕ → Cnt (Prg CRule ℕ)) :
    ∀ rs, (chainP G rs).cost = (rs.map fun r => (G r).cost).sum + rs.length + 1
  | [] => rfl
  | r :: rs => by
    simp only [chainP, cost_bind, cost_tick, cost_pure, chainP_cost G rs, List.map_cons,
      List.sum_cons, List.length_cons]
    ring

/-- The chain over the ranks `0, …, n − 1` is the chain over `Fin n`. -/
lemma chainD_range (n : ℕ) (G : ℕ → Cnt (Prg CRule ℕ)) :
    chainD ((List.range n).map fun r => (G r).val) =
      chainD ((List.finRange n).map fun i : Fin n => (G i).val) := by
  rw [← RkOrd.map_val_finRange, List.map_map]
  rfl

/-! ### Counted wire lists -/

/-- **A counted loop computes `List.ofFn`** of a family on `Fin n`. -/
lemma forC_ofFn {n : ℕ} (F : Fin n → ℕ) (xN : ℕ → Cnt ℕ)
    (hx : ∀ i : Fin n, (xN i).val = F i) : (forC n xN).val = List.ofFn F := by
  rw [forC_val, List.ofFn_eq_map]
  exact List.map_congr_left fun i _ => hx i

/-- **A counted loop over the ranks** lists a family in the order of the ranks. -/
lemma forC_rk {α : Type} [Rk α] (F : α → ℕ) (xN : ℕ → Cnt ℕ)
    (hx : ∀ a, (xN (Rk.rk a)).val = F a) :
    (forC (Rk.card α) xN).val = List.ofFn fun r : Fin (Rk.card α) => F (Rk.unrk r) := by
  refine forC_ofFn _ xN fun r => ?_
  have := hx (Rk.unrk r)
  rwa [Rk.rk_unrk] at this

lemma length_forC (m : ℕ) (g : ℕ → Cnt ℕ) : (forC m g).val.length = m := length_forC_val m g

/-! ### The correction rule of a consumption -/

section Rule

variable {Lr Lc Li m : ℕ}

/-- **The table of quadratic forms in the layout of `CRule.ofAbs`**: by the ranks of the row, the
column and the internal label, then the two bit indices. -/
noncomputable def qTab
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    List (List (List (List (List Bool)))) :=
  List.ofFn fun a : Fin (Rk.card (Bits (Fin Lr))) => List.ofFn fun l : Fin (Rk.card
    (Bits (Fin Lc))) => List.ofFn fun b : Fin (Rk.card (Bits (Fin Li))) =>
      List.ofFn fun i : Fin m =>
      List.ofFn fun j : Fin m => decide (Q (Rk.unrk a) (Rk.unrk l) (Rk.unrk b) i j = 1)

lemma ofAbs_Q {ι : Type} (f : ι → ℕ)
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
    (wd : Bits (Fin Lc) × Fin (m + 1) → ι) (aux : ι) (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι) :
    (CRule.ofAbs f Lr Lc Li m Q g C wd aux c c₀ o).Q = qTab Q := rfl

end Rule

/-- **The counted correction rule** of a consumption (`CRule.ofAbs`): the table `QtR`, the wires
of the combined indicators, of the column indicators and of the read words in the order of their
ranks, the auxiliary wire, the target word, the scalar wire and the data register. -/
def ruleR (Lr Lc Li m : ℕ) (QtR : Cnt (List (List (List (List (List Bool))))))
    (gN CN wdN : ℕ → Cnt ℕ) (auxN : Cnt ℕ) (tgN : ℕ → Cnt ℕ) (t0N : Cnt ℕ) (oN : ℕ → Cnt ℕ) :
    Cnt CRule := do
  let Q ← QtR
  let pLr ← pow2C Lr
  let pLc ← pow2C Lc
  let pLi ← pow2C Li
  let nG ← mulC pLr pLi
  let gl ← forC nG gN
  let Cl ← forC pLc CN
  let m₁ ← addN m 1
  let nW ← mulC pLc m₁
  let wdl ← forC nW wdN
  let a ← auxN
  let cl ← forC m tgN
  let c0 ← t0N
  let ol ← forC m oN
  pure ⟨Lr, Lc, Li, m, Q, gl, Cl, wdl, a, cl, c0, ol⟩

/-- **The counted correction rule is the rule of the correction**, with its wires numbered by
`f`. -/
theorem ruleR_val {ι : Type} (f : ι → ℕ) (Lr Lc Li m : ℕ)
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
    (wd : Bits (Fin Lc) × Fin (m + 1) → ι) (aux : ι) (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)
    (QtR : Cnt (List (List (List (List (List Bool)))))) (gN CN wdN : ℕ → Cnt ℕ) (auxN : Cnt ℕ)
    (tgN : ℕ → Cnt ℕ) (t0N : Cnt ℕ) (oN : ℕ → Cnt ℕ) (hQ : QtR.val = qTab Q)
    (hg : ∀ p, (gN (Rk.rk p)).val = f (g p)) (hC : ∀ l, (CN (Rk.rk l)).val = f (C l))
    (hwd : ∀ q, (wdN (Rk.rk q)).val = f (wd q)) (haux : auxN.val = f aux)
    (hc : ∀ i : Fin m, (tgN i).val = f (c i)) (hc₀ : t0N.val = f c₀)
    (ho : ∀ i : Fin m, (oN i).val = f (o i)) :
    (ruleR Lr Lc Li m QtR gN CN wdN auxN tgN t0N oN).val =
      CRule.ofAbs f Lr Lc Li m Q g C wd aux c c₀ o := by
  have e1 : (forC (2 ^ Lr * 2 ^ Li) gN).val =
      List.ofFn fun r : Fin (Rk.card (Bits (Fin Lr) × Bits (Fin Li))) => f (g (Rk.unrk r)) :=
    forC_rk (fun p => f (g p)) gN hg
  have e2 : (forC (2 ^ Lc) CN).val =
      List.ofFn fun r : Fin (Rk.card (Bits (Fin Lc))) => f (C (Rk.unrk r)) :=
    forC_rk (fun l => f (C l)) CN hC
  have e3 : (forC (2 ^ Lc * (m + 1)) wdN).val =
      List.ofFn fun r : Fin (Rk.card (Bits (Fin Lc) × Fin (m + 1))) => f (wd (Rk.unrk r)) :=
    forC_rk (fun q => f (wd q)) wdN hwd
  have e4 : (forC m tgN).val = List.ofFn fun i => f (c i) := forC_ofFn _ tgN hc
  have e5 : (forC m oN).val = List.ofFn fun i => f (o i) := forC_ofFn _ oN ho
  simp only [ruleR, val_bind, val_pure, pow2C_val, mulC_val, addN_val, hQ, haux, hc₀, e1, e2, e3,
    e4, e5]
  rfl

/-- **The counted consumption node**: the resource register `rN` and the data register `oN`
(wires `0, …, m − 1`), and the counted rule `xR`. -/
def feedR (m : ℕ) (rN oN : ℕ → Cnt ℕ) (xR : Cnt CRule) : Cnt (Prg CRule ℕ) := do
  let rl ← forC m rN
  let ol ← forC m oN
  let x ← xR
  pure (.feed rl ol x)

section Feed

variable {ι : Type} [DecidableEq ι] (f : ι → ℕ) {Lr Lc Li m : ℕ}
  (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
  (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
  (wd : Bits (Fin Lc) × Fin (m + 1) → ι) (aux : ι) (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)
  (r o' : Fin m → ι) (rN oN : ℕ → Cnt ℕ) (xR : Cnt CRule)

omit [DecidableEq ι] in
lemma feedR_val_eq (hr : ∀ i : Fin m, (rN i).val = f (r i))
    (ho' : ∀ i : Fin m, (oN i).val = f (o' i))
    (hx : xR.val = CRule.ofAbs f Lr Lc Li m Q g C wd aux c c₀ o) :
    (feedR m rN oN xR).val =
      .feed (List.ofFn (f ∘ r)) (List.ofFn (f ∘ o'))
        (CRule.ofAbs f Lr Lc Li m Q g C wd aux c c₀ o) := by
  simp only [feedR, val_bind, val_pure, forC_ofFn (f ∘ r) rN hr, forC_ofFn (f ∘ o') oN ho', hx]

/-- **The counted consumption node expands to the consumption relabelled**: the consumption of
the phase state on the register `r` for the data register `o'` with the word-register correction
of the loader of `Q` (Eq. (160) with the reads of Eq. (221)). -/
theorem feedR_val (hr : ∀ i : Fin m, (rN i).val = f (r i))
    (ho' : ∀ i : Fin m, (oN i).val = f (o' i))
    (hx : xR.val = CRule.ofAbs f Lr Lc Li m Q g C wd aux c c₀ o) :
    Prg.circ CRule.sem (feedR m rN oN xR).val =
      (Circ.feedWith r o' (Circ.wordCorr (Ext.corrLoad Q g C wd aux c c₀) c c₀ o)).map f := by
  rw [feedR_val_eq f Q g C wd aux c c₀ o r o' rN oN xR hr ho' hx]
  exact CRule.circ_feed_ofAbs f Lr Lc Li m Q g C wd aux c c₀ o r o'

omit [DecidableEq ι] in
/-- **A consumption node is legalisable** when the data register and the resource register are
disjoint wire by wire after the numbering. -/
theorem feedOK_feed (hne : ∀ i, f (o' i) ≠ f (r i)) :
    Prg.FeedOK (.feed (List.ofFn (f ∘ r)) (List.ofFn (f ∘ o'))
      (CRule.ofAbs f Lr Lc Li m Q g C wd aux c c₀ o)) := by
  refine ⟨by simp [CRule.ofAbs], by simp [CRule.ofAbs], fun i => ?_⟩
  by_cases hi : i < m
  · left
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    simpa using hne ⟨i, hi⟩
  · right
    show m ≤ i
    omega

omit [DecidableEq ι] in
/-- The registers of a consumption node are below `B` when the numbering is. -/
theorem wireBound_feed {B : ℕ} (hf : ∀ v, f v < B) :
    Prg.WireBound B (.feed (List.ofFn (f ∘ r)) (List.ofFn (f ∘ o'))
      (CRule.ofAbs f Lr Lc Li m Q g C wd aux c c₀ o)) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    exact hf _
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    exact hf _

omit [DecidableEq ι] in
/-- **The counted consumption node is legalisable** when the data register and the resource
register are disjoint wire by wire after the numbering. -/
theorem feedOK_feedR (hr : ∀ i : Fin m, (rN i).val = f (r i))
    (ho' : ∀ i : Fin m, (oN i).val = f (o' i))
    (hx : xR.val = CRule.ofAbs f Lr Lc Li m Q g C wd aux c c₀ o)
    (hne : ∀ i, f (o' i) ≠ f (r i)) : Prg.FeedOK (feedR m rN oN xR).val := by
  rw [feedR_val_eq f Q g C wd aux c c₀ o r o' rN oN xR hr ho' hx]
  exact feedOK_feed f Q g C wd aux c c₀ o r o' hne

omit [DecidableEq ι] in
/-- The registers of the consumption node are below `B` when the numbering is. -/
theorem wireBound_feedR {B : ℕ} (hf : ∀ v, f v < B) (hr : ∀ i : Fin m, (rN i).val = f (r i))
    (ho' : ∀ i : Fin m, (oN i).val = f (o' i))
    (hx : xR.val = CRule.ofAbs f Lr Lc Li m Q g C wd aux c c₀ o) :
    Prg.WireBound B (feedR m rN oN xR).val := by
  rw [feedR_val_eq f Q g C wd aux c c₀ o r o' rN oN xR hr ho' hx]
  exact wireBound_feed f Q g C wd aux c c₀ o r o' hf

omit [DecidableEq ι] in
/-- The size of the consumption node: the two registers, the rule and one. -/
theorem size_feedR (hr : ∀ i : Fin m, (rN i).val = f (r i))
    (ho' : ∀ i : Fin m, (oN i).val = f (o' i))
    (hx : xR.val = CRule.ofAbs f Lr Lc Li m Q g C wd aux c c₀ o) :
    Prg.size CRule.sem (feedR m rN oN xR).val =
      m + m + CRule.size (CRule.ofAbs f Lr Lc Li m Q g C wd aux c c₀ o) + 1 := by
  rw [feedR_val_eq f Q g C wd aux c c₀ o r o' rN oN xR hr ho' hx]
  simp [Prg.size, CRule.sem]

end Feed

end InvG

end Gen

end Graded
