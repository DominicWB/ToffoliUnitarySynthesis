import GradedSynthesis.Gen.LeafMicro
import GradedSynthesis.Micro.LeafCirc

/-!
# Counted generation of the leaf circuit (Section 5.4 leaves)

The leaf circuit `Micro.leafCirc P` (`Micro/LeafCirc.lean`) is the gate list `Micro.leafG P`
(the enables, the controlled middle `Micro.midE P`, the enables again) rewritten in the
elementary gate set and placed on the persistent wires and `tL` numbered temporaries by
`Micro.outX`. It has no measurement: it is `Circ.ofList` of a gate list (`leafCirc_eq_ofList`).

The wires are ranked (`Rk`): the interpreter wires `Micro.IWm bexp m K` (program, address,
flag, data, decoder ancillas, decoder outputs, flag-test ancillas, in this order), the enables
`Micro.IWE`, the circuit wires `Micro.XW`, and `PL ⊕ Fin tL`. The placement `Micro.outX` keeps
the ranks (`rk_outX`, the temporaries being numbered by their ranks, `Micro.eT`), so a counted
numbering `pR` of the wires of the leaf circuit on their ranks numbers every wire of the
construction. This file gives (Theorem 2.2):

* the counted ranks of the wire maps of `Micro/Interp.lean`: `progWR`, `qWR`, `addrWR`,
  `flagWR`, `dataWR`, `dAncWR`, `dOutWR`, `fAncWR`, `kWR`, `iWR`, `partWR`, `osWR` (and the
  decoder outputs `fdOR`, `obOR`, `osOR`), `flagInWR`, the placements of the two programs `φDR`,
  `φFR`, the sizes `nDR`, `nFR`, and the offsets of the blocks of `Micro.IWm` (`iwOffR`);
* the generators of the pieces relabelled by any numbering: `hAR` (`Micro.hA`), `restOpR`,
  `fwdFR`, `copyFR` (`Micro.restOp`, `Micro.fwdF`, `Micro.copyF`), `decCPR`
  (`Micro.decCP (Micro.decPB B bexp m K)`), the assemblies `cFwdR`, `cAdjR`, `midER`,
  `enGR`, `leafGR`;
* the controlled, adjoint and elementary rewritings of gate lists on wire numbers
  (`Leaf.ctrlListR`, `Leaf.adjLR`, `Leaf.legalR`);
* **`leafCircR`**: the gate list of `Micro.leafCirc (Micro.decPB B bexp m K)` relabelled by an
  injective numbering (`leafCircR_val`); for `B = 7` this is `Micro.leafCircB`.
-/

open Graded.Micro.SLP

namespace Graded

namespace Gen

open Exec

/-! ### Controlled, adjoint and elementary gate lists on wire numbers -/

namespace Leaf

variable {ι : Type*}

/-- The controlled version of a gate (`Gate.ctrl`) on wire numbers: a match on the gate. -/
def ctrlR (c q : ℕ) (g : Gate ℕ) : Cnt (List (Gate ℕ)) := pure (g.ctrl c q)

/-- **Controlled gate lists** (`ctrlList`): one piece per gate, every cell charged. -/
def ctrlListR (c q : ℕ) (gs : List (Gate ℕ)) : Cnt (List (Gate ℕ)) := flatMapC (ctrlR c q) gs

lemma map_ctrl' {κ : Type*} (f : ι → κ) (c q : ι) (g : Gate ι) :
    (g.ctrl c q).map (Gate.map f) = (g.map f).ctrl (f c) (f q) := by
  cases g <;> rfl

theorem ctrlListR_val (f : ι → ℕ) (c q : ι) (gs : List (Gate ι)) :
    (ctrlListR (f c) (f q) (gs.map (Gate.map f))).val = (ctrlList c q gs).map (Gate.map f) := by
  simp only [ctrlListR, flatMapC_val, ctrlR, val_pure, ctrlList, List.map_flatMap,
    List.flatMap_map]
  exact List.flatMap_congr fun g _ => (map_ctrl' f c q g).symm

lemma length_ctrl_le' (c q : ℕ) (g : Gate ℕ) : (g.ctrl c q).length ≤ 11 := by
  cases g <;> simp [Gate.ctrl]

lemma length_ctrlListR_le (c q : ℕ) (gs : List (Gate ℕ)) :
    (ctrlListR c q gs).val.length ≤ 11 * gs.length := by
  simp only [ctrlListR, flatMapC_val, ctrlR, val_pure, List.length_flatMap]
  calc (gs.map fun g => (g.ctrl c q).length).sum ≤ (gs.map fun _ => 11).sum :=
        List.sum_le_sum fun g _ => length_ctrl_le' c q g
    _ = 11 * gs.length := by simp [Nat.mul_comm]

lemma ctrlListR_cost_le (c q : ℕ) (gs : List (Gate ℕ)) :
    (ctrlListR c q gs).cost ≤ 12 * gs.length := by
  have := flatMapC_cost_le (ctrlR c q) gs (B := 12) (fun g _ => by
    simp only [ctrlR, cost_pure, val_pure]
    have := length_ctrl_le' c q g
    omega)
  rw [ctrlListR]
  omega

/-- **The adjoint gate list** (`S1.adjL`): the inverse gates, reversed. -/
def adjLR (gs : List (Gate ℕ)) : Cnt (List (Gate ℕ)) := do
  let l ← mapC (fun g => pure (S1.adjG g)) gs
  reverseC l

theorem adjLR_val (f : ι → ℕ) (gs : List (Gate ι)) :
    (adjLR (gs.map (Gate.map f))).val = (S1.adjL gs).map (Gate.map f) := by
  simp only [adjLR, val_bind, mapC_val, val_pure, reverseC_val, S1.adjL, List.map_reverse,
    List.map_map]
  congr 1
  exact List.map_congr_left fun g _ => (S1.map_adjG f g).symm

lemma length_adjLR (gs : List (Gate ℕ)) : (adjLR gs).val.length = gs.length := by
  simp [adjLR]

lemma adjLR_cost (gs : List (Gate ℕ)) : (adjLR gs).cost = 2 * gs.length + 1 := by
  simp [adjLR, mapC_cost]; ring

/-- **The elementary rewriting of a gate** (`Gate.legal`) on wire numbers: it compares wires, so
the generator compares wire numbers. -/
def legalR : Gate ℕ → Cnt (List (Gate ℕ))
  | Gate.cz a b => do
    let e ← eqN a b
    pure (if e then [Gate.z a] else [Gate.h b, Gate.cnot a b, Gate.h b])
  | Gate.cnot c t => do
    let e ← eqN c t
    pure (if e then [] else [Gate.cnot c t])
  | Gate.toffoli c₁ c₂ t => do
    let e₁ ← eqN c₁ t
    let e₂ ← eqN c₂ t
    let e₃ ← eqN c₁ c₂
    pure (if e₁ || e₂ then [] else if e₃ then [Gate.cnot c₁ t] else [Gate.toffoli c₁ c₂ t])
  | g => pure [g]

/-- Legalising commutes with an injective relabelling. -/
lemma legal_map' [DecidableEq ι] {κ : Type*} [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (g : Gate ι) : (g.map f).legal = g.legal.map (Gate.map f) := by
  cases g with
  | cz a b =>
    simp only [Gate.map, Gate.legal]
    by_cases h : a = b
    · subst h; simp only []; rfl
    · rw [if_neg (fun e => h (hf e)), if_neg h]; rfl
  | cnot c t =>
    simp only [Gate.map, Gate.legal]
    by_cases h : c = t
    · subst h; simp
    · rw [if_neg (fun e => h (hf e)), if_neg h]; rfl
  | toffoli c₁ c₂ t =>
    simp only [Gate.map, Gate.legal]
    by_cases h1 : c₁ = t ∨ c₂ = t
    · rw [if_pos (h1.imp (congrArg f) (congrArg f)), if_pos h1]; rfl
    · have h1' : ¬ (f c₁ = f t ∨ f c₂ = f t) := fun e => h1 (e.imp (fun x => hf x) (fun x => hf x))
      rw [if_neg h1', if_neg h1]
      by_cases h2 : c₁ = c₂
      · subst h2; simp only []; rfl
      · rw [if_neg (fun e => h2 (hf e)), if_neg h2]; rfl
  | h i => rfl
  | x i => rfl
  | z i => rfl
  | s i => rfl
  | sdg i => rfl
  | t i => rfl
  | tdg i => rfl

/-- **The elementary rewriting relabelled** by an injective numbering. -/
theorem legalR_val [DecidableEq ι] (f : ι → ℕ) (hf : Function.Injective f) (g : Gate ι) :
    (legalR (g.map f)).val = g.legal.map (Gate.map f) := by
  rw [← legal_map' hf]
  cases g with
  | cz a b => by_cases h : f a = f b <;> simp [legalR, Gate.map, Gate.legal, h]
  | cnot c t => by_cases h : f c = f t <;> simp [legalR, Gate.map, Gate.legal, h]
  | toffoli c₁ c₂ t =>
    by_cases h1 : f c₁ = f t
    · simp [legalR, Gate.map, Gate.legal, h1]
    · by_cases h2 : f c₂ = f t
      · simp [legalR, Gate.map, Gate.legal, h2]
      · by_cases h3 : f c₁ = f c₂ <;> simp [legalR, Gate.map, Gate.legal, h1, h2, h3]
  | h i => rfl
  | x i => rfl
  | z i => rfl
  | s i => rfl
  | sdg i => rfl
  | t i => rfl
  | tdg i => rfl

lemma length_legalR_le (g : Gate ℕ) : (legalR g).val.length ≤ 3 := by
  cases g <;> simp only [legalR, val_bind, val_pure, eqN_val] <;> (try split_ifs) <;> simp

/-- The cost of the rewriting of a gate whose wires lie below `2^Z`. -/
lemma legalR_cost_le {Z : ℕ} (g : Gate ℕ) (hg : ∀ v ∈ g.wires, v < 2 ^ Z) :
    (legalR g).cost ≤ 3 * cB Z := by
  cases g with
  | cz a b =>
    have := cN_le_cB (hg a (by simp [Gate.wires])) (hg b (by simp [Gate.wires]))
    simp only [legalR, cost_bind, eqN_cost, cost_pure]; omega
  | cnot c t =>
    have := cN_le_cB (hg c (by simp [Gate.wires])) (hg t (by simp [Gate.wires]))
    simp only [legalR, cost_bind, eqN_cost, cost_pure]; omega
  | toffoli c₁ c₂ t =>
    have h1 := cN_le_cB (hg c₁ (by simp [Gate.wires])) (hg t (by simp [Gate.wires]))
    have h2 := cN_le_cB (hg c₂ (by simp [Gate.wires])) (hg t (by simp [Gate.wires]))
    have h3 := cN_le_cB (hg c₁ (by simp [Gate.wires])) (hg c₂ (by simp [Gate.wires]))
    simp only [legalR, cost_bind, eqN_cost, eqN_val, cost_pure]; omega
  | h i => simp [legalR]
  | x i => simp [legalR]
  | z i => simp [legalR]
  | s i => simp [legalR]
  | sdg i => simp [legalR]
  | t i => simp [legalR]
  | tdg i => simp [legalR]

/-- **The elementary rewriting of a gate list**, relabelled by an injective numbering. -/
def legalListR (gs : List (Gate ℕ)) : Cnt (List (Gate ℕ)) := flatMapC legalR gs

theorem legalListR_val [DecidableEq ι] (f : ι → ℕ) (hf : Function.Injective f)
    (gs : List (Gate ι)) :
    (legalListR (gs.map (Gate.map f))).val = (gs.flatMap Gate.legal).map (Gate.map f) := by
  simp only [legalListR, flatMapC_val, List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun g _ => legalR_val f hf g

/-- The cost of the rewriting of a gate list whose wires lie below `2^Z`. -/
lemma legalListR_cost_le {Z : ℕ} (gs : List (Gate ℕ)) (hg : ∀ g ∈ gs, ∀ v ∈ g.wires, v < 2 ^ Z) :
    (legalListR gs).cost ≤ gs.length * (3 * cB Z + 4) := by
  refine flatMapC_cost_le legalR gs fun g hgs => ?_
  have := legalR_cost_le g (hg g hgs)
  have := length_legalR_le g
  omega

/-- A circuit of gates rewritten in the elementary gate set is the list of the rewritten gates. -/
lemma legal_ofList [DecidableEq ι] (gs : List (Gate ι)) :
    Circ.legal (Circ.ofList gs) = Circ.ofList (gs.flatMap Gate.legal) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, Circ.ofList_append, ← ih]
    rfl

/-- A relabelled list of relabelled gates. -/
lemma map_map_gates {κ μ : Type*} (f : ι → κ) (g : κ → μ) (gs : List (Gate ι)) :
    (gs.map (Gate.map f)).map (Gate.map g) = gs.map (Gate.map (g ∘ f)) := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ => by cases x <;> rfl

end Leaf


/-! ### The ranks of the interpreter wires -/

namespace Micro

open SLP

/-- **The rank offsets of the interpreter wires** `Micro.IWm bexp m K`: program `0, …, K − 1`,
address `K, …`, flag `K + m`, data from `K + m + 1`, decoder ancillas from `K + m + 1 + bexp`,
decoder outputs from `dO = K + m + 1 + bexp + nD`, flag-test ancillas from `dO + 2 bexp + 3`,
`|IWm|` in all; and the constants of the two placements. -/
structure IWOff where
  /-- `bexp`. -/
  bx : ℕ
  /-- `K`: the first leaf wire (address `0`). -/
  q0 : ℕ
  /-- `K + m`: the flag. -/
  fl : ℕ
  /-- `K + m + 1`: the first data wire. -/
  dt : ℕ
  /-- `K + m + 1 + bexp`: the first decoder ancilla. -/
  da : ℕ
  /-- `bexp + 1`: the shift of the decoder's ancillas and outputs. -/
  sh : ℕ
  /-- `da + nD`: the first decoder output. -/
  dO : ℕ
  /-- `dO + 2 bexp + 3`: the first flag-test ancilla. -/
  fa : ℕ
  /-- `fa + 2 bexp = |IWm|`. -/
  card : ℕ
  /-- `1 + 2 bexp`: the inputs of the flag test. -/
  nIF : ℕ
  /-- `1 + 4 bexp`: the inputs and ancillas of the flag test. -/
  eF : ℕ

/-- The offsets, counted (`nD` the number of decoder ancillas). -/
def iwOffR (bexp m K nD : ℕ) : Cnt IWOff := do
  let fl ← addN K m
  let dt ← addN fl 1
  let da ← addN dt bexp
  let sh ← addN bexp 1
  let dO ← addN da nD
  let b2 ← mulC 2 bexp
  let b3 ← addN b2 3
  let fa ← addN dO b3
  let card ← addN fa b2
  let nIF ← addN b2 1
  let eF ← addN nIF b2
  pure ⟨bexp, K, fl, dt, da, sh, dO, fa, card, nIF, eF⟩

/-- The offsets of `Micro.IWm bexp m K`. -/
def iwOff (bexp m K : ℕ) : IWOff :=
  ⟨bexp, K, K + m, K + m + 1, K + m + 1 + bexp, bexp + 1,
    K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K,
    K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K + (2 * bexp + 3),
    K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K + (2 * bexp + 3) + 2 * bexp,
    2 * bexp + 1, 2 * bexp + 1 + 2 * bexp⟩

lemma iwOffR_val (bexp m K : ℕ) :
    (iwOffR bexp m K (_root_.Graded.Micro.nD bexp m K)).val = iwOff bexp m K := by
  simp [iwOffR, iwOff]

lemma iwOffR_cost_le {Z : ℕ} (bexp m K nD : ℕ) (hZ : K + m + nD + 5 * bexp + 4 < 2 ^ Z) :
    (iwOffR bexp m K nD).cost ≤ 11 * cB Z := by
  have e1 : cN K m ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN (K + m) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN (K + m + 1) bexp ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e4 : cN bexp 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e5 : cN (K + m + 1 + bexp) nD ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e6 : cN 2 bexp ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e7 : cN (2 * bexp) 3 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e8 : cN (K + m + 1 + bexp + nD) (2 * bexp + 3) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e9 : cN (K + m + 1 + bexp + nD + (2 * bexp + 3)) (2 * bexp) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have e10 : cN (2 * bexp) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e11 : cN (2 * bexp + 1) (2 * bexp) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [iwOffR, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val, cost_pure]
  omega

/-- The number of decoder ancillas `Micro.nD bexp m K = 2 + stepLen (2 bexp + 1) m · K`. -/
def nDR (bexp m K : ℕ) : Cnt ℕ := do
  let k2 ← k2R bexp
  let m7 ← mulC 7 m
  let k4 ← mulC 4 k2
  let a ← addN 13 m7
  let sl ← addN a k4
  let t ← mulC sl K
  addN 2 t

@[simp] lemma nDR_val (bexp m K : ℕ) : (nDR bexp m K).val = _root_.Graded.Micro.nD bexp m K := by
  rw [nD_eq_stepLen]
  simp [nDR, stepLen]

/-- The number of flag-test ancillas `Micro.nF bexp = 2 bexp`. -/
def nFR (bexp : ℕ) : Cnt ℕ := mulC 2 bexp

@[simp] lemma nFR_val (bexp : ℕ) : (nFR bexp).val = _root_.Graded.Micro.nF bexp := by
  simp [nFR, _root_.Graded.Micro.nF, _root_.Graded.Micro.length_flagGates]

section Ranks

variable {bexp m K : ℕ}

/-- The interpreter wires and their ranks. -/
local notation "rkI" v => ((Rk.rk v : Fin (Rk.card (_root_.Graded.Micro.IWm bexp m K))) : ℕ)

lemma card_IWm : Rk.card (_root_.Graded.Micro.IWm bexp m K) = (iwOff bexp m K).card := by
  show K + (m + 1 + bexp + (_root_.Graded.Micro.nD bexp m K + (1 + (Prog.k2 bexp + 1) +
    _root_.Graded.Micro.nF bexp))) = _
  simp only [iwOff, _root_.Graded.Micro.nF, _root_.Graded.Micro.length_flagGates, Prog.k2]
  ring

/-- `Micro.progW j` has rank `j`. -/
def progWR (j : ℕ) : Cnt ℕ := pure j
/-- `Micro.qW q` has rank `K + rk q`. -/
def qWR (o : IWOff) (r : ℕ) : Cnt ℕ := addN o.q0 r
/-- `Micro.addrW i` has rank `K + i`. -/
def addrWR (o : IWOff) (i : ℕ) : Cnt ℕ := addN o.q0 i
/-- `Micro.flagW` has rank `K + m`. -/
def flagWR (o : IWOff) : Cnt ℕ := pure o.fl
/-- `Micro.dataW b` has rank `K + m + 1 + b`. -/
def dataWR (o : IWOff) (b : ℕ) : Cnt ℕ := addN o.dt b
/-- `Micro.dAncW j` has rank `K + m + 1 + bexp + j`. -/
def dAncWR (o : IWOff) (j : ℕ) : Cnt ℕ := addN o.da j
/-- `Micro.dOutW o'` has rank `dO + rk o'`. -/
def dOutWR (o : IWOff) (r : ℕ) : Cnt ℕ := addN o.dO r
/-- `Micro.fAncW j` has rank `fa + j`. -/
def fAncWR (o : IWOff) (j : ℕ) : Cnt ℕ := addN o.fa j
/-- The found flag `Micro.fdO` has rank `0` among the decoder outputs. -/
def fdOR : Cnt ℕ := pure 0
/-- The index bit `Micro.obO i` has rank `1 + i` among the decoder outputs. -/
def obOR (i : ℕ) : Cnt ℕ := addN 1 i
/-- The sign `Micro.osO` has rank `2 bexp + 2` among the decoder outputs. -/
def osOR (o : IWOff) : Cnt ℕ := do
  let t ← mulC 2 o.bx
  addN t 2
/-- `Micro.kW b = dOutW (obO (bexp + b))`. -/
def kWR (o : IWOff) (b : ℕ) : Cnt ℕ := do
  let i ← addN o.bx b
  let r ← obOR i
  dOutWR o r
/-- `Micro.iW b = dOutW (obO b)`. -/
def iWR (o : IWOff) (b : ℕ) : Cnt ℕ := do
  let r ← obOR b
  dOutWR o r
/-- `Micro.partW = dOutW (obO (2 bexp))`. -/
def partWR (o : IWOff) : Cnt ℕ := do
  let i ← mulC 2 o.bx
  let r ← obOR i
  dOutWR o r
/-- `Micro.osW = dOutW osO`. -/
def osWR (o : IWOff) : Cnt ℕ := do
  let r ← osOR o
  dOutWR o r

lemma progWR_val (j : Fin K) : (progWR j).val = rkI (_root_.Graded.Micro.progW j) := rfl
lemma qWR_val (q : _root_.Graded.Micro.QL bexp m) :
    (qWR (iwOff bexp m K) (Rk.rk q : Fin (Rk.card (_root_.Graded.Micro.QL bexp m)))).val =
      rkI (_root_.Graded.Micro.qW q) := rfl
lemma addrWR_val (i : Fin m) :
    (addrWR (iwOff bexp m K) i).val = rkI (_root_.Graded.Micro.addrW i) := rfl
lemma flagWR_val : (flagWR (iwOff bexp m K)).val = rkI (_root_.Graded.Micro.flagW) := rfl
lemma dataWR_val (b : Fin bexp) :
    (dataWR (iwOff bexp m K) b).val = rkI (_root_.Graded.Micro.dataW b) := by
  show K + m + 1 + b = K + (m + 1 + b); omega
lemma dAncWR_val (j : Fin (_root_.Graded.Micro.nD bexp m K)) :
    (dAncWR (iwOff bexp m K) j).val = rkI (_root_.Graded.Micro.dAncW j) := by
  show K + m + 1 + bexp + j = K + (m + 1 + bexp + j); omega
lemma dOutWR_val (o' : _root_.Graded.Micro.DecO bexp) :
    (dOutWR (iwOff bexp m K)
      (Rk.rk o' : Fin (Rk.card (_root_.Graded.Micro.DecO bexp)))).val =
      rkI (_root_.Graded.Micro.dOutW o') := by
  show K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K +
      ((Rk.rk o' : Fin (Rk.card (_root_.Graded.Micro.DecO bexp))) : ℕ) =
    K + (m + 1 + bexp + (_root_.Graded.Micro.nD bexp m K +
      ((Rk.rk o' : Fin (Rk.card (_root_.Graded.Micro.DecO bexp))) : ℕ))); omega
lemma fAncWR_val (j : Fin (_root_.Graded.Micro.nF bexp)) :
    (fAncWR (iwOff bexp m K) j).val = rkI (_root_.Graded.Micro.fAncW j) := by
  show K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K + (2 * bexp + 3) + j =
    K + (m + 1 + bexp + (_root_.Graded.Micro.nD bexp m K + (1 + (2 * bexp + 1 + 1) + j)))
  omega
lemma fdOR_val : (fdOR).val = ((Rk.rk (_root_.Graded.Micro.fdO : _root_.Graded.Micro.DecO bexp) :
    Fin (Rk.card (_root_.Graded.Micro.DecO bexp))) : ℕ) := rfl
lemma obOR_val (i : ℕ) (h : i < Prog.k2 bexp) : (obOR i).val =
    ((Rk.rk (_root_.Graded.Micro.obO i h : _root_.Graded.Micro.DecO bexp) :
      Fin (Rk.card (_root_.Graded.Micro.DecO bexp))) : ℕ) := rfl
lemma osOR_val : (osOR (iwOff bexp m K)).val =
    ((Rk.rk (_root_.Graded.Micro.osO : _root_.Graded.Micro.DecO bexp) :
      Fin (Rk.card (_root_.Graded.Micro.DecO bexp))) : ℕ) := by
  show 2 * bexp + 2 = 1 + (2 * bexp + 1 + 0); omega
lemma kWR_val (b : Fin bexp) :
    (kWR (iwOff bexp m K) b).val = rkI (_root_.Graded.Micro.kW b) := by
  show K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K + (1 + (bexp + b)) =
    K + (m + 1 + bexp + (_root_.Graded.Micro.nD bexp m K + (1 + (bexp + b)))); omega
lemma iWR_val (b : Fin bexp) :
    (iWR (iwOff bexp m K) b).val = rkI (_root_.Graded.Micro.iW b) := by
  show K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K + (1 + b) =
    K + (m + 1 + bexp + (_root_.Graded.Micro.nD bexp m K + (1 + b))); omega
lemma partWR_val : (partWR (iwOff bexp m K)).val = rkI (_root_.Graded.Micro.partW) := by
  show K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K + (1 + 2 * bexp) =
    K + (m + 1 + bexp + (_root_.Graded.Micro.nD bexp m K + (1 + 2 * bexp))); omega
lemma osWR_val : (osWR (iwOff bexp m K)).val = rkI (_root_.Graded.Micro.osW) := by
  show K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K + (2 * bexp + 2) =
    K + (m + 1 + bexp + (_root_.Graded.Micro.nD bexp m K + (1 + (2 * bexp + 1 + 0)))); omega

/-- **The flag-test inputs** (`Micro.flagInW`): input `0` is the found flag, inputs
`1, …, bexp` the data bits, inputs `bexp + 1, …, 2 bexp` the column bits. -/
def flagInWR (o : IWOff) (i : ℕ) : Cnt ℕ := do
  let z ← eqN i 0
  if z then pure o.dO else do
    let c ← ltC o.bx i
    if c then addN o.dO i else addN o.fl i

lemma flagInWR_val (i : Fin (1 + 2 * bexp)) :
    (flagInWR (iwOff bexp m K) i).val = rkI (_root_.Graded.Micro.flagInW i) := by
  unfold _root_.Graded.Micro.flagInW
  by_cases h0 : (i : ℕ) = 0
  · rw [dif_pos h0]
    simp only [flagInWR, val_bind, eqN_val, h0, decide_true, ↓reduceIte, val_pure]
    show K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K =
      K + (m + 1 + bexp + (_root_.Graded.Micro.nD bexp m K + 0)); omega
  · rw [dif_neg h0]
    by_cases h1 : (i : ℕ) - 1 < bexp
    · rw [dif_pos h1]
      have h0' : decide ((i : ℕ) = 0) = false := decide_eq_false h0
      have h1' : decide (bexp < (i : ℕ)) = false := decide_eq_false (by omega)
      simp only [flagInWR, iwOff, val_bind, eqN_val, h0', Bool.false_eq_true, ↓reduceIte,
        ltC_val, h1', addN_val]
      show K + m + i = K + (m + 1 + (i - 1)); omega
    · rw [dif_neg h1]
      have h0' : decide ((i : ℕ) = 0) = false := decide_eq_false h0
      have h1' : decide (bexp < (i : ℕ)) = true := decide_eq_true (by omega)
      simp only [flagInWR, iwOff, val_bind, eqN_val, h0', Bool.false_eq_true, ↓reduceIte,
        ltC_val, h1', addN_val]
      show K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K + i =
        K + (m + 1 + bexp + (_root_.Graded.Micro.nD bexp m K + (1 + (i - 1)))); omega

/-- **The placement of the decoder** (`Micro.φD`) on ranks: inputs (program, address) keep
their rank, ancillas and outputs are shifted by `bexp + 1`. -/
def φDR (o : IWOff) (r : ℕ) : Cnt ℕ := do
  let c ← ltC r o.fl
  if c then pure r else addN r o.sh

theorem φDR_val (u : BW (Fin (K + m)) (_root_.Graded.Micro.nD bexp m K)
    (_root_.Graded.Micro.DecO bexp)) :
    (φDR (iwOff bexp m K) (Rk.rk u : Fin (Rk.card (BW (Fin (K + m))
      (_root_.Graded.Micro.nD bexp m K) (_root_.Graded.Micro.DecO bexp))))).val =
      rkI (_root_.Graded.Micro.φD u) := by
  rcases u with i | j | o'
  · have hi : ((Rk.rk (Sum.inl i : BW (Fin (K + m)) (_root_.Graded.Micro.nD bexp m K)
        (_root_.Graded.Micro.DecO bexp)) : Fin _) : ℕ) = i := rfl
    rw [hi]
    have hlt : decide ((i : ℕ) < K + m) = true := decide_eq_true i.isLt
    simp only [φDR, val_bind, ltC_val, iwOff, hlt, ↓reduceIte, val_pure]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [_root_.Graded.Micro.φD]; rfl
    · simp [_root_.Graded.Micro.φD]; rfl
  · have hj : ((Rk.rk (Sum.inr (Sum.inl j) : BW (Fin (K + m)) (_root_.Graded.Micro.nD bexp m K)
        (_root_.Graded.Micro.DecO bexp)) : Fin _) : ℕ) = K + m + j := rfl
    rw [hj]
    have hlt : decide (K + m + (j : ℕ) < K + m) = false := decide_eq_false (by omega)
    simp only [φDR, val_bind, ltC_val, iwOff, hlt, Bool.false_eq_true, ↓reduceIte, addN_val]
    show _ = K + (m + 1 + bexp + j); omega
  · have ho : ((Rk.rk (Sum.inr (Sum.inr o') : BW (Fin (K + m)) (_root_.Graded.Micro.nD bexp m K)
        (_root_.Graded.Micro.DecO bexp)) : Fin _) : ℕ) =
        K + m + (_root_.Graded.Micro.nD bexp m K +
          (Rk.rk o' : Fin (Rk.card (_root_.Graded.Micro.DecO bexp)))) := rfl
    rw [ho]
    have hlt : decide (K + m + (_root_.Graded.Micro.nD bexp m K +
        ((Rk.rk o' : Fin (Rk.card (_root_.Graded.Micro.DecO bexp))) : ℕ)) < K + m) = false :=
      decide_eq_false (by omega)
    simp only [φDR, val_bind, ltC_val, iwOff, hlt, Bool.false_eq_true, ↓reduceIte, addN_val]
    show _ = K + (m + 1 + bexp + (_root_.Graded.Micro.nD bexp m K +
      ((Rk.rk o' : Fin (Rk.card (_root_.Graded.Micro.DecO bexp))) : ℕ))); omega

/-- **The placement of the flag test** (`Micro.φF`) on ranks: inputs by `Micro.flagInW`,
ancillas from `fa`, the output on the flag. -/
def φFR (o : IWOff) (r : ℕ) : Cnt ℕ := do
  let c ← ltC r o.nIF
  if c then flagInWR o r else do
    let c' ← ltC r o.eF
    if c' then do
      let j ← subC r o.nIF
      addN o.fa j
    else pure o.fl

theorem φFR_val (u : BW (Fin (1 + 2 * bexp)) (_root_.Graded.Micro.nF bexp) Unit) :
    (φFR (iwOff bexp m K) (Rk.rk u : Fin (Rk.card (BW (Fin (1 + 2 * bexp))
      (_root_.Graded.Micro.nF bexp) Unit)))).val = rkI (_root_.Graded.Micro.φF u) := by
  have hnF : _root_.Graded.Micro.nF bexp = 2 * bexp := _root_.Graded.Micro.length_flagGates bexp
  rcases u with i | j | u
  · have hi : ((Rk.rk (Sum.inl i : BW (Fin (1 + 2 * bexp)) (_root_.Graded.Micro.nF bexp) Unit) :
        Fin _) : ℕ) = i := rfl
    rw [hi]
    have hlt : decide ((i : ℕ) < 2 * bexp + 1) = true := decide_eq_true (by have := i.isLt; omega)
    simp only [φFR, val_bind, ltC_val, iwOff, hlt, ↓reduceIte]
    exact flagInWR_val i
  · have hj : ((Rk.rk (Sum.inr (Sum.inl j) : BW (Fin (1 + 2 * bexp)) (_root_.Graded.Micro.nF bexp)
        Unit) : Fin _) : ℕ) = 1 + 2 * bexp + j := rfl
    rw [hj]
    have hj' : (j : ℕ) < 2 * bexp := by have := j.isLt; omega
    have h1 : decide (1 + 2 * bexp + (j : ℕ) < 2 * bexp + 1) = false := decide_eq_false (by omega)
    have h2 : decide (1 + 2 * bexp + (j : ℕ) < 2 * bexp + 1 + 2 * bexp) = true :=
      decide_eq_true (by omega)
    simp only [φFR, val_bind, ltC_val, iwOff, h1, h2, Bool.false_eq_true, ↓reduceIte, subC_val,
      addN_val]
    show _ = K + (m + 1 + bexp + (_root_.Graded.Micro.nD bexp m K + (1 + (2 * bexp + 1 + 1) + j)))
    omega
  · have hu : ((Rk.rk (Sum.inr (Sum.inr u) : BW (Fin (1 + 2 * bexp)) (_root_.Graded.Micro.nF bexp)
        Unit) : Fin _) : ℕ) = 1 + 2 * bexp + (_root_.Graded.Micro.nF bexp + 0) := rfl
    rw [hu]
    have h1 : decide (1 + 2 * bexp + (_root_.Graded.Micro.nF bexp + 0) < 2 * bexp + 1) = false :=
      decide_eq_false (by omega)
    have h2 : decide (1 + 2 * bexp + (_root_.Graded.Micro.nF bexp + 0) <
        2 * bexp + 1 + 2 * bexp) = false := decide_eq_false (by omega)
    simp only [φFR, val_bind, ltC_val, iwOff, h1, h2, Bool.false_eq_true, ↓reduceIte, val_pure]
    rfl

end Ranks

end Micro


namespace Leaf

variable {ι : Type*}

/-- **CNOTs from register `c` into register `t`** (`Circ.cxReg`) on wire numbers. -/
def cxRegLR (n : ℕ) (cR tR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let is ← rangeC n
  mapC (fun i => do
    let c ← cR i
    let t ← tR i
    pure (Gate.cnot c t)) is

theorem cxRegLR_val (f : ι → ℕ) {n : ℕ} (c t : Fin n → ι) (cR tR : ℕ → Cnt ℕ)
    (hc : ∀ i : Fin n, (cR i).val = f (c i)) (ht : ∀ i : Fin n, (tR i).val = f (t i)) :
    (cxRegLR n cR tR).val = (Circ.cxReg c t).map (Gate.map f) := by
  simp only [cxRegLR, val_bind, rangeC_val', mapC_val, val_pure, Circ.cxReg, List.map_map]
  rw [← RkOrd.map_val_finRange n, List.map_map]
  exact List.map_congr_left fun i _ => by
    simp only [Function.comp_apply, Circ.cnotOf, Gate.map, hc, ht]

lemma length_cxRegLR (n : ℕ) (cR tR : ℕ → Cnt ℕ) : (cxRegLR n cR tR).val.length = n := by
  simp [cxRegLR, rangeC_val']

lemma cxRegLR_cost_le {Z : ℕ} (n : ℕ) (cR tR : ℕ → Cnt ℕ) (cc : ℕ) (hn : n < 2 ^ Z)
    (hc : ∀ i, i < n → (cR i).cost ≤ cc ∧ (tR i).cost ≤ cc) :
    (cxRegLR n cR tR).cost ≤ n * (cB Z + 2 * cc + 1) := by
  simp only [cxRegLR, cost_bind, rangeC_val']
  have h1 := rangeC_cost_le' (n := n) (Z := Z) hn
  have h2 := mapC_cost_le (fun i => do
    let c ← cR i
    let t ← tR i
    pure (Gate.cnot c t) : ℕ → Cnt (Gate ℕ)) (List.range n) (B := 2 * cc) (fun i hi => by
      rw [List.mem_range] at hi
      obtain ⟨e1, e2⟩ := hc i hi
      simp only [cost_bind, cost_pure]
      omega)
  rw [List.length_range] at h2
  nlinarith

end Leaf

namespace Micro

section Pieces

variable {bexp m K : ℕ}

local notation "rkI" v => ((Rk.rk v : Fin (Rk.card (_root_.Graded.Micro.IWm bexp m K))) : ℕ)

/-- A counted numbering composed with a counted rank map. -/
def thenR (φR wR : ℕ → Cnt ℕ) (r : ℕ) : Cnt ℕ := do
  let s ← φR r
  wR s

/-- **The address Hadamards** (`Micro.hA`) on wire numbers. -/
def hAR (o : IWOff) (m : ℕ) (iwR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let is ← rangeC m
  mapC (fun i => do
    let r ← addrWR o i
    let w ← iwR r
    pure (Gate.h w)) is

theorem hAR_val (f : _root_.Graded.Micro.IWm bexp m K → ℕ) (iwR : ℕ → Cnt ℕ)
    (hiw : ∀ v, (iwR (rkI v)).val = f v) :
    (hAR (iwOff bexp m K) m iwR).val = (_root_.Graded.Micro.hA bexp m K).map (Gate.map f) := by
  simp only [hAR, val_bind, rangeC_val', mapC_val, val_pure, _root_.Graded.Micro.hA,
    Circ.hLayer, Logical.coinW, List.map_map]
  rw [← RkOrd.map_val_finRange m, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Gate.map]
  rw [addrWR_val i, hiw]
  rfl

lemma length_hAR (o : IWOff) (m : ℕ) (iwR : ℕ → Cnt ℕ) : (hAR o m iwR).val.length = m := by
  simp [hAR, rangeC_val']

/-- **The data operation after the flag test** (`Micro.restOp`) on wire numbers: flip the flag,
`x ⊕= k`, `x ⊕= i`, `S` on the part bit, `Z` on the sign. -/
def restOpR (o : IWOff) (iwR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let fr ← flagWR o
  let fl ← iwR fr
  let c1 ← Leaf.cxRegLR o.bx (thenR (kWR o) iwR) (thenR (dataWR o) iwR)
  let c2 ← Leaf.cxRegLR o.bx (thenR (iWR o) iwR) (thenR (dataWR o) iwR)
  let pr ← partWR o
  let pw ← iwR pr
  let orr ← osWR o
  let ow ← iwR orr
  let l1 ← appendC [Gate.x fl] c1
  let l2 ← appendC l1 c2
  appendC l2 [Gate.s pw, Gate.z ow]

theorem restOpR_val (f : _root_.Graded.Micro.IWm bexp m K → ℕ) (iwR : ℕ → Cnt ℕ)
    (hiw : ∀ v, (iwR (rkI v)).val = f v) :
    (restOpR (iwOff bexp m K) iwR).val =
      (_root_.Graded.Micro.restOp bexp m K).map (Gate.map f) := by
  have hk := Leaf.cxRegLR_val f _root_.Graded.Micro.kW _root_.Graded.Micro.dataW
    (thenR (kWR (iwOff bexp m K)) iwR) (thenR (dataWR (iwOff bexp m K)) iwR)
    (fun b => by simp only [thenR, val_bind, kWR_val, hiw])
    (fun b => by simp only [thenR, val_bind, dataWR_val, hiw])
  have hi := Leaf.cxRegLR_val f _root_.Graded.Micro.iW _root_.Graded.Micro.dataW
    (thenR (iWR (iwOff bexp m K)) iwR) (thenR (dataWR (iwOff bexp m K)) iwR)
    (fun b => by simp only [thenR, val_bind, iWR_val, hiw])
    (fun b => by simp only [thenR, val_bind, dataWR_val, hiw])
  simp only [restOpR, val_bind, appendC_val, flagWR_val, partWR_val, osWR_val, hiw]
  rw [show (iwOff bexp m K).bx = bexp from rfl, hk, hi]
  simp only [_root_.Graded.Micro.restOp, List.map_append, List.map_cons, List.map_nil, Gate.map]

lemma length_restOpR (o : IWOff) (iwR : ℕ → Cnt ℕ) :
    (restOpR o iwR).val.length = 2 * o.bx + 3 := by
  simp only [restOpR, val_bind, appendC_val, List.length_append, Leaf.length_cxRegLR,
    List.length_cons, List.length_nil]
  ring

/-- **The decoder's compiled gates on the interpreter wires** (`Micro.decCP (Micro.decPB …)`). -/
def decCPR (B bexp m K : ℕ) (o : IWOff) (iwR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) :=
  decPBCompileR B bexp m K (thenR (φDR o) iwR)

theorem decCPR_val (B : ℕ) (f : _root_.Graded.Micro.IWm bexp m K → ℕ) (iwR : ℕ → Cnt ℕ)
    (hiw : ∀ v, (iwR (rkI v)).val = f v) :
    (decCPR B bexp m K (iwOff bexp m K) iwR).val =
      (_root_.Graded.Micro.decCP (_root_.Graded.Micro.decPB B bexp m K)).map (Gate.map f) := by
  rw [decCPR, decPBCompileR_val B bexp m K (f ∘ _root_.Graded.Micro.φD) _
    (fun u => by simp only [thenR, val_bind, φDR_val, hiw, Function.comp_apply]),
    _root_.Graded.Micro.decCP, Leaf.map_map_gates]

/-- **The flag test's computation on the interpreter wires** (`Micro.fwdF`). -/
def fwdFR (o : IWOff) (iwR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) :=
  flagPFwdR o.bx (thenR (φFR o) iwR)

/-- **The copy of the flag test into the flag** (`Micro.copyF`). -/
def copyFR (o : IWOff) (iwR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) :=
  flagPCopyOutR o.bx (thenR (φFR o) iwR)

theorem fwdFR_val (f : _root_.Graded.Micro.IWm bexp m K → ℕ) (iwR : ℕ → Cnt ℕ)
    (hiw : ∀ v, (iwR (rkI v)).val = f v) :
    (fwdFR (iwOff bexp m K) iwR).val = (_root_.Graded.Micro.fwdF bexp m K).map (Gate.map f) := by
  rw [fwdFR, show (iwOff bexp m K).bx = bexp from rfl,
    flagPFwdR_val bexp (f ∘ _root_.Graded.Micro.φF) _
      (fun u => by simp only [thenR, val_bind, φFR_val, hiw, Function.comp_apply]),
    _root_.Graded.Micro.fwdF, Leaf.map_map_gates]

theorem copyFR_val (f : _root_.Graded.Micro.IWm bexp m K → ℕ) (iwR : ℕ → Cnt ℕ)
    (hiw : ∀ v, (iwR (rkI v)).val = f v) :
    (copyFR (iwOff bexp m K) iwR).val = (_root_.Graded.Micro.copyF bexp m K).map (Gate.map f) := by
  rw [copyFR, show (iwOff bexp m K).bx = bexp from rfl,
    flagPCopyOutR_val bexp (f ∘ _root_.Graded.Micro.φF) _
      (fun u => by simp only [thenR, val_bind, φFR_val, hiw, Function.comp_apply]),
    _root_.Graded.Micro.copyF, Leaf.map_map_gates]

/-! #### The controlled middle -/

/-- **The data operation controlled by the forward enable** (`Micro.cFwd`), from the relabelled
pieces: the flag test's computation `fw`, its copy `cp`, the rest `ro`, the enable `ef` and the
ancilla `an`. -/
def cFwdR (fw cp ro : List (Gate ℕ)) (ef an : ℕ) : Cnt (List (Gate ℕ)) := do
  let a ← Leaf.ctrlListR ef an cp
  let fr ← Leaf.reverseC fw
  let b ← Leaf.ctrlListR ef an ro
  let l1 ← appendC fw a
  let l2 ← appendC l1 fr
  appendC l2 b

/-- **The adjoint data operation controlled by the adjoint enable** (`Micro.cAdj`). -/
def cAdjR (fw cp ro : List (Gate ℕ)) (ea an : ℕ) : Cnt (List (Gate ℕ)) := do
  let ra ← Leaf.adjLR ro
  let a ← Leaf.ctrlListR ea an ra
  let b ← Leaf.ctrlListR ea an cp
  let fr ← Leaf.reverseC fw
  let l1 ← appendC a fw
  let l2 ← appendC l1 b
  appendC l2 fr

/-- **The controlled middle** (`Micro.midE`): Hadamards, decoder, the two controlled data
operations, decoder, Hadamards. -/
def midER (ha dc cf ca : List (Gate ℕ)) : Cnt (List (Gate ℕ)) := do
  let l1 ← appendC ha dc
  let l2 ← appendC l1 cf
  let l3 ← appendC l2 ca
  let l4 ← appendC l3 dc
  appendC l4 ha

/-- **The enables from the mode** (`Micro.enG`) on the circuit wires numbered by `xR` (ranks of
`Micro.XW`; `cI = |IWm|`). -/
def enGR (cI : ℕ) (xR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let a ← xR 0
  let b ← xR 1
  let r ← addN 2 cI
  let ef ← xR r
  let r1 ← addN r 1
  let ea ← xR r1
  pure [Gate.toffoli a b ef, Gate.cnot a ef, Gate.toffoli a b ea, Gate.cnot b ea]

/-- **The leaf circuit's gate list** (`Micro.leafG`) from the relabelled enables and middle. -/
def leafGAsmR (en mid : List (Gate ℕ)) : Cnt (List (Gate ℕ)) := do
  let l ← appendC en mid
  appendC l en

lemma liftL_map (fE : _root_.Graded.Micro.IWE bexp m K → ℕ)
    (gs : List (Gate (_root_.Graded.Micro.IWm bexp m K))) :
    (_root_.Graded.Micro.liftL gs).map (Gate.map fE) = gs.map (Gate.map (fE ∘ Sum.inl)) :=
  Leaf.map_map_gates _ _ _

lemma ctrlListR_comp {α β : Type*} (g : α → β) (fE : β → ℕ) (c q : β) (gs : List (Gate α)) :
    (Leaf.ctrlListR (fE c) (fE q) (gs.map (Gate.map (fE ∘ g)))).val =
      (ctrlList c q (gs.map (Gate.map g))).map (Gate.map fE) := by
  rw [← Leaf.map_map_gates g fE gs]
  exact Leaf.ctrlListR_val fE c q _

theorem cFwdR_val (fE : _root_.Graded.Micro.IWE bexp m K → ℕ) :
    (cFwdR ((_root_.Graded.Micro.fwdF bexp m K).map (Gate.map (fE ∘ Sum.inl)))
      ((_root_.Graded.Micro.copyF bexp m K).map (Gate.map (fE ∘ Sum.inl)))
      ((_root_.Graded.Micro.restOp bexp m K).map (Gate.map (fE ∘ Sum.inl)))
      (fE _root_.Graded.Micro.efE) (fE _root_.Graded.Micro.anE)).val =
      (_root_.Graded.Micro.cFwd bexp m K).map (Gate.map fE) := by
  simp only [cFwdR, val_bind, appendC_val, Leaf.reverseC_val, ctrlListR_comp,
    _root_.Graded.Micro.cFwd, _root_.Graded.Micro.liftL, List.map_append, List.map_reverse,
    Leaf.map_map_gates]

theorem cAdjR_val (fE : _root_.Graded.Micro.IWE bexp m K → ℕ) :
    (cAdjR ((_root_.Graded.Micro.fwdF bexp m K).map (Gate.map (fE ∘ Sum.inl)))
      ((_root_.Graded.Micro.copyF bexp m K).map (Gate.map (fE ∘ Sum.inl)))
      ((_root_.Graded.Micro.restOp bexp m K).map (Gate.map (fE ∘ Sum.inl)))
      (fE _root_.Graded.Micro.eaE) (fE _root_.Graded.Micro.anE)).val =
      (_root_.Graded.Micro.cAdj bexp m K).map (Gate.map fE) := by
  simp only [cAdjR, val_bind, appendC_val, Leaf.reverseC_val, Leaf.adjLR_val, ctrlListR_comp,
    _root_.Graded.Micro.cAdj, _root_.Graded.Micro.liftL, List.map_append, List.map_reverse,
    Leaf.map_map_gates]

theorem midER_val (P : _root_.Graded.BProg (Fin (K + m)) (_root_.Graded.Micro.nD bexp m K)
    (_root_.Graded.Micro.DecO bexp)) (fE : _root_.Graded.Micro.IWE bexp m K → ℕ) :
    (midER ((_root_.Graded.Micro.hA bexp m K).map (Gate.map (fE ∘ Sum.inl)))
      ((_root_.Graded.Micro.decCP P).map (Gate.map (fE ∘ Sum.inl)))
      ((_root_.Graded.Micro.cFwd bexp m K).map (Gate.map fE))
      ((_root_.Graded.Micro.cAdj bexp m K).map (Gate.map fE))).val =
      (_root_.Graded.Micro.midE P).map (Gate.map fE) := by
  simp only [midER, val_bind, appendC_val, _root_.Graded.Micro.midE, List.map_append,
    _root_.Graded.Micro.liftL, Leaf.map_map_gates]

/-- The circuit wires and their ranks. -/
local notation "rkX" x => ((Rk.rk x : Fin (Rk.card (_root_.Graded.Micro.XW bexp m K))) : ℕ)

theorem enGR_val (fX : _root_.Graded.Micro.XW bexp m K → ℕ) (xR : ℕ → Cnt ℕ)
    (hx : ∀ x, (xR (rkX x)).val = fX x) :
    (enGR (iwOff bexp m K).card xR).val =
      (_root_.Graded.Micro.enG : List (Gate (_root_.Graded.Micro.XW bexp m K))).map
        (Gate.map fX) := by
  have h0 := hx (Sum.inl 0)
  have h1 := hx (Sum.inl 1)
  have hf := hx (Sum.inr _root_.Graded.Micro.efE)
  have ha := hx (Sum.inr _root_.Graded.Micro.eaE)
  have e0 : (rkX (Sum.inl 0 : _root_.Graded.Micro.XW bexp m K)) = 0 := rfl
  have e1 : (rkX (Sum.inl 1 : _root_.Graded.Micro.XW bexp m K)) = 1 := rfl
  have ef : (rkX (Sum.inr _root_.Graded.Micro.efE : _root_.Graded.Micro.XW bexp m K)) =
      2 + (iwOff bexp m K).card := by
    rw [← card_IWm]; rfl
  have ea : (rkX (Sum.inr _root_.Graded.Micro.eaE : _root_.Graded.Micro.XW bexp m K)) =
      2 + (iwOff bexp m K).card + 1 := by
    rw [← card_IWm]; rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [ef] at hf
  rw [ea] at ha
  simp only [enGR, val_bind, addN_val, val_pure, h0, h1, hf, ha, _root_.Graded.Micro.enG,
    List.map_cons, List.map_nil, Gate.map]

theorem leafGAsmR_val (P : _root_.Graded.BProg (Fin (K + m)) (_root_.Graded.Micro.nD bexp m K)
    (_root_.Graded.Micro.DecO bexp)) (fX : _root_.Graded.Micro.XW bexp m K → ℕ) :
    (leafGAsmR ((_root_.Graded.Micro.enG : List (Gate (_root_.Graded.Micro.XW bexp m K))).map
      (Gate.map fX)) ((_root_.Graded.Micro.midE P).map (Gate.map (fX ∘ Sum.inr)))).val =
      (_root_.Graded.Micro.leafG P).map (Gate.map fX) := by
  simp only [leafGAsmR, val_bind, appendC_val, _root_.Graded.Micro.leafG, List.map_append,
    Leaf.map_map_gates]

end Pieces

/-! ### The leaf circuit -/

section Whole

variable {bexp m K : ℕ}

/-- **The placement of the leaf circuit's wires keeps their ranks.** -/
lemma rk_outX (x : _root_.Graded.Micro.XW bexp m K) :
    ((Rk.rk (_root_.Graded.Micro.outX x) : Fin (Rk.card (_root_.Graded.Micro.PL bexp m K ⊕
      Fin (_root_.Graded.Micro.tL bexp m K)))) : ℕ) =
      (Rk.rk x : Fin (Rk.card (_root_.Graded.Micro.XW bexp m K))) := by
  rcases x with i | (j | (q | sc)) | k
  · rfl
  · rfl
  · rfl
  · show Rk.card (_root_.Graded.Micro.PL bexp m K) +
        ((_root_.Graded.Micro.eT (Sum.inl sc) : Fin (_root_.Graded.Micro.tL bexp m K)) : ℕ) = _
    rw [_root_.Graded.Micro.eT, Rk.eqvOfCard_apply]
    show 2 + (K + Rk.card (_root_.Graded.Micro.QL bexp m)) +
        ((Rk.rk sc : Fin (Rk.card (_root_.Graded.Micro.ScrM bexp m K))) : ℕ) =
      2 + (K + (Rk.card (_root_.Graded.Micro.QL bexp m) +
        ((Rk.rk sc : Fin (Rk.card (_root_.Graded.Micro.ScrM bexp m K))) : ℕ)))
    omega
  · show Rk.card (_root_.Graded.Micro.PL bexp m K) +
        ((_root_.Graded.Micro.eT (Sum.inr k) : Fin (_root_.Graded.Micro.tL bexp m K)) : ℕ) = _
    rw [_root_.Graded.Micro.eT, Rk.eqvOfCard_apply]
    show 2 + (K + Rk.card (_root_.Graded.Micro.QL bexp m)) +
        (Rk.card (_root_.Graded.Micro.ScrM bexp m K) + (k : ℕ)) =
      2 + (K + (Rk.card (_root_.Graded.Micro.QL bexp m) +
        Rk.card (_root_.Graded.Micro.ScrM bexp m K)) + (k : ℕ))
    omega

/-- The numbering of the enables' wires (`Micro.IWE`, rank `r`) from that of the leaf circuit's
wires (rank `2 + r`). -/
def ieOf (pR : ℕ → Cnt ℕ) (r : ℕ) : Cnt ℕ := do
  let s ← addN 2 r
  pR s

/-- **The leaf circuit's gate list** (`Micro.leafG (Micro.decPB B bexp m K)`) on the wire
numbers given by `pR` on the ranks of `PL ⊕ Fin tL`. -/
def leafGR (B bexp m K : ℕ) (pR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let nD ← nDR bexp m K
  let o ← iwOffR bexp m K nD
  let ha ← hAR o m (ieOf pR)
  let dc ← decCPR B bexp m K o (ieOf pR)
  let fw ← fwdFR o (ieOf pR)
  let cp ← copyFR o (ieOf pR)
  let ro ← restOpR o (ieOf pR)
  let ef ← ieOf pR o.card
  let c1 ← addN o.card 1
  let ea ← ieOf pR c1
  let c2 ← addN o.card 2
  let an ← ieOf pR c2
  let cf ← cFwdR fw cp ro ef an
  let ca ← cAdjR fw cp ro ea an
  let mid ← midER ha dc cf ca
  let en ← enGR o.card pR
  leafGAsmR en mid

/-- **The leaf circuit's gate list, relabelled.** -/
theorem leafGR_val (B : ℕ) (f : _root_.Graded.Micro.PL bexp m K ⊕
    Fin (_root_.Graded.Micro.tL bexp m K) → ℕ) (pR : ℕ → Cnt ℕ)
    (hp : ∀ v, (pR (Rk.rk v : Fin (Rk.card (_root_.Graded.Micro.PL bexp m K ⊕
      Fin (_root_.Graded.Micro.tL bexp m K))))).val = f v) :
    (leafGR B bexp m K pR).val =
      (_root_.Graded.Micro.leafG (_root_.Graded.Micro.decPB B bexp m K)).map
        (Gate.map (f ∘ _root_.Graded.Micro.outX)) := by
  set fX := f ∘ _root_.Graded.Micro.outX with hfX
  have hx : ∀ x, (pR (Rk.rk x : Fin (Rk.card (_root_.Graded.Micro.XW bexp m K)))).val = fX x := by
    intro x
    rw [← rk_outX, hp]
    rfl
  set fE : _root_.Graded.Micro.IWE bexp m K → ℕ := fX ∘ Sum.inr with hfE
  have he : ∀ y, (ieOf pR (Rk.rk y : Fin (Rk.card (_root_.Graded.Micro.IWE bexp m K)))).val =
        fE y := by
    intro y
    have := hx (Sum.inr y)
    simp only [ieOf, val_bind, addN_val]
    exact this
  have hw : ∀ v, (ieOf pR (Rk.rk v : Fin (Rk.card (_root_.Graded.Micro.IWm bexp m K)))).val =
        (fE ∘ Sum.inl) v := fun v => he (Sum.inl v)
  have hcard : (iwOff bexp m K).card =
      ((Rk.rk (_root_.Graded.Micro.efE : _root_.Graded.Micro.IWE bexp m K) :
        Fin (Rk.card (_root_.Graded.Micro.IWE bexp m K))) : ℕ) := by
    rw [← card_IWm]; rfl
  have hc1 : (iwOff bexp m K).card + 1 =
      ((Rk.rk (_root_.Graded.Micro.eaE : _root_.Graded.Micro.IWE bexp m K) :
        Fin (Rk.card (_root_.Graded.Micro.IWE bexp m K))) : ℕ) := by
    rw [← card_IWm]; rfl
  have hc2 : (iwOff bexp m K).card + 2 =
      ((Rk.rk (_root_.Graded.Micro.anE : _root_.Graded.Micro.IWE bexp m K) :
        Fin (Rk.card (_root_.Graded.Micro.IWE bexp m K))) : ℕ) := by
    rw [← card_IWm]; rfl
  simp only [leafGR, val_bind, nDR_val, iwOffR_val, addN_val]
  rw [hAR_val _ _ hw, decCPR_val B _ _ hw, fwdFR_val _ _ hw, copyFR_val _ _ hw,
    restOpR_val _ _ hw]
  have hef := he _root_.Graded.Micro.efE
  have hea := he _root_.Graded.Micro.eaE
  have han := he _root_.Graded.Micro.anE
  rw [← hcard] at hef
  rw [← hc1] at hea
  rw [← hc2] at han
  rw [hef, hea, han, cFwdR_val, cAdjR_val, midER_val, enGR_val fX pR hx, hfE,
    leafGAsmR_val]

set_option synthInstance.maxSize 2048 in
/-- **The leaf circuit has no measurement**: it is the list of its rewritten gates. -/
theorem leafCirc_eq_ofList (P : _root_.Graded.BProg (Fin (K + m))
    (_root_.Graded.Micro.nD bexp m K) (_root_.Graded.Micro.DecO bexp)) :
    _root_.Graded.Micro.leafCirc P = Circ.ofList
      (((_root_.Graded.Micro.leafG P).flatMap Gate.legal).map
        (Gate.map _root_.Graded.Micro.outX)) := by
  rw [_root_.Graded.Micro.leafCirc, Leaf.legal_ofList, Circ.map_ofList]

/-- **The leaf circuit on wire numbers**: the gate list of `Micro.leafCirc (Micro.decPB B …)`
(for `B = 7`, `Micro.leafCircB`), relabelled by `pR`. -/
def leafCircR (B bexp m K : ℕ) (pR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let l ← leafGR B bexp m K pR
  Leaf.legalListR l

set_option synthInstance.maxSize 2048 in
/-- **The leaf circuit on wire numbers, relabelled by an injective numbering.** -/
theorem leafCircR_val (B : ℕ) (f : _root_.Graded.Micro.PL bexp m K ⊕
    Fin (_root_.Graded.Micro.tL bexp m K) → ℕ) (hf : Function.Injective f) (pR : ℕ → Cnt ℕ)
    (hp : ∀ v, (pR (Rk.rk v : Fin (Rk.card (_root_.Graded.Micro.PL bexp m K ⊕
      Fin (_root_.Graded.Micro.tL bexp m K))))).val = f v) :
    Circ.ofList (leafCircR B bexp m K pR).val =
      (_root_.Graded.Micro.leafCirc (_root_.Graded.Micro.decPB B bexp m K)).map f := by
  rw [leafCirc_eq_ofList, Circ.map_ofList, Leaf.map_map_gates]
  simp only [leafCircR, val_bind, leafGR_val B f pR hp]
  rw [Leaf.legalListR_val _ (hf.comp _root_.Graded.Micro.outX_injective)]

end Whole

end Micro

end Gen

end Graded
