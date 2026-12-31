import GradedSynthesis.Gen.LeafBProg
import GradedSynthesis.Gen.BasicReg
import GradedSynthesis.GNode.ColTest
import GradedSynthesis.GNode.Prep

/-!
# Counted generation of placed Boolean programs and of controlled swaps (Section 4)

Generators on wire numbers (`Gen/Reg.lean`) for the gadgets of the graded node:

* `Gen.bxorC`, `Gen.bnotC`: a counted exclusive or and a counted negation of bits (one
  operation each); `Gen.gateMap_comp`: relabelling twice is relabelling by the composite;
* `Node.bwR`: the numbering of the wires `BW I ng K = I ⊕ (Fin ng ⊕ K)` of a compiled Boolean
  program from counted families on its inputs, its ancillas and its outputs (`bwR_val`);
* `Node.φBR`: the rank of the placed wire `Node.φB inp u` from the rank of `u` (`φBR_val`);
* `Node.bloadIR`: the compiled program on persistent wires `Node.bloadI inp B`, generated from the
  ranked gate list of `B` (`Gen.BProg.rkGates`) and the ranks of its output signals
  (`bloadIR_val`, `bloadIR_cost_le`);
* `Node.cswapR`, `Node.cswapLR`, `Node.cswapGR`: the Fredkin gate `Node.cswap`, the controlled
  swaps of a list of pairs `Node.cswapL`, and the controlled swap `Node.cswapG` of the two address
  registers of the selected-child space, the pairs `(pW v, rW v)` in the order of `Enum.elems`
  (ranks `0, …, h + j − 1`).
-/

namespace Graded

namespace Gen

open Exec

/-! ### Bits and relabelling -/

/-- **A counted exclusive or** of two bits: one operation. -/
def bxorC (a b : Bool) : Cnt Bool := do
  tick 1
  pure (xor a b)

/-- **A counted negation** of a bit: one operation. -/
def bnotC (a : Bool) : Cnt Bool := do
  tick 1
  pure (!a)

@[simp] lemma bxorC_val (a b : Bool) : (bxorC a b).val = xor a b := rfl
@[simp] lemma bxorC_cost (a b : Bool) : (bxorC a b).cost = 1 := rfl
@[simp] lemma bnotC_val (a : Bool) : (bnotC a).val = !a := rfl
@[simp] lemma bnotC_cost (a : Bool) : (bnotC a).cost = 1 := rfl

/-- Relabelling a gate list twice is relabelling it by the composite. -/
lemma gateMap_comp {ι κ μ : Type*} (g : ι → κ) (f : κ → μ) (l : List (Gate ι)) :
    (l.map (Gate.map g)).map (Gate.map f) = l.map (Gate.map (f ∘ g)) := by
  rw [List.map_map]
  congr 1
  funext x
  cases x <;> rfl

namespace Node

/-! ### The wires of a compiled program -/

section BW

variable {I K : Type} [Rk I] [Rk K]

/-- **The wire of rank `r` of a compiled program** (`BW I ng K = I ⊕ (Fin ng ⊕ K)`), numbered by
the counted families of its inputs (ranks below `nI`), of its ancillas and of its outputs. -/
def bwR (nI ng : ℕ) (inR ancR outR : ℕ → Cnt ℕ) (r : ℕ) : Cnt ℕ := do
  let c ← ltC r nI
  if c then inR r else do
    let s ← subC r nI
    let c' ← ltC s ng
    if c' then ancR s else do
      let t ← subC s ng
      outR t

lemma rk_bw_inl {ng : ℕ} (i : I) :
    ((Rk.rk (Sum.inl i : BW I ng K) : Fin (Rk.card (BW I ng K))) : ℕ) = Rk.rk i := rfl

lemma rk_bw_anc {ng : ℕ} (a : Fin ng) :
    ((Rk.rk (Sum.inr (Sum.inl a) : BW I ng K) : Fin (Rk.card (BW I ng K))) : ℕ) =
      Rk.card I + a := rfl

lemma rk_bw_out {ng : ℕ} (o : K) :
    ((Rk.rk (Sum.inr (Sum.inr o) : BW I ng K) : Fin (Rk.card (BW I ng K))) : ℕ) =
      Rk.card I + (ng + Rk.rk o) := rfl

/-- **The numbering of the wires of a compiled program** computed by the families of the inputs,
the ancillas and the outputs. -/
lemma bwR_val {ng : ℕ} (F : BW I ng K → ℕ) (inR ancR outR : ℕ → Cnt ℕ)
    (hin : ∀ i : I, (inR (Rk.rk i)).val = F (.inl i))
    (hanc : ∀ a : Fin ng, (ancR a).val = F (.inr (.inl a)))
    (hout : ∀ o : K, (outR (Rk.rk o)).val = F (.inr (.inr o))) {nI : ℕ} (hnI : nI = Rk.card I) :
    ∀ v : BW I ng K, (bwR nI ng inR ancR outR (Rk.rk v)).val = F v := by
  subst hnI
  rintro (i | a | o)
  · have h2 : (Rk.rk i : ℕ) < Rk.card I := (Rk.rk i).isLt
    rw [rk_bw_inl]
    simp only [bwR, val_bind, ltC_val, decide_eq_true h2, if_true]
    exact hin i
  · have h2 : ¬ (Rk.card I + (a : ℕ) < Rk.card I) := by omega
    have h3 : (a : ℕ) < ng := a.isLt
    rw [rk_bw_anc]
    simp only [bwR, val_bind, ltC_val, decide_eq_false h2, subC_val, Nat.add_sub_cancel_left,
      decide_eq_true h3, Bool.false_eq_true, if_false, if_true]
    exact hanc a
  · have h2 : ¬ (Rk.card I + (ng + (Rk.rk o : ℕ)) < Rk.card I) := by omega
    have h3 : ¬ (ng + (Rk.rk o : ℕ) < ng) := by omega
    rw [rk_bw_out]
    simp only [bwR, val_bind, ltC_val, decide_eq_false h2, subC_val, Nat.add_sub_cancel_left,
      decide_eq_false h3, Bool.false_eq_true, if_false]
    exact hout o

/-- **The cost of the numbering**: with the families costing at most `c` on their ranks and all
ranks below `nI + ng + nK < 2^Z`, at most `4 cB Z + c`. -/
lemma bwR_cost_le {Z c : ℕ} (nI ng nK : ℕ) (inR ancR outR : ℕ → Cnt ℕ)
    (hZ : nI + ng + nK < 2 ^ Z) (hin : ∀ r, r < nI → (inR r).cost ≤ c)
    (hanc : ∀ a, a < ng → (ancR a).cost ≤ c) (hout : ∀ o, o < nK → (outR o).cost ≤ c)
    {r : ℕ} (hr : r < nI + ng + nK) : (bwR nI ng inR ancR outR r).cost ≤ 4 * cB Z + c := by
  have h1 : cN r nI ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN (r - nI) ng ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : cN (r - nI) nI ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h4 : cN (r - nI - ng) ng ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h5 : cN r nI ≤ cB Z := h1
  simp only [bwR, cost_bind, ltC_cost, ltC_val]
  by_cases hc : r < nI
  · rw [if_pos (decide_eq_true hc)]
    have := hin r hc
    omega
  · rw [if_neg (by simpa using hc)]
    simp only [cost_bind, subC_cost, subC_val, ltC_cost, ltC_val]
    have hrn : cN r nI ≤ cB Z := h1
    by_cases hc' : r - nI < ng
    · rw [if_pos (decide_eq_true hc')]
      have := hanc (r - nI) hc'
      omega
    · rw [if_neg (by simpa using hc')]
      simp only [cost_bind, subC_cost, subC_val]
      have := hout (r - nI - ng) (by omega)
      omega

end BW

/-! ### Compiled programs on persistent wires -/

section BLoad

variable {P I K : Type} [Rk I] [Rk K] {ng : ℕ}

/-- **The counted rank of a placed wire** `φB inp u` in `P ⊕ (K ⊕ Fin ng)`, from the rank of
`u : BW I ng K`; `inpR` gives the ranks of the persistent input wires. -/
def φBR (nI ng nP nK : ℕ) (inpR : ℕ → Cnt ℕ) : ℕ → Cnt ℕ :=
  bwR nI ng inpR (fun a => do let s ← addN nP nK; addN s a) (fun o => addN nP o)

/-- **The rank of a placed wire.** -/
theorem φBR_val [Rk P] (inp : I → P) (inpR : ℕ → Cnt ℕ)
    (hinp : ∀ i : I, (inpR (Rk.rk i)).val = Rk.rk (inp i)) {nI nP nK : ℕ}
    (hnI : nI = Rk.card I) (hnP : nP = Rk.card P) (hnK : nK = Rk.card K) (u : BW I ng K) :
    (φBR nI ng nP nK inpR (Rk.rk u)).val =
      (Rk.rk (Node.φB inp u : P ⊕ (K ⊕ Fin ng)) : ℕ) := by
  subst hnP hnK
  refine bwR_val (fun u => (Rk.rk (Node.φB inp u : P ⊕ (K ⊕ Fin ng)) : ℕ)) _ _ _
    (fun i => ?_) (fun a => ?_) (fun o => ?_) hnI u
  · rw [hinp]; rfl
  · simp only [val_bind, addN_val]
    show _ = Rk.card P + (Rk.card K + (a : ℕ))
    ring
  · simp only [addN_val]
    rfl

lemma φBR_cost_le {Z : ℕ} (nI ng nP nK : ℕ) (inpR : ℕ → Cnt ℕ) (ci : ℕ)
    (hZ : nI + ng + nK < 2 ^ Z) (hP : nP + nK + ng < 2 ^ Z)
    (hinp : ∀ r, r < nI → (inpR r).cost ≤ ci) {r : ℕ} (hr : r < nI + ng + nK) :
    (φBR nI ng nP nK inpR r).cost ≤ 4 * cB Z + (ci + 2 * cB Z) := by
  refine bwR_cost_le nI ng nK _ _ _ hZ (fun r hr => by have := hinp r hr; omega)
    (fun a ha => ?_) (fun o ho => ?_) hr
  · simp only [cost_bind, addN_cost, addN_val]
    have h1 : cN nP nK ≤ cB Z := cN_le_cB (by omega) (by omega)
    have h2 : cN (nP + nK) a ≤ cB Z := cN_le_cB (by omega) (by omega)
    omega
  · simp only [addN_cost]
    have h1 : cN nP o ≤ cB Z := cN_le_cB (by omega) (by omega)
    omega

/-- **The counted compiled program on persistent wires** (`Node.bloadI`): the clean reversible
compilation of the program with ranked gates `gl` and output signal ranks `outRk`, on the wires
numbered by the input family `inR` (on the ranks of `I`), the ancilla family `ancR` (on
`0, …, ng − 1`) and the output family `outR` (on the ranks of `K`). -/
def bloadIR (nI ng nK : ℕ) (inR ancR outR outRk : ℕ → Cnt ℕ) (gl : List (BGate ℕ)) :
    Cnt (List (Gate ℕ)) := do
  let nIg ← addN nI ng
  BProg.compileR nI nIg nK (bwR nI ng inR ancR outR) outRk gl

/-- **The compiled program on persistent wires, relabelled by `f`.** -/
theorem bloadIR_val [Enum K] [RkOrd K] (inp : I → P) (B : BProg I ng K)
    (f : P ⊕ (K ⊕ Fin ng) → ℕ) (inR ancR outR outRk : ℕ → Cnt ℕ)
    (hin : ∀ i : I, (inR (Rk.rk i)).val = f (.inl (inp i)))
    (hanc : ∀ a : Fin ng, (ancR a).val = f (.inr (.inr a)))
    (hout : ∀ o : K, (outR (Rk.rk o)).val = f (.inr (.inl o)))
    (houtRk : ∀ o : K, (outRk (Rk.rk o)).val = Rk.rk (B.out o))
    {nI nK : ℕ} (hnI : nI = Rk.card I) (hnK : nK = Rk.card K) :
    (bloadIR nI ng nK inR ancR outR outRk (BProg.rkGates B)).val =
      (Node.bloadI inp B).map (Gate.map f) := by
  simp only [bloadIR, val_bind, addN_val]
  rw [Node.bloadI, gateMap_comp]
  refine BProg.compileR_val B (f ∘ Node.φB inp) _ outRk
    (bwR_val _ _ _ _ (fun i => hin i) (fun a => hanc a) (fun o => hout o) hnI) houtRk hnI
    (by rw [hnI]) hnK

lemma length_bloadIR_le (nI ng nK : ℕ) (inR ancR outR outRk : ℕ → Cnt ℕ) (gl : List (BGate ℕ)) :
    (bloadIR nI ng nK inR ancR outR outRk gl).val.length ≤ 8 * gl.length + nK := by
  simp only [bloadIR, val_bind, addN_val]
  exact BProg.length_compileR_le _ _ _ _ _ _

/-- **The cost of the compiled program on persistent wires**: for `|gl| = ng` gates whose signal
ranks lie below `nI + ng`, output signal ranks below `nI + ng` costing at most `co`, families
costing at most `c`, and `nI + ng + nK < 2^Z`. -/
theorem bloadIR_cost_le {Z : ℕ} (nI ng nK : ℕ) (inR ancR outR outRk : ℕ → Cnt ℕ)
    (gl : List (BGate ℕ)) (c co : ℕ) (hgl : gl.length = ng) (hZ : nI + ng + nK < 2 ^ Z)
    (hsig : ∀ g ∈ gl, g.a < nI + ng ∧ g.b < nI + ng)
    (houtRk : ∀ r, r < nK → (outRk r).cost ≤ co ∧ (outRk r).val < nI + ng)
    (hin : ∀ r, r < nI → (inR r).cost ≤ c) (hanc : ∀ a, a < ng → (ancR a).cost ≤ c)
    (hout : ∀ o, o < nK → (outR o).cost ≤ c) :
    (bloadIR nI ng nK inR ancR outR outRk gl).cost ≤
      (ng + nK + 2) * (co + 3 * c + 14 * cB Z + 20) := by
  simp only [bloadIR, cost_bind, addN_cost, addN_val]
  have h0 : cN nI ng ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h1 := BProg.compileR_cost_le (Z := Z) nI (nI + ng) nK (bwR nI ng inR ancR outR) outRk gl
    (4 * cB Z + c) co (by omega) (by omega) hsig houtRk
    (fun r hr => bwR_cost_le nI ng nK inR ancR outR hZ hin hanc hout (by omega))
  rw [hgl] at h1
  calc cN nI ng + (BProg.compileR nI (nI + ng) nK (bwR nI ng inR ancR outR) outRk gl).cost
      ≤ cB Z + (ng + nK + 1) * (co + 3 * (4 * cB Z + c) + 2 * cB Z + 20) := by omega
    _ ≤ (ng + nK + 2) * (co + 3 * c + 14 * cB Z + 20) := by nlinarith

end BLoad

/-! ### Controlled swaps -/

section CSwap

variable {ι : Type}

/-- **The counted Fredkin gate** (`Node.cswap c u v`): three literal gates. -/
def cswapR (c u v : ℕ) : Cnt (List (Gate ℕ)) :=
  litC [Gate.cnot v u, Gate.toffoli c u v, Gate.cnot v u]

theorem cswapR_val (f : ι → ℕ) (c u v : ι) :
    (cswapR (f c) (f u) (f v)).val = (Node.cswap c u v).map (Gate.map f) := by
  simp [cswapR, Node.cswap, Gate.map]

@[simp] lemma cswapR_cost (c u v : ℕ) : (cswapR c u v).cost = 3 := by simp [cswapR]

@[simp] lemma length_cswapR (c u v : ℕ) : (cswapR c u v).val.length = 3 := by simp [cswapR]

/-- **The counted controlled swaps of a list of pairs** (`Node.cswapL`). -/
def cswapLR (c : ℕ) (l : List (ℕ × ℕ)) : Cnt (List (Gate ℕ)) :=
  flatMapC (fun p => cswapR c p.1 p.2) l

theorem cswapLR_val (f : ι → ℕ) (c : ι) (l : List (ι × ι)) :
    (cswapLR (f c) (l.map fun p => (f p.1, f p.2))).val = (Node.cswapL c l).map (Gate.map f) := by
  rw [cswapLR, flatMapC_val, Node.cswapL, List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun p _ => ?_
  exact cswapR_val f c p.1 p.2

/-- The controlled swaps of `n` pairs cost exactly `7 n`. -/
lemma cswapLR_cost (c : ℕ) (l : List (ℕ × ℕ)) : (cswapLR c l).cost = 7 * l.length := by
  rw [cswapLR, flatMapC_cost]
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, cswapR_cost, length_cswapR, List.length_cons] at ih ⊢
    rw [ih]
    ring

lemma length_cswapLR (c : ℕ) (l : List (ℕ × ℕ)) : (cswapLR c l).val.length = 3 * l.length := by
  rw [cswapLR, length_flatMapC_val]
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, length_cswapR, List.length_cons] at ih ⊢
    rw [ih]
    ring

/-- **The counted controlled swap of the two address registers** (`Node.cswapG`): the grade wire
`g`, the wires of the first register `pR` and of the second register `rR` on the ranks of the
block indices `FW h j` (`0, …, h + j − 1`, in the order of `Enum.elems`). -/
def cswapGR (h j g : ℕ) (pR rR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let n ← addN h j
  let rs ← Gen.rangeC n
  let ps ← mapC (fun r => do
    let a ← pR r
    let b ← rR r
    pure (a, b)) rs
  cswapLR g ps

/-- **The controlled swap of the address registers, relabelled by `f`.** -/
theorem cswapGR_val {h j : ℕ} {CW CD : Type} (f : Prog.XQ h j CW CD → ℕ) (pR rR : ℕ → Cnt ℕ)
    (hp : ∀ v : Prog.FW h j, (pR (Rk.rk v)).val = f (Prog.pW v))
    (hr : ∀ v : Prog.FW h j, (rR (Rk.rk v)).val = f (Prog.rW v)) :
    (cswapGR h j (f Prog.gW) pR rR).val =
      (Node.cswapG (h := h) (j := j) (CW := CW) (CD := CD)).map (Gate.map f) := by
  simp only [cswapGR, val_bind, addN_val, mapC_val, rangeC_val', val_pure]
  have e : (List.range (h + j)).map (fun r => ((pR r).val, (rR r).val)) =
      ((Enum.elems : List (Prog.FW h j)).map fun v => (Prog.pW v, Prog.rW v)).map
        (fun p : Prog.XQ h j CW CD × Prog.XQ h j CW CD => (f p.1, f p.2)) := by
    have hr' : (Enum.list : List (Prog.FW h j)).map (fun v => ((Rk.rk v : Fin _) : ℕ)) =
        List.range (h + j) := RkOrd.ranks
    rw [← hr', Enum.elems_eq, List.map_map, List.map_map]
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_apply, hp, hr]
  rw [e, cswapLR_val]
  rfl

lemma length_cswapGR (h j g : ℕ) (pR rR : ℕ → Cnt ℕ) :
    (cswapGR h j g pR rR).val.length = 3 * (h + j) := by
  simp only [cswapGR, val_bind, addN_val, length_cswapLR, mapC_val, List.length_map,
    rangeC_val', List.length_range]

/-- **The cost of the controlled swap of the address registers**: with the register families
costing at most `cp` and `cr` on the ranks below `h + j < 2^Z`. -/
theorem cswapGR_cost_le {Z : ℕ} (h j g : ℕ) (pR rR : ℕ → Cnt ℕ) (cp cr : ℕ)
    (hZ : h + j < 2 ^ Z) (hp : ∀ r, r < h + j → (pR r).cost ≤ cp)
    (hr : ∀ r, r < h + j → (rR r).cost ≤ cr) :
    (cswapGR h j g pR rR).cost ≤ (h + j + 1) * (cB Z + cp + cr + 8) := by
  simp only [cswapGR, cost_bind, addN_cost, addN_val, cswapLR_cost]
  have h0 : cN h j ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h1 := rangeC_cost_le' hZ
  have h2 := mapC_cost_le (fun r => do
    let a ← pR r
    let b ← rR r
    pure (a, b) : ℕ → Cnt (ℕ × ℕ)) (Gen.rangeC (h + j)).val (B := cp + cr) fun r hr' => by
      rw [rangeC_val', List.mem_range] at hr'
      simp only [cost_bind, cost_pure]
      have := hp r hr'
      have := hr r hr'
      omega
  have hlen : (Gen.rangeC (h + j)).val.length = h + j := by
    rw [rangeC_val', List.length_range]
  have hlen2 : (mapC (fun r => do
      let a ← pR r
      let b ← rR r
      pure (a, b) : ℕ → Cnt (ℕ × ℕ)) (Gen.rangeC (h + j)).val).val.length = h + j := by
    rw [mapC_val, List.length_map, hlen]
  rw [hlen] at h2
  rw [hlen2]
  nlinarith

end CSwap

end Node

end Gen

end Graded
