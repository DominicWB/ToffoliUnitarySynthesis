import GradedSynthesis.Gen.LvlLay
import GradedSynthesis.Gen.LeafBProg

/-!
# Counted generation of the gate lists of one colour operation (Sections 4.1–4.4 and 7)

Generators on wire numbers (`Gen/Reg.lean`) for the classical gate lists placed around the three
calls of one colour operation of a node (`Level/PChild.lean`, `Level/PMid.lean`,
`Level/PExec.lean`, `Level/PRefl.lean`, `Level/PColour.lean`) and of the node wrapper
(`Level/NodeWrap.lean`). The wires of a colour operation are numbered by a counted family `wR` on
their ranks (`(wR (Rk.rk v)).val = f v`); the ranks of the named wires are the counted rank
functions of `Gen/LvlLay.lean`, from the offsets `O = CWgO.ofN P`.

* `Colour.plWR`, `Colour.ploadSLPR`: a Boolean straight-line program with absolute signal indices
  (`Micro.SLP.toBProg`) compiled and placed on a wire set (`Colour.ploadC`): its inputs on the
  wires `inp`, its outputs and work wires on `outw` (through the counted compilation
  `BProg.compileR`).
* The three programs of a colour: `Colour.colQGatesR` (the colour test `Colour.colQ`, from a
  counted colour `tR`), `Colour.brGatesR` (the branch controls `Colour.brQ df`) and
  `Colour.andGatesR` (the reflection test `Colour.andQ n`), with their output signals
  `Colour.accQR`, `Colour.accAR`.
* `Level.CWg.muGR`, `flipGR`, `czAR`, `tailGR`, `signLR`, `coinHR`: the fixed gate lists;
  `colLR`, `L1R`, `L3R`: the loaded programs; `reflLR`, `prepLR`; and the gate lists around the
  calls `childPreR`, `childPostR`, `preMidR`, `postMidR`, `execPreR`, `execPostR`, `preCR`,
  `postCR`.
* `Level.NodeLay.hSelR`, `gPreGR`, `gPostGR`, `sfLR`: the gate lists of the node wrapper
  `NodeLay.nodeC` around its arguments.
-/

namespace Graded

namespace Gen

open Exec

lemma map_gate_map {α β γ : Type} (f : β → γ) (g : α → β) (l : List (Gate α)) :
    (l.map (Gate.map g)).map (Gate.map f) = l.map (Gate.map (f ∘ g)) := by
  rw [List.map_map]
  congr 1
  funext x
  cases x <;> rfl

namespace Colour

/-! ### Boolean programs placed on a wire set -/

section Pload

/-- **The counted numbering of the wires of a placed program** (`Colour.ploadC`): the wires
`BW (Fin nin) ng (Fin nO)` of the compiled program on their ranks; the inputs through `inpR`, the
ancilla `a` and the output `o` through `outwR` at the ranks `nO + a` and `o` of
`Fin nO ⊕ Fin ng`. -/
def plWR (nin ng nO : ℕ) (inpR outwR : ℕ → Cnt ℕ) (r : ℕ) : Cnt ℕ := do
  let c ← ltC r nin
  if c then inpR r else do
    let r₁ ← subC r nin
    let c₂ ← ltC r₁ ng
    if c₂ then do
      let x ← addN nO r₁
      outwR x
    else do
      let o ← subC r₁ ng
      outwR o

/-- **The counted placed program** (`Colour.ploadC inp outw (Micro.SLP.toBProg nin gs out _)`):
the ranked gates of the program, its length, and the counted compilation on the numbering
`plWR`; `outR` gives the output signals. -/
def ploadSLPR (nin nO : ℕ) (gs : List (BGate ℕ)) (outR inpR outwR : ℕ → Cnt ℕ) :
    Cnt (List (Gate ℕ)) := do
  let gl ← Micro.SLP.toBProgGatesR nin gs
  let ng ← lenC gs
  let nIg ← addN nin ng
  BProg.compileR nin nIg nO (plWR nin ng nO inpR outwR) outR gl

/-- **The placed program relabelled by `f`.** -/
theorem ploadSLPR_val {ι : Type} (f : ι → ℕ) (nin nO : ℕ) (gs : List (BGate ℕ))
    (out : Fin nO → ℕ) (hout : ∀ o, out o < nin + gs.length)
    (inp : Fin nin → ι) (outw : Fin nO ⊕ Fin gs.length → ι) (outR inpR outwR : ℕ → Cnt ℕ)
    (hinp : ∀ k : Fin nin, (inpR k).val = f (inp k))
    (houtw : ∀ v : Fin nO ⊕ Fin gs.length, (outwR (Rk.rk v)).val = f (outw v))
    (houtR : ∀ o : Fin nO, (outR o).val = out o) :
    (ploadSLPR nin nO gs outR inpR outwR).val =
      (Graded.Colour.ploadC inp outw (Micro.SLP.toBProg nin gs out hout)).map (Gate.map f) := by
  simp only [ploadSLPR, val_bind, lenC_val, addN_val]
  rw [Micro.SLP.toBProgGatesR_val nin gs out hout]
  rw [BProg.compileR_val (Micro.SLP.toBProg nin gs out hout)
    (f ∘ Sum.elim inp outw ∘
      Graded.Node.φB (ng := gs.length) (K := Fin nO) (id : Fin nin → Fin nin))
    _ outR ?hw ?ho (nI := nin) (nIg := nin + gs.length) (nO := nO) rfl rfl rfl]
  · simp only [Graded.Colour.ploadC, Graded.Node.bloadI, map_gate_map]
  · intro v
    rcases v with i | a | o
    · have e : ((Rk.rk (Sum.inl i : BW (Fin nin) gs.length (Fin nO)) : Fin _) : ℕ) = i := rfl
      simp only [plWR, e, val_bind, ltC_val, i.isLt, decide_true, if_true, hinp]
      rfl
    · have e : ((Rk.rk (Sum.inr (Sum.inl a) : BW (Fin nin) gs.length (Fin nO)) : Fin _) : ℕ) =
          nin + a := rfl
      have h1 : ¬ (nin + (a : ℕ) < nin) := by omega
      simp only [plWR, e, val_bind, ltC_val, h1, decide_false, Bool.false_eq_true, if_false,
        subC_val, Nat.add_sub_cancel_left, a.isLt, decide_true, if_true, addN_val]
      have := houtw (Sum.inr a)
      rw [show ((Rk.rk (Sum.inr a : Fin nO ⊕ Fin gs.length) : Fin _) : ℕ) = nO + a from rfl]
        at this
      rw [this]
      rfl
    · have e : ((Rk.rk (Sum.inr (Sum.inr o) : BW (Fin nin) gs.length (Fin nO)) : Fin _) : ℕ) =
          nin + (gs.length + o) := rfl
      have h1 : ¬ (nin + (gs.length + (o : ℕ)) < nin) := by omega
      have h2 : ¬ (gs.length + (o : ℕ) < gs.length) := by omega
      simp only [plWR, e, val_bind, ltC_val, h1, h2, decide_false, Bool.false_eq_true, if_false,
        subC_val, Nat.add_sub_cancel_left]
      have := houtw (Sum.inl o)
      rw [show ((Rk.rk (Sum.inl o : Fin nO ⊕ Fin gs.length) : Fin _) : ℕ) = o from rfl] at this
      rw [this]
      rfl
  · intro o
    rw [Micro.SLP.rk_toBProg_out]
    exact houtR o

end Pload

/-! ### The three programs of a colour -/

section Progs

/-- **The counted accumulator signal of the colour test** (`Colour.accQ h b`): `0` for `b = 0`,
`2h + 1 + h + (b − 1)` otherwise. -/
def accQR (h b : ℕ) : Cnt ℕ := do
  let c ← eqN b 0
  if c then pure 0 else do
    let h₂ ← addN h h
    let a ← addN h₂ 1
    let a₂ ← addN a h
    let b₁ ← subC b 1
    addN a₂ b₁

lemma accQR_val (h b : ℕ) : (accQR h b).val = Graded.Colour.accQ h b := by
  cases b with
  | zero => simp [accQR, Graded.Colour.accQ]
  | succ b =>
    simp only [accQR, val_bind, eqN_val, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true,
      if_false, addN_val, subC_val, Graded.Colour.accQ, Nat.add_sub_cancel]
    ring

/-- **The counted gates of the colour test** (`Colour.colQGates h t`), from a counted colour
`tR` on `0, …, h − 1`: the `h` comparisons and the `AND` chain. -/
def colQGatesR (h : ℕ) (tR : ℕ → Cnt Bool) : Cnt (List (BGate ℕ)) := do
  let l₁ ← forC h fun i => do
    let a ← addN 1 i
    let x ← addN 1 h
    let b ← addN x i
    let t ← tR i
    pure (⟨a, b, !t, true, true, false⟩ : BGate ℕ)
  let l₂ ← forC h fun i => do
    let a ← accQR h i
    let h₂ ← addN h h
    let x ← addN h₂ 1
    let b ← addN x i
    pure (Micro.SLP.gAnd a b)
  appendC l₁ l₂

lemma colQGatesR_val (h : ℕ) (t : Fin h → Bool) (tR : ℕ → Cnt Bool)
    (ht : ∀ i : Fin h, (tR i).val = t i) : (colQGatesR h tR).val = Graded.Colour.colQGates h t := by
  simp only [colQGatesR, val_bind, appendC_val, forC_val, Graded.Colour.colQGates]
  rw [← RkOrd.map_val_finRange, List.map_map, List.map_map]
  congr 1
  · refine List.map_congr_left fun i _ => ?_
    simp only [addN_val, val_pure, Function.comp_apply, ht, Graded.Colour.tN,
      dif_pos i.isLt]
  · refine List.map_congr_left fun i _ => ?_
    simp only [addN_val, val_pure, Function.comp_apply, accQR_val]
    rw [show (i : ℕ) = i from rfl, ← two_mul]

lemma length_colQGatesR (h : ℕ) (tR : ℕ → Cnt Bool) : (colQGatesR h tR).val.length = 2 * h := by
  simp only [colQGatesR, val_bind, appendC_val, List.length_append, length_forC_val]
  ring

/-- **The counted gates of the branch controls** (`Colour.brGates df`): a literal list. -/
def brGatesR (df : Bool) : Cnt (List (BGate ℕ)) := litC (Graded.Colour.brGates df)

lemma brGatesR_val (df : Bool) : (brGatesR df).val = Graded.Colour.brGates df := litC_val _

/-- **The counted output signals of the branch controls** (`Colour.brOut`). -/
def brOutR (o : ℕ) : Cnt ℕ :=
  pure (match o with
    | 0 => 19
    | 1 => 23
    | 2 => 24
    | 3 => 25
    | 4 => 27
    | _ => 30)

lemma brOutR_val (o : Fin 6) : (brOutR o).val = Graded.Colour.brOut o := by
  fin_cases o <;> rfl

/-- **The counted accumulator signal of the reflection test** (`Colour.accA n b`). -/
def accAR (n b : ℕ) : Cnt ℕ := do
  let c ← eqN b 0
  if c then pure 0 else do
    let x ← addN 1 n
    let b₁ ← subC b 1
    addN x b₁

lemma accAR_val (n b : ℕ) : (accAR n b).val = Graded.Colour.accA n b := by
  cases b with
  | zero => simp [accAR, Graded.Colour.accA]
  | succ b =>
    simp only [accAR, val_bind, eqN_val, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true,
      if_false, addN_val, subC_val, Graded.Colour.accA, Nat.add_sub_cancel]

/-- **The counted gates of the reflection test** (`Colour.andGates n`). -/
def andGatesR (n : ℕ) : Cnt (List (BGate ℕ)) :=
  forC n fun i => do
    let a ← accAR n i
    let b ← addN 1 i
    pure (Micro.SLP.gAndN a b)

lemma andGatesR_val (n : ℕ) : (andGatesR n).val = Graded.Colour.andGates n := by
  simp only [andGatesR, forC_val, Graded.Colour.andGates]
  rw [← RkOrd.map_val_finRange, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [val_bind, addN_val, val_pure, Function.comp_apply, accAR_val]

end Progs

/-! ### Costs of the placed programs -/

section PloadCost

variable {Z : ℕ}

lemma plWR_cost_le (nin ng nO : ℕ) (inpR outwR : ℕ → Cnt ℕ) (r : ℕ) {ci cw : ℕ}
    (hZ : nin + ng + nO < 2 ^ Z) (hr : r < nin + ng + nO)
    (hinp : ∀ k, k < nin → (inpR k).cost ≤ ci)
    (houtw : ∀ k, k < nO + ng → (outwR k).cost ≤ cw) :
    (plWR nin ng nO inpR outwR r).cost ≤ 4 * cB Z + ci + cw := by
  simp only [plWR, cost_bind, ltC_cost, ltC_val, Level.CWg.cost_ite, subC_cost, subC_val,
    addN_cost, addN_val, decide_eq_true_eq]
  split_ifs with h1 h2
  · have := hinp r h1
    cn_bounds
    omega
  · have := houtw (nO + (r - nin)) (by omega)
    cn_bounds
    omega
  · have := houtw (r - nin - ng) (by omega)
    cn_bounds
    omega

/-- **The cost of a placed program**: the ranked gates, the length, and the compilation with the
numbering `plWR` (inputs of cost at most `ci`, outputs and work wires of cost at most `cw`,
output signals of cost at most `co`). -/
theorem ploadSLPR_cost_le (nin nO : ℕ) (gs : List (BGate ℕ)) (outR inpR outwR : ℕ → Cnt ℕ)
    {ci co cw : ℕ} (hZ : nin + gs.length + nO < 2 ^ Z)
    (hrd : ∀ g ∈ gs, g.a < 2 ^ Z ∧ g.b < 2 ^ Z)
    (hout : ∀ r, r < nO → (outR r).cost ≤ co ∧ (outR r).val < nin + gs.length)
    (hinp : ∀ k, k < nin → (inpR k).cost ≤ ci)
    (houtw : ∀ k, k < nO + gs.length → (outwR k).cost ≤ cw) :
    (ploadSLPR nin nO gs outR inpR outwR).cost ≤
      gs.length * (3 * cB Z + 1) + gs.length * cB Z + cB Z +
        (gs.length + nO + 1) * (co + 3 * (4 * cB Z + ci + cw) + 2 * cB Z + 20) := by
  simp only [ploadSLPR, cost_bind, lenC_val, addN_cost, addN_val]
  have h1 := Micro.SLP.toBProgGatesR_cost_le (Z := Z) nin gs (by omega) hrd
  have h2 := lenC_cost_le (l := gs) (Z := Z) (by omega)
  have h3 := cN_le_cB (Z := Z) (a := nin) (b := gs.length) (by omega) (by omega)
  have hlen := Micro.SLP.length_toBProgGatesR nin gs
  have h4 := BProg.compileR_cost_le (Z := Z) nin (nin + gs.length) nO
    (plWR nin gs.length nO inpR outwR) outR (Micro.SLP.toBProgGatesR nin gs).val
    (4 * cB Z + ci + cw) co (by rw [hlen]) (by omega)
    (fun g hg => by
      have := Micro.SLP.toBProgGatesR_sig_lt nin gs g hg
      exact this)
    (fun r hr => hout r hr)
    (fun r hr => plWR_cost_le nin gs.length nO inpR outwR r (by omega) (by omega) hinp houtw)
  rw [hlen] at h4
  omega

end PloadCost

/-! ### Costs of the programs -/

section ProgCost

variable {Z : ℕ}

lemma accQR_cost_le (h b : ℕ) (hZ : 3 * h + b + 2 < 2 ^ Z) : (accQR h b).cost ≤ 6 * cB Z := by
  simp only [accQR, cost_bind, eqN_cost, eqN_val, Level.CWg.cost_ite, cost_pure, addN_cost,
    addN_val, subC_cost, subC_val, decide_eq_true_eq]
  split_ifs <;> cn_bounds <;> omega

lemma accQR_lt (h b : ℕ) (hb : b ≤ h) : (accQR h b).val < 4 * h + 1 := by
  rw [accQR_val]
  cases b with
  | zero => simp [Graded.Colour.accQ]
  | succ b => simp only [Graded.Colour.accQ]; omega

lemma accAR_cost_le (n b : ℕ) (hZ : n + b + 2 < 2 ^ Z) : (accAR n b).cost ≤ 4 * cB Z := by
  simp only [accAR, cost_bind, eqN_cost, eqN_val, Level.CWg.cost_ite, cost_pure, addN_cost,
    addN_val, subC_cost, subC_val, decide_eq_true_eq]
  split_ifs <;> cn_bounds <;> omega

lemma accAR_lt (n b : ℕ) (hb : b ≤ n) : (accAR n b).val < 1 + n + n := by
  rw [accAR_val]
  cases b with
  | zero => simp [Graded.Colour.accA]
  | succ b => simp only [Graded.Colour.accA]; omega

theorem colQGatesR_cost_le (h : ℕ) (tR : ℕ → Cnt Bool) {ct : ℕ} (hZ : 4 * h + 2 < 2 ^ Z)
    (ht : ∀ i, i < h → (tR i).cost ≤ ct) :
    (colQGatesR h tR).cost ≤ h * (cB Z + (3 * cB Z + ct) + 1) + h * (cB Z + 9 * cB Z + 1) +
      (h + 1) := by
  simp only [colQGatesR, cost_bind, appendC_cost, length_forC_val]
  have h1 := forC_cost_le (Z := Z) (B := 3 * cB Z + ct) h (fun i => do
    let a ← addN 1 i
    let x ← addN 1 h
    let b ← addN x i
    let t ← tR i
    pure (⟨a, b, !t, true, true, false⟩ : BGate ℕ)) (by omega) fun i hi => by
      simp only [cost_bind, addN_cost, addN_val, cost_pure]
      have := ht i hi
      cn_bounds
      omega
  have h2 := forC_cost_le (Z := Z) (B := 9 * cB Z) h (fun i => do
    let a ← accQR h i
    let h₂ ← addN h h
    let x ← addN h₂ 1
    let b ← addN x i
    pure (Micro.SLP.gAnd a b)) (by omega) fun i hi => by
      simp only [cost_bind, addN_cost, addN_val, cost_pure]
      have := accQR_cost_le (Z := Z) h i (by omega)
      cn_bounds
      omega
  omega

lemma colQGatesR_sig (h : ℕ) (tR : ℕ → Cnt Bool) :
    ∀ g ∈ (colQGatesR h tR).val, g.a < 4 * h + 2 ∧ g.b < 4 * h + 2 := by
  intro g hg
  simp only [colQGatesR, val_bind, appendC_val, forC_val, List.mem_append, List.mem_map,
    List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp only [addN_val, val_pure]
    have := i.isLt
    omega
  · simp only [addN_val, val_pure, Micro.SLP.gAnd]
    have := i.isLt
    have := accQR_lt h i (by omega)
    omega

theorem andGatesR_cost_le (n : ℕ) (hZ : 2 * n + 2 < 2 ^ Z) :
    (andGatesR n).cost ≤ n * (cB Z + 5 * cB Z + 1) :=
  forC_cost_le (Z := Z) n _ (by omega) fun i hi => by
    simp only [cost_bind, addN_cost, addN_val, cost_pure]
    have := accAR_cost_le (Z := Z) n i (by omega)
    cn_bounds
    omega

lemma andGatesR_sig (n : ℕ) :
    ∀ g ∈ (andGatesR n).val, g.a < 2 * n + 2 ∧ g.b < 2 * n + 2 := by
  intro g hg
  simp only [andGatesR, forC_val, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨i, rfl⟩ := hg
  simp only [val_bind, addN_val, val_pure, Micro.SLP.gAndN]
  have := i.isLt
  have := accAR_lt n i (by omega)
  omega

lemma length_andGatesR (n : ℕ) : (andGatesR n).val.length = n := by
  simp [andGatesR, length_forC_val]

lemma brGatesR_sig (df : Bool) : ∀ g ∈ (brGatesR df).val, g.a < 32 ∧ g.b < 32 := by
  rw [brGatesR_val]
  cases df <;> decide

lemma length_brGatesR (df : Bool) : (brGatesR df).val.length = 23 := by
  rw [brGatesR_val]; rfl

lemma brOutR_lt (o : ℕ) : (brOutR o).val < 31 := by
  simp only [brOutR, val_pure]
  split <;> omega

end ProgCost

end Colour

/-! ### The gate lists of one colour operation -/

namespace Level

namespace CWg

section Lists

variable (O : CWgO) (wR : ℕ → Cnt ℕ)

/-- **The counted mode wires of the call** (`CWg.muG`): `(e ∧ g, e ∧ ¬g)`. -/
def muGR : Cnt (List (Gate ℕ)) := do
  let e ← numC wR (enCR O)
  let g ← numC wR (gCR O)
  let m₀ ← numC wR (muCR O 0)
  let m₁ ← numC wR (muCR O 1)
  litC [Gate.toffoli e g m₀, Gate.x g, Gate.toffoli e g m₁, Gate.x g]

/-- **The counted grade flip** (`CWg.flipG`). -/
def flipGR : Cnt (List (Gate ℕ)) := do
  let e ← numC wR (enCR O)
  let g ← numC wR (gCR O)
  litC [Gate.cnot e g]

/-- **The counted sector sign before the call** (`CWg.czA`). -/
def czAR : Cnt (List (Gate ℕ)) := do
  let o ← numC wR (outCR O 1)
  let g ← numC wR (gCR O)
  litC [Gate.cz o g]

/-- **The counted sector sign after the call, the flag flip and the two phases**
(`CWg.tailG`). -/
def tailGR : Cnt (List (Gate ℕ)) := do
  let o₂ ← numC wR (outCR O 2)
  let o₃ ← numC wR (outCR O 3)
  let o₄ ← numC wR (outCR O 4)
  let o₅ ← numC wR (outCR O 5)
  let g ← numC wR (gCR O)
  let fl ← numC wR (flagCR O)
  litC [Gate.cz o₂ g, Gate.cnot o₃ fl, Gate.s o₄, Gate.z o₅]

/-- **The counted enabled sign** (`CWg.signL`). -/
def signLR : Cnt (List (Gate ℕ)) := do
  let e ← numC wR (mdCR O 1)
  litC [Gate.z e]

/-- **The counted coin Hadamards** (`CWg.coinH`). -/
def coinHR : Cnt (List (Gate ℕ)) := do
  let c₀ ← numC wR (gNR O 0)
  let c₁ ← numC wR (gNR O 1)
  litC [Gate.h c₀, Gate.h c₁]

/-- **The counted colour test** (`CWg.colL t`), loaded into its register. -/
def colLR (tR : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let gs ← Colour.colQGatesR O.h tR
  let acc ← Colour.accQR O.h O.h
  let h₂ ← addN O.h O.h
  let nin ← addN h₂ 1
  Colour.ploadSLPR nin 1 gs (fun _ => pure acc) (fun k => numC wR (inpColR O k))
    (fun r => numC wR (l2WR O r))

/-- **The counted branch controls** (`CWg.L1 df`), loaded into their register. -/
def L1R (df : Bool) : Cnt (List (Gate ℕ)) := do
  let gs ← Colour.brGatesR df
  Colour.ploadSLPR 8 6 gs Colour.brOutR (fun k => numC wR (inpBR O k))
    (fun r => numC wR (l1WR O r))

/-- **The counted reflection test** (`CWg.L3`), loaded into its register. -/
def L3R : Cnt (List (Gate ℕ)) := do
  let gs ← Colour.andGatesR O.wn
  let acc ← Colour.accAR O.wn O.wn
  let nin ← addN 1 O.wn
  Colour.ploadSLPR nin 1 gs (fun _ => pure acc) (fun k => numC wR (inpRR O k))
    (fun r => numC wR (l3WR O r))

/-- **The counted controlled clean reflection** (`CWg.reflL`). -/
def reflLR : Cnt (List (Gate ℕ)) := do
  let l ← L3R O wR
  let z ← numC wR (l3CR O 0)
  let r ← reverseC l
  let lz ← appendC l [Gate.z z]
  appendC lz r

/-- The number of the wire of rank `x` of the selected-child space (`CWg.qC`). -/
def xqR (x : ℕ) : Cnt ℕ := numC wR (qCR O x)

/-- **The counted preparation of `Q_t`** (`CWg.prepL t`): `prepGatesQ t` (CNOTs from the group
bits of `p` onto those of `r`, `X^t` on the group bits of `r`, Hadamards on the intra-group bits
of `r`) and the controlled swap `cswapG` of the two address registers on the grade, on the
selected-child space (ranks in `XQ`: `r` at `rk v`, the grade at `|WQ|`, `p` at
`|WQ| + 1 + rk v`). -/
def prepLR (tR : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let wq ← addN O.hj O.nCW
  let wq₁ ← addN wq 1
  let l₁ ← cxRegR O.h (fun i => do let x ← addN wq₁ i; xqR O wR x) (fun i => xqR O wR i)
  let l₂ ← xRegR O.h (fun i => xqR O wR i) tR
  let jj ← subC O.hj O.h
  let l₃ ← hRegR jj (fun i => do let x ← addN O.h i; xqR O wR x)
  let g ← xqR O wR wq
  let rs ← Gen.rangeC O.hj
  let ps ← mapC (fun r => do
    let x ← addN wq₁ r
    let a ← xqR O wR x
    let b ← xqR O wR r
    pure (a, b)) rs
  let l₄ ← Node.cswapLRL g ps
  let x₁ ← appendC l₁ l₂
  let x₂ ← appendC x₁ l₃
  appendC x₂ l₄

/-- **The counted gates before the call of the child** (`CWg.childPre t`). -/
def childPreR (tR : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let a ← colLR O wR tR
  let b ← muGR O wR
  appendC a b

/-- **The counted gates after the call of the child** (`CWg.childPost t`). -/
def childPostR (tR : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let m ← muGR O wR
  let mr ← reverseC m
  let fl ← flipGR O wR
  let c ← colLR O wR tR
  let cr ← reverseC c
  let x ← appendC mr fl
  appendC x cr

/-- **The counted gates of the middle before the call** (`CWg.preMid df t`). -/
def preMidR (df : Bool) (tR : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let a ← L1R O wR df
  let b ← czAR O wR
  let c ← childPreR O wR tR
  let x ← appendC a b
  appendC x c

/-- **The counted gates of the middle after the call** (`CWg.postMid df t`). -/
def postMidR (df : Bool) (tR : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let a ← childPostR O wR tR
  let b ← tailGR O wR
  let c ← L1R O wR df
  let cr ← reverseC c
  let x ← appendC a b
  appendC x cr

/-- **The counted gates of one execution before the call** (`CWg.execPre df t`). -/
def execPreR (df : Bool) (tR : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let a ← coinHR O wR
  let b ← prepLR O wR tR
  let c ← preMidR O wR df tR
  let x ← appendC a b
  appendC x c

/-- **The counted gates of one execution after the call** (`CWg.execPost df t`). -/
def execPostR (df : Bool) (tR : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let a ← postMidR O wR df tR
  let b ← prepLR O wR tR
  let br ← reverseC b
  let c ← coinHR O wR
  let x ← appendC a br
  appendC x c

/-- **The counted gates of call `d` before its placed call** (`CWg.preC t d`). -/
def preCR (tR : ℕ → Cnt Bool) : ℕ → Cnt (List (Gate ℕ))
  | 0 => execPreR O wR false tR
  | 1 => do
    let r ← reflLR O wR
    let e ← execPreR O wR true tR
    appendC r e
  | _ => do
    let r ← reflLR O wR
    let e ← execPreR O wR false tR
    appendC r e

/-- **The counted gates of call `d` after its placed call** (`CWg.postC t d`). -/
def postCR (tR : ℕ → Cnt Bool) : ℕ → Cnt (List (Gate ℕ))
  | 0 => execPostR O wR false tR
  | 1 => execPostR O wR true tR
  | _ => do
    let e ← execPostR O wR false tR
    let s ← signLR O wR
    appendC e s

end Lists

section Val

variable (Ro : Type) [Rk Ro] (h j : ℕ) (CW CD Sc : Type) [Rk CW] [Rk CD] [Rk Sc]
  (nb wr n1 n2 n3 : ℕ)

theorem muGR_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) :
    (muGR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)) wR).val =
      (Graded.Level.CWg.muG Ro h j CW CD Sc nb wr n1 n3).map (Gate.map f) := by
  have e1 : (numC wR (enCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)))).val =
      f (Graded.Level.CWg.enC Ro h j CW CD Sc nb wr n1 n3) :=
    numC_val hw (enCR_val Ro h j CW CD Sc nb wr n1 n3)
  have e2 : (numC wR (gCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)))).val =
      f (Graded.Level.CWg.gC Ro h j CW CD Sc nb wr n1 (2 * h) n3) :=
    numC_val hw (gCR_val Ro h j CW CD Sc nb wr n1 (2 * h) n3)
  have e3 : (numC wR (muCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)) 0)).val =
      f (Graded.Level.CWg.muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 0) :=
    numC_val hw (muCR_val Ro h j CW CD Sc nb wr n1 (2 * h) n3 0)
  have e4 : (numC wR (muCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)) 1)).val =
      f (Graded.Level.CWg.muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 1) :=
    numC_val hw (muCR_val Ro h j CW CD Sc nb wr n1 (2 * h) n3 1)
  simp only [muGR, val_bind, litC_val, e1, e2, e3, e4]
  rfl

theorem flipGR_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) :
    (flipGR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)) wR).val =
      (Graded.Level.CWg.flipG Ro h j CW CD Sc nb wr n1 n3).map (Gate.map f) := by
  have e1 : (numC wR (enCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)))).val =
      f (Graded.Level.CWg.enC Ro h j CW CD Sc nb wr n1 n3) :=
    numC_val hw (enCR_val Ro h j CW CD Sc nb wr n1 n3)
  have e2 : (numC wR (gCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)))).val =
      f (Graded.Level.CWg.gC Ro h j CW CD Sc nb wr n1 (2 * h) n3) :=
    numC_val hw (gCR_val Ro h j CW CD Sc nb wr n1 (2 * h) n3)
  simp only [flipGR, val_bind, litC_val, e1, e2]
  rfl

theorem czAR_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) :
    (czAR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) wR).val =
      (Graded.Level.CWg.czA Ro h j CW CD Sc nb wr n3).map (Gate.map f) := by
  have e1 : (numC wR (outCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) 1)).val =
      f (Graded.Level.CWg.outC Ro h j CW CD Sc nb wr n3 1) :=
    numC_val hw (outCR_val Ro h j CW CD Sc nb wr n3 1)
  have e2 : (numC wR (gCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)))).val =
      f (Graded.Level.CWg.gC Ro h j CW CD Sc nb wr 23 (2 * h) n3) :=
    numC_val hw (gCR_val Ro h j CW CD Sc nb wr 23 (2 * h) n3)
  simp only [czAR, val_bind, litC_val, e1, e2]
  rfl

theorem tailGR_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) :
    (tailGR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) wR).val =
      (Graded.Level.CWg.tailG Ro h j CW CD Sc nb wr n3).map (Gate.map f) := by
  have e2 : (numC wR (outCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) 2)).val =
      f (Graded.Level.CWg.outC Ro h j CW CD Sc nb wr n3 2) :=
    numC_val hw (outCR_val Ro h j CW CD Sc nb wr n3 2)
  have e3 : (numC wR (outCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) 3)).val =
      f (Graded.Level.CWg.outC Ro h j CW CD Sc nb wr n3 3) :=
    numC_val hw (outCR_val Ro h j CW CD Sc nb wr n3 3)
  have e4 : (numC wR (outCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) 4)).val =
      f (Graded.Level.CWg.outC Ro h j CW CD Sc nb wr n3 4) :=
    numC_val hw (outCR_val Ro h j CW CD Sc nb wr n3 4)
  have e5 : (numC wR (outCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) 5)).val =
      f (Graded.Level.CWg.outC Ro h j CW CD Sc nb wr n3 5) :=
    numC_val hw (outCR_val Ro h j CW CD Sc nb wr n3 5)
  have eg : (numC wR (gCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)))).val =
      f (Graded.Level.CWg.gC Ro h j CW CD Sc nb wr 23 (2 * h) n3) :=
    numC_val hw (gCR_val Ro h j CW CD Sc nb wr 23 (2 * h) n3)
  have ef : (numC wR (flagCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)))).val =
      f (Graded.Level.CWg.flagC Ro h j CW CD Sc nb wr 23 (2 * h) n3) :=
    numC_val hw (flagCR_val Ro h j CW CD Sc nb wr 23 (2 * h) n3)
  simp only [tailGR, val_bind, litC_val, e2, e3, e4, e5, eg, ef]
  rfl

theorem signLR_val [Fintype CW]
    (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW) → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) :
    (signLR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW)))
      wR).val = (Graded.Level.CWg.signL Ro h j CW CD Sc nb wr).map (Gate.map f) := by
  have e1 : (numC wR (mdCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h)
      (Graded.Level.nWg h j CW))) 1)).val =
      f (Graded.Level.CWg.mdC Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW) 1) :=
    numC_val hw (mdCR_val Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW) 1)
  simp only [signLR, val_bind, litC_val, e1]
  rfl

theorem coinHR_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr n1 n2 n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) :
    (coinHR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3)) wR).val =
      (Graded.Level.CWg.coinH Ro h j CW CD Sc nb wr n1 n2 n3).map (Gate.map f) := by
  have e0 : (numC wR (gNR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3)) 0)).val =
      f (Graded.Level.CWg.gN Ro h j CW CD Sc nb wr n1 n2 n3 (.inl 0)) :=
    numC_val hw (gNR_val Ro h j CW CD Sc nb wr n1 n2 n3 (.inl 0))
  have e1 : (numC wR (gNR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3)) 1)).val =
      f (Graded.Level.CWg.gN Ro h j CW CD Sc nb wr n1 n2 n3 (.inl 1)) :=
    numC_val hw (gNR_val Ro h j CW CD Sc nb wr n1 n2 n3 (.inl 1))
  simp only [coinHR, val_bind, litC_val, e0, e1]
  rfl

theorem colLR_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) (t : Fin h → Bool)
    (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i) :
    (colLR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)) wR tR).val =
      (Graded.Level.CWg.colL Ro h j CW CD Sc nb wr n1 n3 t).map (Gate.map f) := by
  have eh : (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)).h = h := rfl
  simp only [colLR, val_bind, eh, Colour.colQGatesR_val h t tR ht, addN_val, ← two_mul]
  exact Colour.ploadSLPR_val f (2 * h + 1) 1 (Graded.Colour.colQGates h t)
    (fun _ => Graded.Colour.accQ h h) _ _ _ _ _ _
    (fun k => numC_val hw (inpColR_val Ro h j CW CD Sc nb wr n1 n3 k))
    (fun v => numC_val hw (l2WR_val Ro h j CW CD Sc nb wr n1 n3 t v))
    (fun _ => Colour.accQR_val h h)

theorem L1R_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) (df : Bool) :
    (L1R (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) wR df).val =
      (Graded.Level.CWg.L1 Ro h j CW CD Sc nb wr n3 df).map (Gate.map f) := by
  simp only [L1R, val_bind, Colour.brGatesR_val]
  exact Colour.ploadSLPR_val f 8 6 (Graded.Colour.brGates df) Graded.Colour.brOut _ _ _ _ _ _
    (fun k => numC_val hw (inpBR_val Ro h j CW CD Sc nb wr n3 k))
    (fun v => numC_val hw (l1WR_val Ro h j CW CD Sc nb wr n3 df v))
    Colour.brOutR_val

lemma wn_eq_nWg [Fintype CW] (n1 n2 n3 : ℕ) :
    (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3)).wn = Graded.Level.nWg h j CW := by
  show 3 + (h + j + Rk.card CW) = Fintype.card (Prog.WN h j CW)
  rw [← Rk.card_eq_fintypeCard]
  show _ = 2 + (1 + ((h + j) + Rk.card CW))
  omega

theorem L3R_val [Fintype CW] [DecidableEq CW]
    (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW) → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) :
    (L3R (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW)))
      wR).val = (Graded.Level.CWg.L3 Ro h j CW CD Sc nb wr).map (Gate.map f) := by
  simp only [L3R, val_bind, wn_eq_nWg, Colour.andGatesR_val, addN_val]
  exact Colour.ploadSLPR_val f (1 + Graded.Level.nWg h j CW) 1
    (Graded.Colour.andGates (Graded.Level.nWg h j CW))
    (fun _ => Graded.Colour.accA (Graded.Level.nWg h j CW) (Graded.Level.nWg h j CW)) _ _ _ _ _ _
    (fun k => numC_val hw (inpRR_val Ro h j CW CD Sc nb wr k))
    (fun v => numC_val hw (l3WR_val Ro h j CW CD Sc nb wr v))
    (fun _ => Colour.accAR_val _ _)

theorem reflLR_val [Fintype CW] [DecidableEq CW]
    (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW) → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) :
    (reflLR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW)))
      wR).val = (Graded.Level.CWg.reflL Ro h j CW CD Sc nb wr).map (Gate.map f) := by
  have e1 : (numC wR (l3CR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h)
      (Graded.Level.nWg h j CW))) 0)).val =
      f (Graded.Level.CWg.l3C Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW)
        (.inl 0)) :=
    numC_val hw (l3CR_val Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW) (.inl 0))
  simp only [reflLR, val_bind, appendC_val, reverseC_val, e1,
    L3R_val Ro h j CW CD Sc nb wr f wR hw, Graded.Level.CWg.reflL, List.map_append,
    List.map_reverse]
  rfl

theorem prepLR_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr n1 n2 n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) (t : Fin h → Bool)
    (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i) :
    (prepLR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3)) wR tR).val =
      (Graded.Level.CWg.prepL Ro h j CW CD Sc nb wr n1 n2 n3 t).map (Gate.map f) := by
  set O := CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3) with hO
  have hx : ∀ x : Prog.XQ h j CW CD, (xqR O wR (Rk.rk x)).val =
      f (Graded.Level.CWg.qC (Ro := Ro) (Sc := Sc) (nb := nb) (wr := wr) (n1 := n1) (n2 := n2)
        (n3 := n3) x) :=
    fun x => numC_val hw (qCR_val Ro h j CW CD Sc nb wr n1 n2 n3 x)
  have ewq : O.hj + O.nCW = h + j + Rk.card CW := rfl
  have hpW : ∀ v : Prog.FW h j, ((Rk.rk (Prog.pW v : Prog.XQ h j CW CD) : Fin _) : ℕ) =
      h + j + Rk.card CW + 1 + Rk.rk v := by
    intro v
    show (h + j + Rk.card CW) + (1 + Rk.rk v) = _
    omega
  have ej : O.hj - h = j := by show h + j - h = j; omega
  have eh : O.h = h := rfl
  simp only [prepLR, val_bind, addN_val, subC_val, appendC_val, ewq, ej, eh]
  rw [Graded.Level.CWg.prepL, map_gate_map, Prog.prepGatesQ]
  simp only [List.map_append]
  congr 1
  congr 1
  · congr 1
    · refine cxRegR_val (f ∘ Graded.Level.CWg.qC) Prog.pG Prog.rG _ _ (fun i => ?_) (fun i => ?_)
      · have e : ((Rk.rk (Prog.pG i : Prog.XQ h j CW CD) : Fin _) : ℕ) =
            h + j + Rk.card CW + 1 + i := hpW (Sum.inl i)
        have := hx (Prog.pG i)
        rw [e] at this
        exact this
      · exact hx (Prog.rG i)
    · exact xRegR_val (f ∘ Graded.Level.CWg.qC) Prog.rG t _ _ (fun i => hx (Prog.rG i)) ht
  · refine hRegR_val (f ∘ Graded.Level.CWg.qC) Prog.rI _ (fun i => ?_)
    have := hx (Prog.rI i)
    exact this
  · rw [show (xqR O wR (h + j + Rk.card CW)).val = (f ∘ Graded.Level.CWg.qC) Prog.gW from
      hx Prog.gW]
    rw [mapC_val, rangeC_val', show O.hj = Rk.card (Prog.FW h j) from rfl, ← map_rk_univL,
      List.map_map, Graded.Node.cswapG, ← Node.cswapLRL_val, List.map_map, Ext.univL]
    congr 2
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_apply, val_bind, addN_val, val_pure]
    rw [← hpW v, hx]
    exact congrArg (Prod.mk _) (hx (Prog.rW v))

theorem childPreR_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) (t : Fin h → Bool)
    (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i) :
    (childPreR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)) wR tR).val =
      (Graded.Level.CWg.childPre Ro h j CW CD Sc nb wr n1 n3 t).map (Gate.map f) := by
  simp only [childPreR, val_bind, appendC_val,
    colLR_val Ro h j CW CD Sc nb wr n1 n3 f wR hw t tR ht,
    muGR_val Ro h j CW CD Sc nb wr n1 n3 f wR hw, Graded.Level.CWg.childPre, List.map_append]

theorem childPostR_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) (t : Fin h → Bool)
    (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i) :
    (childPostR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)) wR tR).val =
      (Graded.Level.CWg.childPost Ro h j CW CD Sc nb wr n1 n3 t).map (Gate.map f) := by
  simp only [childPostR, val_bind, appendC_val, reverseC_val,
    colLR_val Ro h j CW CD Sc nb wr n1 n3 f wR hw t tR ht,
    muGR_val Ro h j CW CD Sc nb wr n1 n3 f wR hw, flipGR_val Ro h j CW CD Sc nb wr n1 n3 f wR hw,
    Graded.Level.CWg.childPost, List.map_append, List.map_reverse]

theorem preMidR_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) (df : Bool) (t : Fin h → Bool)
    (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i) :
    (preMidR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) wR df tR).val =
      (Graded.Level.CWg.preMid Ro h j CW CD Sc nb wr n3 df t).map (Gate.map f) := by
  simp only [preMidR, val_bind, appendC_val, L1R_val Ro h j CW CD Sc nb wr n3 f wR hw df,
    czAR_val Ro h j CW CD Sc nb wr n3 f wR hw,
    childPreR_val Ro h j CW CD Sc nb wr 23 n3 f wR hw t tR ht,
    Graded.Level.CWg.preMid, List.map_append]

theorem postMidR_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) (df : Bool) (t : Fin h → Bool)
    (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i) :
    (postMidR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) wR df tR).val =
      (Graded.Level.CWg.postMid Ro h j CW CD Sc nb wr n3 df t).map (Gate.map f) := by
  simp only [postMidR, val_bind, appendC_val, reverseC_val,
    L1R_val Ro h j CW CD Sc nb wr n3 f wR hw df, tailGR_val Ro h j CW CD Sc nb wr n3 f wR hw,
    childPostR_val Ro h j CW CD Sc nb wr 23 n3 f wR hw t tR ht,
    Graded.Level.CWg.postMid, List.map_append, List.map_reverse]

theorem execPreR_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) (df : Bool) (t : Fin h → Bool)
    (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i) :
    (execPreR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) wR df tR).val =
      (Graded.Level.CWg.execPre Ro h j CW CD Sc nb wr n3 df t).map (Gate.map f) := by
  simp only [execPreR, val_bind, appendC_val,
    coinHR_val Ro h j CW CD Sc nb wr 23 (2 * h) n3 f wR hw,
    prepLR_val Ro h j CW CD Sc nb wr 23 (2 * h) n3 f wR hw t tR ht,
    preMidR_val Ro h j CW CD Sc nb wr n3 f wR hw df t tR ht,
    Graded.Level.CWg.execPre, List.map_append]

theorem execPostR_val (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3 → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) (df : Bool) (t : Fin h → Bool)
    (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i) :
    (execPostR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) wR df tR).val =
      (Graded.Level.CWg.execPost Ro h j CW CD Sc nb wr n3 df t).map (Gate.map f) := by
  simp only [execPostR, val_bind, appendC_val, reverseC_val,
    coinHR_val Ro h j CW CD Sc nb wr 23 (2 * h) n3 f wR hw,
    prepLR_val Ro h j CW CD Sc nb wr 23 (2 * h) n3 f wR hw t tR ht,
    postMidR_val Ro h j CW CD Sc nb wr n3 f wR hw df t tR ht,
    Graded.Level.CWg.execPost, List.map_append, List.map_reverse]

theorem preCR_val [Fintype CW] [DecidableEq CW]
    (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW) → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) (t : Fin h → Bool)
    (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i) (d : Fin 3) :
    (preCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW))) wR
      tR d).val = (Graded.Level.CWg.preC Ro h j CW CD Sc nb wr t d).map (Gate.map f) := by
  fin_cases d
  · exact execPreR_val Ro h j CW CD Sc nb wr _ f wR hw false t tR ht
  · simp only [preCR, val_bind, appendC_val, reflLR_val Ro h j CW CD Sc nb wr f wR hw,
      execPreR_val Ro h j CW CD Sc nb wr _ f wR hw true t tR ht, Graded.Level.CWg.preC,
      List.map_append]
  · simp only [preCR, val_bind, appendC_val, reflLR_val Ro h j CW CD Sc nb wr f wR hw,
      execPreR_val Ro h j CW CD Sc nb wr _ f wR hw false t tR ht, Graded.Level.CWg.preC,
      List.map_append]

theorem postCR_val [Fintype CW] [DecidableEq CW]
    (f : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW) → ℕ)
    (wR : ℕ → Cnt ℕ) (hw : ∀ v, (wR (Rk.rk v)).val = f v) (t : Fin h → Bool)
    (tR : ℕ → Cnt Bool) (ht : ∀ i : Fin h, (tR i).val = t i) (d : Fin 3) :
    (postCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW))) wR
      tR d).val = (Graded.Level.CWg.postC Ro h j CW CD Sc nb wr t d).map (Gate.map f) := by
  fin_cases d
  · exact execPostR_val Ro h j CW CD Sc nb wr _ f wR hw false t tR ht
  · exact execPostR_val Ro h j CW CD Sc nb wr _ f wR hw true t tR ht
  · simp only [postCR, val_bind, appendC_val, signLR_val Ro h j CW CD Sc nb wr f wR hw,
      execPostR_val Ro h j CW CD Sc nb wr _ f wR hw false t tR ht, Graded.Level.CWg.postC,
      List.map_append]

end Val

/-! ### Lengths and costs -/

section Cost

variable {Z : ℕ} {P : CWgN} {O : CWgO} {wR : ℕ → Cnt ℕ} {cw : ℕ}

lemma numC_cost_le' {M : ℕ} (hwc : ∀ r, r < M → (wR r).cost ≤ cw) {rR : Cnt ℕ} {k : ℕ}
    (hk : rR.cost ≤ k) (hv : rR.val < M) : (numC wR rR).cost ≤ k + cw := by
  rw [numC_cost]
  have := hwc _ hv
  omega

lemma length_ploadSLPR_le (nin nO : ℕ) (gs : List (BGate ℕ)) (outR inpR outwR : ℕ → Cnt ℕ) :
    (Colour.ploadSLPR nin nO gs outR inpR outwR).val.length ≤ 8 * gs.length + nO := by
  simp only [Colour.ploadSLPR, val_bind]
  have := BProg.length_compileR_le nin (nin + (lenC gs).val) nO
    (Colour.plWR nin (lenC gs).val nO inpR outwR) outR (Micro.SLP.toBProgGatesR nin gs).val
  rw [Micro.SLP.length_toBProgGatesR] at this
  simpa using this

theorem muGR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) : (muGR O wR).cost ≤ 4 * (cB Z + cw + 1) := by
  simp only [muGR, cost_bind, litC_cost, List.length_cons, List.length_nil]
  have e1 := numC_cost_le' hwc (k := 0) (by simp [enCR]) (enCR_lt hO)
  have e2 := numC_cost_le' hwc (k := 0) (by simp [gCR]) (gCR_lt hO)
  have e3 := numC_cost_le' hwc (muCR_cost_le hO hP 0 (by norm_num)) (muCR_lt hO 0 (by norm_num))
  have e4 := numC_cost_le' hwc (muCR_cost_le hO hP 1 (by norm_num)) (muCR_lt hO 1 (by norm_num))
  omega

theorem flipGR_cost_le (hO : O = CWgO.ofN P) (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) :
    (flipGR O wR).cost ≤ 2 * (cB Z + cw + 1) := by
  simp only [flipGR, cost_bind, litC_cost, List.length_cons, List.length_nil]
  have e1 := numC_cost_le' hwc (k := 0) (by simp [enCR]) (enCR_lt hO)
  have e2 := numC_cost_le' hwc (k := 0) (by simp [gCR]) (gCR_lt hO)
  omega

theorem czAR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) : (czAR O wR).cost ≤ 2 * (cB Z + cw + 1) := by
  simp only [czAR, cost_bind, litC_cost, List.length_cons, List.length_nil]
  have e1 := numC_cost_le' hwc (outCR_cost_le hO hP 1 (by norm_num)) (outCR_lt hO 1 (by norm_num))
  have e2 := numC_cost_le' hwc (k := 0) (by simp [gCR]) (gCR_lt hO)
  omega

theorem tailGR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) : (tailGR O wR).cost ≤ 6 * (cB Z + cw + 1) := by
  simp only [tailGR, cost_bind, litC_cost, List.length_cons, List.length_nil]
  have e2 := numC_cost_le' hwc (outCR_cost_le hO hP 2 (by norm_num)) (outCR_lt hO 2 (by norm_num))
  have e3 := numC_cost_le' hwc (outCR_cost_le hO hP 3 (by norm_num)) (outCR_lt hO 3 (by norm_num))
  have e4 := numC_cost_le' hwc (outCR_cost_le hO hP 4 (by norm_num)) (outCR_lt hO 4 (by norm_num))
  have e5 := numC_cost_le' hwc (outCR_cost_le hO hP 5 (by norm_num)) (outCR_lt hO 5 (by norm_num))
  have eg := numC_cost_le' hwc (k := 0) (by simp [gCR]) (gCR_lt hO)
  have ef := numC_cost_le' hwc (flagCR_cost_le hO hP) (flagCR_lt hO)
  omega

theorem signLR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) : (signLR O wR).cost ≤ cB Z + cw + 1 := by
  simp only [signLR, cost_bind, litC_cost, List.length_cons, List.length_nil]
  have e1 := numC_cost_le' hwc (mdCR_cost_le hO hP 1 (by norm_num)) (mdCR_lt hO 1 (by norm_num))
  omega

theorem coinHR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) : (coinHR O wR).cost ≤ 2 * (cB Z + cw + 1) := by
  simp only [coinHR, cost_bind, litC_cost, List.length_cons, List.length_nil]
  have hwn : 2 < P.wn + P.dq := by simp only [CWgN.wn]; omega
  have e0 := numC_cost_le' hwc (gNR_cost_le hO hP 0 (by omega)) (gNR_lt hO 0 (by omega))
  have e1 := numC_cost_le' hwc (gNR_cost_le hO hP 1 (by omega)) (gNR_lt hO 1 (by omega))
  omega


theorem colLR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (hn2 : P.n2 = 2 * P.h)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) (tR : ℕ → Cnt Bool) {ct : ℕ}
    (ht : ∀ i, i < P.h → (tR i).cost ≤ ct) :
    (colLR O wR tR).cost ≤ (P.h + 1) * (100 * cB Z + 12 * cw + ct + 50) := by
  have eh : O.h = P.h := by subst hO; rfl
  have s1 : 4 * P.h + 2 < 2 ^ Z := by
    simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP; omega
  simp only [colLR, cost_bind, addN_cost, addN_val, eh]
  have c1 := Colour.colQGatesR_cost_le (Z := Z) P.h tR (by omega) ht
  have c2 := Colour.accQR_cost_le (Z := Z) P.h P.h (by omega)
  have c3 := cN_le_cB (Z := Z) (a := P.h) (b := P.h) (by omega) (by omega)
  have c4 := cN_le_cB (Z := Z) (a := P.h + P.h) (b := 1) (by omega) (by omega)
  have hlen := Colour.length_colQGatesR P.h tR
  have c5 := Colour.ploadSLPR_cost_le (Z := Z) (P.h + P.h + 1) 1 (Colour.colQGatesR P.h tR).val
    (fun _ => pure (Colour.accQR P.h P.h).val) (fun k => numC wR (inpColR O k))
    (fun r => numC wR (l2WR O r)) (ci := 5 * cB Z + cw) (co := 0) (cw := cB Z + cw)
    (by rw [hlen]; omega)
    (fun g hg => by have := Colour.colQGatesR_sig P.h tR g hg; omega)
    (fun r _ => ⟨by simp, by
      simp only [val_pure, hlen]
      have := Colour.accQR_lt P.h P.h le_rfl
      omega⟩)
    (fun k hk => numC_cost_le' hwc (inpColR_cost_le hO hP k (by omega))
      (inpColR_lt hO k (by omega)))
    (fun k hk => numC_cost_le' hwc (l2WR_cost_le hO hP k (by rw [hlen] at hk; omega))
      (l2WR_lt hO k (by rw [hlen] at hk; omega)))
  rw [hlen] at c5
  generalize cB Z = B at *
  nlinarith [Nat.zero_le (P.h * B), Nat.zero_le (P.h * cw), Nat.zero_le (P.h * ct)]

theorem length_colLR_le (O : CWgO) (wR : ℕ → Cnt ℕ) (tR : ℕ → Cnt Bool) :
    (colLR O wR tR).val.length ≤ 16 * O.h + 1 := by
  simp only [colLR, val_bind]
  have := length_ploadSLPR_le (addN (addN O.h O.h).val 1).val 1 (Colour.colQGatesR O.h tR).val
    (fun _ => pure (Colour.accQR O.h O.h).val) (fun k => numC wR (inpColR O k))
    (fun r => numC wR (l2WR O r))
  rw [Colour.length_colQGatesR] at this
  omega

theorem L1R_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (hn1 : P.n1 = 23)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) (df : Bool) :
    (L1R O wR df).cost ≤ 1200 * (cB Z + cw + 1) := by
  have hc : 40 ≤ P.card ∧ P.card < 2 ^ Z := by
    simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP ⊢; omega
  simp only [L1R, cost_bind]
  have hb : (Colour.brGatesR df).cost = 23 := by
    simp only [Colour.brGatesR, litC_cost]; rfl
  have hlen := Colour.length_brGatesR df
  have c5 := Colour.ploadSLPR_cost_le (Z := Z) 8 6 (Colour.brGatesR df).val Colour.brOutR
    (fun k => numC wR (inpBR O k)) (fun r => numC wR (l1WR O r)) (ci := 5 * cB Z + cw) (co := 0)
    (cw := cB Z + cw) (by rw [hlen]; omega)
    (fun g hg => by have := Colour.brGatesR_sig df g hg; omega)
    (fun r _ => ⟨by simp [Colour.brOutR], by
      have := Colour.brOutR_lt r
      rw [hlen]; omega⟩)
    (fun k hk => numC_cost_le' hwc (inpBR_cost_le hO hP k hk) (inpBR_lt hO k hk))
    (fun k hk => numC_cost_le' hwc (l1WR_cost_le hO hP k (by rw [hlen] at hk; omega))
      (l1WR_lt hO k (by rw [hlen] at hk; omega)))
  rw [hlen] at c5
  omega

theorem length_L1R_le (O : CWgO) (wR : ℕ → Cnt ℕ) (df : Bool) :
    (L1R O wR df).val.length ≤ 190 := by
  simp only [L1R, val_bind]
  have := length_ploadSLPR_le 8 6 (Colour.brGatesR df).val Colour.brOutR
    (fun k => numC wR (inpBR O k)) (fun r => numC wR (l1WR O r))
  rw [Colour.length_brGatesR] at this
  omega

theorem L3R_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (hn3 : P.n3 = P.wn)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) :
    (L3R O wR).cost ≤ (P.wn + 1) * (100 * cB Z + 12 * cw + 50) := by
  have ew : O.wn = P.wn := by subst hO; rfl
  have s2 : P.wn + P.wn + 2 < 2 ^ Z := by
    simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.dq] at hP; omega
  simp only [L3R, cost_bind, addN_cost, addN_val, ew]
  have c1 := Colour.andGatesR_cost_le (Z := Z) P.wn (by omega)
  have c2 := Colour.accAR_cost_le (Z := Z) P.wn P.wn (by omega)
  have c4 := cN_le_cB (Z := Z) (a := 1) (b := P.wn) (by omega) (by omega)
  have hlen := Colour.length_andGatesR P.wn
  have c5 := Colour.ploadSLPR_cost_le (Z := Z) (1 + P.wn) 1 (Colour.andGatesR P.wn).val
    (fun _ => pure (Colour.accAR P.wn P.wn).val) (fun k => numC wR (inpRR O k))
    (fun r => numC wR (l3WR O r)) (ci := 3 * cB Z + cw) (co := 0) (cw := cB Z + cw)
    (by rw [hlen]; omega)
    (fun g hg => by have := Colour.andGatesR_sig P.wn g hg; omega)
    (fun r _ => ⟨by simp, by
      simp only [val_pure, hlen]
      have := Colour.accAR_lt P.wn P.wn le_rfl
      omega⟩)
    (fun k hk => numC_cost_le' hwc (inpRR_cost_le hO hP k hk) (inpRR_lt hO k hk))
    (fun k hk => numC_cost_le' hwc (l3WR_cost_le hO hP k (by rw [hlen] at hk; omega))
      (l3WR_lt hO k (by rw [hlen] at hk; omega)))
  rw [hlen] at c5
  generalize cB Z = B at *
  nlinarith [Nat.zero_le (P.wn * B), Nat.zero_le (P.wn * cw)]

theorem length_L3R_le (O : CWgO) (wR : ℕ → Cnt ℕ) : (L3R O wR).val.length ≤ 8 * O.wn + 1 := by
  simp only [L3R, val_bind]
  have := length_ploadSLPR_le (addN 1 O.wn).val 1 (Colour.andGatesR O.wn).val
    (fun _ => pure (Colour.accAR O.wn O.wn).val) (fun k => numC wR (inpRR O k))
    (fun r => numC wR (l3WR O r))
  rw [Colour.length_andGatesR] at this
  omega

theorem reflLR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (hn3 : P.n3 = P.wn)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) :
    (reflLR O wR).cost ≤ (P.wn + 1) * (100 * cB Z + 12 * cw + 50) + cB Z + cw +
      3 * (8 * P.wn + 1) + 3 := by
  have ew : O.wn = P.wn := by subst hO; rfl
  simp only [reflLR, cost_bind, reverseC_cost, appendC_cost, appendC_val, List.length_append,
    List.length_cons, List.length_nil]
  have c1 := L3R_cost_le hO hP hn3 hwc
  have c2 := numC_cost_le' hwc (l3CR_cost_le hO hP 0 (by omega)) (l3CR_lt hO 0 (by omega))
  have l1 := length_L3R_le O wR
  rw [ew] at l1
  omega

theorem length_reflLR_le (O : CWgO) (wR : ℕ → Cnt ℕ) :
    (reflLR O wR).val.length ≤ 2 * (8 * O.wn + 1) + 1 := by
  simp only [reflLR, val_bind, appendC_val, reverseC_val, List.length_append, List.length_cons,
    List.length_nil, List.length_reverse]
  have := length_L3R_le O wR
  omega

lemma xqR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) (x : ℕ) (hx : x < P.wq + P.dq) :
    (xqR O wR x).cost ≤ cB Z + cw :=
  numC_cost_le' hwc (qCR_cost_le hO hP x hx) (qCR_lt hO x hx)

theorem length_prepLR_le (O : CWgO) (wR : ℕ → Cnt ℕ) (tR : ℕ → Cnt Bool) :
    (prepLR O wR tR).val.length ≤ 5 * O.h + 4 * (O.hj - O.h) + 3 * (O.hj - O.h) := by
  simp only [prepLR, val_bind, appendC_val, List.length_append, Node.length_cswapLRL, mapC_val,
    List.length_map, rangeC_val', List.length_range, subC_val, addN_val]
  have l1 : (cxRegR O.h (fun i => do let x ← addN (O.hj + O.nCW + 1) i; xqR O wR x)
      (fun i => xqR O wR i)).val.length = O.h := length_forC_val _ _
  have l2 : (xRegR O.h (fun i => xqR O wR i) tR).val.length ≤ O.h := by
    simp only [xRegR, val_bind, mapC_val, List.length_map, filterC_val, rangeC_val']
    exact (List.length_filter_le _ _).trans (by simp)
  have l3 : (hRegR (O.hj - O.h) (fun i => do let x ← addN O.h i; xqR O wR x)).val.length =
      O.hj - O.h := length_forC_val _ _
  omega

/-- The cost of the preparation of `Q_t`, for a colour of cost at most `ct` per bit. -/
theorem prepLR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) (tR : ℕ → Cnt Bool) {ct : ℕ}
    (ht : ∀ i, i < P.h → (tR i).cost ≤ ct) :
    (prepLR O wR tR).cost ≤ (P.h + P.j + 1) * (40 * cB Z + 10 * cw + ct + 40) := by
  have eh : O.h = P.h := by subst hO; rfl
  have ehj : O.hj = P.h + P.j := by subst hO; rfl
  have ec : O.nCW = P.nCW := by subst hO; rfl
  have hs : P.wq + P.dq + 2 < 2 ^ Z := by
    simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn] at hP; omega
  have hwq : P.wq = P.h + P.j + P.nCW := rfl
  have hdq : P.dq = 1 + (P.h + P.j + P.nCD) := rfl
  have hl := length_prepLR_le O wR tR
  rw [eh, ehj, Nat.add_sub_cancel_left] at hl
  simp only [prepLR, cost_bind, addN_cost, addN_val, subC_cost, subC_val, appendC_cost,
    appendC_val, List.length_append, eh, ehj, ec, Nat.add_sub_cancel_left, Node.cswapLRL_cost,
    mapC_val, List.length_map, rangeC_val', List.length_range]
  have c0 := cN_le_cB (Z := Z) (a := P.h + P.j) (b := P.nCW) (by omega) (by omega)
  have c0' := cN_le_cB (Z := Z) (a := P.h + P.j + P.nCW) (b := 1) (by omega) (by omega)
  have c0'' := cN_le_cB (Z := Z) (a := P.h + P.j) (b := P.h) (by omega) (by omega)
  have c1 := cxRegR_cost_le (Z := Z) P.h
    (fun i => do let x ← addN (P.h + P.j + P.nCW + 1) i; xqR O wR x) (fun i => xqR O wR i)
    (2 * cB Z + cw) (cB Z + cw) (by omega)
    (fun i hi => by
      simp only [cost_bind, addN_cost, addN_val]
      have := xqR_cost_le hO hP hwc (P.h + P.j + P.nCW + 1 + i) (by omega)
      have := cN_le_cB (Z := Z) (a := P.h + P.j + P.nCW + 1) (b := i) (by omega) (by omega)
      omega)
    (fun i hi => xqR_cost_le hO hP hwc i (by omega))
  have c2 := xRegR_cost_le (Z := Z) P.h (fun i => xqR O wR i) tR (cB Z + cw) ct (by omega)
    (fun i hi => xqR_cost_le hO hP hwc i (by omega)) ht
  have c3 := hRegR_cost_le (Z := Z) P.j (fun i => do let x ← addN P.h i; xqR O wR x)
    (2 * cB Z + cw) (by omega)
    (fun i hi => by
      simp only [cost_bind, addN_cost, addN_val]
      have := xqR_cost_le hO hP hwc (P.h + i) (by omega)
      have := cN_le_cB (Z := Z) (a := P.h) (b := i) (by omega) (by omega)
      omega)
  have c4 := xqR_cost_le hO hP hwc (P.h + P.j + P.nCW) (by omega)
  have c5 := rangeC_cost_le' (Z := Z) (n := P.h + P.j) (by omega)
  have c6 := mapC_cost_le (fun r => do
    let x ← addN (P.h + P.j + P.nCW + 1) r
    let a ← xqR O wR x
    let b ← xqR O wR r
    pure (a, b)) (Gen.rangeC (P.h + P.j)).val (B := 3 * cB Z + 2 * cw) fun r hr => by
      rw [rangeC_val', List.mem_range] at hr
      simp only [cost_bind, addN_cost, addN_val, cost_pure]
      have := xqR_cost_le hO hP hwc (P.h + P.j + P.nCW + 1 + r) (by omega)
      have := xqR_cost_le hO hP hwc r (by omega)
      have := cN_le_cB (Z := Z) (a := P.h + P.j + P.nCW + 1) (b := r) (by omega) (by omega)
      omega
  rw [rangeC_val', List.length_range] at c6
  have l1 : (cxRegR P.h (fun i => do let x ← addN (P.h + P.j + P.nCW + 1) i; xqR O wR x)
      (fun i => xqR O wR i)).val.length = P.h := length_forC_val _ _
  have l2 : (xRegR P.h (fun i => xqR O wR i) tR).val.length ≤ P.h := by
    simp only [xRegR, val_bind, mapC_val, List.length_map, filterC_val, rangeC_val']
    exact (List.length_filter_le _ _).trans (by simp)
  have l3 : (hRegR P.j (fun i => do let x ← addN P.h i; xqR O wR x)).val.length = P.j :=
    length_forC_val _ _
  rw [l1, l3]
  clear hwc ht hP hs hl
  generalize cB Z = B at *
  linarith [Nat.zero_le (P.h * B), Nat.zero_le (P.j * B), Nat.zero_le (P.h * cw),
    Nat.zero_le (P.j * cw), Nat.zero_le (P.h * ct), Nat.zero_le (P.j * ct)]

/-! #### The gates around the calls -/

lemma length_muGR (O : CWgO) (wR : ℕ → Cnt ℕ) : (muGR O wR).val.length = 4 := by simp [muGR]
lemma length_flipGR (O : CWgO) (wR : ℕ → Cnt ℕ) : (flipGR O wR).val.length = 1 := by
  simp [flipGR]
lemma length_czAR (O : CWgO) (wR : ℕ → Cnt ℕ) : (czAR O wR).val.length = 1 := by simp [czAR]
lemma length_tailGR (O : CWgO) (wR : ℕ → Cnt ℕ) : (tailGR O wR).val.length = 4 := by
  simp [tailGR]
lemma length_signLR (O : CWgO) (wR : ℕ → Cnt ℕ) : (signLR O wR).val.length = 1 := by
  simp [signLR]
lemma length_coinHR (O : CWgO) (wR : ℕ → Cnt ℕ) : (coinHR O wR).val.length = 2 := by
  simp [coinHR]

theorem length_childPreR_le (O : CWgO) (wR : ℕ → Cnt ℕ) (tR : ℕ → Cnt Bool) :
    (childPreR O wR tR).val.length ≤ 16 * O.h + 5 := by
  simp only [childPreR, val_bind, appendC_val, List.length_append, length_muGR]
  have := length_colLR_le O wR tR
  omega

theorem length_childPostR_le (O : CWgO) (wR : ℕ → Cnt ℕ) (tR : ℕ → Cnt Bool) :
    (childPostR O wR tR).val.length ≤ 16 * O.h + 6 := by
  simp only [childPostR, val_bind, appendC_val, reverseC_val, List.length_append,
    List.length_reverse, length_muGR, length_flipGR]
  have := length_colLR_le O wR tR
  omega

theorem length_preMidR_le (O : CWgO) (wR : ℕ → Cnt ℕ) (df : Bool) (tR : ℕ → Cnt Bool) :
    (preMidR O wR df tR).val.length ≤ 16 * O.h + 196 := by
  simp only [preMidR, val_bind, appendC_val, List.length_append, length_czAR]
  have := length_childPreR_le O wR tR
  have := length_L1R_le O wR df
  omega

theorem length_postMidR_le (O : CWgO) (wR : ℕ → Cnt ℕ) (df : Bool) (tR : ℕ → Cnt Bool) :
    (postMidR O wR df tR).val.length ≤ 16 * O.h + 200 := by
  simp only [postMidR, val_bind, appendC_val, reverseC_val, List.length_append,
    List.length_reverse, length_tailGR]
  have := length_childPostR_le O wR tR
  have := length_L1R_le O wR df
  omega

theorem length_execPreR_le (O : CWgO) (wR : ℕ → Cnt ℕ) (df : Bool) (tR : ℕ → Cnt Bool) :
    (execPreR O wR df tR).val.length ≤ 21 * O.h + 7 * (O.hj - O.h) + 198 := by
  simp only [execPreR, val_bind, appendC_val, List.length_append, length_coinHR]
  have := length_preMidR_le O wR df tR
  have := length_prepLR_le O wR tR
  omega

theorem length_execPostR_le (O : CWgO) (wR : ℕ → Cnt ℕ) (df : Bool) (tR : ℕ → Cnt Bool) :
    (execPostR O wR df tR).val.length ≤ 21 * O.h + 7 * (O.hj - O.h) + 202 := by
  simp only [execPostR, val_bind, appendC_val, reverseC_val, List.length_append,
    List.length_reverse, length_coinHR]
  have := length_postMidR_le O wR df tR
  have := length_prepLR_le O wR tR
  omega

/-- The common size factor `h + j + |WN| + 1` of the bounds below. -/
lemma one_le_M (P : CWgN) : 1 ≤ P.h + P.j + P.wn + 1 := by omega

theorem childPreR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (hn2 : P.n2 = 2 * P.h)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) (tR : ℕ → Cnt Bool) {ct : ℕ}
    (ht : ∀ i, i < P.h → (tR i).cost ≤ ct) :
    (childPreR O wR tR).cost ≤ (P.h + 1) * (100 * cB Z + 12 * cw + ct + 50) +
      4 * (cB Z + cw + 1) + (16 * P.h + 2) := by
  have eh : O.h = P.h := by subst hO; rfl
  simp only [childPreR, cost_bind, appendC_cost]
  have c1 := colLR_cost_le hO hP hn2 hwc tR ht
  have c2 := muGR_cost_le hO hP hwc
  have l1 := length_colLR_le O wR tR
  rw [eh] at l1
  omega

theorem childPostR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (hn2 : P.n2 = 2 * P.h)
    (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) (tR : ℕ → Cnt Bool) {ct : ℕ}
    (ht : ∀ i, i < P.h → (tR i).cost ≤ ct) :
    (childPostR O wR tR).cost ≤ (P.h + 1) * (100 * cB Z + 12 * cw + ct + 50) +
      6 * (cB Z + cw + 1) + (16 * P.h + 17) := by
  have eh : O.h = P.h := by subst hO; rfl
  simp only [childPostR, cost_bind, appendC_cost, reverseC_cost, reverseC_val, appendC_val,
    List.length_append, List.length_reverse, length_muGR, length_flipGR]
  have c1 := colLR_cost_le hO hP hn2 hwc tR ht
  have c2 := muGR_cost_le hO hP hwc
  have c3 := flipGR_cost_le (Z := Z) hO hwc
  have l1 := length_colLR_le O wR tR
  rw [eh] at l1
  omega

theorem preMidR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (hn1 : P.n1 = 23)
    (hn2 : P.n2 = 2 * P.h) (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) (df : Bool)
    (tR : ℕ → Cnt Bool) {ct : ℕ} (ht : ∀ i, i < P.h → (tR i).cost ≤ ct) :
    (preMidR O wR df tR).cost ≤ (P.h + 1) * (100 * cB Z + 12 * cw + ct + 50) +
      1206 * (cB Z + cw + 1) + (16 * P.h + 400) := by
  simp only [preMidR, cost_bind, appendC_cost, appendC_val, List.length_append, length_czAR]
  have c1 := L1R_cost_le hO hP hn1 hwc df
  have c2 := czAR_cost_le hO hP hwc
  have c3 := childPreR_cost_le hO hP hn2 hwc tR ht
  have l1 := length_L1R_le O wR df
  omega

theorem postMidR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (hn1 : P.n1 = 23)
    (hn2 : P.n2 = 2 * P.h) (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) (df : Bool)
    (tR : ℕ → Cnt Bool) {ct : ℕ} (ht : ∀ i, i < P.h → (tR i).cost ≤ ct) :
    (postMidR O wR df tR).cost ≤ (P.h + 1) * (100 * cB Z + 12 * cw + ct + 50) +
      1212 * (cB Z + cw + 1) + (48 * P.h + 450) := by
  have eh : O.h = P.h := by subst hO; rfl
  simp only [postMidR, cost_bind, appendC_cost, reverseC_cost, appendC_val, List.length_append,
    length_tailGR]
  have c1 := L1R_cost_le hO hP hn1 hwc df
  have c2 := tailGR_cost_le hO hP hwc
  have c3 := childPostR_cost_le hO hP hn2 hwc tR ht
  have l1 := length_L1R_le O wR df
  have l2 := length_childPostR_le O wR tR
  rw [eh] at l2
  omega

theorem execPreR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (hn1 : P.n1 = 23)
    (hn2 : P.n2 = 2 * P.h) (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) (df : Bool)
    (tR : ℕ → Cnt Bool) {ct : ℕ} (ht : ∀ i, i < P.h → (tR i).cost ≤ ct) :
    (execPreR O wR df tR).cost ≤ (P.h + 1) * (100 * cB Z + 12 * cw + ct + 50) +
      (P.h + P.j + 1) * (40 * cB Z + 10 * cw + ct + 40) + 1208 * (cB Z + cw + 1) +
        (21 * P.h + 7 * P.j + 410) := by
  have eh : O.h = P.h := by subst hO; rfl
  have ehj : O.hj = P.h + P.j := by subst hO; rfl
  simp only [execPreR, cost_bind, appendC_cost, appendC_val, List.length_append, length_coinHR]
  have c1 := coinHR_cost_le hO hP hwc
  have c2 := prepLR_cost_le hO hP hwc tR ht
  have c3 := preMidR_cost_le hO hP hn1 hn2 hwc df tR ht
  have l2 := length_prepLR_le O wR tR
  rw [eh, ehj, Nat.add_sub_cancel_left] at l2
  omega

theorem execPostR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (hn1 : P.n1 = 23)
    (hn2 : P.n2 = 2 * P.h) (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw) (df : Bool)
    (tR : ℕ → Cnt Bool) {ct : ℕ} (ht : ∀ i, i < P.h → (tR i).cost ≤ ct) :
    (execPostR O wR df tR).cost ≤ (P.h + 1) * (100 * cB Z + 12 * cw + ct + 50) +
      (P.h + P.j + 1) * (40 * cB Z + 10 * cw + ct + 40) + 1214 * (cB Z + cw + 1) +
        (100 * P.h + 30 * P.j + 900) := by
  have eh : O.h = P.h := by subst hO; rfl
  have ehj : O.hj = P.h + P.j := by subst hO; rfl
  simp only [execPostR, cost_bind, appendC_cost, reverseC_cost, reverseC_val, appendC_val,
    List.length_append, List.length_reverse]
  have c1 := coinHR_cost_le hO hP hwc
  have c2 := prepLR_cost_le hO hP hwc tR ht
  have c3 := postMidR_cost_le hO hP hn1 hn2 hwc df tR ht
  have l1 := length_postMidR_le O wR df tR
  have l2 := length_prepLR_le O wR tR
  rw [eh] at l1
  rw [eh, ehj, Nat.add_sub_cancel_left] at l2
  omega

theorem preCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (hn1 : P.n1 = 23)
    (hn2 : P.n2 = 2 * P.h) (hn3 : P.n3 = P.wn) (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw)
    (tR : ℕ → Cnt Bool) {ct : ℕ} (ht : ∀ i, i < P.h → (tR i).cost ≤ ct) (d : ℕ) :
    (preCR O wR tR d).cost ≤ (P.h + 1) * (100 * cB Z + 12 * cw + ct + 50) +
      (P.h + P.j + 1) * (40 * cB Z + 10 * cw + ct + 40) + 1208 * (cB Z + cw + 1) +
        (21 * P.h + 7 * P.j + 410) +
      ((P.wn + 1) * (100 * cB Z + 12 * cw + 50) + cB Z + cw + 3 * (8 * P.wn + 1) + 3 +
        (16 * P.wn + 4)) := by
  have ew : O.wn = P.wn := by subst hO; rfl
  have l1 := length_reflLR_le O wR
  rw [ew] at l1
  have c1 := reflLR_cost_le hO hP hn3 hwc
  match d with
  | 0 => exact (execPreR_cost_le hO hP hn1 hn2 hwc false tR ht).trans (by omega)
  | 1 =>
    have c2 := execPreR_cost_le hO hP hn1 hn2 hwc true tR ht
    have e : (preCR O wR tR 1).cost = (reflLR O wR).cost + (execPreR O wR true tR).cost +
        ((reflLR O wR).val.length + 1) := by
      simp only [preCR, cost_bind, appendC_cost, Nat.add_assoc]
    rw [e]
    omega
  | k + 2 =>
    have c2 := execPreR_cost_le hO hP hn1 hn2 hwc false tR ht
    have e : (preCR O wR tR (k + 2)).cost = (reflLR O wR).cost +
        (execPreR O wR false tR).cost + ((reflLR O wR).val.length + 1) := by
      simp only [preCR, cost_bind, appendC_cost, Nat.add_assoc]
    rw [e]
    omega

theorem postCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (hn1 : P.n1 = 23)
    (hn2 : P.n2 = 2 * P.h) (hwc : ∀ r, r < P.card → (wR r).cost ≤ cw)
    (tR : ℕ → Cnt Bool) {ct : ℕ} (ht : ∀ i, i < P.h → (tR i).cost ≤ ct) (d : ℕ) :
    (postCR O wR tR d).cost ≤ (P.h + 1) * (100 * cB Z + 12 * cw + ct + 50) +
      (P.h + P.j + 1) * (40 * cB Z + 10 * cw + ct + 40) + 1215 * (cB Z + cw + 1) +
        (121 * P.h + 37 * P.j + 1103) := by
  have eh : O.h = P.h := by subst hO; rfl
  have ehj : O.hj = P.h + P.j := by subst hO; rfl
  match d with
  | 0 => exact (execPostR_cost_le hO hP hn1 hn2 hwc false tR ht).trans (by omega)
  | 1 => exact (execPostR_cost_le hO hP hn1 hn2 hwc true tR ht).trans (by omega)
  | k + 2 =>
    have c1 := execPostR_cost_le hO hP hn1 hn2 hwc false tR ht
    have c2 := signLR_cost_le hO hP hwc
    have l1 := length_execPostR_le O wR false tR
    rw [eh, ehj, Nat.add_sub_cancel_left] at l1
    have e : (postCR O wR tR (k + 2)).cost = (execPostR O wR false tR).cost +
        (signLR O wR).cost + ((execPostR O wR false tR).val.length + 1) := by
      simp only [postCR, cost_bind, appendC_cost, Nat.add_assoc]
    rw [e]
    omega

end Cost

end CWg

end Level

end Gen

end Graded

namespace Graded

namespace Gen

open Exec

namespace Level

namespace NodeLay

/-! ### The node wrapper (`Level.NodeLay`) -/

section Wrap

variable {ι : Type} {h j : ℕ} {CW CD : Type} [Rk CW] [Rk CD]

/-- **The counted rank of the grade wire** `qN Prog.gN` among the wires `NW4 h j CW CD` of the
node wrapper: `4 + 1 + (h + 1) + |WN|`. -/
def gradeRkR (h j nCW : ℕ) : Cnt ℕ := do
  let a ← addN h j
  let b ← addN a nCW
  let c ← addN 3 b
  let d ← addN h 1
  let e ← addN d c
  addN 5 e

lemma gradeRkR_val :
    (gradeRkR h j (Rk.card CW)).val =
      ((Rk.rk (Sum.inr (Sum.inr Prog.gN) : Prog.NW4 h j CW CD) : Fin _) : ℕ) := by
  show _ = 4 + (1 + ((h + 1) + ((2 + (1 + ((h + j) + Rk.card CW))) + 0)))
  simp only [gradeRkR, val_bind, addN_val]
  omega

/-- **The counted selector Hadamards** (`NodeLay.hSel`). -/
def hSelR (q4R : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) :=
  forC 4 fun i => do
    let w ← q4R i
    pure (Gate.h w)

theorem hSelR_val (f : ι → ℕ) (L : Graded.Level.NodeLay h j CW CD ι) (q4R : ℕ → Cnt ℕ)
    (hq : ∀ v, (q4R (Rk.rk v)).val = f (L.q4 v)) :
    (hSelR q4R).val = L.hSel.map (Gate.map f) := by
  simp only [hSelR, forC_val, Graded.Level.NodeLay.hSel, Circ.hLayer, Logical.coinW, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [val_bind, val_pure, Function.comp_apply, Gate.map]
  exact congrArg Gate.h (hq (Sum.inl i))

lemma grPre_map {κ : Type} (f : κ → ℕ) (wa we gw : κ) (an : Fin 2 → κ) :
    (Graded.Colour.grPre wa we gw an).map (Gate.map f) =
      Graded.Colour.grPre (f wa) (f we) (f gw) (f ∘ an) := by
  simp [Graded.Colour.grPre, Graded.Colour.grPh, Gate.map]

lemma grPost_map {κ : Type} (f : κ → ℕ) (wa we gw : κ) (an : Fin 2 → κ) :
    (Graded.Colour.grPost wa we gw an).map (Gate.map f) =
      Graded.Colour.grPost (f wa) (f we) (f gw) (f ∘ an) := by
  simp [Graded.Colour.grPost, Graded.Colour.grPh, Gate.map]

lemma sfG_map {κ : Type} (f : κ → ℕ) (sel : Fin 4 → κ) (we fl : κ) (an : Fin 5 → κ) :
    (Graded.Colour.sfG sel we fl an).map (Gate.map f) =
      Graded.Colour.sfG (f ∘ sel) (f we) (f fl) (f ∘ an) := by
  simp [Graded.Colour.sfG, Graded.Colour.sfPre, Graded.Colour.sfMid, Gate.map]

/-- **The counted grade step before the product** (`NodeLay.gPreG`): the grade template
`Colour.grPre` on the direction `wa`, the enable `we`, the grade wire and the ancillas `anGR`. -/
def gPreGR (h j nCW : ℕ) (q4R : ℕ → Cnt ℕ) (wa we : ℕ) (anGR : ℕ → Cnt ℕ) :
    Cnt (List (Gate ℕ)) := do
  let g ← numC q4R (gradeRkR h j nCW)
  let a₀ ← anGR 0
  let a₁ ← anGR 1
  litC (Graded.Colour.grPre wa we g ![a₀, a₁])

/-- **The counted grade step after the product** (`NodeLay.gPostG`). -/
def gPostGR (h j nCW : ℕ) (q4R : ℕ → Cnt ℕ) (wa we : ℕ) (anGR : ℕ → Cnt ℕ) :
    Cnt (List (Gate ℕ)) := do
  let g ← numC q4R (gradeRkR h j nCW)
  let a₀ ← anGR 0
  let a₁ ← anGR 1
  litC (Graded.Colour.grPost wa we g ![a₀, a₁])

/-- **The counted signs and flag of the selector branches** (`NodeLay.sfL`): the template
`Colour.sfG` on the selector wires (ranks `0, …, 3`), the enable, the flag (rank `4`) and the
ancillas `anSR`. -/
def sfLR (q4R : ℕ → Cnt ℕ) (we : ℕ) (anSR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let s₀ ← q4R 0
  let s₁ ← q4R 1
  let s₂ ← q4R 2
  let s₃ ← q4R 3
  let fl ← q4R 4
  let a₀ ← anSR 0
  let a₁ ← anSR 1
  let a₂ ← anSR 2
  let a₃ ← anSR 3
  let a₄ ← anSR 4
  litC (Graded.Colour.sfG ![s₀, s₁, s₂, s₃] we fl ![a₀, a₁, a₂, a₃, a₄])

theorem gPreGR_val (f : ι → ℕ) (L : Graded.Level.NodeLay h j CW CD ι) (q4R anGR : ℕ → Cnt ℕ)
    (hq : ∀ v, (q4R (Rk.rk v)).val = f (L.q4 v)) (ha : ∀ i : Fin 2, (anGR i).val = f (L.anG i)) :
    (gPreGR h j (Rk.card CW) q4R (f L.wa) (f L.we) anGR).val = L.gPreG.map (Gate.map f) := by
  have hg := numC_val (f := f ∘ L.q4) hq (gradeRkR_val (CD := CD))
  have e : (![(anGR 0).val, (anGR 1).val] : Fin 2 → ℕ) = f ∘ L.anG := by
    funext i; fin_cases i
    · exact ha 0
    · exact ha 1
  simp only [gPreGR, val_bind, litC_val, hg, Graded.Level.NodeLay.gPreG, grPre_map, e]
  rfl

theorem gPostGR_val (f : ι → ℕ) (L : Graded.Level.NodeLay h j CW CD ι) (q4R anGR : ℕ → Cnt ℕ)
    (hq : ∀ v, (q4R (Rk.rk v)).val = f (L.q4 v)) (ha : ∀ i : Fin 2, (anGR i).val = f (L.anG i)) :
    (gPostGR h j (Rk.card CW) q4R (f L.wa) (f L.we) anGR).val = L.gPostG.map (Gate.map f) := by
  have hg := numC_val (f := f ∘ L.q4) hq (gradeRkR_val (CD := CD))
  have e : (![(anGR 0).val, (anGR 1).val] : Fin 2 → ℕ) = f ∘ L.anG := by
    funext i; fin_cases i
    · exact ha 0
    · exact ha 1
  simp only [gPostGR, val_bind, litC_val, hg, Graded.Level.NodeLay.gPostG, grPost_map, e]
  rfl

theorem sfLR_val (f : ι → ℕ) (L : Graded.Level.NodeLay h j CW CD ι) (q4R anSR : ℕ → Cnt ℕ)
    (hq : ∀ v, (q4R (Rk.rk v)).val = f (L.q4 v)) (ha : ∀ i : Fin 5, (anSR i).val = f (L.anS i)) :
    (sfLR q4R (f L.we) anSR).val = L.sfL.map (Gate.map f) := by
  have es : (![(q4R 0).val, (q4R 1).val, (q4R 2).val, (q4R 3).val] : Fin 4 → ℕ) =
      f ∘ Graded.Level.selW L.q4 := by
    funext i; fin_cases i
    · exact hq (Sum.inl 0)
    · exact hq (Sum.inl 1)
    · exact hq (Sum.inl 2)
    · exact hq (Sum.inl 3)
  have efl : (q4R 4).val = f (Graded.Level.flW L.q4) := hq (Sum.inr (Sum.inl ()))
  have ea : (![(anSR 0).val, (anSR 1).val, (anSR 2).val, (anSR 3).val, (anSR 4).val] :
      Fin 5 → ℕ) = f ∘ L.anS := by
    funext i; fin_cases i
    · exact ha 0
    · exact ha 1
    · exact ha 2
    · exact ha 3
    · exact ha 4
  simp only [sfLR, val_bind, litC_val, Graded.Level.NodeLay.sfL, sfG_map, efl]
  rw [es, ea]

/-! #### Costs of the node wrapper -/

lemma gradeRkR_cost_le {Z : ℕ} (h j nCW : ℕ) (hZ : 2 * h + j + nCW + 10 < 2 ^ Z) :
    (gradeRkR h j nCW).cost ≤ 6 * cB Z := by
  simp only [gradeRkR, cost_bind, addN_cost, addN_val]
  cn_bounds
  omega

theorem hSelR_cost_le {Z : ℕ} (q4R : ℕ → Cnt ℕ) {cq : ℕ} (hZ : 4 < 2 ^ Z)
    (hq : ∀ r, r < 4 → (q4R r).cost ≤ cq) : (hSelR q4R).cost ≤ 4 * (cB Z + cq + 1) :=
  forC_cost_le (Z := Z) 4 _ hZ fun i hi => by
    simp only [cost_bind, cost_pure, add_zero]
    exact hq i hi

theorem gPreGR_cost_le {Z : ℕ} (h j nCW : ℕ) (q4R : ℕ → Cnt ℕ) (wa we : ℕ)
    (anGR : ℕ → Cnt ℕ) {cq ca : ℕ} (hZ : 2 * h + j + nCW + 10 < 2 ^ Z)
    (hq : ∀ r, (q4R r).cost ≤ cq) (ha : ∀ r, r < 2 → (anGR r).cost ≤ ca) :
    (gPreGR h j nCW q4R wa we anGR).cost ≤ 6 * cB Z + cq + 2 * ca + 10 := by
  simp only [gPreGR, cost_bind, numC_cost, litC_cost, Graded.Colour.grPre,
    Graded.Colour.grPh, List.length_append, List.length_cons, List.length_nil]
  have := gradeRkR_cost_le h j nCW hZ
  have := hq (gradeRkR h j nCW).val
  have := ha 0 (by norm_num)
  have := ha 1 (by norm_num)
  omega

theorem gPostGR_cost_le {Z : ℕ} (h j nCW : ℕ) (q4R : ℕ → Cnt ℕ) (wa we : ℕ)
    (anGR : ℕ → Cnt ℕ) {cq ca : ℕ} (hZ : 2 * h + j + nCW + 10 < 2 ^ Z)
    (hq : ∀ r, (q4R r).cost ≤ cq) (ha : ∀ r, r < 2 → (anGR r).cost ≤ ca) :
    (gPostGR h j nCW q4R wa we anGR).cost ≤ 6 * cB Z + cq + 2 * ca + 10 := by
  simp only [gPostGR, cost_bind, numC_cost, litC_cost, Graded.Colour.grPost,
    Graded.Colour.grPh, List.length_append, List.length_cons, List.length_nil]
  have := gradeRkR_cost_le h j nCW hZ
  have := hq (gradeRkR h j nCW).val
  have := ha 0 (by norm_num)
  have := ha 1 (by norm_num)
  omega

theorem sfLR_cost_le (q4R : ℕ → Cnt ℕ) (we : ℕ) (anSR : ℕ → Cnt ℕ) {cq ca : ℕ}
    (hq : ∀ r, r < 5 → (q4R r).cost ≤ cq) (ha : ∀ r, r < 5 → (anSR r).cost ≤ ca) :
    (sfLR q4R we anSR).cost ≤ 5 * cq + 5 * ca + 14 := by
  simp only [sfLR, cost_bind, litC_cost, Graded.Colour.sfG, Graded.Colour.sfPre,
    Graded.Colour.sfMid, List.length_append, List.length_cons, List.length_nil,
    List.length_reverse]
  have := hq 0 (by norm_num)
  have := hq 1 (by norm_num)
  have := hq 2 (by norm_num)
  have := hq 3 (by norm_num)
  have := hq 4 (by norm_num)
  have := ha 0 (by norm_num)
  have := ha 1 (by norm_num)
  have := ha 2 (by norm_num)
  have := ha 3 (by norm_num)
  have := ha 4 (by norm_num)
  omega

end Wrap

end NodeLay

end Level

end Gen

end Graded
