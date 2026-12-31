import GradedSynthesis.Gen.BasicAmp
import GradedSynthesis.Gen.BasicCoins
import GradedSynthesis.Gen.BasicRefl
import GradedSynthesis.Gen.PrgMap

/-!
# The compact description of the amplified word (Lemma 9.2, Theorem 2.2)

The amplified word `Amp.cAmp cs` of Lemma 9.2 (Section 9.3) is `V` followed by `1608` rounds of
`R ; Vᴴ ; R ; V ; −1`, where `R` is the reflection about zero persistent work and `V = R† S R` is
built around one selection circuit `cs`. Written out it holds `3217` copies of the selection
circuit; its compact description (`Gen.Prg`) holds three: one in the first `V` and two in the
round, which is described once and repeated by `Prg.rep 1608`. Everything here is generic in the
type of correction rules and their semantics `S : RuleSem ρ ℕ`: the amplified word adds no
consumption of its own.

* `Amp.loop_eq_loopC`: the repetition `Amp.loop` of Section 9.3 is the repetition `Gen.loopC` of
  the descriptions; `Amp.map_loop`: relabelling commutes with it.
* `Amp.gatesN`, `seqN`, `repN`: one counted node of a description (one operation each).
* `Amp.cSP`, `cSAP`, `cVP`, `bodyP`, `ampP`: the descriptions of `cS`, `cSA`, `cV` and `cVA`,
  `body` and `cAmp`, assembled from descriptions of their parts; their value lemmas state that
  they expand to the relabelled circuits when the parts do.
* `Amp.prepNumR`, `Amp.ancNumR`: the counted numberings of the wires of the two-coin preparation
  and of the ladder ancillas of the reflection, from a counted numbering `gR` of all wires on
  their ranks (through the layout maps `fPrepR`, `fReflR`).
* **`Amp.ampR`**: the generator. From the counted numbering `gR` and a description `csP` of the
  relabelled selection circuit it computes the gate lists `orG`, `flagG`, `swapG`, the
  preparation and its reverse, the reflection gadget and the sign, and assembles the description.
* **`Amp.ampR_val`**: if `gR` computes a numbering `f` of the wires on their ranks and `csP`
  expands to `(cs.map fSel).map f`, the description expands to `(cAmp cs).map f`
  (`ampR_val_rk`: the numbering by the ranks).
* **`Amp.ampR_cost_le`**: the generator costs at most
  `200 (2^k (k + 1) + w + k + 5) (cB Z + c_g + 1)` for operands below `2^Z` and a numbering of
  cost at most `c_g` on the ranks.
* **`Amp.ampR_size_le`**, **`Amp.ampR_work_le`**: the description has size at most
  `3 size(csP) + 228 · 2^k + 8 (w + k) + 45`, and the work of its controller is at most
  `3217 (work(csP) + 1) + 3217 (wc (76 · 2^k + 4 (w + k) + 5) + 15)`.
-/

namespace Graded

namespace Gen

open Exec

namespace Amp

/-! ### Relabelling -/

/-- `Circ.map_seq` without a decidability assumption on the wires. -/
lemma circ_map_seq {ι κ : Type*} (f : ι → κ) (c d : Circ ι) :
    (c.seq d).map f = (c.map f).seq (d.map f) := by
  classical
  exact Circ.map_seq f c d

/-- `Circ.map_ofList` without a decidability assumption on the wires. -/
lemma circ_map_ofList {ι κ : Type*} (f : ι → κ) (gs : List (Gate ι)) :
    (Circ.ofList gs).map f = Circ.ofList (gs.map (Gate.map f)) := by
  classical
  exact Circ.map_ofList f gs

/-- **The repetition of Section 9.3 is the repetition of the descriptions.** -/
theorem loop_eq_loopC {ι : Type*} (c : Circ ι) : ∀ n, Graded.Amp.loop c n = loopC c n
  | 0 => rfl
  | n + 1 => by rw [Graded.Amp.loop, loopC, loop_eq_loopC c n]

/-- **Relabelling a repetition.** -/
theorem map_loop {ι κ : Type*} (f : ι → κ) (c : Circ ι) (n : ℕ) :
    (Graded.Amp.loop c n).map f = loopC (c.map f) n := by
  rw [loop_eq_loopC]
  induction n with
  | zero => rfl
  | succ n ih => rw [loopC, loopC, circ_map_seq, ih]

/-! ### Counted nodes of a description -/

section Nodes

variable {ρ : Type}

/-- **A counted gate-block node** of a description: one operation. -/
def gatesN (l : List (Gate ℕ)) : Cnt (Prg ρ ℕ) := do
  tick 1
  pure (Prg.gates l)

/-- **A counted sequencing node** of a description: one operation. -/
def seqN (a b : Prg ρ ℕ) : Cnt (Prg ρ ℕ) := do
  tick 1
  pure (Prg.seq a b)

/-- **A counted repetition node** of a description: one operation. -/
def repN (n : ℕ) (a : Prg ρ ℕ) : Cnt (Prg ρ ℕ) := do
  tick 1
  pure (Prg.rep n a)

@[simp] lemma gatesN_val (l : List (Gate ℕ)) : (gatesN l : Cnt (Prg ρ ℕ)).val = Prg.gates l :=
  rfl

@[simp] lemma gatesN_cost (l : List (Gate ℕ)) : (gatesN l : Cnt (Prg ρ ℕ)).cost = 1 := rfl

@[simp] lemma seqN_val (a b : Prg ρ ℕ) : (seqN a b).val = Prg.seq a b := rfl

@[simp] lemma seqN_cost (a b : Prg ρ ℕ) : (seqN a b).cost = 1 := rfl

@[simp] lemma repN_val (n : ℕ) (a : Prg ρ ℕ) : (repN n a).val = Prg.rep n a := rfl

@[simp] lemma repN_cost (n : ℕ) (a : Prg ρ ℕ) : (repN n a).cost = 1 := rfl

/-- **The description of the selection `S`** (`Amp.cS`) from the descriptions of `orG`, `flagG`
and of the selection circuit: `orG ; sel ; orG ; flagG`. -/
def cSP (oP fP csP : Prg ρ ℕ) : Cnt (Prg ρ ℕ) := do
  let a ← seqN oP fP
  let b ← seqN csP a
  seqN oP b

/-- **The description of the adjoint selection** (`Amp.cSA`):
`flagG ; orG ; swapG ; sel ; swapG ; orG`. -/
def cSAP (oP fP wP csP : Prg ρ ℕ) : Cnt (Prg ρ ℕ) := do
  let a₁ ← seqN wP oP
  let a₂ ← seqN csP a₁
  let a₃ ← seqN wP a₂
  let a₄ ← seqN oP a₃
  seqN fP a₄

/-- **The description of `V = R† S R`** (`Amp.cV`; with the adjoint selection, `Amp.cVA`): the
preparation, the selection, the reversed preparation. -/
def cVP (pP sP aP : Prg ρ ℕ) : Cnt (Prg ρ ℕ) := do
  let a ← seqN sP aP
  seqN pP a

/-- **The description of one round** (`Amp.body`): `R ; Vᴴ ; R ; V ; −1`. -/
def bodyP (rP vaP vP nP : Prg ρ ℕ) : Cnt (Prg ρ ℕ) := do
  let a₁ ← seqN vP nP
  let a₂ ← seqN rP a₁
  let a₃ ← seqN vaP a₂
  seqN rP a₃

/-- **The description of the amplified word** (`Amp.cAmp`): `V`, then the round repeated `1608`
times. -/
def ampP (vP bP : Prg ρ ℕ) : Cnt (Prg ρ ℕ) := do
  let l ← repN 1608 bP
  seqN vP l

@[simp] lemma cSP_cost (oP fP csP : Prg ρ ℕ) : (cSP oP fP csP).cost = 3 := rfl

@[simp] lemma cSAP_cost (oP fP wP csP : Prg ρ ℕ) : (cSAP oP fP wP csP).cost = 5 := rfl

@[simp] lemma cVP_cost (pP sP aP : Prg ρ ℕ) : (cVP pP sP aP).cost = 2 := rfl

@[simp] lemma bodyP_cost (rP vaP vP nP : Prg ρ ℕ) : (bodyP rP vaP vP nP).cost = 4 := rfl

@[simp] lemma ampP_cost (vP bP : Prg ρ ℕ) : (ampP vP bP).cost = 2 := rfl

end Nodes

/-! ### Expansion of the assembled descriptions -/

section Assembly

variable {ρ : Type} (S : RuleSem ρ ℕ)

lemma circ_gates (l : List (Gate ℕ)) : Prg.circ S (Prg.gates l) = Circ.ofList l := rfl

lemma circ_seq (a b : Prg ρ ℕ) :
    Prg.circ S (Prg.seq a b) = (Prg.circ S a).seq (Prg.circ S b) := rfl

lemma circ_rep (n : ℕ) (a : Prg ρ ℕ) : Prg.circ S (Prg.rep n a) = loopC (Prg.circ S a) n := rfl

variable {D : Type} {w k t : ℕ} {f : Graded.Amp.GW D w k t → ℕ}
  {cs : Circ ((Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) ⊕ Fin t)}

/-- A gate list on the persistent wires, relabelled. -/
lemma map_pers (f : Graded.Amp.GW D w k t → ℕ) (gs : List (Gate (Block.PB D w k))) :
    (Graded.Amp.pers gs : Circ (Graded.Amp.GW D w k t)).map f =
      Circ.ofList (gs.map (Gate.map (f ∘ Sum.inl))) := by
  rw [Graded.Amp.pers, Circ.map_map, circ_map_ofList]

/-- The two-coin preparation in the layout, relabelled. -/
lemma map_cPrep (f : Graded.Amp.GW D w k t → ℕ) :
    (Graded.Amp.cPrep : Circ (Graded.Amp.GW D w k t)).map f =
      Circ.ofList ((Graded.Coins.prep k).map (Gate.map (f ∘ Graded.Amp.fPrep))) := by
  rw [Graded.Amp.cPrep, Circ.map_map, circ_map_ofList]

/-- The reversed two-coin preparation in the layout, relabelled. -/
lemma map_cPrepA (f : Graded.Amp.GW D w k t → ℕ) :
    (Graded.Amp.cPrepA : Circ (Graded.Amp.GW D w k t)).map f =
      Circ.ofList ((Graded.Coins.prep k).map (Gate.map (f ∘ Graded.Amp.fPrep))).reverse := by
  rw [Graded.Amp.cPrepA, Circ.map_map, circ_map_ofList, List.map_reverse]

/-- The reflection in the layout, relabelled. -/
lemma map_cRefl (f : Graded.Amp.GW D w k t → ℕ) :
    (Graded.Amp.cRefl : Circ (Graded.Amp.GW D w k t)).map f =
      Circ.ofList ((Graded.ReflGadget.gadget (Graded.Block.fW : Block.PB D w k)
        Graded.Amp.restW Graded.Amp.restW_ne_nil).map (Gate.map (f ∘ Graded.Amp.fRefl))) := by
  rw [Graded.Amp.cRefl, Circ.map_map, circ_map_ofList]

/-- The global sign, relabelled. -/
lemma map_cNeg (f : Graded.Amp.GW D w k t → ℕ) :
    (Graded.Amp.cNeg : Circ (Graded.Amp.GW D w k t)).map f =
      Circ.ofList ((negGadget (Sum.inl Graded.Block.fW : Graded.Amp.GW D w k t)).map
        (Gate.map f)) := by
  rw [Graded.Amp.cNeg, circ_map_ofList]

/-- **The description of `S` expands to the relabelled selection `S`.** -/
lemma cSP_val {oP fP csP : Prg ρ ℕ}
    (ho : Prg.circ S oP = (Graded.Amp.pers Graded.Amp.orG : Circ (Graded.Amp.GW D w k t)).map f)
    (hf : Prg.circ S fP =
      (Graded.Amp.pers Graded.Amp.flagG : Circ (Graded.Amp.GW D w k t)).map f)
    (hc : Prg.circ S csP = (cs.map Graded.Amp.fSel).map f) :
    Prg.circ S (cSP oP fP csP).val = (Graded.Amp.cS cs).map f := by
  simp only [cSP, val_bind, seqN_val, circ_seq, ho, hf, hc, Graded.Amp.cS, circ_map_seq]

/-- **The description of `Sᴴ` expands to the relabelled adjoint selection.** -/
lemma cSAP_val {oP fP wP csP : Prg ρ ℕ}
    (ho : Prg.circ S oP = (Graded.Amp.pers Graded.Amp.orG : Circ (Graded.Amp.GW D w k t)).map f)
    (hf : Prg.circ S fP =
      (Graded.Amp.pers Graded.Amp.flagG : Circ (Graded.Amp.GW D w k t)).map f)
    (hw : Prg.circ S wP =
      (Graded.Amp.pers Graded.Amp.swapG : Circ (Graded.Amp.GW D w k t)).map f)
    (hc : Prg.circ S csP = (cs.map Graded.Amp.fSel).map f) :
    Prg.circ S (cSAP oP fP wP csP).val = (Graded.Amp.cSA cs).map f := by
  simp only [cSAP, val_bind, seqN_val, circ_seq, ho, hf, hw, hc, Graded.Amp.cSA, circ_map_seq]

/-- **The description of `R† X R` expands to the relabelled circuit.** -/
lemma cVP_val {pP sP aP : Prg ρ ℕ} {X : Circ (Graded.Amp.GW D w k t)}
    (hp : Prg.circ S pP = (Graded.Amp.cPrep : Circ (Graded.Amp.GW D w k t)).map f)
    (hs : Prg.circ S sP = X.map f)
    (ha : Prg.circ S aP = (Graded.Amp.cPrepA : Circ (Graded.Amp.GW D w k t)).map f) :
    Prg.circ S (cVP pP sP aP).val = (Graded.Amp.cPrep.seq (X.seq Graded.Amp.cPrepA)).map f := by
  simp only [cVP, val_bind, seqN_val, circ_seq, hp, hs, ha, circ_map_seq]

/-- **The description of a round expands to the relabelled round.** -/
lemma bodyP_val {rP vaP vP nP : Prg ρ ℕ}
    (hr : Prg.circ S rP = (Graded.Amp.cRefl : Circ (Graded.Amp.GW D w k t)).map f)
    (hva : Prg.circ S vaP = (Graded.Amp.cVA cs).map f)
    (hv : Prg.circ S vP = (Graded.Amp.cV cs).map f)
    (hn : Prg.circ S nP = (Graded.Amp.cNeg : Circ (Graded.Amp.GW D w k t)).map f) :
    Prg.circ S (bodyP rP vaP vP nP).val = (Graded.Amp.body cs).map f := by
  simp only [bodyP, val_bind, seqN_val, circ_seq, hr, hva, hv, hn, Graded.Amp.body,
    circ_map_seq]

/-- **The description of the amplified word expands to the relabelled amplified word.** -/
lemma ampP_val {vP bP : Prg ρ ℕ} (hv : Prg.circ S vP = (Graded.Amp.cV cs).map f)
    (hb : Prg.circ S bP = (Graded.Amp.body cs).map f) :
    Prg.circ S (ampP vP bP).val = (Graded.Amp.cAmp cs).map f := by
  simp only [ampP, val_bind, seqN_val, repN_val, circ_seq, circ_rep, hv, hb, Graded.Amp.cAmp,
    circ_map_seq, map_loop]

end Assembly

/-! ### The generator -/

section Generator

variable {ρ : Type}

/-- **The counted numbering of the wires of the two-coin preparation** on their ranks: the
layout `fPrepR`, then the numbering `gR` of all wires. -/
def prepNumR (nD w k t : ℕ) (gR : ℕ → Cnt ℕ) (r : ℕ) : Cnt ℕ := numC gR (fPrepR nD w k t r)

/-- **The counted numbering of the ladder ancilla `j` of the reflection**: the layout `fReflR`
at the rank `|PB| + j`, then the numbering `gR` of all wires. -/
def ancNumR (nD w k t : ℕ) (gR : ℕ → Cnt ℕ) (j : ℕ) : Cnt ℕ :=
  numC gR (do
    let n ← Block.cardPBR nD w k
    let r ← addN n j
    fReflR nD w k t r)

/-- **The generator of the description of the amplified word** (Lemma 9.2). The wires are
numbered by the counted family `gR` on their ranks; `csP` describes the relabelled selection
circuit and is used for each of its three occurrences. The gate lists of the mode logic, of the
two-coin preparation and its reverse, of the reflection and of the sign are computed once; the
round is described once and repeated `1608` times. -/
def ampR (nD w k t : ℕ) (gR : ℕ → Cnt ℕ) (csP : Prg ρ ℕ) : Cnt (Prg ρ ℕ) := do
  let oL ← orGR nD w k gR
  let fL ← flagGR nD w k gR
  let wL ← swapGR nD w k gR
  let pL ← Coins.prepR k (prepNumR nD w k t gR)
  let aL ← reverseC pL
  let fl ← numC gR (Block.fWR nD w k)
  let rest ← restWR nD w k gR
  let rL ← ReflGadget.gadgetR fl rest (ancNumR nD w k t gR)
  let nL ← negGadgetR fl
  let oP ← gatesN oL
  let fP ← gatesN fL
  let wP ← gatesN wL
  let pP ← gatesN pL
  let aP ← gatesN aL
  let rP ← gatesN rL
  let nP ← gatesN nL
  let sP ← cSP oP fP csP
  let saP ← cSAP oP fP wP csP
  let vP ← cVP pP sP aP
  let vaP ← cVP pP saP aP
  let bP ← bodyP rP vaP vP nP
  ampP vP bP

/-! ### Value -/

section Value

variable (S : RuleSem ρ ℕ) {D : Type} [Rk D] {w k t : ℕ}

/-- **The description of the amplified word expands to the relabelled amplified word**
(Lemma 9.2): for a numbering `f` of the wires computed by `gR` on their ranks, and a
description `csP` of the selection circuit relabelled by `f`. -/
theorem ampR_val (f : Graded.Amp.GW D w k t → ℕ) (gR : ℕ → Cnt ℕ)
    (hg : ∀ v : Graded.Amp.GW D w k t, (gR (Rk.rk v)).val = f v)
    (cs : Circ ((Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) ⊕ Fin t)) (csP : Prg ρ ℕ)
    (hcs : Prg.circ S csP = (cs.map Graded.Amp.fSel).map f) :
    Prg.circ S (ampR (Rk.card D) w k t gR csP).val = (Graded.Amp.cAmp cs).map f := by
  have hp : ∀ v : Block.PB D w k, (gR (Rk.rk v)).val = (f ∘ Sum.inl) v := fun v => hg (Sum.inl v)
  have hfl : (numC gR (Block.fWR (Rk.card D) w k)).val =
      f (Sum.inl (Graded.Block.fW : Block.PB D w k)) := numC_val hp Block.fWR_val
  -- the gate lists
  have ho : Prg.circ S (Prg.gates (orGR (Rk.card D) w k gR).val) =
      (Graded.Amp.pers Graded.Amp.orG : Circ (Graded.Amp.GW D w k t)).map f := by
    rw [circ_gates, map_pers, orGR_val _ gR hp]
  have hf : Prg.circ S (Prg.gates (flagGR (Rk.card D) w k gR).val) =
      (Graded.Amp.pers Graded.Amp.flagG : Circ (Graded.Amp.GW D w k t)).map f := by
    rw [circ_gates, map_pers, flagGR_val _ gR hp]
  have hw : Prg.circ S (Prg.gates (swapGR (Rk.card D) w k gR).val) =
      (Graded.Amp.pers Graded.Amp.swapG : Circ (Graded.Amp.GW D w k t)).map f := by
    rw [circ_gates, map_pers, swapGR_val _ gR hp]
  have hpr : (Coins.prepR k (prepNumR (Rk.card D) w k t gR)).val =
      (Graded.Coins.prep k).map (Gate.map (f ∘ Graded.Amp.fPrep)) :=
    Coins.prepR_val _ _ fun v => numC_val hg (fPrepR_val (D := D) (w := w) (t := t) v)
  have hpP : Prg.circ S (Prg.gates (Coins.prepR k (prepNumR (Rk.card D) w k t gR)).val) =
      (Graded.Amp.cPrep : Circ (Graded.Amp.GW D w k t)).map f := by
    rw [circ_gates, map_cPrep, hpr]
  have haP : Prg.circ S
      (Prg.gates (reverseC (Coins.prepR k (prepNumR (Rk.card D) w k t gR)).val).val) =
      (Graded.Amp.cPrepA : Circ (Graded.Amp.GW D w k t)).map f := by
    rw [circ_gates, reverseC_val, map_cPrepA, hpr]
  have hanc : ∀ j : Fin (Graded.Amp.restW (D := D) (w := w) (k := k)).length,
      (ancNumR (Rk.card D) w k t gR j).val = (f ∘ Graded.Amp.fRefl) (Sum.inr j) := by
    intro j
    have h := fReflR_val (D := D) (w := w) (k := k) (t := t) (Sum.inr j)
    simp only [Rk.rk_inr, Rk.rk_fin] at h
    refine numC_val hg ?_
    simp only [val_bind, addN_val, Block.cardPBR_val]
    exact h
  have hrP : Prg.circ S (Prg.gates (ReflGadget.gadgetR
      (numC gR (Block.fWR (Rk.card D) w k)).val (restWR (Rk.card D) w k gR).val
      (ancNumR (Rk.card D) w k t gR)).val) =
      (Graded.Amp.cRefl : Circ (Graded.Amp.GW D w k t)).map f := by
    rw [circ_gates, map_cRefl, hfl, restWR_val _ gR hp]
    exact congrArg Circ.ofList
      (ReflGadget.gadgetR_val _ _ _ (f ∘ Graded.Amp.fRefl) _ hanc)
  have hnP : Prg.circ S (Prg.gates (negGadgetR (numC gR (Block.fWR (Rk.card D) w k)).val).val) =
      (Graded.Amp.cNeg : Circ (Graded.Amp.GW D w k t)).map f := by
    rw [circ_gates, map_cNeg, hfl, negGadgetR_val]
  have hv := cVP_val S hpP (cSP_val S ho hf hcs) haP
  have hva := cVP_val S hpP (cSAP_val S ho hf hw hcs) haP
  simp only [ampR, val_bind, gatesN_val]
  exact ampP_val S hv (bodyP_val S hrP hva hv hnP)

/-- **The description for the numbering by ranks** (`ampR_val` with `gR = pure`). -/
theorem ampR_val_rk (cs : Circ ((Fin 2 ⊕ (Fin (k + 1) ⊕ (D ⊕ Fin w))) ⊕ Fin t))
    (csP : Prg ρ ℕ) (hcs : Prg.circ S csP =
      (cs.map Graded.Amp.fSel).map fun v : Graded.Amp.GW D w k t => (Rk.rk v : ℕ)) :
    Prg.circ S (ampR (Rk.card D) w k t pure csP).val =
      (Graded.Amp.cAmp cs).map fun v : Graded.Amp.GW D w k t => (Rk.rk v : ℕ) :=
  ampR_val S _ pure (fun _ => rfl) cs csP hcs

end Value

/-! ### Lengths of the gate lists -/

@[simp] lemma length_orGR (nD w k : ℕ) (wR : ℕ → Cnt ℕ) : (orGR nD w k wR).val.length = 6 := by
  simp [orGR]

@[simp] lemma length_flagGR (nD w k : ℕ) (wR : ℕ → Cnt ℕ) :
    (flagGR nD w k wR).val.length = 5 := by
  simp [flagGR]

@[simp] lemma length_swapGR (nD w k : ℕ) (wR : ℕ → Cnt ℕ) :
    (swapGR nD w k wR).val.length = 3 := by
  simp [swapGR]

@[simp] lemma length_negGadgetR (v : ℕ) : (negGadgetR v).val.length = 4 := by
  simp [negGadgetR]

/-- The two-coin preparation has `38 · 2^k − 18` gates. -/
lemma length_prepR (k : ℕ) (wR : ℕ → Cnt ℕ) :
    (Coins.prepR k wR).val.length + 18 = 38 * 2 ^ k := by
  have hl := Coins.length_treeR k wR k (numC wR (Coins.eTR k)).val
  simp only [Coins.prepR, val_bind, litC_val, appendC_val, reverseC_val, List.length_append,
    List.length_reverse, Coins.length_bellPrepR, List.length_cons, List.length_nil]
  omega

/-- The reflection gadget has at most `4 |rest| + 3` gates. -/
lemma length_gadgetR_le (t₀ : ℕ) (rest : List ℕ) (ancR : ℕ → Cnt ℕ) :
    (ReflGadget.gadgetR t₀ rest ancR).val.length ≤ 4 * rest.length + 3 := by
  have h := ReflGadget.length_fwdR_le t₀ rest ancR
  simp only [ReflGadget.gadgetR, val_bind, litC_val, reverseC_val, appendC_val,
    List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  omega

/-! ### Cost -/

section Cost

/-- The layout of the preparation stays below the number of wires `nD + 2w + 3k + t + 13`. -/
lemma fPrepR_val_lt {nD w k t r : ℕ} (hr : r < 2 * k + 6) :
    (fPrepR nD w k t r).val < nD + 2 * w + 3 * k + t + 13 := by
  simp only [fPrepR, val_bind, addN_val, ltC_val]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h
    simp only [Block.pWR, val_bind, addN_val]
    omega
  · simp only [decide_eq_true_eq] at h
    simp only [val_bind, subC_val, addN_val, Block.cardPBR, Block.mWR, Block.pWR]
    omega

/-- The layout of the ladder ancillas stays below the number of wires. -/
lemma fReflR_val_lt {nD w k t j : ℕ} (hj : j < w + k + 4) :
    (fReflR nD w k t ((Block.cardPBR nD w k).val + j)).val < nD + 2 * w + 3 * k + t + 13 := by
  have hn : (Block.cardPBR nD w k).val = nD + (w + (k + 2 + 3)) := by
    simp [Block.cardPBR, Block.mWR, Block.pWR]
  simp only [fReflR, val_bind, ltC_val]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h
    omega
  · simp only [val_bind, subC_val, addN_val]
    omega

section Pieces

variable {Z cg nD w k t : ℕ} {gR : ℕ → Cnt ℕ}

lemma prepNumR_cost_le (hZ : nD + 2 * w + 3 * k + t + 16 < 2 ^ Z)
    (hg : ∀ r, r < nD + 2 * w + 3 * k + t + 13 → (gR r).cost ≤ cg) {r : ℕ}
    (hr : r < 2 * k + 6) : (prepNumR nD w k t gR r).cost ≤ 10 * cB Z + cg := by
  have h₁ := fPrepR_cost_le (Z := Z) nD w k t r (by omega) (by omega)
  have h₂ := hg _ (fPrepR_val_lt (nD := nD) (w := w) (t := t) hr)
  rw [prepNumR, numC_cost]
  omega

lemma ancNumR_cost_le (hZ : nD + 2 * w + 3 * k + t + 16 < 2 ^ Z)
    (hg : ∀ r, r < nD + 2 * w + 3 * k + t + 13 → (gR r).cost ≤ cg) {j : ℕ}
    (hj : j < w + k + 4) : (ancNumR nD w k t gR j).cost ≤ 15 * cB Z + cg := by
  have hn : (Block.cardPBR nD w k).val = nD + (w + (k + 2 + 3)) := by
    simp [Block.cardPBR, Block.mWR, Block.pWR]
  have h₁ : (Block.cardPBR nD w k).cost ≤ 4 * cB Z := Block.cardPBR_cost_le nD w k (by omega)
  have h₂ : cN (Block.cardPBR nD w k).val j ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h₃ := fReflR_cost_le (Z := Z) nD w k t ((Block.cardPBR nD w k).val + j) (by omega) hZ
  have h₄ := hg _ (fReflR_val_lt (nD := nD) (t := t) hj)
  simp only [ancNumR, numC_cost, cost_bind, addN_cost, val_bind, addN_val]
  omega

end Pieces

/-- **The cost of the generator of the amplified word**, for operands below `2^Z` and a
numbering of cost at most `cg` on the ranks of the `nD + 2w + 3k + t + 13` wires. -/
theorem ampR_cost_le {Z cg : ℕ} (nD w k t : ℕ) (gR : ℕ → Cnt ℕ) (csP : Prg ρ ℕ)
    (hZ : nD + 2 * w + 3 * k + t + 16 < 2 ^ Z)
    (hg : ∀ r, r < nD + 2 * w + 3 * k + t + 13 → (gR r).cost ≤ cg) :
    (ampR nD w k t gR csP).cost ≤ 200 * (2 ^ k * (k + 1) + w + k + 5) * (cB Z + cg + 1) := by
  have hZ' : nD + w + k + 8 < 2 ^ Z := by omega
  have hw : ∀ r, r < nD + w + k + 5 → (gR r).cost ≤ cg := fun r hr => hg r (by omega)
  have h₁ := orGR_cost_le nD w k gR hZ' hw
  have h₂ := flagGR_cost_le nD w k gR hZ' hw
  have h₃ := swapGR_cost_le nD w k gR hZ' hw
  have h₄ := Coins.prepR_cost_le (Z := Z) (cw := 10 * cB Z + cg) k (prepNumR nD w k t gR)
    (by omega) fun r hr => prepNumR_cost_le hZ hg hr
  have h₅ := length_prepR k (prepNumR nD w k t gR)
  have h₆ : (numC gR (Block.fWR nD w k)).cost ≤ 4 * cB Z + cg := by
    have a₁ := Block.fWR_cost_le nD w k hZ'
    have a₂ := hw (Block.fWR nD w k).val (by simp [Block.fWR, Block.mWR, Block.pWR]; omega)
    rw [numC_cost]
    omega
  have h₇ := restWR_cost_le nD w k gR hZ' hw
  have hl := length_restWR nD w k gR
  have hne : (restWR nD w k gR).val ≠ [] := by
    intro h
    rw [h] at hl
    simp at hl
  have h₈ := ReflGadget.gadgetR_cost_le (Z := Z) (numC gR (Block.fWR nD w k)).val
    (restWR nD w k gR).val hne (ancNumR nD w k t gR) (15 * cB Z + cg) (by rw [hl]; omega)
    fun j hj => ancNumR_cost_le hZ hg (by rw [hl] at hj; exact hj)
  rw [hl] at h₈
  simp only [ampR, cost_bind, gatesN_cost, cSP_cost, cSAP_cost, cVP_cost, bodyP_cost, ampP_cost,
    reverseC_cost, negGadgetR_cost]
  generalize cB Z = B at *
  generalize 2 ^ k = P at *
  nlinarith [Nat.zero_le (P * k * B), Nat.zero_le (P * k * cg), Nat.zero_le (P * k),
    Nat.zero_le (P * B), Nat.zero_le (P * cg), Nat.zero_le (w * B), Nat.zero_le (w * cg),
    Nat.zero_le (k * B), Nat.zero_le (k * cg)]

/-- **The cost of the generator for the numbering by ranks.** -/
theorem ampR_cost_le_rk {Z : ℕ} (nD w k t : ℕ) (csP : Prg ρ ℕ)
    (hZ : nD + 2 * w + 3 * k + t + 16 < 2 ^ Z) :
    (ampR nD w k t pure csP).cost ≤ 200 * (2 ^ k * (k + 1) + w + k + 5) * (cB Z + 1) := by
  have := ampR_cost_le (cg := 0) nD w k t pure csP hZ fun _ _ => le_refl 0
  simpa using this

end Cost

/-! ### Size and work of the description -/

section Size

variable (S : RuleSem ρ ℕ)

/-- **The size of the description**: three copies of the description of the selection, the
mode logic, two copies of the preparation in each of the two `V`s and two reflections. -/
theorem ampR_size_le (nD w k t : ℕ) (gR : ℕ → Cnt ℕ) (csP : Prg ρ ℕ) :
    Prg.size S (ampR nD w k t gR csP).val ≤
      3 * Prg.size S csP + 228 * 2 ^ k + 8 * (w + k) + 45 := by
  have hP := length_prepR k (prepNumR nD w k t gR)
  have hG := length_gadgetR_le (numC gR (Block.fWR nD w k)).val (restWR nD w k gR).val
    (ancNumR nD w k t gR)
  rw [length_restWR] at hG
  have hN : Nat.size 1608 ≤ 11 := Nat.size_le.2 (by norm_num)
  simp only [ampR, ampP, bodyP, cVP, cSP, cSAP, val_bind, gatesN_val, seqN_val, repN_val,
    Prg.size, length_orGR, length_flagGR, length_swapGR, reverseC_val, List.length_reverse,
    length_negGadgetR]
  omega

/-- **The work of the controller on the description**: `3217` runs of the description of the
selection, each with its preparations and mode logic, and `3216` reflections. -/
theorem ampR_work_le (wc nD w k t : ℕ) (gR : ℕ → Cnt ℕ) (csP : Prg ρ ℕ) :
    Prg.work S wc (ampR nD w k t gR csP).val ≤
      3217 * (Prg.work S wc csP + 1) + 3217 * (wc * (76 * 2 ^ k + 4 * (w + k) + 5) + 15) := by
  have hP := length_prepR k (prepNumR nD w k t gR)
  have hG := length_gadgetR_le (numC gR (Block.fWR nD w k)).val (restWR nD w k gR).val
    (ancNumR nD w k t gR)
  rw [length_restWR] at hG
  simp only [ampR, ampP, bodyP, cVP, cSP, cSAP, val_bind, gatesN_val, seqN_val, repN_val,
    Prg.work, length_orGR, length_flagGR, length_swapGR, reverseC_val, List.length_reverse,
    length_negGadgetR]
  generalize Prg.work S wc csP = C
  generalize (Coins.prepR k (prepNumR nD w k t gR)).val.length = P at hP ⊢
  generalize (ReflGadget.gadgetR (numC gR (Block.fWR nD w k)).val (restWR nD w k gR).val
    (ancNumR nD w k t gR)).val.length = G at hG ⊢
  have e₁ : wc * P + wc * 18 = wc * (38 * 2 ^ k) := by rw [← Nat.mul_add, hP]
  have e₂ : wc * G ≤ wc * (4 * (w + k + 4) + 3) := Nat.mul_le_mul_left _ hG
  nlinarith [Nat.zero_le (wc * w), Nat.zero_le (wc * k), Nat.zero_le (wc * 2 ^ k)]

end Size

end Generator

end Amp

end Gen

end Graded
