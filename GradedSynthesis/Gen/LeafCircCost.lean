import GradedSynthesis.Gen.LeafCirc

/-!
# The cost of generating the leaf circuit (Section 5.4 leaves)

Explicit bounds on the bit operations charged by the generators of `Gen/LeafCirc.lean`
(Theorem 2.2). With a numbering `pR` of the leaf circuit's wires costing at most `cp` on their
ranks, every operand below `2^Z` (`DecZ` for the decoder, `LeafZ` for the rest):

* `leafGR_cost_le`: the gate list `Micro.leafG (Micro.decPB B bexp m K)` costs at most the bound
  `decBound` of the compiled decoder (`Gen/LeafMicro.lean`) plus
  `1000 (nD + m + bexp + 1) (cp + cB Z + 1)`;
* `length_leafGR_le`: it has at most `20 nD + 2 m + 200 bexp + 200` gates;
* `leafCircR_cost_le`: the rewriting in the elementary gate set adds three operations and
  `3 cB Z + 4` per gate.
-/

open Graded.Micro.SLP

namespace Graded

namespace Gen

open Exec

namespace Micro

/-- **The bound of the compiled decoder** (`decPBCompileR_cost_le`), with numbering cost `cw`. -/
def decBound (B bexp m K Z cw : ℕ) : ℕ :=
  8 * cB Z + K * ((m + Prog.k2 bexp + 1) *
      ((9 * B + 51) * cB Z + 3 * (3 * cB Z) + 30) + 14 * cB Z +
        (stepLen (Prog.k2 bexp) m + 2) * cB Z + stepLen (Prog.k2 bexp) m + 1) + 4 +
      5 * cB Z + _root_.Graded.Micro.nD bexp m K * (4 * cB Z + 1) +
      (_root_.Graded.Micro.nD bexp m K + (Prog.k2 bexp + 2) + 1) *
        (6 * cB Z + 3 * cw + 2 * cB Z + 20)

lemma decBound_mono {B bexp m K Z cw cw' : ℕ} (h : cw ≤ cw') :
    decBound B bexp m K Z cw ≤ decBound B bexp m K Z cw' := by
  unfold decBound
  gcongr

/-- The operand bound of the leaf circuit's generator. -/
def LeafZ (B bexp m K Z : ℕ) : Prop :=
  DecZ B bexp m K Z ∧
    K + m + _root_.Graded.Micro.nD bexp m K + 8 * bexp + 8 * m + B + 40 < 2 ^ Z

lemma thenR_cost (φR wR : ℕ → Cnt ℕ) (r : ℕ) :
    (thenR φR wR r).cost = (φR r).cost + (wR (φR r).val).cost := by
  simp [thenR]

lemma thenR_val (φR wR : ℕ → Cnt ℕ) (r : ℕ) : (thenR φR wR r).val = (wR (φR r).val).val := by
  simp [thenR]

section Costs

variable {bexp m K : ℕ}

/-- **The temporaries are numbered by their ranks** (`Micro.eT`). -/
lemma eT_val (x : _root_.Graded.Micro.ScrM bexp m K ⊕ Fin 3) :
    ((_root_.Graded.Micro.eT x : Fin (_root_.Graded.Micro.tL bexp m K)) : ℕ) =
      (Rk.rk x : Fin (Rk.card (_root_.Graded.Micro.ScrM bexp m K ⊕ Fin 3))) :=
  Rk.eqvOfCard_apply _ x

/-- The forward enable `Micro.efE` has rank `|IWm|` among the wires `Micro.IWE`. -/
lemma rk_efE : ((Rk.rk (_root_.Graded.Micro.efE : _root_.Graded.Micro.IWE bexp m K) :
    Fin (Rk.card (_root_.Graded.Micro.IWE bexp m K))) : ℕ) = (iwOff bexp m K).card := by
  rw [← card_IWm]; rfl

/-- The adjoint enable `Micro.eaE` has rank `|IWm| + 1`. -/
lemma rk_eaE : ((Rk.rk (_root_.Graded.Micro.eaE : _root_.Graded.Micro.IWE bexp m K) :
    Fin (Rk.card (_root_.Graded.Micro.IWE bexp m K))) : ℕ) = (iwOff bexp m K).card + 1 := by
  rw [← card_IWm]; rfl

/-- The ancilla of the controlled gates `Micro.anE` has rank `|IWm| + 2`. -/
lemma rk_anE : ((Rk.rk (_root_.Graded.Micro.anE : _root_.Graded.Micro.IWE bexp m K) :
    Fin (Rk.card (_root_.Graded.Micro.IWE bexp m K))) : ℕ) = (iwOff bexp m K).card + 2 := by
  rw [← card_IWm]; rfl

/-- The number of interpreter wires. -/
lemma iwOff_card (bexp m K : ℕ) : (iwOff bexp m K).card =
    K + m + _root_.Graded.Micro.nD bexp m K + 5 * bexp + 4 := by
  simp only [iwOff]; ring

/-- The placement of the decoder costs at most `2 cB Z` and stays among the interpreter wires. -/
lemma φDR_cost_val {Z : ℕ} (r : ℕ)
    (hr : r < K + m + _root_.Graded.Micro.nD bexp m K + (Prog.k2 bexp + 2))
    (hZ : K + m + _root_.Graded.Micro.nD bexp m K + 5 * bexp + 4 < 2 ^ Z) :
    (φDR (iwOff bexp m K) r).cost ≤ 2 * cB Z ∧
      (φDR (iwOff bexp m K) r).val < (iwOff bexp m K).card := by
  have hk2 : Prog.k2 bexp = 2 * bexp + 1 := rfl
  rw [iwOff_card]
  have e1 : cN r (K + m) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN r (bexp + 1) ≤ cB Z := cN_le_cB (by omega) (by omega)
  by_cases h : r < K + m
  · simp only [φDR, iwOff, cost_bind, ltC_cost, ltC_val, decide_eq_true h, ↓reduceIte, cost_pure,
      val_bind, val_pure]
    omega
  · simp only [φDR, iwOff, cost_bind, ltC_cost, ltC_val, decide_eq_false h, Bool.false_eq_true,
      ↓reduceIte, addN_cost, val_bind, addN_val]
    omega

/-- The placement of the flag test costs at most `5 cB Z` and stays among the interpreter
wires. -/
lemma φFR_cost_val {Z : ℕ} (r : ℕ) (hr : r < 2 + 4 * bexp)
    (hZ : K + m + _root_.Graded.Micro.nD bexp m K + 5 * bexp + 4 < 2 ^ Z) :
    (φFR (iwOff bexp m K) r).cost ≤ 5 * cB Z ∧
      (φFR (iwOff bexp m K) r).val < (iwOff bexp m K).card := by
  rw [iwOff_card]
  have e1 : cN r (2 * bexp + 1) ≤ cB Z := cN_le_cB (by omega) (by omega)
  by_cases h1 : r < 2 * bexp + 1
  · have e2 : cN r 0 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e3 : cN bexp r ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e4 : cN (K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K) r ≤ cB Z :=
      cN_le_cB (by omega) (by omega)
    have e5 : cN (K + m) r ≤ cB Z := cN_le_cB (by omega) (by omega)
    by_cases h0 : r = 0
    · subst h0
      simp only [φFR, flagInWR, iwOff, cost_bind, ltC_cost, ltC_val, eqN_cost, eqN_val,
        decide_eq_true h1, ↓reduceIte, decide_true, cost_pure, val_bind, val_pure]
      omega
    · by_cases h2 : bexp < r
      · simp only [φFR, flagInWR, iwOff, cost_bind, ltC_cost, ltC_val, eqN_cost, eqN_val,
          decide_eq_true h1, ↓reduceIte, decide_eq_false h0, Bool.false_eq_true,
          decide_eq_true h2, addN_cost, val_bind, addN_val]
        omega
      · simp only [φFR, flagInWR, iwOff, cost_bind, ltC_cost, ltC_val, eqN_cost, eqN_val,
          decide_eq_true h1, ↓reduceIte, decide_eq_false h0, Bool.false_eq_true,
          decide_eq_false h2, addN_cost, val_bind, addN_val]
        omega
  · have e2 : cN r (2 * bexp + 1 + 2 * bexp) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e3 : cN r (2 * bexp + 1) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e4 : cN (K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K + (2 * bexp + 3))
        (r - (2 * bexp + 1)) ≤ cB Z := cN_le_cB (by omega) (by omega)
    by_cases h2 : r < 2 * bexp + 1 + 2 * bexp
    · simp only [φFR, iwOff, cost_bind, ltC_cost, ltC_val, decide_eq_false h1, Bool.false_eq_true,
        ↓reduceIte, decide_eq_true h2, subC_cost, subC_val, addN_cost, val_bind, addN_val]
      omega
    · simp only [φFR, iwOff, cost_bind, ltC_cost, ltC_val, decide_eq_false h1, Bool.false_eq_true,
        ↓reduceIte, decide_eq_false h2, cost_pure, val_bind, val_pure]
      omega

lemma hAR_cost_le {Z : ℕ} (o : IWOff) (m : ℕ) (iwR : ℕ → Cnt ℕ) (cw : ℕ)
    (hZ : o.q0 + m < 2 ^ Z) (hw : ∀ i, i < m → (iwR (o.q0 + i)).cost ≤ cw) :
    (hAR o m iwR).cost ≤ m * (2 * cB Z + cw + 1) := by
  simp only [hAR, cost_bind, rangeC_val']
  have h1 := rangeC_cost_le' (n := m) (Z := Z) (by omega)
  have h2 := mapC_cost_le (fun i => do
    let r ← addrWR o i
    let w ← iwR r
    pure (Gate.h w) : ℕ → Cnt (Gate ℕ)) (List.range m) (B := cB Z + cw) (fun i hi => by
      rw [List.mem_range] at hi
      have e1 : cN o.q0 i ≤ cB Z := cN_le_cB (by omega) (by omega)
      have := hw i hi
      simp only [addrWR, cost_bind, addN_cost, addN_val, cost_pure]
      omega)
  rw [List.length_range] at h2
  nlinarith

lemma restOpR_cost_le {Z : ℕ} (iwR : ℕ → Cnt ℕ) (cw : ℕ)
    (hZ : K + m + _root_.Graded.Micro.nD bexp m K + 5 * bexp + 4 < 2 ^ Z)
    (hw : ∀ r, r < (iwOff bexp m K).card → (iwR r).cost ≤ cw) :
    (restOpR (iwOff bexp m K) iwR).cost ≤ 2 * bexp * (7 * cB Z + 2 * cw + 1) + 3 * cw +
      6 * cB Z + 4 * bexp + 10 := by
  have hc := iwOff_card bexp m K
  -- the families
  have hk : ∀ b, b < bexp → (thenR (kWR (iwOff bexp m K)) iwR b).cost ≤ 3 * cB Z + cw := by
    intro b hb
    have e1 : cN bexp b ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e2 : cN 1 (bexp + b) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e3 : cN (K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K) (1 + (bexp + b)) ≤ cB Z :=
      cN_le_cB (by omega) (by omega)
    have e4 := hw ((K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K) + (1 + (bexp + b)))
      (by omega)
    simp only [thenR, kWR, obOR, dOutWR, iwOff, cost_bind, val_bind, addN_cost, addN_val]
    omega
  have hi : ∀ b, b < bexp → (thenR (iWR (iwOff bexp m K)) iwR b).cost ≤ 3 * cB Z + cw := by
    intro b hb
    have e2 : cN 1 b ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e3 : cN (K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K) (1 + b) ≤ cB Z :=
      cN_le_cB (by omega) (by omega)
    have e4 := hw ((K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K) + (1 + b)) (by omega)
    simp only [thenR, iWR, obOR, dOutWR, iwOff, cost_bind, val_bind, addN_cost, addN_val]
    omega
  have hd : ∀ b, b < bexp → (thenR (dataWR (iwOff bexp m K)) iwR b).cost ≤ 3 * cB Z + cw := by
    intro b hb
    have e3 : cN (K + m + 1) b ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e4 := hw (K + m + 1 + b) (by omega)
    simp only [thenR, dataWR, iwOff, cost_bind, addN_cost, addN_val]
    omega
  have c1 := Leaf.cxRegLR_cost_le (Z := Z) bexp (thenR (kWR (iwOff bexp m K)) iwR)
    (thenR (dataWR (iwOff bexp m K)) iwR) (3 * cB Z + cw) (by omega)
    (fun i hi' => ⟨hk i hi', hd i hi'⟩)
  have c2 := Leaf.cxRegLR_cost_le (Z := Z) bexp (thenR (iWR (iwOff bexp m K)) iwR)
    (thenR (dataWR (iwOff bexp m K)) iwR) (3 * cB Z + cw) (by omega)
    (fun i hi' => ⟨hi i hi', hd i hi'⟩)
  have f1 := hw (K + m) (by omega)
  have p1 : cN 2 bexp ≤ cB Z := cN_le_cB (by omega) (by omega)
  have p2 : cN 1 (2 * bexp) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have p3 : cN (K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K) (1 + 2 * bexp) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have p4 := hw ((K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K) + (1 + 2 * bexp)) (by omega)
  have q2 : cN (2 * bexp) 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have q3 : cN (K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K) (2 * bexp + 2) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have q4 := hw ((K + m + 1 + bexp + _root_.Graded.Micro.nD bexp m K) + (2 * bexp + 2)) (by omega)
  simp only [restOpR, flagWR, partWR, osWR, osOR, obOR, dOutWR, iwOff, cost_bind, cost_pure,
    val_bind, val_pure, addN_cost, addN_val, mulC_cost, mulC_val, appendC_cost, appendC_val,
    List.length_append,
    List.length_cons, List.length_nil, Leaf.length_cxRegLR]
  simp only [iwOff] at c1 c2
  nlinarith

end Costs


/-! ### The assemblies -/

lemma cFwdR_cost_le (fw cp ro : List (Gate ℕ)) (ef an : ℕ) :
    (cFwdR fw cp ro ef an).cost ≤ 5 * fw.length + 34 * cp.length + 12 * ro.length + 4 := by
  have h1 := Leaf.ctrlListR_cost_le ef an cp
  have h2 := Leaf.ctrlListR_cost_le ef an ro
  have h3 := Leaf.length_ctrlListR_le ef an cp
  simp only [cFwdR, cost_bind, appendC_cost, appendC_val, Leaf.reverseC_cost,
    Leaf.reverseC_val, List.length_append, List.length_reverse]
  omega

lemma length_cFwdR_le (fw cp ro : List (Gate ℕ)) (ef an : ℕ) :
    (cFwdR fw cp ro ef an).val.length ≤ 2 * fw.length + 11 * cp.length + 11 * ro.length := by
  have h3 := Leaf.length_ctrlListR_le ef an cp
  have h4 := Leaf.length_ctrlListR_le ef an ro
  simp only [cFwdR, val_bind, appendC_val, Leaf.reverseC_val, List.length_append,
    List.length_reverse]
  omega

lemma cAdjR_cost_le (fw cp ro : List (Gate ℕ)) (ea an : ℕ) :
    (cAdjR fw cp ro ea an).cost ≤ 3 * fw.length + 23 * cp.length + 47 * ro.length + 5 := by
  have h0 := Leaf.adjLR_cost ro
  have hl := Leaf.length_adjLR ro
  have h1 := Leaf.ctrlListR_cost_le ea an (Leaf.adjLR ro).val
  have h2 := Leaf.ctrlListR_cost_le ea an cp
  have h3 := Leaf.length_ctrlListR_le ea an (Leaf.adjLR ro).val
  have h4 := Leaf.length_ctrlListR_le ea an cp
  rw [hl] at h1 h3
  simp only [cAdjR, cost_bind, appendC_cost, appendC_val, Leaf.reverseC_cost,
    Leaf.reverseC_val, List.length_append]
  omega

lemma length_cAdjR_le (fw cp ro : List (Gate ℕ)) (ea an : ℕ) :
    (cAdjR fw cp ro ea an).val.length ≤ 2 * fw.length + 11 * cp.length + 11 * ro.length := by
  have hl := Leaf.length_adjLR ro
  have h3 := Leaf.length_ctrlListR_le ea an (Leaf.adjLR ro).val
  have h4 := Leaf.length_ctrlListR_le ea an cp
  rw [hl] at h3
  simp only [cAdjR, val_bind, appendC_val, Leaf.reverseC_val, List.length_append,
    List.length_reverse]
  omega

lemma midER_cost (ha dc cf ca : List (Gate ℕ)) :
    (midER ha dc cf ca).cost =
      5 * ha.length + 5 * dc.length + 3 * cf.length + 2 * ca.length + 5 := by
  simp only [midER, cost_bind, appendC_cost, appendC_val, List.length_append]
  ring

lemma length_midER (ha dc cf ca : List (Gate ℕ)) :
    (midER ha dc cf ca).val.length = 2 * ha.length + 2 * dc.length + cf.length + ca.length := by
  simp only [midER, val_bind, appendC_val, List.length_append]
  ring

lemma enGR_cost_le {Z : ℕ} (cI : ℕ) (xR : ℕ → Cnt ℕ) (cp : ℕ) (hZ : cI + 4 < 2 ^ Z)
    (hx : ∀ r, r ≤ cI + 3 → (xR r).cost ≤ cp) : (enGR cI xR).cost ≤ 4 * cp + 2 * cB Z := by
  have e1 : cN 2 cI ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN (2 + cI) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have x0 := hx 0 (by omega)
  have x1 := hx 1 (by omega)
  have x2 := hx (2 + cI) (by omega)
  have x3 := hx (2 + cI + 1) (by omega)
  simp only [enGR, cost_bind, addN_cost, addN_val, cost_pure]
  omega

lemma length_enGR (cI : ℕ) (xR : ℕ → Cnt ℕ) : (enGR cI xR).val.length = 4 := by
  simp [enGR]

lemma leafGAsmR_cost (en mid : List (Gate ℕ)) :
    (leafGAsmR en mid).cost = 2 * en.length + mid.length + 2 := by
  simp only [leafGAsmR, cost_bind, appendC_cost, appendC_val, List.length_append]
  ring

lemma length_leafGAsmR (en mid : List (Gate ℕ)) :
    (leafGAsmR en mid).val.length = 2 * en.length + mid.length := by
  simp only [leafGAsmR, val_bind, appendC_val, List.length_append]
  ring

/-! ### Lengths of the pieces -/

lemma length_decPBCompileR_le (B bexp m K : ℕ) (wR : ℕ → Cnt ℕ) :
    (decPBCompileR B bexp m K wR).val.length ≤
      8 * _root_.Graded.Micro.nD bexp m K + (2 * bexp + 3) := by
  have hl : (decDataR B bexp m K).val.1.length = _root_.Graded.Micro.nD bexp m K := by
    rw [(decDataR_val B bexp m K).1, _root_.Graded.Micro.length_decGatesB]
  simp only [decPBCompileR, val_bind, addN_val, lenC_val, k2R_val]
  have := BProg.length_compileR_le (K + m) (K + m + (decDataR B bexp m K).val.1.length)
    (Prog.k2 bexp + 2) wR (decOutR (Prog.k2 bexp) (decDataR B bexp m K).val.2)
    (SLP.toBProgGatesR (K + m) (decDataR B bexp m K).val.1).val
  rw [SLP.length_toBProgGatesR, hl] at this
  rw [hl]
  have hk2 : Prog.k2 bexp = 2 * bexp + 1 := rfl
  omega

lemma length_flagPFwdR_le (bexp : ℕ) (wR : ℕ → Cnt ℕ) :
    (flagPFwdR bexp wR).val.length ≤ 8 * bexp := by
  simp only [flagPFwdR, val_bind, mulC_val, addN_val]
  have := BProg.length_fwdR_le (1 + 2 * bexp) wR (flagRkGatesR bexp).val
  rw [(flagRkGatesR_props bexp).1] at this
  omega

lemma length_flagPCopyOutR (bexp : ℕ) (wR : ℕ → Cnt ℕ) :
    (flagPCopyOutR bexp wR).val.length = 1 := by
  simp only [flagPCopyOutR, val_bind, mulC_val, addN_val, accIdxR_val]
  exact BProg.length_copyOutR _ _ _ _

/-- **The length of the leaf circuit's gate list.** -/
theorem length_leafGR_le (B bexp m K : ℕ) (pR : ℕ → Cnt ℕ) :
    (leafGR B bexp m K pR).val.length ≤
      20 * _root_.Graded.Micro.nD bexp m K + 2 * m + 200 * bexp + 200 := by
  have hd := length_decPBCompileR_le B bexp m K
    (thenR (φDR (iwOff bexp m K)) (ieOf pR))
  have hf := length_flagPFwdR_le bexp (thenR (φFR (iwOff bexp m K)) (ieOf pR))
  have hc := length_flagPCopyOutR bexp (thenR (φFR (iwOff bexp m K)) (ieOf pR))
  have hr := length_restOpR (iwOff bexp m K) (ieOf pR)
  have hh := length_hAR (iwOff bexp m K) m (ieOf pR)
  simp only [leafGR, val_bind, nDR_val, iwOffR_val, length_leafGAsmR, length_enGR,
    length_midER]
  simp only [decCPR, fwdFR, copyFR, show (iwOff bexp m K).bx = bexp from rfl] at hd hf hc hr ⊢
  set fw := (flagPFwdR bexp (thenR (φFR (iwOff bexp m K)) (ieOf pR))).val
  set cp := (flagPCopyOutR bexp (thenR (φFR (iwOff bexp m K)) (ieOf pR))).val
  set ro := (restOpR (iwOff bexp m K) (ieOf pR)).val
  have h1 := length_cFwdR_le fw cp ro (ieOf pR (iwOff bexp m K).card).val
    (ieOf pR ((iwOff bexp m K).card + 2)).val
  have h2 := length_cAdjR_le fw cp ro (ieOf pR ((iwOff bexp m K).card + 1)).val
    (ieOf pR ((iwOff bexp m K).card + 2)).val
  simp only [addN_val]
  omega


/-! ### The total -/

lemma nDR_cost_le {Z : ℕ} (bexp m K : ℕ)
    (hZ : stepLen (Prog.k2 bexp) m * K + stepLen (Prog.k2 bexp) m + 4 < 2 ^ Z) :
    (nDR bexp m K).cost ≤ 8 * cB Z := by
  unfold stepLen at hZ
  have hk2 : Prog.k2 bexp = 2 * bexp + 1 := rfl
  have h0 := k2R_cost_le (Z := Z) bexp (by omega)
  have e1 : cN 7 m ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN 4 (Prog.k2 bexp) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN 13 (7 * m) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e4 : cN (13 + 7 * m) (4 * Prog.k2 bexp) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have hK : K < 2 ^ Z := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h]; exact Nat.two_pow_pos Z
    · have : K ≤ (13 + 7 * m + 4 * Prog.k2 bexp) * K := Nat.le_mul_of_pos_left _ (by omega)
      omega
  have e5 : cN (13 + 7 * m + 4 * Prog.k2 bexp) K ≤ cB Z := cN_le_cB (by omega) hK
  have e6 : cN 2 ((13 + 7 * m + 4 * Prog.k2 bexp) * K) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [nDR, cost_bind, k2R_val, mulC_cost, mulC_val, addN_cost, addN_val]
  omega

lemma ieOf_cost (pR : ℕ → Cnt ℕ) (r : ℕ) : (ieOf pR r).cost = cN 2 r + (pR (2 + r)).cost := by
  simp [ieOf]

private lemma leafCost_arith (nD m bexp β cp dec c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
    c15 c16 c17 c18 c19 lfw lcp lro ldc : ℕ)
    (h1 : c1 ≤ 8 * β) (h2 : c2 ≤ 11 * β) (h3 : c3 ≤ m * (2 * β + (β + cp) + 1))
    (h4 : c4 ≤ dec)
    (h5 : c5 ≤ bexp * (12 * β + 3) + 1 + 2 * β + 2 * bexp * (3 * β + 1) + 2 * β +
      2 * bexp * (3 * (5 * β + (β + cp)) + β + 6))
    (h6 : c6 ≤ 8 * β + (2 * β + 2 * (5 * β + (β + cp)) + 1))
    (h7 : c7 ≤ 2 * bexp * (7 * β + 2 * (β + cp) + 1) + 3 * (β + cp) + 6 * β + 4 * bexp + 10)
    (h8 : c8 ≤ β + cp) (h9 : c9 ≤ β) (h10 : c10 ≤ β + cp) (h11 : c11 ≤ β) (h12 : c12 ≤ β + cp)
    (h13 : c13 ≤ 5 * lfw + 34 * lcp + 12 * lro + 4)
    (h14 : c14 ≤ 3 * lfw + 23 * lcp + 47 * lro + 5)
    (h15 : c15 = 5 * m + 5 * ldc + 3 * c18 + 2 * c19 + 5)
    (h16 : c16 ≤ 4 * cp + 2 * β)
    (h17 : c17 = 2 * 4 + (2 * m + 2 * ldc + c18 + c19) + 2)
    (hfw : lfw ≤ 8 * bexp) (hcp : lcp = 1) (hro : lro = 2 * bexp + 3)
    (hdc : ldc ≤ 8 * nD + (2 * bexp + 3))
    (h18 : c18 ≤ 2 * lfw + 11 * lcp + 11 * lro) (h19 : c19 ≤ 2 * lfw + 11 * lcp + 11 * lro) :
    c1 + (c2 + (c3 + (c4 + (c5 + (c6 + (c7 + (c8 + (c9 + (c10 + (c11 + (c12 + (c13 + (c14 +
      (c15 + (c16 + c17))))))))))))))) ≤ dec + 1000 * (nD + m + bexp + 1) * (cp + β + 1) := by
  subst hcp hro h15 h17
  nlinarith [Nat.zero_le (m * β), Nat.zero_le (m * cp), Nat.zero_le (bexp * β),
    Nat.zero_le (bexp * cp), Nat.zero_le (nD * β), Nat.zero_le (nD * cp)]

/-- **The cost of the leaf circuit's gate list**: with `pR` costing at most `cp` on the ranks of
the leaf circuit's wires and `LeafZ B bexp m K Z`, at most the decoder's bound plus
`1000 (nD + m + bexp + 1) (cp + cB Z + 1)`. -/
theorem leafGR_cost_le {Z : ℕ} (B bexp m K : ℕ) (pR : ℕ → Cnt ℕ) (cp : ℕ)
    (hZ : LeafZ B bexp m K Z)
    (hp : ∀ r, r < (iwOff bexp m K).card + 5 → (pR r).cost ≤ cp) :
    (leafGR B bexp m K pR).cost ≤ decBound B bexp m K Z (3 * cB Z + cp) +
      1000 * (_root_.Graded.Micro.nD bexp m K + m + bexp + 1) * (cp + cB Z + 1) := by
  obtain ⟨hD, hN⟩ := hZ
  have hD' := hD
  unfold DecZ at hD'
  have hc := iwOff_card bexp m K
  have hnD := nD_eq_stepLen bexp m K
  have hk2 : Prog.k2 bexp = 2 * bexp + 1 := rfl
  have hS : stepLen (Prog.k2 bexp) m = 13 + 7 * m + 4 * Prog.k2 bexp := rfl
  -- the numbering of the interpreter wires
  have hie : ∀ r, r < (iwOff bexp m K).card + 3 → (ieOf pR r).cost ≤ cB Z + cp := by
    intro r hr
    rw [ieOf_cost]
    have := hp (2 + r) (by omega)
    have : cN 2 r ≤ cB Z := cN_le_cB (by omega) (by omega)
    omega
  have c1 := nDR_cost_le (Z := Z) bexp m K (by omega)
  have c2 := iwOffR_cost_le (Z := Z) bexp m K (_root_.Graded.Micro.nD bexp m K) (by omega)
  have c3 := hAR_cost_le (Z := Z) (iwOff bexp m K) m (ieOf pR) (cB Z + cp)
    (by simp only [iwOff]; omega) (fun i hi => hie _ (by simp only [iwOff] at hc ⊢; omega))
  have c4 := decPBCompileR_cost_le (Z := Z) B bexp m K
    (thenR (φDR (iwOff bexp m K)) (ieOf pR)) (3 * cB Z + cp) hD (fun r hr => by
      obtain ⟨e1, e2⟩ := φDR_cost_val (Z := Z) r hr (by omega)
      rw [thenR_cost]
      have := hie (φDR (iwOff bexp m K) r).val (by omega)
      omega)
  have c5 := flagPFwdR_cost_le (Z := Z) bexp (thenR (φFR (iwOff bexp m K)) (ieOf pR))
    (5 * cB Z + (cB Z + cp)) (by omega) (fun r hr => by
      obtain ⟨e1, e2⟩ := φFR_cost_val (Z := Z) (bexp := bexp) (m := m) (K := K) r (by omega)
        (by omega)
      rw [thenR_cost]
      have := hie (φFR (iwOff bexp m K) r).val (by omega)
      omega)
  have c6 := flagPCopyOutR_cost_le (Z := Z) bexp (thenR (φFR (iwOff bexp m K)) (ieOf pR))
    (5 * cB Z + (cB Z + cp)) (by omega) (fun r hr => by
      obtain ⟨e1, e2⟩ := φFR_cost_val (Z := Z) (bexp := bexp) (m := m) (K := K) r hr (by omega)
      rw [thenR_cost]
      have := hie (φFR (iwOff bexp m K) r).val (by omega)
      omega)
  have c7 := restOpR_cost_le (Z := Z) (bexp := bexp) (m := m) (K := K) (ieOf pR) (cB Z + cp)
    (by omega) (fun r hr => hie r (by omega))
  have c8 := hie (iwOff bexp m K).card (by omega)
  have c9 : cN (iwOff bexp m K).card 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c10 := hie ((iwOff bexp m K).card + 1) (by omega)
  have c11 : cN (iwOff bexp m K).card 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c12 := hie ((iwOff bexp m K).card + 2) (by omega)
  have hd := length_decPBCompileR_le B bexp m K (thenR (φDR (iwOff bexp m K)) (ieOf pR))
  have hf := length_flagPFwdR_le bexp (thenR (φFR (iwOff bexp m K)) (ieOf pR))
  have hcp := length_flagPCopyOutR bexp (thenR (φFR (iwOff bexp m K)) (ieOf pR))
  have hro := length_restOpR (iwOff bexp m K) (ieOf pR)
  have hh := length_hAR (iwOff bexp m K) m (ieOf pR)
  have c16 := enGR_cost_le (Z := Z) (iwOff bexp m K).card pR cp (by omega)
    (fun r hr => hp r (by omega))
  simp only [leafGR, cost_bind, nDR_val, iwOffR_val, addN_cost, addN_val,
    leafGAsmR_cost, length_enGR, length_midER, midER_cost]
  simp only [decCPR, fwdFR, copyFR, show (iwOff bexp m K).bx = bexp from rfl] at hro ⊢
  set fw := (flagPFwdR bexp (thenR (φFR (iwOff bexp m K)) (ieOf pR))).val
  set cp' := (flagPCopyOutR bexp (thenR (φFR (iwOff bexp m K)) (ieOf pR))).val
  set ro := (restOpR (iwOff bexp m K) (ieOf pR)).val
  set dc := (decPBCompileR B bexp m K (thenR (φDR (iwOff bexp m K)) (ieOf pR))).val
  set ef := (ieOf pR (iwOff bexp m K).card).val
  set ea := (ieOf pR ((iwOff bexp m K).card + 1)).val
  set an := (ieOf pR ((iwOff bexp m K).card + 2)).val
  have c13 := cFwdR_cost_le fw cp' ro ef an
  have c14 := cAdjR_cost_le fw cp' ro ea an
  have l13 := length_cFwdR_le fw cp' ro ef an
  have l14 := length_cAdjR_le fw cp' ro ea an
  rw [hh]
  exact leafCost_arith (_root_.Graded.Micro.nD bexp m K) m bexp (cB Z) cp _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ fw.length cp'.length ro.length dc.length c1 c2 c3
    (decBound_mono le_rfl |>.trans' c4) c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 rfl c16 rfl hf hcp
    hro hd l13 l14


lemma wires_map_eq {ι κ : Type*} (h : ι → κ) (g : Gate ι) : (g.map h).wires = g.wires.map h := by
  cases g <;> rfl

/-- The number of wires of the leaf circuit. -/
lemma card_PLT (bexp m K : ℕ) :
    Rk.card (_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) =
      (iwOff bexp m K).card + 5 := by
  have h1 : _root_.Graded.Micro.tL bexp m K =
      Rk.card (_root_.Graded.Micro.ScrM bexp m K ⊕ Fin 3) := by
    rw [Rk.card_eq_fintypeCard]
  have h2 := card_IWm (bexp := bexp) (m := m) (K := K)
  show 2 + (K + Rk.card (_root_.Graded.Micro.QL bexp m)) + _root_.Graded.Micro.tL bexp m K = _
  rw [h1, ← h2]
  show 2 + (K + Rk.card (_root_.Graded.Micro.QL bexp m)) +
      (Rk.card (_root_.Graded.Micro.ScrM bexp m K) + 3) =
    K + (Rk.card (_root_.Graded.Micro.QL bexp m) + Rk.card (_root_.Graded.Micro.ScrM bexp m K)) + 5
  omega

/-- **The cost of the leaf circuit on wire numbers**: the gate list and its rewriting in the
elementary gate set, for a numbering whose numbers lie below `2^Z`. -/
theorem leafCircR_cost_le {Z : ℕ} (B bexp m K : ℕ) (pR : ℕ → Cnt ℕ) (cp : ℕ)
    (hZ : LeafZ B bexp m K Z)
    (hp : ∀ r, r < (iwOff bexp m K).card + 5 → (pR r).cost ≤ cp)
    (hpv : ∀ r, r < (iwOff bexp m K).card + 5 → (pR r).val < 2 ^ Z) :
    (leafCircR B bexp m K pR).cost ≤ decBound B bexp m K Z (3 * cB Z + cp) +
      1000 * (_root_.Graded.Micro.nD bexp m K + m + bexp + 1) * (cp + cB Z + 1) +
      (20 * _root_.Graded.Micro.nD bexp m K + 2 * m + 200 * bexp + 200) * (3 * cB Z + 4) := by
  have h1 := leafGR_cost_le B bexp m K pR cp hZ hp
  have hl := length_leafGR_le B bexp m K pR
  set f : _root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K) → ℕ :=
    fun v => (pR (Rk.rk v : Fin (Rk.card (_root_.Graded.Micro.PL bexp m K ⊕
      Fin (_root_.Graded.Micro.tL bexp m K))))).val with hf
  have hval := leafGR_val B f pR (fun v => rfl)
  have hw : ∀ g ∈ (leafGR B bexp m K pR).val, ∀ v ∈ g.wires, v < 2 ^ Z := by
    intro g hg v hv
    rw [hval] at hg
    obtain ⟨g₀, -, rfl⟩ := List.mem_map.1 hg
    rw [wires_map_eq] at hv
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    simp only [hf, Function.comp_apply]
    refine hpv _ ?_
    have := (Rk.rk (_root_.Graded.Micro.outX x) : Fin (Rk.card (_root_.Graded.Micro.PL bexp m K ⊕
      Fin (_root_.Graded.Micro.tL bexp m K)))).isLt
    have hc := card_PLT bexp m K
    omega
  have h2 := Leaf.legalListR_cost_le (Z := Z) (leafGR B bexp m K pR).val hw
  simp only [leafCircR, cost_bind]
  have h3 : (leafGR B bexp m K pR).val.length * (3 * cB Z + 4) ≤
      (20 * _root_.Graded.Micro.nD bexp m K + 2 * m + 200 * bexp + 200) * (3 * cB Z + 4) :=
    Nat.mul_le_mul_right _ hl
  omega

end Micro

end Gen

end Graded
