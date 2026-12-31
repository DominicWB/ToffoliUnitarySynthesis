import GradedSynthesis.Level.PRecords
import GradedSynthesis.Colour.Counts

/-!
# The elementary colour circuit with an abstract call and its resources

`colourGE` is the colour circuit with every gate list rewritten in the elementary gate set
(`Circ.legal`) around the three placed call circuits; it has the records of `colourG`
(`recs_colourGE`, `records_colourGE`, `records_colourGE_map`). Its resources
(`counts_colourGE`): elementary whenever the call circuit is; Toffoli gates at most three times
those of the call circuit and the `Colour.gatesC` gates around the calls; operations at most
three times those of the call circuit and three times those gates. `card_CWg`: the number of
wires.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

open Prog Node Logical Colour Supply Parity

namespace CWg

/-! ### The gate lists -/

section Lists

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW] [DecidableEq CW] [Rk CW]
  [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ} {n1 n2 n3 : ℕ}

lemma noT_coinH : ∀ g ∈ coinH Ro h j CW CD Sc nb wr n1 n2 n3, g.NoT := by
  intro g hg
  simp only [coinH, Circ.hLayer, List.mem_map] at hg
  obtain ⟨g₀, ⟨w, -, rfl⟩, rfl⟩ := hg
  trivial

lemma length_coinH : (coinH Ro h j CW CD Sc nb wr n1 n2 n3).length = 2 := by
  simp [coinH, Circ.hLayer, coinW]

lemma noT_prepL (t : Fin h → Bool) : ∀ g ∈ prepL Ro h j CW CD Sc nb wr n1 n2 n3 t, g.NoT := by
  intro g hg
  simp only [prepL, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  refine Gate.NoT.map ?_ _
  simp only [prepGatesQ, cswapG, cswapL, cswap, Circ.cxReg, Circ.xReg, Circ.hReg, Circ.hLayer,
    Circ.cnotOf, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
    List.mem_ofFn, List.mem_filter, List.not_mem_nil] at hg₀
  aesop (add norm simp [Gate.NoT])

lemma length_prepL_le (t : Fin h → Bool) :
    (prepL Ro h j CW CD Sc nb wr n1 n2 n3 t).length ≤ 5 * h + 4 * j := by
  simp only [prepL, prepGatesQ, cswapG, List.length_map, List.length_append, length_cswapL,
    Circ.cxReg, Circ.hReg, Circ.hLayer, Circ.xReg, List.length_ofFn, List.length_finRange,
    Enum.length_elems, Fintype.card_sum, Fintype.card_fin]
  have := List.length_filter_le (fun i => t i) (List.finRange h)
  rw [List.length_finRange] at this
  omega

lemma noT_L1 (df : Bool) : ∀ g ∈ L1 Ro h j CW CD Sc nb wr n3 df, g.NoT := noT_ploadC _ _ _

lemma length_L1_le (df : Bool) : (L1 Ro h j CW CD Sc nb wr n3 df).length ≤ 190 := by
  refine (length_ploadC_le (inpB Ro h j CW CD Sc nb wr n3) (l1W Ro h j CW CD Sc nb wr n3 df)
    (brQ df)).trans ?_
  rw [length_brGates]
  simp

lemma noT_czA : ∀ g ∈ czA Ro h j CW CD Sc nb wr n3, g.NoT := by
  intro g hg; simp only [czA, List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; trivial

lemma noT_tailG : ∀ g ∈ tailG Ro h j CW CD Sc nb wr n3, g.NoT := by
  intro g hg
  simp only [tailG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> trivial

lemma noT_colL (t : Fin h → Bool) : ∀ g ∈ colL Ro h j CW CD Sc nb wr n1 n3 t, g.NoT :=
  noT_ploadC _ _ _

lemma length_colL_le (t : Fin h → Bool) : (colL Ro h j CW CD Sc nb wr n1 n3 t).length ≤ 16 * h + 1 := by
  refine (length_ploadC_le (inpCol Ro h j CW CD Sc nb wr n1 n3) (l2W Ro h j CW CD Sc nb wr n1 n3 t)
    (colQ h t)).trans ?_
  rw [length_colQGates]
  simp only [Fintype.card_fin]
  omega

lemma noT_muG : ∀ g ∈ muG Ro h j CW CD Sc nb wr n1 n3, g.NoT := by
  intro g hg
  simp only [muG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> trivial

lemma noT_flipG : ∀ g ∈ flipG Ro h j CW CD Sc nb wr n1 n3, g.NoT := by
  intro g hg; simp only [flipG, List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; trivial

lemma noT_L3 : ∀ g ∈ L3 Ro h j CW CD Sc nb wr, g.NoT := noT_ploadC _ _ _

lemma length_L3_le : (L3 Ro h j CW CD Sc nb wr).length ≤ 8 * nWg h j CW + 1 := by
  refine (length_ploadC_le (inpR Ro h j CW CD Sc nb wr) (l3W Ro h j CW CD Sc nb wr)
    (andQ (nWg h j CW))).trans ?_
  rw [length_andGates]
  simp

lemma noT_reflL : ∀ g ∈ reflL Ro h j CW CD Sc nb wr, g.NoT := by
  unfold reflL
  refine noT_app (noT_app noT_L3 ?_) (noT_rev noT_L3)
  intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; trivial

lemma length_reflL_le : (reflL Ro h j CW CD Sc nb wr).length ≤ 16 * nWg h j CW + 3 := by
  have := length_L3_le (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc)
  simp only [reflL, List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  omega

lemma noT_signL : ∀ g ∈ signL Ro h j CW CD Sc nb wr, g.NoT := by
  intro g hg; simp only [signL, List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; trivial

lemma noT_execPre (df : Bool) (t : Fin h → Bool) :
    ∀ g ∈ execPre Ro h j CW CD Sc nb wr n3 df t, g.NoT := by
  unfold execPre preMid childPre
  exact noT_app (noT_app noT_coinH (noT_prepL t))
    (noT_app (noT_app (noT_L1 df) noT_czA) (noT_app (noT_colL t) noT_muG))

lemma noT_execPost (df : Bool) (t : Fin h → Bool) :
    ∀ g ∈ execPost Ro h j CW CD Sc nb wr n3 df t, g.NoT := by
  unfold execPost postMid childPost
  exact noT_app (noT_app (noT_app (noT_app (noT_app (noT_app (noT_rev noT_muG) noT_flipG)
    (noT_rev (noT_colL t))) noT_tailG) (noT_rev (noT_L1 df))) (noT_rev (noT_prepL t))) noT_coinH

lemma length_execPre_le (df : Bool) (t : Fin h → Bool) :
    (execPre Ro h j CW CD Sc nb wr n3 df t).length ≤ 198 + 21 * h + 4 * j := by
  have h1 := length_prepL_le (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (j := j) (Sc := Sc)
    (n1 := 23) (n2 := 2 * h) (n3 := n3) t
  have h2 := length_L1_le (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc)
    (n3 := n3) df
  have h3 := length_colL_le (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (j := j) (Sc := Sc)
    (n1 := 23) (n3 := n3) t
  simp only [execPre, preMid, childPre, List.length_append, length_coinH, czA, muG,
    List.length_cons, List.length_nil]
  omega

lemma length_execPost_le (df : Bool) (t : Fin h → Bool) :
    (execPost Ro h j CW CD Sc nb wr n3 df t).length ≤ 202 + 21 * h + 4 * j := by
  have h1 := length_prepL_le (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (j := j) (Sc := Sc)
    (n1 := 23) (n2 := 2 * h) (n3 := n3) t
  have h2 := length_L1_le (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc)
    (n3 := n3) df
  have h3 := length_colL_le (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (j := j) (Sc := Sc)
    (n1 := 23) (n3 := n3) t
  simp only [execPost, postMid, childPost, List.length_append, List.length_reverse, length_coinH,
    tailG, muG, flipG, List.length_cons, List.length_nil]
  omega

lemma noT_preC (t : Fin h → Bool) (d : Fin 3) : ∀ g ∈ preC Ro h j CW CD Sc nb wr t d, g.NoT := by
  fin_cases d
  · exact noT_execPre _ t
  · exact noT_app noT_reflL (noT_execPre _ t)
  · exact noT_app noT_reflL (noT_execPre _ t)

lemma noT_postC (t : Fin h → Bool) (d : Fin 3) : ∀ g ∈ postC Ro h j CW CD Sc nb wr t d, g.NoT := by
  fin_cases d
  · exact noT_execPost _ t
  · exact noT_execPost _ t
  · exact noT_app (noT_execPost _ t) noT_signL

lemma length_prepost_le (t : Fin h → Bool) :
    ((preC Ro h j CW CD Sc nb wr t 0).length + (postC Ro h j CW CD Sc nb wr t 0).length) +
      ((preC Ro h j CW CD Sc nb wr t 1).length + (postC Ro h j CW CD Sc nb wr t 1).length) +
      ((preC Ro h j CW CD Sc nb wr t 2).length + (postC Ro h j CW CD Sc nb wr t 2).length) ≤
      gatesC h j (nWg h j CW) := by
  have a0 := length_execPre_le (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (j := j) (Sc := Sc)
    (n3 := nWg h j CW) false t
  have a1 := length_execPre_le (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (j := j) (Sc := Sc)
    (n3 := nWg h j CW) true t
  have b0 := length_execPost_le (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (j := j) (Sc := Sc)
    (n3 := nWg h j CW) false t
  have b1 := length_execPost_le (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (j := j) (Sc := Sc)
    (n3 := nWg h j CW) true t
  have r := length_reflL_le (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc)
  simp only [preC, postC, List.length_append, signL, List.length_cons, List.length_nil]
  unfold gatesC
  omega

end Lists

/-! ### The elementary calls -/

section Circuits

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {Rc : Type} [Fintype Rc]
  [DecidableEq Rc] {Li : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Rk CW] [Fintype CD]
  [DecidableEq CD] {U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)}

/-- **The elementary call `d`**: its gate lists rewritten in the elementary gate set, and the
call circuit placed by `callG ro ad d`. (Irreducible: a call is only unfolded on purpose, by its
equation.) -/
@[irreducible] noncomputable def callDE (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U)
    (t : Fin h → Bool) (d : Fin 3) :
    Circ (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW)) :=
  ((Circ.legal (Circ.ofList (preC Ro h j CW CD c.Sc c.nb c.w t d))).seq
    (c.circ.map (callG (n1 := 23) (n2 := 2 * h) (n3 := nWg h j CW) ro ad d))).seq
    (Circ.legal (Circ.ofList (postC Ro h j CW CD c.Sc c.nb c.w t d)))

lemma recs_callDE (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U)
    (t : Fin h → Bool) (d : Fin 3) : (callDE ro ad c t d).recs = (callD ro ad c t d).recs := by
  simp only [callDE, callD, Circ.recs_seq, Circ.recs_legal]

lemma elem_callDE (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U)
    (hc : c.circ.Elem) (t : Fin h → Bool) (d : Fin 3) : (callDE ro ad c t d).Elem := by
  unfold callDE
  exact Circ.Elem.seq (Circ.Elem.seq (Circ.elem_legal (Circ.noT_ofList (noT_preC t d)))
    (Circ.Elem.map hc (callG_injective ro ad d))) (Circ.elem_legal (Circ.noT_ofList (noT_postC t d)))

lemma tofCount_callDE (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U)
    (t : Fin h → Bool) (d : Fin 3) :
    (callDE ro ad c t d).tofCount ≤ (preC Ro h j CW CD c.Sc c.nb c.w t d).length +
      c.circ.tofCount + (postC Ro h j CW CD c.Sc c.nb c.w t d).length := by
  have tp := (Circ.tofCount_legal_le (Circ.ofList (preC Ro h j CW CD c.Sc c.nb c.w t d))).trans
    (tofCount_ofList_le _)
  have tq := (Circ.tofCount_legal_le (Circ.ofList (postC Ro h j CW CD c.Sc c.nb c.w t d))).trans
    (tofCount_ofList_le _)
  unfold callDE
  simp only [Circ.tofCount_seq, Circ.tofCount_map]
  omega

lemma opCount_callDE (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U)
    (t : Fin h → Bool) (d : Fin 3) :
    (callDE ro ad c t d).opCount ≤ 3 * (preC Ro h j CW CD c.Sc c.nb c.w t d).length +
      c.circ.opCount + 3 * (postC Ro h j CW CD c.Sc c.nb c.w t d).length := by
  have op := Circ.opCount_legal_le (Circ.ofList (preC Ro h j CW CD c.Sc c.nb c.w t d))
  have oq := Circ.opCount_legal_le (Circ.ofList (postC Ro h j CW CD c.Sc c.nb c.w t d))
  rw [Circ.opCount_ofList] at op oq
  unfold callDE
  simp only [Circ.opCount_seq, Circ.opCount_map]
  omega

end Circuits

end CWg

/-! ### The elementary colour circuit -/

section Main

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {Rc : Type} [Fintype Rc]
  [DecidableEq Rc] {Li : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Rk CW] [Fintype CD]
  [DecidableEq CD] {U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)}

/-- **The elementary colour circuit with an abstract call**: its three elementary calls in turn. -/
noncomputable def colourGE (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U)
    (t : Fin h → Bool) : Circ (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW)) :=
  ((Circ.stop.seq (CWg.callDE ro ad c t 0)).seq (CWg.callDE ro ad c t 1)).seq
    (CWg.callDE ro ad c t 2)

/-- The elementary colour circuit has the records of the colour circuit. -/
lemma recs_colourGE (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U)
    (t : Fin h → Bool) : (colourGE ro ad c t).recs = (colourG ro ad c t).recs := by
  simp only [colourGE, colourG, Circ.recs_seq, CWg.recs_callDE]

/-- **The records of the elementary colour circuit** (as `records_colourG`). -/
theorem records_colourGE (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) (t : Fin h → Bool)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc]
    (E : Matrix (Bits (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW))) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → AdmG c.Good ro z) :
    RecordsAre (colourGE ro ad c t) (threeP h j ro c * E)
      (colTG Ro h j CW CD c.Sc c.nb c.w (famG ro ad U) t * E) 1 (colWG c.γ) := by
  have hr := records_colourG ro ad c hU t E hE
  unfold RecordsAre at hr ⊢
  rwa [recs_colourGE]

/-- **The elementary colour circuit among other colours and spectators** (as
`records_colourG_map`). -/
theorem records_colourGE_map (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) (t : Fin h → Bool)
    {κ : Type} [Fintype κ] [DecidableEq κ]
    {φ : CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW) → κ} (hφ : Function.Injective φ)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits κ) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → AdmG c.Good ro (z ∘ φ)) :
    RecordsAre ((colourGE ro ad c t).map φ) (liftOp φ (threeP h j ro c) * E)
      (liftOp φ (colTG Ro h j CW CD c.Sc c.nb c.w (famG ro ad U) t) * E) 1 (colWG c.γ) :=
  RecordsAre.map_of hφ (fun E' hE' => records_colourGE ro ad c hU t E' hE') E hE

/-- **Resources of the elementary colour circuit**: elementary when the call circuit is;
Toffoli gates at most three times those of the call circuit and the `gatesC` gates around the
calls; operations at most three times those of the call circuit and three times those gates. -/
theorem counts_colourGE (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U)
    (hc : c.circ.Elem) (t : Fin h → Bool) :
    (colourGE ro ad c t).Elem ∧
      (colourGE ro ad c t).tofCount ≤ 3 * c.circ.tofCount + gatesC h j (nWg h j CW) ∧
      (colourGE ro ad c t).opCount ≤ 3 * c.circ.opCount + 3 * gatesC h j (nWg h j CW) := by
  have hl := CWg.length_prepost_le (Ro := Ro) (j := j) (CW := CW) (CD := CD) (Sc := c.Sc)
    (nb := c.nb) (wr := c.w) t
  have t0 : (Circ.stop : Circ (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW))).tofCount =
    0 := rfl
  have o0 : (Circ.stop : Circ (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW))).opCount =
    0 := rfl
  have e0 : (Circ.stop : Circ (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW))).Elem :=
    trivial
  refine ⟨?_, ?_, ?_⟩
  · unfold colourGE
    exact Circ.Elem.seq (Circ.Elem.seq (Circ.Elem.seq e0 (CWg.elem_callDE ro ad c hc t 0))
      (CWg.elem_callDE ro ad c hc t 1)) (CWg.elem_callDE ro ad c hc t 2)
  · unfold colourGE
    simp only [Circ.tofCount_seq, t0]
    have := CWg.tofCount_callDE ro ad c t 0
    have := CWg.tofCount_callDE ro ad c t 1
    have := CWg.tofCount_callDE ro ad c t 2
    omega
  · unfold colourGE
    simp only [Circ.opCount_seq, o0]
    have := CWg.opCount_callDE ro ad c t 0
    have := CWg.opCount_callDE ro ad c t 1
    have := CWg.opCount_callDE ro ad c t 2
    omega

end Main

/-- **The wires of one colour with an abstract call.** -/
lemma card_CWg {Ro : Type} [Fintype Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW] [Fintype CD]
    [Fintype Sc] {nb wr : ℕ} :
    Fintype.card (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) =
      Fintype.card Ro + 2 * nWg h j CW + 3 * h + j + Fintype.card CD + Fintype.card Sc +
        6 * nb * wr + 40 := by
  simp only [CWg, PPg, PAg, nWg, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  ring

end Level

end Graded
