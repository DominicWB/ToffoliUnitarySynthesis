import GradedSynthesis.Colour.Records

/-!
# The elementary colour circuit and its resources

`colourE` is the colour circuit with every lookup and every gate list rewritten in the elementary
gate set (`Circ.legal`); it has the records of `colourC` (`recs_colourE`). Its resources
(`counts_colourE`): elementary; Toffoli gates at most the three elementary selected calls' and the
`gatesC` gates around them; operations at most the three calls' and three times those gates.
`card_CWr`: the number of wires.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog Node Logical SelLeaf Supply Parity

/-! ### Gate lists without `T` -/

section Gen

variable {ι : Type}

lemma noT_app {l₁ l₂ : List (Gate ι)} (h₁ : ∀ g ∈ l₁, g.NoT) (h₂ : ∀ g ∈ l₂, g.NoT) :
    ∀ g ∈ l₁ ++ l₂, g.NoT := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  exacts [h₁ g hg, h₂ g hg]

lemma noT_rev {l : List (Gate ι)} (h : ∀ g ∈ l, g.NoT) : ∀ g ∈ l.reverse, g.NoT :=
  fun g hg => h g (List.mem_reverse.1 hg)

lemma noT_of_classical {g : Gate ι} (h : Circ.Classical g) : g.NoT := by
  cases g <;> trivial

variable [Fintype ι] [DecidableEq ι] {I K' : Type} [Fintype I] [DecidableEq I]
  [Fintype K'] [DecidableEq K'] [Enum K'] {ng : ℕ}

lemma noT_ploadC (inp : I → ι) (outw : K' ⊕ Fin ng → ι) (B : BProg I ng K') :
    ∀ g ∈ ploadC inp outw B, g.NoT :=
  fun g hg => noT_of_classical (ploadC_classical inp outw B g hg)

lemma length_ploadC_le (inp : I → ι) (outw : K' ⊕ Fin ng → ι) (B : BProg I ng K') :
    (ploadC inp outw B).length ≤ 8 * ng + Fintype.card K' := by
  unfold ploadC bloadI
  simp only [List.length_map]
  exact BProg.length_compile_le B

lemma tofCount_ofList_le (gs : List (Gate ι)) : (Circ.ofList gs).tofCount ≤ gs.length := by
  have := Circ.tofCount_le_opCount (Circ.ofList gs)
  rwa [Circ.opCount_ofList] at this

end Gen

section Lists

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C] {n1 n2 n3 : ℕ}

lemma noT_coinH : ∀ g ∈ coinH bexp m K L h j C n1 n2 n3, g.NoT := by
  intro g hg
  simp only [coinH, Circ.hLayer, List.mem_map] at hg
  obtain ⟨g₀, ⟨w, -, rfl⟩, rfl⟩ := hg
  trivial

lemma length_coinH : (coinH bexp m K L h j C n1 n2 n3).length = 2 := by
  simp [coinH, Circ.hLayer, coinW]

lemma noT_prepL (t : Fin h → Bool) : ∀ g ∈ prepL bexp m K L h j C n1 n2 n3 t, g.NoT := by
  intro g hg
  simp only [prepL, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  refine Gate.NoT.map ?_ _
  simp only [prepGatesQ, cswapG, cswapL, cswap, Circ.cxReg, Circ.xReg, Circ.hReg, Circ.hLayer,
    Circ.cnotOf, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
    List.mem_ofFn, List.mem_filter, List.not_mem_nil] at hg₀
  aesop (add norm simp [Gate.NoT])

lemma length_prepL_le (t : Fin h → Bool) :
    (prepL bexp m K L h j C n1 n2 n3 t).length ≤ 5 * h + 4 * j := by
  simp only [prepL, prepGatesQ, cswapG, List.length_map, List.length_append, length_cswapL,
    Circ.cxReg, Circ.hReg, Circ.hLayer, Circ.xReg, List.length_ofFn, List.length_finRange,
    Enum.length_elems, Fintype.card_sum, Fintype.card_fin]
  have := List.length_filter_le (fun i => t i) (List.finRange h)
  rw [List.length_finRange] at this
  omega

lemma noT_L1 (df : Bool) : ∀ g ∈ L1 bexp m K L h j C n3 df, g.NoT := noT_ploadC _ _ _

lemma length_L1_le (df : Bool) : (L1 bexp m K L h j C n3 df).length ≤ 190 := by
  refine (length_ploadC_le (inpB bexp m K L h j C n3) (l1W bexp m K L h j C n3 df)
    (brQ df)).trans ?_
  rw [length_brGates]
  simp

lemma noT_czA : ∀ g ∈ czA bexp m K L h j C n3, g.NoT := by
  intro g hg; simp only [czA, List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; trivial

lemma noT_tailG : ∀ g ∈ tailG bexp m K L h j C n3, g.NoT := by
  intro g hg
  simp only [tailG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> trivial

lemma noT_colL (t : Fin h → Bool) : ∀ g ∈ colL bexp m K L h j C n1 n3 t, g.NoT :=
  noT_ploadC _ _ _

lemma length_colL_le (t : Fin h → Bool) : (colL bexp m K L h j C n1 n3 t).length ≤ 16 * h + 1 := by
  refine (length_ploadC_le (inpCol bexp m K L h j C n1 n3) (l2W bexp m K L h j C n1 n3 t)
    (colQ h t)).trans ?_
  rw [length_colQGates]
  simp only [Fintype.card_fin]
  omega

lemma noT_muG : ∀ g ∈ muG bexp m K L h j C n1 n3, g.NoT := by
  intro g hg
  simp only [muG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> trivial

lemma noT_flipG : ∀ g ∈ flipG bexp m K L h j C n1 n3, g.NoT := by
  intro g hg; simp only [flipG, List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; trivial

lemma noT_L3 : ∀ g ∈ L3 bexp m K L h j C, g.NoT := noT_ploadC _ _ _

lemma length_L3_le : (L3 bexp m K L h j C).length ≤ 8 * nW h j m + 1 := by
  refine (length_ploadC_le (inpR bexp m K L h j C) (l3W bexp m K L h j C)
    (andQ (nW h j m))).trans ?_
  rw [length_andGates]
  simp

lemma noT_reflL : ∀ g ∈ reflL bexp m K L h j C, g.NoT := by
  unfold reflL
  refine noT_app (noT_app noT_L3 ?_) (noT_rev noT_L3)
  intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; trivial

lemma length_reflL_le : (reflL bexp m K L h j C).length ≤ 16 * nW h j m + 3 := by
  have := length_L3_le (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
  simp only [reflL, List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  omega

lemma noT_signL : ∀ g ∈ signL bexp m K L h j C, g.NoT := by
  intro g hg; simp only [signL, List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; trivial

lemma noT_execPre (df : Bool) (t : Fin h → Bool) :
    ∀ g ∈ execPre bexp m K L h j C n3 df t, g.NoT := by
  unfold execPre preMid childPre
  exact noT_app (noT_app noT_coinH (noT_prepL t))
    (noT_app (noT_app (noT_L1 df) noT_czA) (noT_app (noT_colL t) noT_muG))

lemma noT_execPost (df : Bool) (t : Fin h → Bool) :
    ∀ g ∈ execPost bexp m K L h j C n3 df t, g.NoT := by
  unfold execPost postMid childPost
  exact noT_app (noT_app (noT_app (noT_app (noT_app (noT_app (noT_rev noT_muG) noT_flipG)
    (noT_rev (noT_colL t))) noT_tailG) (noT_rev (noT_L1 df))) (noT_rev (noT_prepL t))) noT_coinH

lemma length_execPre_le (df : Bool) (t : Fin h → Bool) :
    (execPre bexp m K L h j C n3 df t).length ≤ 198 + 21 * h + 4 * j := by
  have h1 := length_prepL_le (bexp := bexp) (m := m) (K := K) (L := L) (j := j) (C := C)
    (n1 := 23) (n2 := 2 * h) (n3 := n3) t
  have h2 := length_L1_le (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
    (n3 := n3) df
  have h3 := length_colL_le (bexp := bexp) (m := m) (K := K) (L := L) (j := j) (C := C)
    (n1 := 23) (n3 := n3) t
  simp only [execPre, preMid, childPre, List.length_append, length_coinH, czA, muG,
    List.length_cons, List.length_nil]
  omega

lemma length_execPost_le (df : Bool) (t : Fin h → Bool) :
    (execPost bexp m K L h j C n3 df t).length ≤ 202 + 21 * h + 4 * j := by
  have h1 := length_prepL_le (bexp := bexp) (m := m) (K := K) (L := L) (j := j) (C := C)
    (n1 := 23) (n2 := 2 * h) (n3 := n3) t
  have h2 := length_L1_le (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
    (n3 := n3) df
  have h3 := length_colL_le (bexp := bexp) (m := m) (K := K) (L := L) (j := j) (C := C)
    (n1 := 23) (n3 := n3) t
  simp only [execPost, postMid, childPost, List.length_append, List.length_reverse, length_coinH,
    tailG, muG, flipG, List.length_cons, List.length_nil]
  omega

lemma noT_preC (t : Fin h → Bool) (d : Fin 3) : ∀ g ∈ preC bexp m K L h j C t d, g.NoT := by
  fin_cases d
  · exact noT_execPre _ t
  · exact noT_app noT_reflL (noT_execPre _ t)
  · exact noT_app noT_reflL (noT_execPre _ t)

lemma noT_postC (t : Fin h → Bool) (d : Fin 3) : ∀ g ∈ postC bexp m K L h j C t d, g.NoT := by
  fin_cases d
  · exact noT_execPost _ t
  · exact noT_execPost _ t
  · exact noT_app (noT_execPost _ t) noT_signL

/-- **The gates around the three calls of one colour.** -/
def gatesC (h j n : ℕ) : ℕ := 1207 + 126 * h + 24 * j + 32 * n

lemma length_prepost_le (t : Fin h → Bool) :
    ((preC bexp m K L h j C t 0).length + (postC bexp m K L h j C t 0).length) +
      ((preC bexp m K L h j C t 1).length + (postC bexp m K L h j C t 1).length) +
      ((preC bexp m K L h j C t 2).length + (postC bexp m K L h j C t 2).length) ≤
      gatesC h j (nW h j m) := by
  have a0 := length_execPre_le (bexp := bexp) (m := m) (K := K) (L := L) (j := j) (C := C)
    (n3 := nW h j m) false t
  have a1 := length_execPre_le (bexp := bexp) (m := m) (K := K) (L := L) (j := j) (C := C)
    (n3 := nW h j m) true t
  have b0 := length_execPost_le (bexp := bexp) (m := m) (K := K) (L := L) (j := j) (C := C)
    (n3 := nW h j m) false t
  have b1 := length_execPost_le (bexp := bexp) (m := m) (K := K) (L := L) (j := j) (C := C)
    (n3 := nW h j m) true t
  have r := length_reflL_le (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
  simp only [preC, postC, List.length_append, signL, List.length_cons, List.length_nil]
  unfold gatesC
  omega

end Lists

/-! ### The elementary colour circuit -/

section Circuits

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}

section Defs

variable (bexp m K L h j C P)

/-- **The elementary call `d`**: its gate lists and its two lookups rewritten in the elementary
gate set, and the elementary leaf circuit. (Irreducible: a call is only unfolded on purpose, by
its equation.) -/
@[irreducible] noncomputable def callDE (t : Fin h → Bool)
    (corr₁ corr₂ : Bits (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) →
      List (Gate (SW bexp m K L (hiA h j bexp) (loA h j bexp) C))) (d : Fin 3) :
    Circ (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) :=
  ((Circ.legal (Circ.ofList (preC bexp m K L h j C t d))).seq
    ((callE P corr₁ corr₂).map (callC d))).seq
    (Circ.legal (Circ.ofList (postC bexp m K L h j C t d)))

/-- **The elementary circuit of one colour**: its three elementary calls in turn. -/
noncomputable def colourE (t : Fin h → Bool)
    (corr₁ corr₂ : Bits (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) →
      List (Gate (SW bexp m K L (hiA h j bexp) (loA h j bexp) C))) :
    Circ (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) :=
  ((Circ.stop.seq (callDE bexp m K L h j C P t corr₁ corr₂ 0)).seq
    (callDE bexp m K L h j C P t corr₁ corr₂ 1)).seq (callDE bexp m K L h j C P t corr₁ corr₂ 2)

end Defs

lemma recs_callDE (t : Fin h → Bool)
    (corr₁ corr₂ : Bits (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) →
      List (Gate (SW bexp m K L (hiA h j bexp) (loA h j bexp) C))) (d : Fin 3) :
    (callDE bexp m K L h j C P t corr₁ corr₂ d).recs =
      (callD bexp m K L h j C P t corr₁ corr₂ d).recs := by
  simp only [callDE, callD, Circ.recs_seq, Circ.recs_legal,
    Circ.recs_map (callC_injective (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d), recs_callE]

/-- The elementary colour circuit has the records of the colour circuit. -/
lemma recs_colourE (t : Fin h → Bool)
    (corr₁ corr₂ : Bits (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) →
      List (Gate (SW bexp m K L (hiA h j bexp) (loA h j bexp) C))) :
    (colourE bexp m K L h j C P t corr₁ corr₂).recs =
      (colourC bexp m K L h j C P t corr₁ corr₂).recs := by
  simp only [colourE, colourC, Circ.recs_seq, recs_callDE]

lemma RecordsAre.of_colourE {t : Fin h → Bool}
    {corr₁ corr₂ : Bits (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) →
      List (Gate (SW bexp m K L (hiA h j bexp) (loA h j bexp) C))}
    {Kc Kc' : Type*} [Fintype Kc'] {E : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ}
    {E' : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc' ℂ}
    {V : Matrix Kc' Kc ℂ} {γ : List ℝ}
    (hr : RecordsAre (colourC bexp m K L h j C P t corr₁ corr₂) E E' V γ) :
    RecordsAre (colourE bexp m K L h j C P t corr₁ corr₂) E E' V γ := by
  unfold RecordsAre at hr ⊢
  rwa [recs_colourE]

/-- **Resources of the elementary colour circuit**: elementary; Toffoli gates at most three
elementary selected calls' and the `gatesC` gates around them; operations at most the three
calls' and three times those gates (`T`, `B`: the corrections' Toffoli gates and lengths). -/
theorem counts_colourE (hK : 1 ≤ K) (t : Fin h → Bool)
    (corr₁ corr₂ : Bits (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) →
      List (Gate (SW bexp m K L (hiA h j bexp) (loA h j bexp) C)))
    (T B : ℕ) (hT₁ : ∀ s, ((corr₁ s).map Gate.tof).sum ≤ T)
    (hT₂ : ∀ s, ((corr₂ s).map Gate.tof).sum ≤ T)
    (hB₁ : ∀ s, (corr₁ s).length ≤ B) (hB₂ : ∀ s, (corr₂ s).length ≤ B)
    (hN₁ : ∀ s, ∀ g ∈ corr₁ s, g.NoT) (hN₂ : ∀ s, ∀ g ∈ corr₂ s, g.NoT) :
    (colourE bexp m K L h j C P t corr₁ corr₂).Elem ∧
      (colourE bexp m K L h j C P t corr₁ corr₂).tofCount ≤
        3 * (2 * (6 * LeafCall.wd (hiA h j bexp) (loA h j bexp) K + T) + (Micro.leafCirc P).tofCount) +
          gatesC h j (nW h j m) ∧
      (colourE bexp m K L h j C P t corr₁ corr₂).opCount ≤
        3 * (2 * (3 * (18 * LeafCall.wd (hiA h j bexp) (loA h j bexp) K + B)) + (Micro.leafCirc P).opCount) +
          3 * gatesC h j (nW h j m) := by
  obtain ⟨e, tc, oc⟩ := counts_callE (P := P) (L := L) hK corr₁ corr₂ T B hT₁ hT₂ hB₁ hB₂ hN₁ hN₂
  have hl := length_prepost_le (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j)
    (C := C) t
  have tp : ∀ d, (Circ.legal (Circ.ofList (preC bexp m K L h j C t d))).tofCount ≤
      (preC bexp m K L h j C t d).length := fun d =>
    (Circ.tofCount_legal_le _).trans (tofCount_ofList_le _)
  have tq : ∀ d, (Circ.legal (Circ.ofList (postC bexp m K L h j C t d))).tofCount ≤
      (postC bexp m K L h j C t d).length := fun d =>
    (Circ.tofCount_legal_le _).trans (tofCount_ofList_le _)
  have op : ∀ d, (Circ.legal (Circ.ofList (preC bexp m K L h j C t d))).opCount ≤
      3 * (preC bexp m K L h j C t d).length := fun d => by
    have := Circ.opCount_legal_le (Circ.ofList (preC bexp m K L h j C t d))
    rwa [Circ.opCount_ofList] at this
  have oq : ∀ d, (Circ.legal (Circ.ofList (postC bexp m K L h j C t d))).opCount ≤
      3 * (postC bexp m K L h j C t d).length := fun d => by
    have := Circ.opCount_legal_le (Circ.ofList (postC bexp m K L h j C t d))
    rwa [Circ.opCount_ofList] at this
  have t0 : (Circ.stop : Circ (CWr bexp m K L h j C 23 (2 * h) (nW h j m))).tofCount = 0 := rfl
  have o0 : (Circ.stop : Circ (CWr bexp m K L h j C 23 (2 * h) (nW h j m))).opCount = 0 := rfl
  have eD : ∀ d, (callDE bexp m K L h j C P t corr₁ corr₂ d).Elem := fun d => by
    unfold callDE
    exact Circ.Elem.seq (Circ.Elem.seq (Circ.elem_legal (Circ.noT_ofList (noT_preC t d)))
      (Circ.Elem.map e (callC_injective (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d)))
      (Circ.elem_legal (Circ.noT_ofList (noT_postC t d)))
  have tD : ∀ d, (callDE bexp m K L h j C P t corr₁ corr₂ d).tofCount ≤
      (preC bexp m K L h j C t d).length + (callE P corr₁ corr₂).tofCount +
        (postC bexp m K L h j C t d).length := fun d => by
    unfold callDE
    simp only [Circ.tofCount_seq, Circ.tofCount_map]
    have := tp d; have := tq d
    omega
  have oD : ∀ d, (callDE bexp m K L h j C P t corr₁ corr₂ d).opCount ≤
      3 * (preC bexp m K L h j C t d).length + (callE P corr₁ corr₂).opCount +
        3 * (postC bexp m K L h j C t d).length := fun d => by
    unfold callDE
    simp only [Circ.opCount_seq, Circ.opCount_map]
    have := op d; have := oq d
    omega
  have e0 : (Circ.stop : Circ (CWr bexp m K L h j C 23 (2 * h) (nW h j m))).Elem := trivial
  refine ⟨?_, ?_, ?_⟩
  · unfold colourE
    exact Circ.Elem.seq (Circ.Elem.seq (Circ.Elem.seq e0 (eD 0)) (eD 1)) (eD 2)
  · unfold colourE
    simp only [Circ.tofCount_seq, t0]
    have := tD 0; have := tD 1; have := tD 2
    omega
  · unfold colourE
    simp only [Circ.opCount_seq, o0]
    have := oD 0; have := oD 1; have := oD 2
    omega

/-- **The wires of one colour.** -/
lemma card_CWr : Fintype.card (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) =
    L + 2 * nW h j m + 3 * h + j + bexp + K + Micro.tL bexp m K + Fintype.card C +
      14 * LeafCall.wd (hiA h j bexp) (loA h j bexp) K + 2 ^ loA h j bexp + 40 := by
  simp only [CWr, PP, PA, ScW, nW, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, Fintype.card_fun]
  ring

end Circuits

end Colour

end Graded
