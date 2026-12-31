import GradedSynthesis.Colour.Shift

/-!
# The colour of a time slot for a coherent direction

A time slot of the timestamped product executes colour `t = cs[i]` forward and colour
`t' = cs[i.rev]` in the adjoint. The circuit `colourS` keeps one physical colour `t`: the
label-controlled grade-one shift by `t ⊕ t'` (one Toffoli per set bit, from a label bit `k` and the
grade into a group bit of `p`), the elementary colour circuit of physical colour `t` with the
compact table of the label-selected colour `colSel t t' k lb` (`t'` when bit `k` of the label is
set, `t` otherwise), and the shift again. With the direction copied into bit `k` of the label,
the slot applies the colour operation of `t` forward and of `t'` in the adjoint.

* `colourS_records`: for every family `kids` of leaf strings, with the compact tables of the
  selected colours, the slot applies `colTd`, the colour operation of the label-selected colour,
  with the records `teleWeights (6w)` of the colour circuit; the shifts make no measurement.
* `colSel_colAtG`: with the direction copied into bit `k`, the selected colour is
  `Node.colAtG cs i a`.
* `colourS_counts`: elementary, with at most `2h` Toffoli gates and `2h` operations besides those of
  the colour circuit, on the colour's wires.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog Node Logical SelLeaf Supply Parity

/-! ### The good-input conditions do not read the address -/

section Adm

variable {bexp m K L ah al : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- **The good-input condition of a call does not read its address.** -/
lemma good_congr_adr {y y' : Bits (SW bexp m K L ah al C)}
    (h : ∀ v, (∀ a, (.inr (.inr (.inl a)) : SW bexp m K L ah al C) ≠ v) →
      (∀ a, (.inr (.inr (.inr (.inl a))) : SW bexp m K L ah al C) ≠ v) → y v = y' v) :
    Good y ↔ Good y' := by
  have h1 : ∀ k, y ((SelLeaf.W false).dst k) = y' ((SelLeaf.W false).dst k) :=
    fun k => h _ (fun a => by wires2) (fun a => by wires2)
  have h2 : ∀ τ, y (tmpW τ) = y' (tmpW τ) := fun τ => h _ (fun a => by wires2) (fun a => by wires2)
  have h3 : ∀ t, y ((SelLeaf.W false).pa t) = y' ((SelLeaf.W false).pa t) :=
    fun t => h _ (fun a => by wires2) (fun a => by wires2)
  have h4 : ∀ t, y ((SelLeaf.W false).pb t) = y' ((SelLeaf.W false).pb t) :=
    fun t => h _ (fun a => by wires2) (fun a => by wires2)
  have h5 : ∀ β, y ((SelLeaf.W false).ind β) = y' ((SelLeaf.W false).ind β) :=
    fun β => h _ (fun a => by wires2) (fun a => by wires2)
  have h6 : y ∘ (SelLeaf.W false).res = y' ∘ (SelLeaf.W false).res :=
    funext fun k => h _ (fun a => by wires2) (fun a => by wires2)
  have h7 : y ∘ (SelLeaf.W true).res = y' ∘ (SelLeaf.W true).res :=
    funext fun k => h _ (fun a => by wires2) (fun a => by wires2)
  simp only [SelLeaf.Good, XorLk.Wires.Clean, h1, h2, h3, h4, h5, h6, h7]

end Adm

/-! ### The shift gates on the colour's wires -/

section Wires

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C] {n1 n2 n3 : ℕ}

lemma listFn_shG_off (k : Fin L) (δ : Fin h → Bool) (z : Bits (CWr bexp m K L h j C n1 n2 n3))
    (v : CWr bexp m K L h j C n1 n2 n3) (hv : ∀ i, pC bexp m K L h j C n1 n2 n3 (.inl i) ≠ v) :
    Circ.listFn (shG bexp m K L h j C n1 n2 n3 k δ) z v = z v := by
  rw [listFn_shG, if_neg]
  rintro ⟨⟨i, -, hi⟩, -⟩
  exact hv i hi

lemma adC_ne_gC (y : LeafCall.AdG h j) :
    adC (bexp := bexp) (m := m) (K := K) (L := L) (C := C) (n1 := n1) (n2 := n2) (n3 := n3) y ≠
      gC bexp m K L h j C n1 n2 n3 := by
  rcases y with v | u <;> simp [adC, adN, nodC, gC]

lemma adC_ne_labC (y : LeafCall.AdG h j) (k : Fin L) :
    adC (bexp := bexp) (m := m) (K := K) (L := L) (C := C) (n1 := n1) (n2 := n2) (n3 := n3) y ≠
      labC bexp m K L h j C n1 n2 n3 k := by
  rcases y with v | u <;> simp [adC, adN, nodC, labC]

/-- A call's wire that is not one of its address wires is not a group bit of `p`. -/
lemma callC_ne_pC (d : Fin 3) (v : SW bexp m K L (hiA h j bexp) (loA h j bexp) C)
    (ha : ∀ a, (.inr (.inr (.inl a)) : SW bexp m K L (hiA h j bexp) (loA h j bexp) C) ≠ v)
    (hb : ∀ a, (.inr (.inr (.inr (.inl a))) : SW bexp m K L (hiA h j bexp) (loA h j bexp) C) ≠ v)
    (i : Fin h) :
    callC (n1 := n1) (n2 := n2) (n3 := n3) d v ≠ pC bexp m K L h j C n1 n2 n3 (.inl i) := by
  intro he
  rcases he' : eA h j bexp (Sum.inl (Sum.inl i)) with a | a
  · have e : pC bexp m K L h j C n1 n2 n3 (.inl i) =
        callC (n1 := n1) (n2 := n2) (n3 := n3) d (.inr (.inr (.inl a))) := by
      show _ = adC ((eA h j bexp).symm (.inl a))
      rw [← he', Equiv.symm_apply_apply]
      rfl
    rw [e] at he
    exact ha a (callC_injective d he).symm
  · have e : pC bexp m K L h j C n1 n2 n3 (.inl i) =
        callC (n1 := n1) (n2 := n2) (n3 := n3) d (.inr (.inr (.inr (.inl a)))) := by
      show _ = adC ((eA h j bexp).symm (.inr a))
      rw [← he', Equiv.symm_apply_apply]
      rfl
    rw [e] at he
    exact hb a (callC_injective d he).symm

lemma callC_ne_gC (d : Fin 3) (v : SW bexp m K L (hiA h j bexp) (loA h j bexp) C) :
    callC (n1 := n1) (n2 := n2) (n3 := n3) d v ≠ gC bexp m K L h j C n1 n2 n3 := by
  rcases v with (((μ | k | w | x) | τ) | c) | (i | a | a | t | t | β | k | k) <;>
    first
    | exact adC_ne_gC _
    | simp [callC, gC, muC, scC, cwC, cdC, labC, nodC, resC]

lemma frame_shG (k : Fin L) (δ : Fin h → Bool) :
    Circ.Frame (shG bexp m K L h j C n1 n2 n3 k δ) (fun v => v = labC bexp m K L h j C n1 n2 n3 k ∨
      v = gC bexp m K L h j C n1 n2 n3 ∨ ∃ i, pC bexp m K L h j C n1 n2 n3 (.inl i) = v) := by
  intro g hg w hw
  simp only [shG, List.mem_map] at hg
  obtain ⟨i, -, rfl⟩ := hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)

end Wires

section Comm

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C]

lemma callC_res_ne (d : Fin 3) (b : Bool)
    (β : Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp)
      (loA h j bexp) K)) (k : Fin L) :
    callC (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C) (n1 := 23)
        (n2 := 2 * h) (n3 := nW h j m) d ((SelLeaf.W b).res β) ≠
          labC bexp m K L h j C 23 (2 * h) (nW h j m) k ∧
      callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d ((SelLeaf.W b).res β) ≠
        gC bexp m K L h j C 23 (2 * h) (nW h j m) ∧
      ∀ i, callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d ((SelLeaf.W b).res β) ≠
        pC bexp m K L h j C 23 (2 * h) (nW h j m) (.inl i) := by
  cases b
  all_goals
    refine ⟨fun he => ?_, callC_ne_gC d _,
      callC_ne_pC d _ (fun a => by wires2) (fun a => by wires2)⟩
    have e : labC bexp m K L h j C 23 (2 * h) (nW h j m) k =
        callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d (labW k) := rfl
    rw [e] at he
    have := callC_injective d he
    revert this
    wires2

/-- **The shift gates commute with a pending state of the colour.** -/
lemma comm_shG_pendC (k : Fin L) (δ : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (cd : Fin 2 × Fin 3) :
    Commute (Circ.listOp (shG bexp m K L h j C 23 (2 * h) (nW h j m) k δ))
      (pendC bexp m K L h j C f cd) := by
  unfold pendC pend
  rw [liftOp_mul (callC_injective _), liftOp_selQ (callC_injective _),
    liftOp_hReg (callC_injective _)]
  refine Commute.mul_right ?_ ?_
  · unfold selQ
    refine (comm_mono_id_classical (shG_classical k δ) ?_).symm
    intro z
    have e1 : Circ.listFn (shG bexp m K L h j C 23 (2 * h) (nW h j m) k δ) z ∘
        (callC cd.2 ∘ (SelLeaf.W (decide (cd.1 = 1))).lab) =
        z ∘ (callC cd.2 ∘ (SelLeaf.W (decide (cd.1 = 1))).lab) := by
      funext i
      exact listFn_shG_off k δ z _ fun i' he =>
        callC_ne_pC cd.2 _ (fun a => by wires2) (fun a => by wires2) i' he.symm
    have e2 : Circ.listFn (shG bexp m K L h j C 23 (2 * h) (nW h j m) k δ) z ∘
        (callC cd.2 ∘ (SelLeaf.W (decide (cd.1 = 1))).res) =
        z ∘ (callC cd.2 ∘ (SelLeaf.W (decide (cd.1 = 1))).res) := by
      funext β
      exact listFn_shG_off k δ z _ fun i' he => (callC_res_ne cd.2 _ β k).2.2 i' he.symm
    simp only [e1, e2]
  · exact listOp_comm_of_disjoint (frame_shG k δ) (frame_hReg _) fun v hv ⟨β, hβ⟩ => by
      subst hβ
      obtain ⟨h1, h2, h3⟩ := callC_res_ne (bexp := bexp) (m := m) (C := C) cd.2
        (decide (cd.1 = 1)) β k
      rcases hv with hv | hv | ⟨i, hi⟩
      · exact h1 hv
      · exact h2 hv
      · exact h3 i hi.symm

/-- **The shift gates commute with the six pending states of the colour.** -/
lemma comm_shG_sixP (k : Fin L) (δ : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K)) :
    Circ.listOp (shG bexp m K L h j C 23 (2 * h) (nW h j m) k δ) * sixP bexp m K L h j C f =
      sixP bexp m K L h j C f * Circ.listOp (shG bexp m K L h j C 23 (2 * h) (nW h j m) k δ) := by
  have hc := comm_shG_pendC (bexp := bexp) (m := m) (C := C) k δ f
  unfold sixP
  exact ((hc _).mul_right ((hc _).mul_right ((hc _).mul_right ((hc _).mul_right
    ((hc _).mul_right (hc _)))))).eq

/-- **The shift gates keep the inputs admissible**: they change only group bits of `p`, which
the computed registers, the mode wires and the calls' good-input conditions do not read. -/
lemma admC_shG {L : ℕ} (k : Fin L) (δ : Fin h → Bool)
    (z : Bits (CWr bexp m K L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j m)))
    (hz : AdmC (GoodInd labW eInd tInd) z) :
    AdmC (GoodInd labW eInd tInd)
      (Circ.listFn (shG bexp m K L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j m) k δ) z) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hG⟩ := hz
  refine ⟨⟨fun v => ?_, fun v => ?_, fun v => ?_, fun i => ?_⟩, fun d => ?_⟩
  · rw [listFn_shG_off k δ z _ fun i => by simp [pC, l1C, nodC]]; exact h1 v
  · rw [listFn_shG_off k δ z _ fun i => by simp [pC, l2C, nodC]]; exact h2 v
  · rw [listFn_shG_off k δ z _ fun i => by simp [pC, l3C, nodC]]; exact h3 v
  · rw [listFn_shG_off k δ z _ fun i => by simp [pC, muC, nodC]]; exact h4 i
  · obtain ⟨hg, hgi⟩ := hG d
    have hag : ∀ v, (∀ a, (.inr (.inr (.inl a)) :
        SW bexp m K L (hiA h j bexp) (loA h j bexp) (Bits (Fin L) ⊕ Unit)) ≠ v) →
        (∀ a, (.inr (.inr (.inr (.inl a))) :
          SW bexp m K L (hiA h j bexp) (loA h j bexp) (Bits (Fin L) ⊕ Unit)) ≠ v) →
        (z ∘ callC d) v =
          (Circ.listFn (shG bexp m K L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j m) k δ) z ∘
            callC d) v :=
      fun v ha hb => (listFn_shG_off k δ z _ fun i he => callC_ne_pC d v ha hb i he.symm).symm
    refine ⟨(good_congr_adr hag).1 hg, ?_⟩
    exact Eq.mp (readsLC_goodInd _ _ (fun i => hag _ (fun a => by wires2) (fun a => by wires2))
      (fun c => hag _ (fun a => by wires2) (fun a => by wires2))) hgi

end Comm

end Colour

/-! ### The slot circuit -/

namespace Round

open Prog Logical Sec5 Depth Precision Colour SelLeaf LeafCall

section Slot

variable {l L h j : ℕ}

/-- The colour selected by bit `k` of the label: `t'` when it is set, `t` otherwise. -/
def colSel (t t' : Fin h → Bool) (k : Fin L) (lb : Bits (Fin L)) : Fin h → Bool :=
  if lb k then t' else t

lemma gx_colSel (t t' : Fin h → Bool) (k : Fin L) :
    (fun lb => gx t (colSel t t' k lb)) = fun lb => if lb k then gx t t' else fun _ => false := by
  funext lb
  unfold colSel
  split_ifs
  · rfl
  · funext i; simp [gx]

/-- **The colour of a time slot**: the label-controlled grade-one shift by `t ⊕ t'`, the colour
circuit of physical colour `t` and the shift again. -/
noncomputable def colourS (l L h j : ℕ) (t t' : Fin h → Bool) (k : Fin L)
    (f : Bits (Fin L) → Bits (Fin (hiA h j (bexp l))) → Bits (Fin (loA h j (bexp l))) →
      Bits (Fin (KL l))) :
    Circ (CWl l L h j) :=
  (Circ.ofList (shG (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h)
      (nW h j (gridExp l)) k (gx t t'))).seq
    ((colourL l L h j t f).seq (Circ.ofList (shG (bexp l) (gridExp l) (KL l) L h j
      (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j (gridExp l)) k (gx t t'))))

/-- **The colour of a time slot applies the label-selected colour operation.** For every family
`kids` of leaf strings, the slot circuit with the compact tables of the selected colours applies
`colTd`, the colour operation of colour `colSel t t' k lb` with the leaf family
`(lb, p, r) ↦ decU hl 0 (kids lb p r)`, to every admissible input, with the records
`teleWeights (6w)` of the colour circuit. Placed by any injective `φ` among other wires. -/
theorem colourS_records (F : SeedFamily l) (hl : 4095 ≤ l) (t t' : Fin h → Bool) (k : Fin L)
    (kids : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    {κ : Type*} [Fintype κ] [DecidableEq κ] {φ : CWl l L h j → κ} (hφ : Function.Injective φ)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits κ) Kc ℂ)
    (hE : ∀ z k', E z k' ≠ 0 → AdmC (GoodInd labW eInd tInd) (z ∘ φ)) :
    RecordsAre ((colourS l L h j t t' k fun lb => tableC (colSel t t' k lb) (kids lb)).map φ)
      (liftOp φ (sixP (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit)
        fun lb => tableC (colSel t t' k lb) (kids lb)) * E)
      (liftOp φ (colTd (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit)
        (fun lb p r => decU (F := F) hl 0 (kids lb p r)) (colSel t t' k)) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (6 * wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))) := by
  set S := shG (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h)
    (nW h j (gridExp l)) k (gx t t') with hSdef
  have hS : Circ.listOp S = shC (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h)
      (nW h j (gridExp l)) (fun lb => gx t (colSel t t' k lb)) := by
    rw [hSdef, listOp_shG, gx_colSel]
  have hSφ : Circ.listOp (S.map (Gate.map φ)) = liftOp φ (Circ.listOp S) := Circ.listOp_map hφ S
  have hcl : ∀ g ∈ S.map (Gate.map φ), Circ.Classical g := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    simp only [hSdef, shG, List.mem_map] at hg'
    obtain ⟨i, -, rfl⟩ := hg'
    trivial
  have hE' : ∀ z k', (Circ.listOp (S.map (Gate.map φ)) * E) z k' ≠ 0 →
      AdmC (GoodInd labW eInd tInd) (z ∘ φ) := by
    intro z k' hz
    obtain ⟨z₀, rfl, hz₀⟩ := Supply.supp_classical hcl hz
    rw [Micro.listFn_mapG hφ, Function.extend_comp hφ]
    exact admC_shG k (gx t t') _ (hE z₀ k' hz₀)
  have hr := colourL_records F hl t (fun lb => tableC (colSel t t' k lb) (kids lb)) hφ _ hE'
  rw [famU_tableC] at hr
  have h2 := Parity.RecordsAre.seq_ofList (gs := S.map (Gate.map φ)) hr
  have hcomm : liftOp φ (sixP (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit)
        fun lb => tableC (colSel t t' k lb) (kids lb)) * Circ.listOp (S.map (Gate.map φ)) =
      Circ.listOp (S.map (Gate.map φ)) * liftOp φ (sixP (bexp l) (gridExp l) (KL l) L h j
        (Bits (Fin L) ⊕ Unit) fun lb => tableC (colSel t t' k lb) (kids lb)) := by
    rw [hSφ, ← liftOp_mul hφ, ← liftOp_mul hφ, hSdef, comm_shG_sixP]
  have h3 := RecordsAre.ofList_seq (h2.congr_in (by rw [← Matrix.mul_assoc, hcomm,
    Matrix.mul_assoc]))
  have hmap : (colourS l L h j t t' k fun lb => tableC (colSel t t' k lb) (kids lb)).map φ =
      (Circ.ofList (S.map (Gate.map φ))).seq (((colourL l L h j t fun lb =>
        tableC (colSel t t' k lb) (kids lb)).map φ).seq (Circ.ofList (S.map (Gate.map φ)))) := by
    rw [colourS, Circ.map_seq, Circ.map_seq, Circ.map_ofList, hSdef]
  rw [hmap]
  refine h3.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSφ,
    ← liftOp_mul hφ, ← liftOp_mul hφ, hS, colT_shift]

lemma shG_elem (k : Fin L) (δ : Fin h → Bool) :
    ∀ g ∈ shG (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h)
      (nW h j (gridExp l)) k δ, g.Elem := by
  intro g hg
  simp only [shG, List.mem_map] at hg
  obtain ⟨i, -, rfl⟩ := hg
  refine ⟨?_, ?_, ?_⟩ <;> simp [labC, gC, pC, nodC]

lemma length_shG_le (k : Fin L) (δ : Fin h → Bool) :
    (shG (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h)
      (nW h j (gridExp l)) k δ).length ≤ h := by
  simp only [shG, List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_finRange).le

lemma tof_shG_le (k : Fin L) (δ : Fin h → Bool) :
    ((shG (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h)
      (nW h j (gridExp l)) k δ).map Gate.tof).sum ≤ h := by
  have e : ∀ g ∈ shG (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h)
      (nW h j (gridExp l)) k δ, Gate.tof g = 1 := by
    intro g hg
    simp only [shG, List.mem_map] at hg
    obtain ⟨i, -, rfl⟩ := hg
    rfl
  rw [List.map_congr_left e, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  exact length_shG_le k δ

/-- **Resources of the slot**: elementary, with at most `2h` Toffoli gates and `2h` operations
besides those of the colour circuit (`colourL_counts`), on the colour's wires. -/
theorem colourS_counts (t t' : Fin h → Bool) (k : Fin L)
    (f : Bits (Fin L) → Bits (Fin (hiA h j (bexp l))) → Bits (Fin (loA h j (bexp l))) →
      Bits (Fin (KL l))) :
    (colourS l L h j t t' k f).Elem ∧
      (colourS l L h j t t' k f).tofCount ≤
        2 * h + (3 * (12 * wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + leafT l) +
          gatesC h j (nW h j (gridExp l))) ∧
      (colourS l L h j t t' k f).opCount ≤
        2 * h + (3 * (6 * (18 * wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
          (wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
            wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + 1) * (2 * 2 ^ L + 1)) +
          3 * leafT l) + 3 * gatesC h j (nW h j (gridExp l))) := by
  obtain ⟨e, tc, oc, -⟩ := colourL_counts (l := l) (L := L) t f
  have ht := tof_shG_le (l := l) (j := j) k (gx t t')
  have hn := length_shG_le (l := l) (j := j) k (gx t t')
  refine ⟨?_, ?_, ?_⟩
  · unfold colourS
    exact (Circ.elem_ofList (shG_elem k _)).seq (e.seq (Circ.elem_ofList (shG_elem k _)))
  · unfold colourS
    simp only [Circ.tofCount_seq, Circ.tofCount_ofList]
    omega
  · unfold colourS
    simp only [Circ.opCount_seq, Circ.opCount_ofList]
    omega

/-- **The colour of time slot `i`.** With the direction `a` copied into bit `k` of the label, the
colour selected for `t = cs[i]` and `t' = cs[i.rev]` is `Node.colAtG cs i a`: `cs[i]` forward and
`cs[i.rev]` in the adjoint. -/
lemma colSel_colAtG (cs : List (Fin h → Bool)) (i : Fin cs.length) (k : Fin L)
    (lb : Bits (Fin L)) (a : Bool) (ha : lb k = a) :
    colSel (cs.get i) (cs.get i.rev) k lb = Node.colAtG cs i a := by
  unfold colSel Node.colAtG
  rw [ha]
  cases a <;> rfl

end Slot

end Round

end Graded
