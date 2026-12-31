import GradedSynthesis.Colour.Slot

/-!
# The packed parent feeding the colour of a time slot

The circuit of `Colour/Fed.lean` with the colour circuit replaced by the slot circuit
`Round.colourS`: the compact packed supply, the decoder of the call label, the label-controlled
grade-one shift, the colour circuit of physical colour `t` with the compact tables of the selected
colours `colSel t t' kb lb`, the shift again, and the decoder reversed. The table of the supply is
`tabS t t' kb kids`, so the six pending states are those of the selected colour. With the
direction copied into bit `kb` of the call label, the slot applies colour `t` forward and colour
`t'` in the adjoint (`Round.colSel_colAtG`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog SelLeaf Supply Bank Parity Round Depth

section FedSlot

variable {l Lx g k M q h j Rb : ℕ}

/-- The compact tables of the selected colours. -/
noncomputable def tabS (t t' : Fin h → Bool) (kb : Fin (Lx + g + k))
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l))) :
    Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) → Bits (Fin (loA h j (bexp l))) →
      Bits (Fin (KL l)) :=
  fun lb => tableC (colSel t t' kb lb) (kids lb)

/-- **The packed parent feeding the colour of a time slot.** -/
noncomputable def fedSCirc
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2))
    (t t' : Fin h → Bool) (kb : Fin (Lx + g + k)) :
    Circ (PFW Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)) :=
  ((pSup (tabS t t' kb kids) encG enc m' rt).map Sum.inl).seq
    ((Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb))).seq
      (((colourS l (Lx + g + k) h j t t' kb (tabS t t' kb kids)).map
          (pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb))).seq
        (Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb
          (BatchW.ancN rt.k Rb)).reverse)))

/-- **The records of the packed parent feeding the colour of a time slot.** On the inputs of
`Colour.records_fed`, the circuit takes the parent's pending state to the colour operation of the
label-selected colour `colSel t t' kb lb` with the leaf family
`(lb, p, r) ↦ decU hl 0 (kids lb p r)`, with the records `teleWeights (R w + 6w)`: the packed
parent is charged once and the six slots once
each; the shifts make no measurement. -/
theorem records_fedS (F : SeedFamily l) (hl : 4095 ≤ l)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (hm : IsBank m') (rt : Router Rb (nEv q 2))
    (hrt : BatchW.Tests m' rt) (t t' : Fin h → Bool) (kb : Fin (Lx + g + k)) {Kc : Type*}
    [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (PFW Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb))) Kc ℂ}
    (hE : ∀ z k', E₀ z k' ≠ 0 →
      ((pW Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
          (BatchW.ancN rt.k Rb)).Clean (z ∘ Sum.inl) ∧
        (∀ p, z (Sum.inl ((pW Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb)).pI p)) = false) ∧
        (∀ a, z (Sum.inl (gI Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) a)) = false) ∧
        z ∘ Sum.inl ∘ pR Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
          Rb (BatchW.ancN rt.k Rb) = bzero ∧
        (∀ a, z (Sum.inl (pE Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) a)) = false) ∧
        z (Sum.inl (pT Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
          Rb (BatchW.ancN rt.k Rb))) = false ∧
        BatchW.Clean (z ∘ Sum.inl ∘ qF Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb))) ∧
      ((∀ a, z (Sum.inl (cE Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) a)) = false) ∧
        z (Sum.inl (cT Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
          Rb (BatchW.ancN rt.k Rb))) = false) ∧
      CleanA (z ∘ pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)) ∧
      ∀ d, Good (z ∘ pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) ∘
        callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j (gridExp l)) d)) :
    RecordsAre (fedSCirc kids encG enc m' rt t t' kb)
      (liftOp Sum.inl (selQ (pW Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb)).labX
          (pR Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
            (BatchW.ancN rt.k Rb))
          (packedQ (wd_pos (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))
            (pGrp (tabS t t' kb kids) encG enc) m') *
        Circ.listOp (Circ.hReg (pR Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb)))) * E₀)
      (liftOp (pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb))
        (colTd (bexp l) (gridExp l) (KL l) (Lx + g + k) h j (CcP Lx g k)
          (fun lb p r => decU (F := F) hl 0 (kids lb p r)) (colSel t t' kb)) *
        E₀)
      1 (teleWeights (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
        6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))) := by
  have h1 := RecordsAre.map_of Sum.inl_injective
    (fun E' hE' => records_pSup (bexp := bexp l) (m := gridExp l) (tabS t t' kb kids) encG enc m' hm
      rt hrt (E := E') hE') E₀ (fun z k' hz => (hE z k' hz).1)
  have h2 := records_around fDec_classical
    ((colourS l (Lx + g + k) h j t t' kb (tabS t t' kb kids)).map
      (pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)))
    (comm_fDec_six (tabS t t' kb kids)) (comm_fDec_sel _)
    (fun z hz => cond_fDec z hz.1.1 hz.1.2 hz.2.1 hz.2.2)
    (fun E hE' => colourS_records F hl t t' kb kids pfC_injective E hE')
    (fun z k' hz => (hE z k' hz).2)
  rw [six_match] at h2
  have h3 := h1.seq h2
  rw [teleWeights_seq, Matrix.one_mul] at h3
  exact h3

/-- **The elementary circuit of the packed parent feeding the colour of a time slot.** -/
noncomputable def fedSE
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2))
    (t t' : Fin h → Bool) (kb : Fin (Lx + g + k)) :
    Circ (PFW Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)) :=
  ((supE (tabS t t' kb kids) encG enc m' rt).map Sum.inl).seq
    ((Circ.legal (Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb
        (BatchW.ancN rt.k Rb)))).seq
      (((colourS l (Lx + g + k) h j t t' kb (tabS t t' kb kids)).map
          (pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb))).seq
        (Circ.legal (Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb
          (BatchW.ancN rt.k Rb)).reverse))))

lemma recs_fedSE
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2))
    (t t' : Fin h → Bool) (kb : Fin (Lx + g + k)) :
    (fedSE kids encG enc m' rt t t' kb).recs = (fedSCirc kids encG enc m' rt t t' kb).recs := by
  simp only [fedSE, fedSCirc, Circ.recs_seq, Circ.recs_legal, Circ.recs_map Sum.inl_injective,
    recs_supE]

/-- **The packed parent feeding the colour of a time slot, as one elementary circuit**: the
records of `records_fedS`, `Circ.Elem`, the worst-record Toffoli count and operation count (those
of `Colour.fed_endpoint` and at most `2h` more of each for the shifts) and the number of wires. -/
theorem fedS_endpoint (F : SeedFamily l) (hl : 4095 ≤ l)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (hm : IsBank m') (rt : Router Rb (nEv q 2))
    (hrt : BatchW.Tests m' rt) (t t' : Fin h → Bool) (kb : Fin (Lx + g + k)) {Kc : Type*}
    [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (PFW Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb))) Kc ℂ}
    (hE : ∀ z k', E₀ z k' ≠ 0 →
      ((pW Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
          (BatchW.ancN rt.k Rb)).Clean (z ∘ Sum.inl) ∧
        (∀ p, z (Sum.inl ((pW Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb)).pI p)) = false) ∧
        (∀ a, z (Sum.inl (gI Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) a)) = false) ∧
        z ∘ Sum.inl ∘ pR Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
          Rb (BatchW.ancN rt.k Rb) = bzero ∧
        (∀ a, z (Sum.inl (pE Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) a)) = false) ∧
        z (Sum.inl (pT Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
          Rb (BatchW.ancN rt.k Rb))) = false ∧
        BatchW.Clean (z ∘ Sum.inl ∘ qF Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb))) ∧
      ((∀ a, z (Sum.inl (cE Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) a)) = false) ∧
        z (Sum.inl (cT Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
          Rb (BatchW.ancN rt.k Rb))) = false) ∧
      CleanA (z ∘ pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)) ∧
      ∀ d, Good (z ∘ pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) ∘
        callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j (gridExp l)) d)) :
    RecordsAre (fedSE kids encG enc m' rt t t' kb)
      (liftOp Sum.inl (selQ (pW Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb)).labX
          (pR Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
            (BatchW.ancN rt.k Rb))
          (packedQ (wd_pos (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))
            (pGrp (tabS t t' kb kids) encG enc) m') *
        Circ.listOp (Circ.hReg (pR Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb)))) * E₀)
      (liftOp (pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb))
        (colTd (bexp l) (gridExp l) (KL l) (Lx + g + k) h j (CcP Lx g k)
          (fun lb p r => decU (F := F) hl 0 (kids lb p r)) (colSel t t' kb)) *
        E₀)
      1 (teleWeights (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
        6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))) ∧
    (fedSE kids encG enc m' rt t t' kb).Elem ∧
    (fedSE kids encG enc m' rt t t' kb).tofCount ≤
      (2 * ((2 ^ Lx - 1) + ((2 ^ g - 1) + (2 ^ k - 1))) +
        (2 * (2 * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
            LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) * (3 * (q * q) + 2 * q)) +
          2 * (2 * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) *
            (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))))) +
      2 * (2 ^ (Lx + g + k) - 1) +
      (2 * h + (3 * (12 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + leafT l) +
        gatesC h j (nW h j (gridExp l)))) ∧
    (fedSE kids encG enc m' rt t t' kb).opCount ≤
      3 * (2 * ((2 ^ (Lx + 1) - 1) + ((2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1))) +
        (2 * 3 * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
            LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) +
          2 * (6 * (q * q) + 2 * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
            LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (nEv q 2 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) +
              2 * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) *
                (2 * nEv q 2 + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
            2 * (BatchW.ancN rt.k Rb * M) +
            (3 * (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
                Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) +
              (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
                Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + 1) *
                (2 * 2 ^ Lx + 1))))) +
      3 * (2 * (2 ^ (Lx + g + k + 1) - 1)) +
      (2 * h + (3 * (6 * (18 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
          (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
            LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + 1) *
            (2 * 2 ^ (Lx + g + k) + 1)) + 3 * leafT l) + 3 * gatesC h j (nW h j (gridExp l)))) ∧
    Fintype.card (PFW Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)) =
      Fintype.card (PCW Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
        Rb (BatchW.ancN rt.k Rb)) + (41 + 3 * h + nW h j (gridExp l)) := by
  obtain ⟨se, st, so⟩ := counts_supE (bexp := bexp l) (m := gridExp l) (tabS t t' kb kids) encG
    enc m' rt
  obtain ⟨ce, ct, co⟩ := colourS_counts (l := l) (L := Lx + g + k) t t' kb (tabS t t' kb kids)
  have hdt : ((fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)).map
      Gate.tof).sum = 2 ^ (Lx + g + k) - 1 := XorLk.tof_decoder _ _ _
  have hdl : (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)).length =
      2 ^ (Lx + g + k + 1) - 1 := Circ.length_decoder _ _ _
  have hN1 : (Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb
      (BatchW.ancN rt.k Rb))).NoT := Circ.noT_ofList fun y hy => (fDec_classical y hy).noT
  have hN2 : (Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb
      (BatchW.ancN rt.k Rb)).reverse).NoT :=
    Circ.noT_ofList fun y hy => (fDec_classical y (List.mem_reverse.1 hy)).noT
  have t1 := Circ.tofCount_legal_le (Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j
    Rb (BatchW.ancN rt.k Rb)))
  have t2 := Circ.tofCount_legal_le (Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j
    Rb (BatchW.ancN rt.k Rb)).reverse)
  have o1 := Circ.opCount_legal_le (Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j
    Rb (BatchW.ancN rt.k Rb)))
  have o2 := Circ.opCount_legal_le (Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j
    Rb (BatchW.ancN rt.k Rb)).reverse)
  simp only [Circ.tofCount_ofList, Circ.opCount_ofList, List.map_reverse, List.sum_reverse,
    List.length_reverse, hdt, hdl] at t1 t2 o1 o2
  refine ⟨?_, ?_, ?_, ?_, card_PFW _ _ _ _ _ _ _ _ _ _ _ _⟩
  · have hr := records_fedS F hl kids encG enc m' hm rt hrt t t' kb hE
    unfold RecordsAre at hr ⊢
    rwa [recs_fedSE]
  · unfold fedSE
    exact (se.map Sum.inl_injective).seq ((Circ.elem_legal hN1).seq
      ((ce.map pfC_injective).seq (Circ.elem_legal hN2)))
  · unfold fedSE
    simp only [Circ.tofCount_seq, Circ.tofCount_map]
    omega
  · unfold fedSE
    simp only [Circ.opCount_seq, Circ.opCount_map]
    omega

end FedSlot

end Colour

end Graded
