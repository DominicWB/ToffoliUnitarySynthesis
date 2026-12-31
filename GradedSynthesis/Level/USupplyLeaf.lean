import GradedSynthesis.Level.USupplyCounts
import GradedSynthesis.Supply.PackedAll

/-!
# The leaf instance of the compact packed supply (Section 6.3)

The layout `Supply.PCWA` of the packed parent with `H` triples at the last internal level is an
abstract layout of the compact packed supply (`Level.USup.leafLay`): the supply's registers
`pWA`, the bank's scratch, the parent register `pRA`, the group register `gBA` and the entry
register `eBA`.

* `leafLay_bk`: its bank placement is `qFA`.
* `pCoreA_eq`: the packed supply `pCoreA` is `pCoreG` with the indicator-loaded correction
  `pCorrA`.
* `pSupA_eq`: the compact packed supply `pSupA` is `pSupG` between the decoder of the outer label
  and its reversal.
* `records_pSupA_generic`: the records of `records_pSupA`, derived from `records_pSupG`.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

namespace USup

open Supply Parity Bank

section Leaf

variable {Lx g k M q bexp m K ah al Rb nA H : ℕ}

/-- The bank's scratch on the leaf layout. -/
def leafF (s : PkS q H (LeafCall.wd ah al K) Rb nA) : PCWA Lx g k M q bexp m K ah al Rb nA H :=
  .inr (.inr (.inr (.inl s)))

/-- A wire of the call label other than the outer label is not a supply register. -/
lemma cLA_ne_qEA (i : Fin (Lx + g + k)) (hi : ∀ j, i ≠ Fin.castAdd k (Fin.castAdd g j))
    (x : Reg (Lx + M) q H (LeafCall.wd ah al K)) :
    cLA Lx g k M q bexp m K ah al Rb nA H i ≠ qEA Lx g k M q bexp m K ah al Rb nA H x := by
  rcases x with x | r
  · induction x using Fin.addCases with
    | left j =>
      rw [qE_castAddA]
      intro h
      exact hi j (by simpa [cLA] using h)
    | right a =>
      rw [qE_natAddA]
      simp [cLA, gIA]
  · simp [cLA, qEA]

variable (Lx g k M q bexp m K ah al Rb nA H) in
/-- **The leaf layout as an abstract layout**: the supply's registers `pWA`, the bank's scratch,
the parent register `pRA`, the group register `gBA` and the entry register `eBA`. -/
def leafLay :
    ULay (PCWA Lx g k M q bexp m K ah al Rb nA H) Lx M q H (LeafCall.wd ah al K) Rb nA g k where
  W := pWA Lx g k M q bexp m K ah al Rb nA H
  f := leafF
  r := pRA Lx g k M q bexp m K ah al Rb nA H
  gB := gBA Lx g k M q bexp m K ah al Rb nA H
  eB := eBA Lx g k M q bexp m K ah al Rb nA H
  f_inj := fun _ _ h => by simpa [leafF] using h
  r_inj := fun _ _ h => by simpa [pRA] using h
  f_W := fun _ x => ne_qEA (by simp [leafF]) (by simp [leafF, cLA]) (by simp [leafF, gIA]) x
  r_W := fun _ x => ne_qEA (by simp [pRA]) (by simp [pRA, cLA]) (by simp [pRA, gIA]) x
  r_f := fun _ _ => by simp [pRA, leafF]
  gB_W := fun j x => cLA_ne_qEA _
    (fun j' h => natAdd_ne_castAdd' j j' (Fin.castAdd_injective _ _ h)) x
  gB_r := fun _ _ => by simp [gBA, cLA, pRA]
  eB_W := fun j x => cLA_ne_qEA _ (fun j' h => natAdd_ne_castAdd' j _ h) x
  eB_r := fun _ _ => by simp [eBA, cLA, pRA]

/-- The bank placement of the leaf layout is `qFA`. -/
lemma leafLay_bk :
    (leafLay Lx g k M q bexp m K ah al Rb nA H).bk = qFA Lx g k M q bexp m K ah al Rb nA H := by
  funext x
  cases x with
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | ind a => exact qE_natAddA Lx g k M q bexp m K ah al Rb nA H a
  | _ => rfl

/-- The call label of the leaf layout is `cLA`. -/
lemma leafLay_cLab :
    (leafLay Lx g k M q bexp m K ah al Rb nA H).cLab = cLA Lx g k M q bexp m K ah al Rb nA H := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j => simp [ULay.cLab, Fin.append_left, leafLay]
    | right j => simp [ULay.cLab, Fin.append_left, Fin.append_right, leafLay, gBA]
  | right j => simp [ULay.cLab, Fin.append_right, leafLay, eBA]

/-- **The packed supply of the leaf layout** is the generic one with the indicator-loaded
correction. -/
lemma pCoreA_eq
    (tabs : Fin H → Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q H)) :
    pCoreA (bexp := bexp) (m := m) tabs encG enc m' rt =
      pCoreG rt (leafLay Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) (wd_pos ah al K) m'
        (pCorrA tabs encG enc m' rt) := by
  unfold pCoreA pCoreG
  rw [leafLay_bk]
  rfl

/-- **The compact packed supply of the leaf layout** is the generic one between the decoder of
the outer label (into the parent's correction indicators) and its reversal. -/
lemma pSupA_eq
    (tabs : Fin H → Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q H)) :
    pSupA (bexp := bexp) (m := m) tabs encG enc m' rt =
      (Circ.ofList (Circ.decoder Lx
          (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
          (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H))).seq
        ((pSupG rt (leafLay Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
            (wd_pos ah al K) encG enc m' (pCorrA tabs encG enc m' rt)).seq
          (Circ.ofList (Circ.decoder Lx
            (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
            (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)).reverse)) := by
  unfold pSupA pSupG
  rw [pCoreA_eq]
  have hd : pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc =
      Circ.decoder Lx (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
          (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) ++
        (leafLay Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).dec encG enc := rfl
  rw [hd, List.reverse_append, Circ.ofList_append, Circ.ofList_append, Circ.seq_assoc,
    Circ.seq_assoc, Circ.seq_assoc]

/-- The parent's correction condition on the leaf layout does not read the bank's scratch, the
group indicators or the supply's own registers. -/
lemma leaf_indep :
    Indep (fun v => ∃ s, (leafLay Lx g k M q bexp m K ah al Rb nA H).f s = v)
        (GoodInd (pWA Lx g k M q bexp m K ah al Rb nA H).labX
          (pEA Lx g k M q bexp m K ah al Rb nA H) (pTA Lx g k M q bexp m K ah al Rb nA H)) ∧
      Indep (fun v => ∃ a, (leafLay Lx g k M q bexp m K ah al Rb nA H).W.indG a = v)
        (GoodInd (pWA Lx g k M q bexp m K ah al Rb nA H).labX
          (pEA Lx g k M q bexp m K ah al Rb nA H) (pTA Lx g k M q bexp m K ah al Rb nA H)) ∧
      Indep (leafLay Lx g k M q bexp m K ah al Rb nA H).W.Own
        (GoodInd (pWA Lx g k M q bexp m K ah al Rb nA H).labX
          (pEA Lx g k M q bexp m K ah al Rb nA H) (pTA Lx g k M q bexp m K ah al Rb nA H)) :=
  (leafLay Lx g k M q bexp m K ah al Rb nA H).indep_goodInd
    (fun a s => by simp [pEA, leafLay, leafF])
    (fun a x => ne_qEA (by simp [pEA]) (by simp [pEA, cLA]) (by simp [pEA, gIA]) x)
    (fun s => by simp [pTA, leafLay, leafF])
    (fun x => ne_qEA (by simp [pTA]) (by simp [pTA, cLA]) (by simp [pTA, gIA]) x)

end Leaf

section LeafRecords

variable {Lx g k M q bexp m K ah al Rb H : ℕ}

/-- **The records of the leaf's compact packed supply from the generic supply**: the statement
of `records_pSupA`, derived from `records_pSupG` on the leaf layout, with the decoder of the outer
label into the parent's correction indicators before it and its reversal after it. -/
theorem records_pSupA_generic
    (tabs : Fin H → Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (hm : IsBank m') (rt : Router Rb (nEv q H))
    (hrt : BatchW.Tests m' rt) {l : List (Fin H × Fin 3)} (hl : l.Perm (Wires.allSlots H))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits (PCWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) Kc ℂ}
    (hE : ∀ z k', E z k' ≠ 0 →
      (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).Clean z ∧
        (∀ p, z ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).pI p) = false) ∧
        (∀ a, z (gIA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H a) = false) ∧
        z ∘ pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H = bzero ∧
        (∀ a, z (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H a) = false) ∧
        z (pTA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) = false ∧
        BatchW.Clean (z ∘ qFA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) :
    RecordsAre (pSupA tabs encG enc m' rt)
      (selQ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
          (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
          (packedQ (wd_pos ah al K) (pGrpA tabs encG enc) m') *
        Circ.listOp (Circ.hReg (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) * E)
      ((l.map fun cd => (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).pendC
          (XorLk.Wires.lkF (tabs cd.1))
          (cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) cd).prod * E)
      1 (teleWeights (Rb * LeafCall.wd ah al K)) := by
  rw [pSupA_eq]
  have hcl := Circ.decoder_classical Lx
    (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
    (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
  have hnot : ∀ z v, (∀ a, pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H a ≠ v) →
      Circ.listFn (Circ.decoder Lx (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
        (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) z v = z v :=
    fun z v hv => listFn_decoder_of_not _ _ z v hv
  have hnotr : ∀ z v, (∀ a, pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H a ≠ v) →
      Circ.listFn (Circ.decoder Lx (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
        (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)).reverse z v = z v :=
    fun z v hv => listFn_decoder_rev_of_not _ _ z v hv
  have hframe := Circ.decoder_frame Lx
    (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
    (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
  -- the generic supply on rows with the parent's correction indicators
  have hot : ∀ j, BatchW.bankReg (qFA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) j ≠
      pTA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H := fun j => by
    obtain ⟨x, hx⟩ := bankReg_mem (qFA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) j
    rw [hx]
    exact qF_ne_pTA x
  have het : ∀ a, pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H a ≠
      pTA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H := fun a => by simp [pEA, pTA]
  have hc : CorrValid (pCorrA tabs encG enc m' rt)
      (leafLay Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).W.labX
      (BatchW.bankReg (leafLay Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).bk)
      (packedQ (wd_pos ah al K) (pGrpA tabs encG enc) m')
      (GoodInd (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
        (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
        (pTA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) := by
    rw [leafLay_bk]
    exact feedCorr_valid hot het
  have hrec := fun (E' : Matrix (Bits (PCWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H))
      Kc ℂ) hE' =>
    records_pSupG rt (leafLay Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
      (wd_pos ah al K) encG enc (pGrpA tabs encG enc) m' hm hrt hc leaf_indep.1 leaf_indep.2.1
      leaf_indep.2.2 (fun c => XorLk.Wires.lkF (tabs c))
      (fun _ => cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
      (fun _ i _ d β => by simp [leafLay, cLA, Wires.yW])
      (fun _ i a => by
        change _ ≠ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).indG a
        rw [pW_indGA]
        simp [cLA, gIA])
      (fun _ i p => by simp [leafLay, cLA, Wires.pI]) hl (E := E') hE'
      (fun z _ _ c => pData_labelA (tabs c) encG enc z)
  refine records_around hcl _ ?_ ?_ ?_ hrec hE
  · -- the decoder of the outer label commutes with the parent's pending state
    dsimp only [leafLay]
    have h1 : selQ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
        (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
        (packedQ (wd_pos ah al K) (pGrpA tabs encG enc) m') *
        Circ.listOp (Circ.decoder Lx (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
          (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) =
        Circ.listOp (Circ.decoder Lx (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
          (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) *
        selQ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
          (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
          (packedQ (wd_pos ah al K) (pGrpA tabs encG enc) m') := by
      unfold selQ
      apply comm_mono_id_classical hcl
      intro z
      have e1 : Circ.listFn (Circ.decoder Lx
          (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
          (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) z ∘
            (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX =
          z ∘ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX :=
        funext fun i => hnot z _ fun a => by rw [pW_labXA]; simp [pEA, cLA]
      have e2 : Circ.listFn (Circ.decoder Lx
          (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
          (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) z ∘
            pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H =
          z ∘ pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H :=
        funext fun j => hnot z _ fun a => by simp [pEA, pRA]
      simp only [e1, e2]
    have h2 : Circ.listOp (Circ.hReg (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) *
        Circ.listOp (Circ.decoder Lx (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
          (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) =
        Circ.listOp (Circ.decoder Lx (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
          (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) *
        Circ.listOp (Circ.hReg (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) :=
      listOp_comm_of_disjoint (frame_hReg _) hframe fun v ⟨j, hj⟩ h => by
        subst hj
        rcases h with ⟨i, hi⟩ | ⟨a, ha⟩
        · rw [pW_labXA] at hi
          simp [cLA, pRA] at hi
        · simp [pEA, pRA] at ha
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc]
  · -- the reversed decoder commutes with the compact pending states
    have hC : ∀ cd : Fin H × Fin 3, Commute (Circ.listOp (Circ.decoder Lx
        (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
        (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)).reverse)
        ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).pendC
          (XorLk.Wires.lkF (tabs cd.1)) (cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
          cd) := by
      intro cd
      unfold Wires.pendC
      refine Commute.mul_right ?_ ?_
      · unfold selQ
        refine (comm_mono_id_classical (Circ.classical_reverse hcl) fun z => ?_).symm
        have e1 : Circ.listFn (Circ.decoder Lx
            (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
            (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)).reverse z ∘
              cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H =
            z ∘ cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H :=
          funext fun i => hnotr z _ fun a => by simp [pEA, cLA]
        have e2 : Circ.listFn (Circ.decoder Lx
            (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
            (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)).reverse z ∘
              (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).yW cd.1 cd.2 =
            z ∘ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).yW cd.1 cd.2 :=
          funext fun β => hnotr z _ fun a => by simp [pEA, Wires.yW]
        simp only [e1, e2]
      · exact listOp_comm_of_disjoint (fun x hx => hframe x (List.mem_reverse.1 hx))
          (frame_hReg _) fun v h ⟨β, hβ⟩ => by
            subst hβ
            rcases h with ⟨i, hi⟩ | ⟨a, ha⟩
            · rw [pW_labXA] at hi
              simp [cLA, Wires.yW] at hi
            · simp [pEA, Wires.yW] at ha
    refine (Commute.list_prod_right _ _ fun y hy => ?_).eq
    obtain ⟨cd, -, rfl⟩ := List.mem_map.1 hy
    exact hC cd
  · -- the decoded rows
    rintro z ⟨hCl, hp0, hg0, hr0, he0, ht0, hbc⟩
    obtain ⟨o1, -⟩ := Circ.listFn_decoder Lx
      (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
      (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) pE_injectiveA
      (fun i a => by rw [pW_labXA]; simp [cLA, pEA]) z he0
    have hW : ∀ x, Circ.listFn (Circ.decoder Lx
        (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
        (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) z
          ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).e x) =
        z ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).e x) := fun x =>
      hnot z _ fun a => ne_qEA (by simp [pEA]) (by simp [pEA, cLA]) (by simp [pEA, gIA]) x
    have hlab : Circ.listFn (Circ.decoder Lx
        (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
        (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) z ∘
          (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX =
        z ∘ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX :=
      funext fun i => hW _
    refine ⟨?_, fun p => (hW _).trans (hp0 p), fun a => ?_, ?_, ⟨fun a => ?_, ?_⟩, fun s => ?_⟩
    · obtain ⟨c1, c2, c3, c4, c5⟩ := hCl
      exact ⟨fun a => (hW _).trans (c1 a), fun b => (hW _).trans (c2 b),
        fun p => (hW _).trans (c3 p), fun p => (hW _).trans (c4 p),
        fun c k' β => (hW _).trans (c5 c k' β)⟩
    · refine (hW _).trans ?_
      change z ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).indG a) = false
      rw [pW_indGA]
      exact hg0 a
    · funext j
      rw [Function.comp_apply, hnot z _ fun a => by simp [pEA, leafLay, pRA]]
      exact congrFun hr0 j
    · rw [o1 a, hlab]
    · rw [hnot z _ fun a => by simp [pEA, pTA]]
      exact ht0
    · rw [hnot z _ fun a => by simp [pEA, leafLay, leafF]]
      obtain ⟨b1, b2, -, -, b5, b6, b7⟩ := hbc
      rcases s with ⟨t, i⟩ | ⟨t, i⟩ | ⟨j, i⟩ | ⟨j, i⟩ | n
      · exact b1 t i
      · exact b2 t i
      · exact b5 j i
      · exact b6 j i
      · exact b7 n

/-- The statement derived from the generic supply is the statement of `records_pSupA`. -/
example : type_of% @records_pSupA.{0} := @records_pSupA_generic.{0}

end LeafRecords

end USup

end Level

end Graded
