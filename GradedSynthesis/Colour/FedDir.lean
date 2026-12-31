import GradedSynthesis.Colour.FedRev

/-!
# The live direction copied into the call label

The packed parent supplies the colours' forward pending states, which do not read the label bit
`kD`. A CNOT then copies the live direction (the colours' direction wire) onto the clean label
wire `kD`; the time slots run with this extended label; the CNOT erases the copy before the
controls change (`records_fedDir`). On rows where the label wire `kD` is clean, the copy, the time
slots and the erasure apply the time slots' colours selected by the direction wire itself:
`t i` forward and `t i.rev` in the adjoint (`fedDir_slots`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog SelLeaf Supply Bank Parity

/-! ### The direction wire and the copy -/

section Copy

variable {Lx g k M q bexp m K h j Rb nA H : ℕ}

variable (Lx g k M q bexp m K h j Rb nA H) in
/-- **The colours' direction wire** on the joint layout. -/
def dirA : PFWA Lx g k M q bexp m K h j Rb nA H := Sum.inr (.inl (.inr 0))

lemma pfPA_dir : pfPA Lx g k M q bexp m K h j Rb nA H (.inl (.inr (.inr 0))) =
    dirA Lx g k M q bexp m K h j Rb nA H := rfl

variable (Lx g k M q bexp m K h j Rb nA H) in
/-- **The copy of the direction** onto the label wire `kD`. -/
def cpyG (kD : Fin (Lx + g + k)) : List (Gate (PFWA Lx g k M q bexp m K h j Rb nA H)) :=
  [Gate.cnot (dirA Lx g k M q bexp m K h j Rb nA H)
    (Sum.inl (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H kD))]

lemma dirA_ne_cLA (kD : Fin (Lx + g + k)) :
    dirA Lx g k M q bexp m K h j Rb nA H ≠
      Sum.inl (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H kD) := by
  simp [dirA]

lemma classical_cpyG (kD : Fin (Lx + g + k)) :
    ∀ g' ∈ cpyG Lx g k M q bexp m K h j Rb nA H kD, Circ.Classical g' := by
  intro g' hg
  simp only [cpyG, List.mem_singleton] at hg
  subst hg
  trivial

lemma listFn_cpyG (kD : Fin (Lx + g + k)) (z : Bits (PFWA Lx g k M q bexp m K h j Rb nA H))
    (v : PFWA Lx g k M q bexp m K h j Rb nA H) :
    Circ.listFn (cpyG Lx g k M q bexp m K h j Rb nA H kD) z v =
      if v = Sum.inl (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H kD) then
        xor (z v) (z (dirA Lx g k M q bexp m K h j Rb nA H)) else z v := by
  simp only [cpyG, Circ.listFn, Function.comp_apply, id, Gate.fn]
  rw [Node.cnotFun_apply _ _ (dirA_ne_cLA kD)]
  split_ifs with hv
  · rw [hv]
  · rfl

lemma listFn_cpyG_off (kD : Fin (Lx + g + k)) (z : Bits (PFWA Lx g k M q bexp m K h j Rb nA H))
    (v : PFWA Lx g k M q bexp m K h j Rb nA H)
    (hv : v ≠ Sum.inl (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H kD)) :
    Circ.listFn (cpyG Lx g k M q bexp m K h j Rb nA H kD) z v = z v := by
  rw [listFn_cpyG, if_neg hv]

lemma frame_cpyG (kD : Fin (Lx + g + k)) :
    Circ.Frame (cpyG Lx g k M q bexp m K h j Rb nA H kD)
      (fun v => v = dirA Lx g k M q bexp m K h j Rb nA H ∨
        v = Sum.inl (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H kD)) := by
  intro g' hg w hw
  simp only [cpyG, List.mem_singleton] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end Copy

/-! ### The good-input conditions do not read the label -/

section NoLab

variable {bexp m K L ah al : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- **The good-input condition of a call does not read its label.** -/
lemma indep_good_lab : Indep (fun v : SW bexp m K L ah al C => ∃ i, labW i = v) Good := by
  intro z z' h
  have hq : ∀ v : SW bexp m K L ah al C, (∀ i, labW i ≠ v) → z v = z' v :=
    fun v hv => h v fun ⟨i, hi⟩ => hv i hi
  have h1 : ∀ k, z ((W false).dst k) = z' ((W false).dst k) := fun k => hq _ fun i => by wires2
  have h2 : ∀ τ, z (tmpW τ) = z' (tmpW τ) := fun τ => hq _ fun i => by wires2
  have h3 : ∀ t, z ((W false).pa t) = z' ((W false).pa t) := fun t => hq _ fun i => by wires2
  have h4 : ∀ t, z ((W false).pb t) = z' ((W false).pb t) := fun t => hq _ fun i => by wires2
  have h5 : ∀ β, z ((W false).ind β) = z' ((W false).ind β) := fun β => hq _ fun i => by wires2
  have h6 : z ∘ (W false).res = z' ∘ (W false).res :=
    funext fun k => hq _ fun i => by wires2
  have h7 : z ∘ (W true).res = z' ∘ (W true).res :=
    funext fun k => hq _ fun i => by wires2
  simp only [Good, XorLk.Wires.Clean, h1, h2, h3, h4, h5, h6, h7]

end NoLab

/-! ### The time slots' conditions do not read the label -/

section SlotLab

open Round Depth

variable {l Lx g k M q h j Rb nA s : ℕ}

lemma pfCA_eq_cLA {tr : Bool → Fin (2 * s)} (htr : Function.Injective tr)
    (v : CWp Lx g k (bexp l) (gridExp l) (KL l) h j) (kD : Fin (Lx + g + k))
    (hv : pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) tr v =
      Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA
        (2 * s) kD)) :
    v = labC (bexp l) (gridExp l) (KL l) (Lx + g + k) h j (CcP Lx g k) 23 (2 * h)
      (nW h j (gridExp l)) kD :=
  pfC_injectiveA htr (hv.trans rfl)

/-- **The time slots' conditions do not read the label bit `kD`.** -/
lemma slotCond_congr (kD : Fin (Lx + g + k))
    {z z' : Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s))}
    (hzz : ∀ v, v ≠ Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
      (loA h j (bexp l)) Rb nA (2 * s) kD) → z v = z' v)
    (hz : SlotCond (l := l) s z) : SlotCond (l := l) s z' := by
  have hinj : ∀ i, Function.Injective (trB s i) := fun i b b' hb => (trB_inj i b i b' hb).2
  obtain ⟨⟨hcE, hcT⟩, hA⟩ := hz
  refine ⟨⟨fun a => ?_, ?_⟩, fun i => ⟨?_, fun d => ?_⟩⟩
  · rw [← hzz _ (by simp [cEA, cLA])]; exact hcE a
  · rw [← hzz _ (by simp [cTA, cLA])]; exact hcT
  · have hc : ∀ v, z (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i) v) =
        z' (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i) v) ∨
        v = labC (bexp l) (gridExp l) (KL l) (Lx + g + k) h j (CcP Lx g k) 23 (2 * h)
          (nW h j (gridExp l)) kD := fun v => by
      by_cases hv : pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i) v =
          Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
            Rb nA (2 * s) kD)
      · exact Or.inr (pfCA_eq_cLA (hinj i) v kD hv)
      · exact Or.inl (hzz _ hv)
    obtain ⟨h1, h2, h3, h4⟩ := (hA i).1
    refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩
    · rcases hc (l1C _ _ _ _ _ _ _ _ _ _ v) with e | e
      · rw [Function.comp_apply, ← e]; exact h1 v
      · simp [l1C, labC] at e
    · rcases hc (l2C _ _ _ _ _ _ _ _ _ _ v) with e | e
      · rw [Function.comp_apply, ← e]; exact h2 v
      · simp [l2C, labC] at e
    · rcases hc (l3C _ _ _ _ _ _ _ _ _ _ v) with e | e
      · rw [Function.comp_apply, ← e]; exact h3 v
      · simp [l3C, labC] at e
    · rcases hc (muC _ _ _ _ _ _ _ _ _ _ v) with e | e
      · rw [Function.comp_apply, ← e]; exact h4 v
      · simp [muC, labC] at e
  · have hG := (hA i).2 d
    have e := indep_good_lab
      (z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i) ∘
        callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j (gridExp l)) d)
      (z' ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i) ∘
        callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j (gridExp l)) d) fun v hv => by
      by_cases hv' : pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i)
          (callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j (gridExp l)) d v) =
          Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
            Rb nA (2 * s) kD)
      · exact absurd ⟨kD, (callC_injective d (pfCA_eq_cLA (hinj i) _ kD hv' |>.trans rfl)).symm⟩ hv
      · exact hzz _ hv'
    exact e ▸ hG

end SlotLab

/-! ### The invocation with the copied direction -/

section Dir

open Round Depth

variable {l Lx g k M q h j Rb nA s : ℕ}

/-- **The copy commutes with the forward pending states**, which do not read the label bit `kD`. -/
lemma comm_cpyG_sixF (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k))
    (hkids : ∀ lb lb' : Bits (Fin (Lx + g + k)), (∀ i, i ≠ kD → lb i = lb' i) → kids lb = kids lb')
    (i : Fin s) :
    Commute (Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD))
      (sixL M q Rb nA (trB s) (tabF t kids) i) := by
  have hpend : ∀ cd : Fin (2 * s) × Fin 3,
      Commute (Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD))
        (liftOp Sum.inl ((pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb nA (2 * s)).pendC (XorLk.Wires.lkF (tabF t kids i))
            (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA
              (2 * s)) cd)) := by
    intro cd
    rw [liftOp_pendC_θS]
    refine Commute.mul_right ?_ ?_
    · refine (comm_mono_id_classical (classical_cpyG kD) fun z => ?_).symm
      have hs : Circ.listFn (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD) z ∘
          (Sum.inl ∘ (pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
            Rb nA (2 * s)).yW cd.1 cd.2) = z ∘ (Sum.inl ∘ (pWA Lx g k M q (bexp l) (gridExp l) (KL l)
              (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s)).yW cd.1 cd.2) :=
        funext fun β => listFn_cpyG_off kD z _ (by simp [cLA, Wires.yW])
      have hl : tabF t kids i (Circ.listFn (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA
          (2 * s) kD) z ∘ (Sum.inl ∘ cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
            (loA h j (bexp l)) Rb nA (2 * s))) = tabF t kids i (z ∘ (Sum.inl ∘ cLA Lx g k M q (bexp l)
              (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s))) := by
        unfold tabF
        refine congrArg _ (hkids _ _ fun i' hi' => listFn_cpyG_off kD z _ fun e => hi' ?_)
        simpa [cLA] using e
      unfold θS XorLk.Wires.lkF XorLk.Wires.tabZ
      rw [hs, hl]
    · exact listOp_comm_of_disjoint (frame_cpyG kD) (frame_hReg _) fun v hv ⟨β, hβ⟩ => by
        subst hβ
        rcases hv with hv | hv
        · simp [dirA] at hv
        · simp [cLA, Wires.yW] at hv
  unfold sixL Wires.sixT
  simp only [liftOp_mul Sum.inl_injective]
  exact (hpend _).mul_right ((hpend _).mul_right ((hpend _).mul_right ((hpend _).mul_right
    ((hpend _).mul_right (hpend _)))))

variable (l M q h j Rb) in
/-- **One packed parent supplying all colours of an invocation, with the live direction**: the
compact packed supply of the colours' forward tables, the copy of the direction onto the label
wire `kD`, the time slots and the erasure of the copy. -/
noncomputable def fedDirC (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k)) (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q (2 * s)) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q (2 * s))) :
    Circ (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) (2 * s)) :=
  ((pSupA (tabB (tabF t kids)) encG enc m' rt).map Sum.inl).seq
    ((Circ.ofList (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) (2 * s)
      kD)).seq
      ((revCoreC l M q h j Rb (BatchW.ancN rt.k Rb) t kids kD).seq
        (Circ.ofList (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
          (2 * s) kD))))

/-- **The records of one packed parent supplying all colours, with the live direction.** If the
child family does not read the label bit `kD`, then on inputs whose rows satisfy the supply's
conditions and `SlotCond` the circuit takes the parent's pending state to the time slots' colour
operations conjugated by the copy of the direction, with the records `teleWeights (R w + 6 s w)`:
the packed parent is charged once per invocation and each of the `6 s` slots once. -/
theorem records_fedDir (F : SeedFamily l) (hl : 4095 ≤ l) (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k))
    (hkids : ∀ lb lb' : Bits (Fin (Lx + g + k)), (∀ i, i ≠ kD → lb i = lb' i) → kids lb = kids lb')
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q (2 * s)) → Fin Rb × Fin Rb) (hm : IsBank m')
    (rt : Router Rb (nEv q (2 * s))) (hrt : BatchW.Tests m' rt)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
      (2 * s))) Kc ℂ}
    (hE : ∀ z k', E₀ z k' ≠ 0 → SupCond rt z ∧ SlotCond (l := l) s z) :
    RecordsAre (fedDirC l M q h j Rb t kids kD encG enc m' rt)
      (parentIn M q Rb t kids encG enc m' rt * E₀)
      (Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) (2 * s)
        kD) * (slotOps M q Rb (BatchW.ancN rt.k Rb) F hl t kids kD *
          (Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
            (2 * s) kD) * E₀)))
      1 (teleWeights (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
        6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) * s)) := by
  have h1 := records_supF t kids encG enc m' hm rt hrt fun z k' hz => (hE z k' hz).1
  have hE' : ∀ z k', (Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb
      (BatchW.ancN rt.k Rb) (2 * s) kD) * E₀) z k' ≠ 0 → SlotCond (l := l) s z := by
    intro z k' hz
    obtain ⟨z₀, rfl, hz₀⟩ := supp_classical (classical_cpyG kD) hz
    exact slotCond_congr kD (fun v hv => (listFn_cpyG_off kD z₀ v hv).symm) (hE z₀ k' hz₀).2
  have h2 := RecordsAre.seq_ofList (gs := cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb
    (BatchW.ancN rt.k Rb) (2 * s) kD) (records_revCore F hl t kids kD _ hE')
  have hcomm : ((List.finRange s).map (sixL M q Rb (BatchW.ancN rt.k Rb) (trB s) (tabF t kids))).prod *
      (Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) (2 * s)
        kD) * E₀) =
      Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) (2 * s)
        kD) * (((List.finRange s).map (sixL M q Rb (BatchW.ancN rt.k Rb) (trB s)
          (tabF t kids))).prod * E₀) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (Commute.list_prod_right _ _ fun X hX => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hX
        exact comm_cpyG_sixF t kids kD hkids i).eq]
  have h2' := RecordsAre.ofList_seq (h2.congr_in hcomm)
  have h3 := h1.seq h2'
  rw [teleWeights_seq, Matrix.one_mul] at h3
  exact h3

end Dir

/-! ### The time slots selected by the direction wire -/

section Gen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma mono_conj_apply {f : Bits ι → Bits ι} (hf : ∀ y, f (f y) = y) (X : Op ι) (z z' : Bits ι) :
    (mono f (fun _ => 1) * X * mono f (fun _ => 1)) z z' = X (f z) (f z') := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f z')]
  · rw [mono_apply, if_pos rfl, mul_one, mono_mul_apply, Finset.sum_eq_single (f z)]
    · rw [hf, if_pos rfl, one_mul]
    · intro b _ hb
      rw [if_neg]
      intro hzb; apply hb; rw [hzb, hf]
    · simp
  · intro b _ hb
    rw [mono_apply, if_neg, mul_zero]
    intro hbz; exact hb hbz
  · simp

/-- **Operators agreeing on the columns where a wire is clear act alike on clear rows.** -/
lemma mul_eq_of_agree {w : ι} {X Y : Op ι} (hXY : ∀ z y, y w = false → X z y = Y z y) {Kc : Type*}
    {E : Matrix (Bits ι) Kc ℂ} (hE : ∀ y k, E y k ≠ 0 → y w = false) : X * E = Y * E := by
  ext z k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : E y k = 0
  · rw [hy, mul_zero, mul_zero]
  · rw [hXY z y (hE y k hy)]

/-- **Products of operators agreeing on clear columns act alike on clear rows**, if the second
operators keep the wire. -/
lemma list_prod_mul_eq_of_agree {α : Type*} {w : ι} (Xf Yf : α → Op ι) {U : ι → Prop} (hw : ¬U w)
    (hY : ∀ a, Supply.Pres (Yf a) U) (hXY : ∀ a z y, y w = false → Xf a z y = Yf a z y)
    {Kc : Type*} : ∀ (L : List α) (E : Matrix (Bits ι) Kc ℂ), (∀ y k, E y k ≠ 0 → y w = false) →
      (L.map Xf).prod * E = (L.map Yf).prod * E
  | [], _, _ => rfl
  | a :: L, E, hE => by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Matrix.mul_assoc,
      Matrix.mul_assoc, list_prod_mul_eq_of_agree Xf Yf hw hY hXY L E hE]
    refine mul_eq_of_agree (hXY a) fun y k hy => ?_
    have hP : Supply.Pres (L.map Yf).prod U :=
      pres_list_prod _ fun X hX => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hX; exact hY b
    exact supp_mul_of_pres hP (fun z z' hzz => by
      show (z w = false) = (z' w = false)
      rw [hzz w hw]) hE y k hy

/-- **Placed selections agreeing on the controls where a wire is clear agree on its clear
columns.** -/
lemma liftOp_selOpG_agree {Lw R : Type} [Fintype Lw] [DecidableEq Lw] [Fintype R] [DecidableEq R]
    {ψ : Lw ⊕ R → ι} (hψ : Function.Injective ψ) {G₁ G₂ : Bits Lw → Op R} (w₀ : Lw)
    (hG : ∀ c, c w₀ = false → G₁ c = G₂ c) (z y : Bits ι) (hy : y (ψ (Sum.inl w₀)) = false) :
    liftOp ψ (selOpG G₁) z y = liftOp ψ (selOpG G₂) z y := by
  rw [liftOp_apply hψ, liftOp_apply hψ]
  split_ifs with hA
  · simp only [selOpG, Matrix.of_apply]
    split_ifs with hc
    · have hk : ((z ∘ ψ) ∘ Sum.inl) w₀ = false := by rw [hc]; exact hy
      rw [hG _ hk]
    · rfl
  · rfl

/-- Conjugation of a product by an involution. -/
lemma conj_list_prod {C : Op ι} (hC : C * C = 1) :
    ∀ L : List (Op ι), C * L.prod * C = (L.map fun X => C * X * C).prod
  | [] => by simpa using hC
  | X :: L => by
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← conj_list_prod hC L]
    calc C * (X * L.prod) * C = C * X * (C * C) * L.prod * C := by
          rw [hC, Matrix.mul_one, Matrix.mul_assoc C X]
      _ = C * X * C * (C * L.prod * C) := by simp only [Matrix.mul_assoc]

end Gen

section Mode

open Round Depth

variable {l Lx g k M q h j Rb nA s : ℕ}

/-- The control with the label bit `kD` replaced by its XOR with the direction. -/
def γD {L : ℕ} (kD : Fin L) (c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2))) :
    Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2)) :=
  fun w => if w = Sum.inl kD then xor (c w) (c (.inr (.inr 0))) else c w

lemma γD_γD {L : ℕ} (kD : Fin L) (c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2))) : γD kD (γD kD c) = c := by
  funext w
  unfold γD
  by_cases hw : w = Sum.inl kD
  · subst hw; simp
  · simp [hw]

lemma listFn_cpyG_invol (kD : Fin (Lx + g + k))
    (z : Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s))) :
    Circ.listFn (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD)
      (Circ.listFn (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD) z) = z := by
  funext v
  have hd : Circ.listFn (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD) z
      (dirA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)) =
      z (dirA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)) :=
    listFn_cpyG_off kD z _ (dirA_ne_cLA kD)
  rw [listFn_cpyG, hd, listFn_cpyG]
  by_cases hv : v = Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
    (loA h j (bexp l)) Rb nA (2 * s) kD)
  · rw [if_pos hv, if_pos hv, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [if_neg hv, if_neg hv]

/-- **The copy conjugates a placed selected operator into the selection by the XOR of the label
bit `kD` and the direction.** -/
lemma conj_cpyG {tr : Bool → Fin (2 * s)} (htr : Function.Injective tr) (kD : Fin (Lx + g + k))
    (G : Bits (Fin (Lx + g + k) ⊕ (Fin 4 ⊕ Fin 2)) →
      Op (WN h j (LW (gridExp l)) ⊕ DQ h j (Fin (bexp l)))) :
    Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD) *
        liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) tr)
          (liftOp Sum.inl (selOpG G)) *
        Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD) =
      liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) tr)
        (liftOp Sum.inl (selOpG fun c => G (γD kD c))) := by
  set ψ := pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) tr ∘ Sum.inl with hψdef
  have hψ : Function.Injective ψ := (pfC_injectiveA htr).comp Sum.inl_injective
  rw [← liftOp_comp (pfC_injectiveA htr) Sum.inl_injective,
    ← liftOp_comp (pfC_injectiveA htr) Sum.inl_injective,
    Circ.listOp_classical _ (classical_cpyG kD)]
  ext z z'
  rw [mono_conj_apply (listFn_cpyG_invol kD), liftOp_apply hψ, liftOp_apply hψ]
  set f := Circ.listFn (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD) with hfdef
  have hcw : ψ (.inl (.inl kD)) = Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l)
      (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s) kD) := rfl
  have hdir : ψ (.inl (.inr (.inr 0))) = dirA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA
      (2 * s) := rfl
  -- the copy changes only the label wire `kD`, inside the selected wires
  have hoff : ∀ y v, (¬∃ a, ψ a = v) → f y v = y v := fun y v hv =>
    listFn_cpyG_off kD y v fun e => hv ⟨_, hcw.trans e.symm⟩
  have hag : AgreeOff ψ (f z) (f z') ↔ AgreeOff ψ z z' := by
    constructor
    · intro h v hv; rw [← hoff z v hv, ← hoff z' v hv]; exact h v hv
    · intro h v hv; rw [hoff z v hv, hoff z' v hv]; exact h v hv
  have hctl : ∀ y : Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)),
      (f y ∘ ψ) ∘ Sum.inl = γD kD ((y ∘ ψ) ∘ Sum.inl) := by
    intro y
    funext w
    simp only [Function.comp_apply, hfdef]
    rw [listFn_cpyG]
    unfold γD
    by_cases hw : w = Sum.inl kD
    · subst hw
      rw [if_pos hcw, if_pos rfl]
      rfl
    · have hne : ψ (Sum.inl w) ≠ Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb nA (2 * s) kD) := fun e => hw (by
        have := hψ (e.trans hcw.symm)
        simpa using this)
      rw [if_neg hne, if_neg hw]
      rfl
  have hnod : ∀ y : Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)),
      (f y ∘ ψ) ∘ Sum.inr = (y ∘ ψ) ∘ Sum.inr := by
    intro y
    funext u
    simp only [Function.comp_apply, hfdef]
    rw [listFn_cpyG_off kD y _ fun e => ?_]
    have := hψ (e.trans hcw.symm)
    simp at this
  by_cases hA : AgreeOff ψ z z'
  · rw [if_pos (hag.2 hA), if_pos hA]
    simp only [selOpG, Matrix.of_apply]
    rw [hctl z, hctl z', hnod z, hnod z']
    by_cases hc : (z ∘ ψ) ∘ Sum.inl = (z' ∘ ψ) ∘ Sum.inl
    · rw [if_pos (by rw [hc]), if_pos hc]
    · rw [if_neg (fun e => hc (by rw [← γD_γD kD ((z ∘ ψ) ∘ Sum.inl), e, γD_γD])), if_neg hc]
  · rw [if_neg (fun e => hA (hag.1 e)), if_neg hA]

end Mode

/-! ### The colour operation selected by the direction wire -/

section ColTm

open Node Logical

variable (bexp m K L h j : ℕ) (C : Type) [Fintype C] [DecidableEq C]

/-- **The colour operation of a time slot selected by the direction**: colour `t` forward and
colour `t'` in the adjoint, read from the direction wire itself. -/
noncomputable def colTm (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (t t' : Fin h → Bool) : Op (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) :=
  liftOp Sum.inl (selOpG fun c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2)) =>
    execOp (pieceW4 (Uf (c ∘ Sum.inl)) (if c (.inr (.inr 0)) then t' else t)
      (σOf (c ∘ Sum.inr ∘ Sum.inl))) (c (.inr (.inr 0))) (c (.inr (.inr 1))))

variable {bexp m K L h j C}

lemma pres_colTm (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (t t' : Fin h → Bool) :
    Supply.Pres (colTm bexp m K L h j C Uf t t')
      (fun v => ∃ u, nodC bexp m K L h j C 23 (2 * h) (nW h j m) u = v) := by
  unfold colTm
  refine pres_mono' (pres_liftOp Sum.inl_injective (pres_selOpG _)) ?_
  rintro v ⟨a, ⟨u, rfl⟩, rfl⟩
  exact ⟨u, rfl⟩

/-- **At the time slot `i` the direction `a` selects `Node.colAtG cs i a`.** -/
lemma ite_colAtG (cs : List (Fin h → Bool)) (i : Fin cs.length) (a : Bool) :
    (if a then cs.get i.rev else cs.get i) = colAtG cs i a := by
  unfold colAtG
  cases a <;> rfl

end ColTm

section Slots

open Round Depth Node Logical

variable {l Lx g k M q h j Rb nA s : ℕ}

variable (M q Rb nA) in
/-- **The time slots' colour operations selected by the direction**: slot `i` applies `t i`
forward and `t i.rev` in the adjoint, placed on its triples; slot `0` first. -/
noncomputable def slotOpsM (F : SeedFamily l) (hl : 4095 ≤ l) (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l))) :
    Op (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)) :=
  ((List.finRange s).map fun i =>
    liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i))
      (colTm (bexp l) (gridExp l) (KL l) (Lx + g + k) h j (CcP Lx g k)
        (fun lb p r => decU (F := F) hl 0 (kids lb p r)) (t i) (t i.rev))).reverse.prod

/-- **The copy, the label-selected time slots and the erasure act as the time slots selected by
the direction** on every input whose rows have a clean label wire `kD`, if the child family does
not read that wire. -/
theorem fedDir_slots (F : SeedFamily l) (hl : 4095 ≤ l) (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k))
    (hkids : ∀ lb lb' : Bits (Fin (Lx + g + k)), (∀ i, i ≠ kD → lb i = lb' i) → kids lb = kids lb')
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (E₀ : Matrix (Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s))) Kc ℂ)
    (hE : ∀ z k', E₀ z k' ≠ 0 → z (Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l)
      (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s) kD)) = false) :
    Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD) *
        (slotOps M q Rb nA F hl t kids kD *
          (Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD) * E₀)) =
      slotOpsM M q Rb nA F hl t kids * E₀ := by
  have hinj : ∀ i, Function.Injective (trB s i) := fun i b b' hb => (trB_inj i b i b' hb).2
  have hCC : Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD) *
      Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD) = 1 := by
    rw [Circ.listOp_classical _ (classical_cpyG kD), mono_mul_mono]
    have e : (Circ.listFn (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD) ∘
        Circ.listFn (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD)) = id :=
      funext (listFn_cpyG_invol kD)
    rw [e]
    simp only [mul_one]
    exact mono_id_one
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  unfold slotOps slotOpsM
  rw [← List.map_reverse, ← List.map_reverse, conj_list_prod hCC, List.map_map]
  -- each conjugated slot is the slot selected by the XOR of the label bit and the direction
  have hconj : ∀ i, Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)
      kD) * liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i))
      (colTd (bexp l) (gridExp l) (KL l) (Lx + g + k) h j (CcP Lx g k)
        (fun lb p r => decU (F := F) hl 0 (kids lb p r)) (colSel (t i) (t i.rev) kD)) *
      Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD) =
      liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i))
        (liftOp Sum.inl (selOpG fun c => execOp (pieceW4 (fun p r => decU (F := F) hl 0
          (kids ((γD kD c) ∘ Sum.inl) p r)) (colSel (t i) (t i.rev) kD ((γD kD c) ∘ Sum.inl))
            (σOf ((γD kD c) ∘ Sum.inr ∘ Sum.inl))) ((γD kD c) (.inr (.inr 0)))
              ((γD kD c) (.inr (.inr 1))))) := by
    intro i
    unfold colTd
    exact conj_cpyG (hinj i) kD _
  have hfun : ((fun X => Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)
      kD) * X * Circ.listOp (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) kD)) ∘
      fun i => liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i))
        (colTd (bexp l) (gridExp l) (KL l) (Lx + g + k) h j (CcP Lx g k)
          (fun lb p r => decU (F := F) hl 0 (kids lb p r)) (colSel (t i) (t i.rev) kD))) =
      fun i => liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i))
        (liftOp Sum.inl (selOpG fun c => execOp (pieceW4 (fun p r => decU (F := F) hl 0
          (kids ((γD kD c) ∘ Sum.inl) p r)) (colSel (t i) (t i.rev) kD ((γD kD c) ∘ Sum.inl))
            (σOf ((γD kD c) ∘ Sum.inr ∘ Sum.inl))) ((γD kD c) (.inr (.inr 0)))
              ((γD kD c) (.inr (.inr 1))))) := funext hconj
  rw [hfun]
  -- the two products agree on rows with a clean label wire `kD`
  refine list_prod_mul_eq_of_agree _ _ (U := fun v => ∃ i : Fin s, ∃ u,
      pfPA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (.inr u) = v)
    (w := Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
      Rb nA (2 * s) kD)) ?_ ?_ ?_ _ E₀ hE
  · rintro ⟨i, u, hu⟩
    exact pfPA_nod_ne_cLA u kD hu
  · intro i
    exact pres_mono' (pres_placedA (hinj i) _ (pres_colTm _ _ _)) fun v ⟨u, hu⟩ => ⟨i, u, hu⟩
  · intro i z y hy
    have hψ : Function.Injective (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)
        (trB s i) ∘ Sum.inl) := (pfC_injectiveA (hinj i)).comp Sum.inl_injective
    unfold colTm
    rw [← liftOp_comp (pfC_injectiveA (hinj i)) Sum.inl_injective,
      ← liftOp_comp (pfC_injectiveA (hinj i)) Sum.inl_injective]
    refine liftOp_selOpG_agree hψ (Sum.inl kD) ?_ z y hy
    intro c hc
    have e1 : (γD kD c) ∘ Sum.inl = Function.update (c ∘ Sum.inl) kD (c (.inr (.inr 0))) := by
      funext i'
      unfold γD
      by_cases hi' : i' = kD
      · rw [hi']; simp [hc]
      · simp [hi']
    have e2 : (γD kD c) ∘ Sum.inr ∘ Sum.inl = c ∘ Sum.inr ∘ Sum.inl := by
      funext w; simp [γD]
    have e3 : γD kD c (.inr (.inr 0)) = c (.inr (.inr 0)) := by simp [γD]
    have e4 : γD kD c (.inr (.inr 1)) = c (.inr (.inr 1)) := by simp [γD]
    have hkid : kids (Function.update (c ∘ Sum.inl) kD (c (.inr (.inr 0)))) = kids (c ∘ Sum.inl) :=
      hkids _ _ fun i' hi' => by simp [hi']
    have hsel : colSel (t i) (t i.rev) kD (Function.update (c ∘ Sum.inl) kD (c (.inr (.inr 0)))) =
        if c (.inr (.inr 0)) then t i.rev else t i := by
      simp [colSel]
    rw [e1, e2, e3, e4, hkid, hsel]

/-- **One packed parent supplying all colours of an invocation, with the live direction.** If the
child family does not read the label bit `kD`, then on inputs whose rows satisfy the supply's
conditions and `SlotCond` and have a clean label wire `kD`, the circuit takes the parent's pending
state to the time slots' colour operations selected by the direction wire (slot `i` applies
colour `t i` forward and `t i.rev` in the adjoint; slot `0` first), with the records
`teleWeights (R w + 6 s w)`: the packed parent is charged once per invocation and each of the
`6 s` slots once. -/
theorem records_fedDirM (F : SeedFamily l) (hl : 4095 ≤ l) (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k))
    (hkids : ∀ lb lb' : Bits (Fin (Lx + g + k)), (∀ i, i ≠ kD → lb i = lb' i) → kids lb = kids lb')
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q (2 * s)) → Fin Rb × Fin Rb) (hm : IsBank m')
    (rt : Router Rb (nEv q (2 * s))) (hrt : BatchW.Tests m' rt)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
      (2 * s))) Kc ℂ}
    (hE : ∀ z k', E₀ z k' ≠ 0 → SupCond rt z ∧ SlotCond (l := l) s z ∧
      z (Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
        (BatchW.ancN rt.k Rb) (2 * s) kD)) = false) :
    RecordsAre (fedDirC l M q h j Rb t kids kD encG enc m' rt)
      (parentIn M q Rb t kids encG enc m' rt * E₀)
      (slotOpsM M q Rb (BatchW.ancN rt.k Rb) F hl t kids * E₀)
      1 (teleWeights (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
        6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) * s)) := by
  refine (records_fedDir F hl t kids kD hkids encG enc m' hm rt hrt
    fun z k' hz => ⟨(hE z k' hz).1, (hE z k' hz).2.1⟩).congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one,
    fedDir_slots F hl t kids kD hkids E₀ fun z k' hz => (hE z k' hz).2.2]

end Slots

end Colour

end Graded
