import GradedSynthesis.Level.NodeAlg
import GradedSynthesis.Colour.SelSign
import GradedSynthesis.Colour.GradeG
import GradedSynthesis.Colour.Records

/-!
# The four-scale node around its timestamped product, as one circuit

The node program (Section 4.4, Eq. (69)) in the mode of its mode wires: the selector
Hadamards, the first basis word (`W` forward, `V` in the adjoint), the grade step (flip forward,
phase `+i` on grade zero in the adjoint), the timestamped product, the grade step after it
(phase `-i` forward, flip in the adjoint), the second basis word (`V†` forward, `W†` in the
adjoint), the enabled signs and flag flip of the selector branches, and the selector Hadamards.

* `blk_mono`: a register-local monomial operator is a monomial operator;
* `blk_gPre`, `blk_gPost`: the grade steps on the node's grade wire, in the mode of the mode
  wires, are the operators of the grade templates `Colour.grPre`, `Colour.grPost`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Level

open Prog Node Logical Colour

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A register-local monomial operator is monomial.** -/
lemma blk_mono {R : Type*} [Fintype R] [DecidableEq R] {r : R → ι} (hr : Function.Injective r)
    (π : Bits ι → Bits R → Bits R) (θ : Bits ι → Bits R → ℂ) :
    blk r (fun z => mono (π z) (θ z)) = mono (nestP r π) (fun z => θ z (z ∘ r)) := by
  ext z' z
  rw [blk_apply, mono_apply, mono_apply]
  unfold nestP
  by_cases h1 : AgreeOff r z' z
  · by_cases h2 : z' ∘ r = π z (z ∘ r)
    · rw [if_pos h1, if_pos h2, if_pos ((eq_extend_iff hr _ _ _).2 ⟨h2.symm, h1⟩)]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 ((eq_extend_iff hr _ _ _).1 h).1.symm)]
  · rw [if_neg h1, if_neg (fun h => h1 ((eq_extend_iff hr _ _ _).1 h).2)]

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

lemma PhG_conjTranspose :
    (PhG : Op (NW h j CW CD))ᴴ = mono id fun z => if z Prog.gN then 1 else Complex.I := by
  unfold PhG
  ext a b
  simp only [conjTranspose_apply, mono_apply, id]
  by_cases hab : a = b
  · subst hab
    split_ifs <;> simp
  · rw [if_neg (fun h => hab h.symm), if_neg hab, star_zero]

lemma nestP_xFun {R : Type*} [Fintype R] [DecidableEq R] {r : R → ι} (hr : Function.Injective r)
    (w : R) (z : Bits ι) :
    Function.extend r (xFun w (z ∘ r)) z = Function.update z (r w) (!z (r w)) := by
  funext x
  by_cases hx : ∃ a, r a = x
  · obtain ⟨a, rfl⟩ := hx
    rw [hr.extend_apply]
    simp only [xFun, Function.update_apply, Function.comp_apply, hr.eq_iff]
  · rw [Function.extend_apply' _ _ _ hx, Function.update_of_ne (fun h => hx ⟨w, h.symm⟩)]

section Grade

variable {q : NW h j CW CD → ι} (hq : Function.Injective q) {wa we : ι}
include hq

/-- The grade step before the product, in mode `(a, e)`. -/
noncomputable def gPre (a e : Bool) : Op (NW h j CW CD) :=
  if e then (if a then PhGᴴ else XG) else 1

/-- The grade step after the product, in mode `(a, e)`. -/
noncomputable def gPost (a e : Bool) : Op (NW h j CW CD) :=
  if e then (if a then XG else PhG) else 1

omit hq in
lemma gPre_eq (a e : Bool) : (gPre a e : Op (NW h j CW CD)) =
    mono (if e && !a then xFun Prog.gN else id)
      (if e && a then (fun z => if z Prog.gN then 1 else Complex.I) else fun _ => 1) := by
  unfold gPre
  cases e <;> cases a <;> simp [PhG_conjTranspose, XG, mono_id_one]

omit hq in
lemma gPost_eq (a e : Bool) : (gPost a e : Op (NW h j CW CD)) =
    mono (if e && a then xFun Prog.gN else id)
      (if e && !a then (fun z => if z Prog.gN then 1 else -Complex.I) else fun _ => 1) := by
  unfold gPost
  cases e <;> cases a <;> simp [PhG, XG, mono_id_one]

/-- **The grade step before the product is the grade template's operator.** -/
lemma blk_gPre : blk q (fun z => gPre (z wa) (z we)) = mono (grPreFn wa we (q Prog.gN))
    (grPrePh wa we (q Prog.gN)) := by
  simp_rw [gPre_eq]
  rw [blk_mono hq (fun z => if z we && !z wa then xFun Prog.gN else id)
    (fun z => if z we && z wa then (fun y => if y Prog.gN then 1 else Complex.I) else fun _ => 1)]
  refine mono_congr (fun z => ?_) (fun z _ => ?_)
  · unfold grPrePh
    by_cases h3 : z (q Prog.gN) <;> cases z we <;> cases z wa <;> simp [h3]
  · unfold nestP grPreFn
    cases h1 : z we <;> cases h2 : z wa <;> simp [h1, h2, nestP_xFun hq, extend_comp_self hq]

/-- **The grade step after the product is the grade template's operator.** -/
lemma blk_gPost : blk q (fun z => gPost (z wa) (z we)) = mono (grPostFn wa we (q Prog.gN))
    (grPostPh wa we (q Prog.gN)) := by
  simp_rw [gPost_eq]
  rw [blk_mono hq (fun z => if z we && z wa then xFun Prog.gN else id)
    (fun z => if z we && !z wa then (fun y => if y Prog.gN then 1 else -Complex.I) else fun _ => 1)]
  refine mono_congr (fun z => ?_) (fun z _ => ?_)
  · unfold grPostPh
    by_cases h3 : z (q Prog.gN) <;> cases z we <;> cases z wa <;> simp [h3]
  · unfold nestP grPostFn
    cases h1 : z we <;> cases h2 : z wa <;> simp [h1, h2, nestP_xFun hq, extend_comp_self hq]

end Grade

/-! ### The node wrapper -/

/-- **The wires of the node wrapper**: the node's wires with its selector and flag, the direction
and enable wires, five ancillas of the sign and flag step and two of the grade steps. -/
structure NodeLay (h j : ℕ) (CW CD ι : Type) where
  q4 : NW4 h j CW CD → ι
  wa : ι
  we : ι
  anS : Fin 5 → ι
  anG : Fin 2 → ι

/-- The node wrapper's wires are distinct. -/
structure NodeLay.OK (L : NodeLay h j CW CD ι) : Prop where
  q4_inj : Function.Injective L.q4
  wa_we : L.wa ≠ L.we
  q4_wa : ∀ x, L.q4 x ≠ L.wa
  q4_we : ∀ x, L.q4 x ≠ L.we
  anS_inj : Function.Injective L.anS
  anG_inj : Function.Injective L.anG
  anS_q4 : ∀ k x, L.anS k ≠ L.q4 x
  anG_q4 : ∀ k x, L.anG k ≠ L.q4 x
  anS_wa : ∀ k, L.anS k ≠ L.wa
  anS_we : ∀ k, L.anS k ≠ L.we
  anG_wa : ∀ k, L.anG k ≠ L.wa
  anG_we : ∀ k, L.anG k ≠ L.we

namespace NodeLay

variable (L : NodeLay h j CW CD ι)

/-- The selector Hadamards. -/
noncomputable def hSel : List (Gate ι) :=
  (Circ.hLayer (coinW 4 (Unit ⊕ NW h j CW CD))).map (Gate.map L.q4)

/-- The grade step before the product. -/
def gPreG : List (Gate ι) := grPre L.wa L.we (qN L.q4 Prog.gN) L.anG

/-- The grade step after the product. -/
def gPostG : List (Gate ι) := grPost L.wa L.we (qN L.q4 Prog.gN) L.anG

/-- The signs and the flag of the selector branches. -/
def sfL : List (Gate ι) := sfG (selW L.q4) L.we (flW L.q4) L.anS

/-- **The node wrapper**: selector Hadamards, the first word `w₁`, the grade step, the
timestamped product `core`, the grade step, the second word `w₂`, the signs and flag flip and the
selector Hadamards. -/
noncomputable def nodeC (core w₁ w₂ : Circ ι) : Circ ι :=
  (Circ.ofList L.hSel).seq (w₁.seq ((Circ.ofList L.gPreG).seq (core.seq
    ((Circ.ofList L.gPostG).seq (w₂.seq (Circ.ofList (L.sfL ++ L.hSel)))))))

/-- The first basis word in the mode of the mode wires: `W` forward, `V` in the adjoint. -/
noncomputable def word₁ (Vb Wb : Bits ι → Op (FW h j ⊕ CD)) (z : Bits ι) : Op (NW h j CW CD) :=
  if z L.we then (if z L.wa then liftOp dN (Vb z) else liftOp dN (Wb z)) else 1

/-- The second basis word in the mode of the mode wires: `V†` forward, `W†` in the adjoint. -/
noncomputable def word₂ (Vb Wb : Bits ι → Op (FW h j ⊕ CD)) (z : Bits ι) : Op (NW h j CW CD) :=
  if z L.we then (if z L.wa then liftOp dN (Wb z)ᴴ else liftOp dN (Vb z)ᴴ) else 1

/-- The timestamped product of the node's pieces, in the mode of the mode wires, at the scale of
the selector. -/
noncomputable def coreF (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (z : Bits ι) : Op (NW h j CW CD) :=
  execOp (tsProd (tsListG4 (Sec2.colList h).reverse (U z) (σOf (z ∘ selW L.q4)))) (z L.wa)
    (z L.we)

/-- The records of the node wrapper. -/
noncomputable def wts (γ₁ γc γ₂ : List ℝ) : List ℝ :=
  γ₁.flatMap fun g => (γc.flatMap fun g' => γ₂.map (· * g')).map (· * g)

end NodeLay

lemma preN_eq (Vb Wb : Op (FW h j ⊕ CD)) (a e : Bool) :
    (preN Vb Wb a e : Op (NW h j CW CD)) =
      gPre a e * (if e then (if a then liftOp dN Vb else liftOp dN Wb) else 1) := by
  unfold preN gPre
  cases e <;> cases a <;> simp

lemma postN_eq (Vb Wb : Op (FW h j ⊕ CD)) (a e : Bool) :
    (postN Vb Wb a e : Op (NW h j CW CD)) =
      (if e then (if a then liftOp dN Wbᴴ else liftOp dN Vbᴴ) else 1) * gPost a e := by
  unfold postN gPost
  cases e <;> cases a <;> simp

/-! ### The records of the node wrapper -/

section Records

variable {L : NodeLay h j CW CD ι}

/-- The node's wires on the layout. -/
def NodeLay.inQ (L : NodeLay h j CW CD ι) (v : ι) : Prop := ∃ x, L.q4 x = v

lemma NodeLay.OK.sfWires (hL : L.OK) : SFWires (selW L.q4) L.we (flW L.q4) L.anS where
  sel_inj := fun a b hab => by simpa [selW] using hL.q4_inj hab
  an_inj := hL.anS_inj
  sel_an := fun i k => (hL.anS_q4 k _).symm
  sel_we := fun i => hL.q4_we _
  sel_fl := fun i h => by cases hL.q4_inj h
  an_we := hL.anS_we
  an_fl := fun k => hL.anS_q4 k _
  we_fl := fun h => hL.q4_we _ h.symm

lemma NodeLay.OK.grWires (hL : L.OK) : GrWires L.wa L.we (qN L.q4 Prog.gN) L.anG where
  an01 := fun h => by simpa using hL.anG_inj h
  wa_we := hL.wa_we
  wa_gw := fun h => hL.q4_wa _ h.symm
  we_gw := fun h => hL.q4_we _ h.symm
  an_wa := hL.anG_wa
  an_we := hL.anG_we
  an_gw := fun k => hL.anG_q4 k _

lemma NodeLay.OK.qN_inj (hL : L.OK) : Function.Injective (qN L.q4) := fun a b hab => by
  simpa [qN] using hL.q4_inj hab

lemma flatMap_one_map (γ : List ℝ) : (γ.flatMap fun g => [1].map (· * g)) = γ := by
  have e : (fun g : ℝ => [1].map (· * g)) = fun g => [g] := by
    funext g; simp
  rw [e]
  induction γ with
  | nil => rfl
  | cons g γ ih => rw [List.flatMap_cons, ih]; rfl

lemma pres_blk_qN (A : Bits ι → Op (NW h j CW CD)) : Supply.Pres (blk (qN L.q4) A) L.inQ :=
  pres_mono' (pres_blk _ A) fun _ ⟨_, hx⟩ => ⟨_, hx⟩

lemma listOp_hSel (hL : L.OK) :
    Circ.listOp L.hSel = liftOp L.q4 (HcG 4 (Unit ⊕ NW h j CW CD)) := by
  unfold NodeLay.hSel HcG
  rw [Circ.listOp_map hL.q4_inj]

/-- **The records of the node wrapper.** The first word `w₁`, the product `core` (consuming the
pending input `Pin`) and the second word `w₂` act as their register-local operators on inputs
whose rows satisfy their conditions `A₁`, `Ac`, `A₂`; these conditions do not read the node's
wires, and the pending input keeps `A₁` and the clean grade ancillas and commutes with the steps
before the product. Then on every input whose rows satisfy all conditions with clean ancillas,
the wrapper takes the pending input to the four-scale node in the mode of the mode wires, with
the records of its three parts. -/
theorem records_nodeC (hL : L.OK) (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (Vb Wb : Bits ι → Op (FW h j ⊕ CD)) (hU : ReadsOff L.q4 U) (hV : ReadsOff L.q4 Vb)
    (hW : ReadsOff L.q4 Wb) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (core w₁ w₂ : Circ ι) (Pin : Op ι) (Ac A₁ A₂ : Bits ι → Prop) (γc γ₁ γ₂ : List ℝ)
    (hcore : ∀ E : Matrix (Bits ι) Kc ℂ, (∀ z k, E z k ≠ 0 → Ac z) →
      RecordsAre core (Pin * E) (blk (qN L.q4) (L.coreF U) * E) 1 γc)
    (hw₁ : ∀ E : Matrix (Bits ι) Kc ℂ, (∀ z k, E z k ≠ 0 → A₁ z) →
      RecordsAre w₁ E (blk (qN L.q4) (L.word₁ Vb Wb) * E) 1 γ₁)
    (hw₂ : ∀ E : Matrix (Bits ι) Kc ℂ, (∀ z k, E z k ≠ 0 → A₂ z) →
      RecordsAre w₂ E (blk (qN L.q4) (L.word₂ Vb Wb) * E) 1 γ₂)
    (hAc : Parity.Indep L.inQ Ac) (hA₁ : Parity.Indep L.inQ A₁) (hA₂ : Parity.Indep L.inQ A₂)
    (hP₁ : ∀ X : Matrix (Bits ι) Kc ℂ, (∀ z k, X z k ≠ 0 → A₁ z) →
      ∀ z k, (Pin * X) z k ≠ 0 → A₁ z)
    (hPG : ∀ X : Matrix (Bits ι) Kc ℂ, (∀ z k, X z k ≠ 0 → ∀ i, z (L.anG i) = false) →
      ∀ z k, (Pin * X) z k ≠ 0 → ∀ i, z (L.anG i) = false)
    (hcH : Commute Pin (liftOp L.q4 (HcG 4 (Unit ⊕ NW h j CW CD))))
    (hcW : Commute Pin (blk (qN L.q4) (L.word₁ Vb Wb)))
    (hcG : Commute Pin (mono (grPreFn L.wa L.we (qN L.q4 Prog.gN)) (grPrePh L.wa L.we (qN L.q4 Prog.gN))))
    (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → Ac z ∧ A₁ z ∧ A₂ z ∧ (∀ i, z (L.anS i) = false) ∧
      ∀ i, z (L.anG i) = false) :
    RecordsAre (L.nodeC core w₁ w₂) (Pin * E)
      (blk L.q4 (fun z => execOp (nodeG4 (U z) (Vb z) (Wb z)) (z L.wa) (z L.we)) * E) 1
      (NodeLay.wts γ₁ γc γ₂) := by
  have hqN := hL.qN_inj
  set Hq := liftOp L.q4 (HcG 4 (Unit ⊕ NW h j CW CD)) with hHq
  set W1 := blk (qN L.q4) (L.word₁ Vb Wb) with hW1
  set G1 := mono (grPreFn L.wa L.we (qN L.q4 Prog.gN)) (grPrePh L.wa L.we (qN L.q4 Prog.gN))
    with hG1
  set T := blk (qN L.q4) (L.coreF U) with hT
  set G2 := mono (grPostFn L.wa L.we (qN L.q4 Prog.gN)) (grPostPh L.wa L.we (qN L.q4 Prog.gN))
    with hG2
  set W2 := blk (qN L.q4) (L.word₂ Vb Wb) with hW2
  set SF := mono (sfF L.q4 L.we) (sfP L.q4 L.we) with hSF
  have hra : ∀ x, qN L.q4 x ≠ L.wa := fun x => hL.q4_wa _
  have hre : ∀ x, qN L.q4 x ≠ L.we := fun x => hL.q4_we _
  have eG1 : G1 = blk (qN L.q4) (fun z => gPre (z L.wa) (z L.we)) := (blk_gPre hqN).symm
  have eG2 : G2 = blk (qN L.q4) (fun z => gPost (z L.wa) (z L.we)) := (blk_gPost hqN).symm
  -- every step acts on the node's wires only
  have pHq : Supply.Pres Hq L.inQ := pres_mono' (Supply.pres_liftOp hL.q4_inj
    (V := fun _ => True) (fun _ _ _ _ hv => absurd trivial hv)) fun _ ⟨x, _, hx⟩ => ⟨x, hx⟩
  have pW1 : Supply.Pres W1 L.inQ := pres_blk_qN _
  have pG1 : Supply.Pres G1 L.inQ := by rw [eG1]; exact pres_blk_qN _
  have pT : Supply.Pres T L.inQ := pres_blk_qN _
  have pG2 : Supply.Pres G2 L.inQ := by rw [eG2]; exact pres_blk_qN _
  have pW2 : Supply.Pres W2 L.inQ := pres_blk_qN _
  -- the conditions not reading the node's wires
  set Ad : Bits ι → Prop := fun z => Ac z ∧ A₁ z ∧ A₂ z ∧ (∀ i, z (L.anS i) = false) ∧
    ∀ i, z (L.anG i) = false with hAd
  have hAdI : Parity.Indep L.inQ Ad := by
    intro z z' hzz
    have eS : ∀ i, z (L.anS i) = z' (L.anS i) := fun i =>
      hzz _ fun ⟨x, hx⟩ => hL.anS_q4 i x hx.symm
    have eG : ∀ i, z (L.anG i) = z' (L.anG i) := fun i =>
      hzz _ fun ⟨x, hx⟩ => hL.anG_q4 i x hx.symm
    simp only [hAd, hAc z z' hzz, hA₁ z z' hzz, hA₂ z z' hzz, eS, eG]
  have step : ∀ (X : Op ι), Supply.Pres X L.inQ → ∀ Y : Matrix (Bits ι) Kc ℂ,
      (∀ z k, Y z k ≠ 0 → Ad z) → ∀ z k, (X * Y) z k ≠ 0 → Ad z :=
    fun X hX Y hY => Supply.supp_mul_of_pres hX hAdI hY
  -- the states
  have h1 := step Hq pHq E hE
  have h2 := step W1 pW1 _ h1
  have h3 := step G1 pG1 _ h2
  have h4 := step T pT _ h3
  have h5 := step G2 pG2 _ h4
  have h6 := step W2 pW2 _ h5
  -- the steps after the product
  have r6 : RecordsAre (Circ.ofList (L.sfL ++ L.hSel)) (W2 * (G2 * (T * (G1 * (W1 * (Hq * E))))))
      (Hq * (SF * (W2 * (G2 * (T * (G1 * (W1 * (Hq * E)))))))) 1 [1] := by
    rw [RecordsAre.ofList_iff, Circ.listOp_append, Matrix.mul_assoc]
    unfold NodeLay.sfL
    rw [sfG_mul_clean hL.sfWires _ (fun z k hz => (h6 z k hz).2.2.2.1), listOp_hSel hL]
    simp only [Complex.ofReal_one, one_smul, Matrix.mul_one]
    rfl
  have r5 := (hw₂ _ (fun z k hz => (h5 z k hz).2.2.1)).seq r6
  rw [Matrix.mul_one] at r5
  have r4 : RecordsAre ((Circ.ofList L.gPostG).seq (w₂.seq (Circ.ofList (L.sfL ++ L.hSel))))
      (T * (G1 * (W1 * (Hq * E))))
      (Hq * (SF * (W2 * (G2 * (T * (G1 * (W1 * (Hq * E)))))))) 1
      (γ₂.flatMap fun g => [1].map (· * g)) := by
    refine RecordsAre.ofList_seq ?_
    rw [show Circ.listOp L.gPostG * (T * (G1 * (W1 * (Hq * E)))) = G2 * (T * (G1 * (W1 * (Hq * E))))
      from grPost_mul_clean hL.grWires _ (fun z k hz => (h4 z k hz).2.2.2.2)]
    exact r5
  rw [flatMap_one_map] at r4
  have r3 := (hcore _ (fun z k hz => (h3 z k hz).1)).seq r4
  rw [Matrix.mul_one] at r3
  have r2 : RecordsAre ((Circ.ofList L.gPreG).seq (core.seq ((Circ.ofList L.gPostG).seq
      (w₂.seq (Circ.ofList (L.sfL ++ L.hSel)))))) (Pin * (W1 * (Hq * E)))
      (Hq * (SF * (W2 * (G2 * (T * (G1 * (W1 * (Hq * E)))))))) 1
      (γc.flatMap fun g => γ₂.map (· * g)) := by
    refine RecordsAre.ofList_seq ?_
    have hc : ∀ z k, (Pin * (W1 * (Hq * E))) z k ≠ 0 → ∀ i, z (L.anG i) = false :=
      hPG _ fun z k hz => (h2 z k hz).2.2.2.2
    rw [show Circ.listOp L.gPreG * (Pin * (W1 * (Hq * E))) = Pin * (G1 * (W1 * (Hq * E))) by
      unfold NodeLay.gPreG
      rw [grPre_mul_clean hL.grWires _ hc, ← Matrix.mul_assoc, ← hcG.eq, Matrix.mul_assoc]]
    exact r3
  have r1 := (hw₁ _ (hP₁ _ fun z k hz => (h1 z k hz).2.1)).congr_out
    (E₁ := Pin * (W1 * (Hq * E))) (V₁ := 1) (by
      rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, ← hcW.eq, Matrix.mul_assoc])
  have r0 := r1.seq r2
  rw [Matrix.mul_one] at r0
  unfold NodeLay.nodeC
  refine RecordsAre.ofList_seq ?_
  rw [listOp_hSel hL, ← Matrix.mul_assoc, ← hcH.eq, Matrix.mul_assoc]
  refine r0.congr_out ?_
  -- the four-scale node
  have hi : Function.Injective (L.q4 ∘ (Sum.inr : Unit ⊕ NW h j CW CD → NW4 h j CW CD)) :=
    hL.q4_inj.comp Sum.inr_injective
  have hV' : ReadsOff (qN L.q4) Vb :=
    readsOff_comp hi Sum.inr_injective (readsOff_comp hL.q4_inj Sum.inr_injective hV)
  have hW' : ReadsOff (qN L.q4) Wb :=
    readsOff_comp hi Sum.inr_injective (readsOff_comp hL.q4_inj Sum.inr_injective hW)
  have hra' := readsOff_wire (r := qN L.q4) hra
  have hre' := readsOff_wire (r := qN L.q4) hre
  have ePost : blk (qN L.q4) (fun z => postN (Vb z) (Wb z) (z L.wa) (z L.we)) = W2 * G2 := by
    simp_rw [postN_eq]
    rw [eG2, hW2, blk_mul_blk hqN]
    · rfl
    · intro z v
      have e1 : Function.extend (qN L.q4) v z L.wa = z L.wa := hra' z v
      have e2 : Function.extend (qN L.q4) v z L.we = z L.we := hre' z v
      show (if _ then _ else _) = (if _ then _ else _)
      rw [e1, e2, hV' z v, hW' z v]
  have ePre : blk (qN L.q4) (fun z => preN (Vb z) (Wb z) (z L.wa) (z L.we)) = G1 * W1 := by
    simp_rw [preN_eq]
    rw [eG1, hW1, blk_mul_blk hqN]
    · rfl
    · intro z v
      have e1 : Function.extend (qN L.q4) v z L.wa = z L.wa := hra' z v
      have e2 : Function.extend (qN L.q4) v z L.we = z L.we := hre' z v
      simp only [e1, e2]
  rw [blk_nodeG4 hL.q4_inj hL.q4_wa hL.q4_we U Vb Wb hU hV hW, ePost, ePre]
  simp only [Matrix.mul_one, Matrix.mul_assoc]
  rfl

end Records

end Level

end Graded
