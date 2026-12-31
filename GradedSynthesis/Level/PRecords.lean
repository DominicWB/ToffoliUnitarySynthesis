import GradedSynthesis.Level.PColour

/-!
# One colour with an abstract call consumes the pending states of its three calls

The colour circuit `colourG ro ad c t`: three calls, each the gates of `preC t d`, the call circuit
`c.circ` placed by `callG ro ad d` and the gates of `postC t d` (Sections 4.2–4.4, Eqs. (59), (65)
and (69)). Call `d` consumes the pending phase states `pendG d` of its resource registers
(`Level.pendAll` placed at the slot `d`). From the pending states of the three calls on inputs
that are otherwise admissible (`AdmG`: clean computed registers and mode wires of the calls,
`Good` on the value of each call's read-only region read through `ro`, clean resources and clean
scratch), the circuit acts on every record as the colour operation `colTG` of the family
`famG ro ad U` selected through the call (`records_colourG`), with the record weights of three
calls (`colWG`). Placed among other wires by any injective map, the same holds for every input
that is admissible on the placed wires (`records_colourG_map`).

* `liftOp_pendAll`, `pres_pendAll`, `comm_pendAll`: a pending state lifts to the placed wires,
  changes only its resource registers, and commutes with every operator that changes none of
  the wires it reads and commutes with its Hadamards.
* `listFn_ploadC_off`, `presW_preC`, `presW_postC`: the gates of a colour change none of the
  wires of the calls' read-only region, resources and scratch, nor the mode wires of the colour
  (which they read): a call may therefore read the direction of the colour itself.
* `three_calls1`: three calls in turn, each consuming one pending input.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

open Prog Node Logical Colour Supply Parity

/-! ### Pending states -/

section PendGen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma liftOp_list_prod {κ : Type} [Fintype κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) : ∀ l : List (Op ι), liftOp f l.prod = (l.map (liftOp f)).prod
  | [] => by simp [liftOp_one hf]
  | A :: l => by
    rw [List.prod_cons, liftOp_mul hf, liftOp_list_prod hf l, List.map_cons, List.prod_cons]

/-- **A placed pending state is the pending state on the placed wires.** -/
lemma liftOp_pendAll {κ : Type} [Fintype κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) {Lo nb w : ℕ} (labO : Fin Lo → ι) (res : Fin nb → Fin (w + w) → ι)
    (F : Fin nb → Bits (Fin Lo) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    liftOp f (pendAll labO res F) = pendAll (f ∘ labO) (fun b => f ∘ res b) F := by
  unfold pendAll
  rw [liftOp_list_prod hf, List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply]
  unfold pendOf
  rw [liftOp_mul hf, liftOp_selQ hf, liftOp_hReg hf]

lemma pres_list_prod {U : ι → Prop} :
    ∀ l : List (Op ι), (∀ A ∈ l, Supply.Pres A U) → Supply.Pres l.prod U
  | [], _ => by
    intro z z' hz v _
    rw [List.prod_nil, Matrix.one_apply] at hz
    by_cases hzz : z = z'
    · rw [hzz]
    · rw [if_neg hzz] at hz; exact absurd rfl hz
  | A :: l, h => by
    rw [List.prod_cons]
    exact pres_mul' (h A List.mem_cons_self)
      (pres_list_prod l fun B hB => h B (List.mem_cons_of_mem _ hB))

/-- **A pending state changes only its resource registers.** -/
lemma pres_pendAll {Lo nb w : ℕ} (labO : Fin Lo → ι) (res : Fin nb → Fin (w + w) → ι)
    (F : Fin nb → Bits (Fin Lo) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    Supply.Pres (pendAll labO res F) (fun v => ∃ b i, res b i = v) := by
  unfold pendAll
  refine pres_list_prod _ fun A hA => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hA
  unfold pendOf selQ
  refine pres_mul' (pres_mono_id _ _) ?_
  exact pres_mono' (pres_of_frame (Parity.frame_hReg _)) fun v ⟨i, hi⟩ => ⟨b, i, hi⟩

/-- **An operator commutes with a pending state** if it changes none of the wires the state
reads (the outer label and the resource registers) and commutes with its Hadamards. -/
lemma comm_pendAll {X : Op ι} {U : ι → Prop} (hX : Supply.Pres X U) {Lo nb w : ℕ}
    (labO : Fin Lo → ι) (res : Fin nb → Fin (w + w) → ι)
    (F : Fin nb → Bits (Fin Lo) → Matrix (Fin w) (Fin w) (ZMod 2))
    (hlab : ∀ i, ¬U (labO i)) (hres : ∀ b i, ¬U (res b i))
    (hH : ∀ b, Commute X (Circ.listOp (Circ.hReg (res b)))) :
    Commute X (pendAll labO res F) := by
  unfold pendAll
  refine Commute.list_prod_right _ _ fun A hA => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hA
  unfold pendOf selQ
  refine Commute.mul_right ?_ (hH b)
  refine (comm_mono_id_of_pres hX ?_).symm
  intro z z' hzz
  have h1 : z ∘ labO = z' ∘ labO := funext fun i => hzz _ (hlab i)
  have h2 : z ∘ res b = z' ∘ res b := funext fun i => hzz _ (hres b i)
  simp only [h1, h2]

end PendGen

/-! ### Three calls in turn -/

/-- **Three calls in turn, each consuming one pending input**: if call `d` takes `P d * X` to
`S d * X` on admissible `X`, the operators of the earlier calls commute with the later pending
inputs and the admissibility is kept, then the three calls take the three pending inputs to
`S 2 * S 1 * S 0`. -/
theorem three_calls1 {ι : Type} [Fintype ι] [DecidableEq ι] {Kc K₀ : Type*} [Fintype Kc]
    [DecidableEq Kc] [Fintype K₀] {sup : Circ ι} {E₀ : Matrix (Bits ι) K₀ ℂ} {V : Matrix Kc K₀ ℂ}
    {γ : List ℝ} (P : Fin 3 → Op ι) {E : Matrix (Bits ι) Kc ℂ}
    (hs : RecordsAre sup E₀ (P 0 * (P 1 * (P 2 * E))) V γ)
    (call : Fin 3 → Circ ι) (S : Fin 3 → Op ι) (δ : Fin 3 → List ℝ)
    (Adm : Fin 3 → Matrix (Bits ι) Kc ℂ → Prop)
    (hcall : ∀ d X, Adm d X → RecordsAre (call d) (P d * X) (S d * X) (1 : Matrix Kc Kc ℂ) (δ d))
    (hc01 : Commute (S 0) (P 1)) (hc02 : Commute (S 0) (P 2)) (hc12 : Commute (S 1) (P 2))
    (hA₀ : Adm 0 (P 1 * (P 2 * E))) (hA₁ : Adm 1 (P 2 * (S 0 * E)))
    (hA₂ : Adm 2 (S 1 * (S 0 * E))) :
    RecordsAre (((sup.seq (call 0)).seq (call 1)).seq (call 2)) E₀ (S 2 * (S 1 * (S 0 * E)))
      ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * V)))
      (((γ.flatMap fun g => (δ 0).map (· * g)).flatMap fun g => (δ 1).map (· * g)).flatMap
        fun g => (δ 2).map (· * g)) := by
  have h0 := hs.seq (hcall 0 _ hA₀)
  have e1 : S 0 * (P 1 * (P 2 * E)) = P 1 * (P 2 * (S 0 * E)) := by
    rw [← Matrix.mul_assoc, hc01.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (S 0), hc02.eq,
      Matrix.mul_assoc]
  rw [e1] at h0
  have h1 := h0.seq (hcall 1 _ hA₁)
  have e2 : S 1 * (P 2 * (S 0 * E)) = P 2 * (S 1 * (S 0 * E)) := by
    rw [← Matrix.mul_assoc, hc12.eq, Matrix.mul_assoc]
  rw [e2] at h1
  exact h1.seq (hcall 2 _ hA₂)

/-! ### Placed Boolean programs change only their outputs and work wires -/

section PloadPres

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I K' : Type} [Fintype I] [DecidableEq I]
  [Fintype K'] [DecidableEq K'] [Enum K'] {ng : ℕ}

lemma pres_listOp_classical {gs : List (Gate ι)} (hcl : ∀ g ∈ gs, Circ.Classical g)
    {U : ι → Prop} (h : ∀ z v, ¬U v → Circ.listFn gs z v = z v) :
    Supply.Pres (Circ.listOp gs) U := by
  rw [Circ.listOp_classical _ hcl]
  intro z z' hz v hv
  rw [mono_apply] at hz
  split_ifs at hz with hzz
  · rw [hzz]; exact h z' v hv
  · exact absurd rfl hz

/-- **A placed Boolean program changes only its outputs and work wires**, on every input. -/
lemma listFn_ploadC_off {inp : I → ι} {outw : K' ⊕ Fin ng → ι}
    (hg : Function.Injective (Sum.elim inp outw)) (B : BProg I ng K') (z : Bits ι) (v : ι)
    (hv : ¬∃ o, outw o = v) : Circ.listFn (ploadC inp outw B) z v = z v := by
  by_cases hin : ∃ i, inp i = v
  · obtain ⟨i, rfl⟩ := hin
    unfold ploadC
    rw [listFn_map hg, show inp i = Sum.elim inp outw (Sum.inl i) from rfl, hg.extend_apply]
    exact bloadI_persistent Function.injective_id B _ i
  · exact Circ.listFn_apply_of_frame (ploadC_frame inp outw B) z v (by
      rintro ⟨u, hu⟩
      rcases u with u | u
      · exact hin ⟨u, hu⟩
      · exact hv ⟨u, hu⟩)

lemma pres_ploadC {inp : I → ι} {outw : K' ⊕ Fin ng → ι}
    (hg : Function.Injective (Sum.elim inp outw)) (B : BProg I ng K') :
    Supply.Pres (Circ.listOp (ploadC inp outw B)) (fun v => ∃ o, outw o = v) :=
  pres_listOp_classical (ploadC_classical inp outw B) fun z v hv => listFn_ploadC_off hg B z v hv

lemma pres_ploadC_rev {inp : I → ι} {outw : K' ⊕ Fin ng → ι}
    (hg : Function.Injective (Sum.elim inp outw)) (B : BProg I ng K') :
    Supply.Pres (Circ.listOp (ploadC inp outw B).reverse) (fun v => ∃ o, outw o = v) := by
  refine pres_listOp_classical (fun g hg' => ploadC_classical inp outw B g (List.mem_reverse.1 hg'))
    fun z v hv => ?_
  have h1 := Circ.listFn_reverse_apply (ploadC inp outw B).reverse z
  rw [List.reverse_reverse] at h1
  have h2 := listFn_ploadC_off hg B (Circ.listFn (ploadC inp outw B).reverse z) v hv
  rw [h1] at h2
  exact h2.symm

end PloadPres

namespace CWg

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW]
  [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ}
  {n1 n2 n3 : ℕ}

/-! ### The gates of the colour avoid the calls' wires -/

/-- The wires of the gates: none of the shared scratch, the resources and the read-only region. -/
def GF (v : CWg Ro h j CW CD Sc nb wr n1 n2 n3) : Prop :=
  (∀ s, v ≠ scC Ro h j CW CD Sc nb wr n1 n2 n3 s) ∧ (∀ d b β, v ≠ resC Ro h j CW CD Sc nb wr n1 n2 n3 d b β) ∧
    ∀ i, v ≠ labC Ro h j CW CD Sc nb wr n1 n2 n3 i

lemma GF_nodC (x : WN h j CW ⊕ DQ h j CD) : GF (nodC Ro h j CW CD Sc nb wr n1 n2 n3 x) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [nodC, scC, resC, labC]

lemma GF_mdC (i : Fin 2) : GF (mdC Ro h j CW CD Sc nb wr n1 n2 n3 i) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [mdC, scC, resC, labC]

lemma GF_selC (i : Fin 4) : GF (selC Ro h j CW CD Sc nb wr n1 n2 n3 i) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [selC, scC, resC, labC]

lemma GF_muC (i : Fin 2) : GF (muC Ro h j CW CD Sc nb wr n1 n2 n3 i) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [muC, scC, resC, labC]

lemma GF_l1C (v : Fin 6 ⊕ Fin n1) : GF (l1C Ro h j CW CD Sc nb wr n1 n2 n3 v) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [l1C, scC, resC, labC]

lemma GF_l2C (v : Fin 1 ⊕ Fin n2) : GF (l2C Ro h j CW CD Sc nb wr n1 n2 n3 v) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [l2C, scC, resC, labC]

lemma GF_l3C (v : Fin 1 ⊕ Fin n3) : GF (l3C Ro h j CW CD Sc nb wr n1 n2 n3 v) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [l3C, scC, resC, labC]

section Frames

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW] [DecidableEq CW] [Rk CW]
  [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ}

local notation "GFc" => GF (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc)
  (n1 := 23) (n2 := 2 * h) (n3 := nWg h j CW)

lemma frame_coinH : Circ.Frame (coinH Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) GFc :=
  frame_map _ _ _ fun _ => GF_nodC _

lemma frame_prepL (t : Fin h → Bool) : Circ.Frame (prepL Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) t) GFc :=
  frame_map _ _ _ fun _ => GF_nodC _

lemma frame_L1 (df : Bool) : Circ.Frame (L1 Ro h j CW CD Sc nb wr (nWg h j CW) df) GFc := by
  unfold L1 ploadC
  refine frame_map _ _ _ fun u => ?_
  rcases u with u | u
  · simp only [Sum.elim_inl, inpB, Function.comp_apply]
    generalize eIB.symm u = x
    rcases x with x | (x | x)
    · exact GF_mdC _
    · exact GF_nodC _
    · exact GF_selC _
  · exact GF_l1C _

lemma frame_colL (t : Fin h → Bool) : Circ.Frame (colL Ro h j CW CD Sc nb wr 23 (nWg h j CW) t) GFc := by
  unfold colL ploadC
  refine frame_map _ _ _ fun u => ?_
  rcases u with u | u
  · simp only [Sum.elim_inl, inpCol, Function.comp_apply]
    generalize (eIQ h).symm u = x
    rcases x with x | (x | x)
    · exact GF_l1C _
    · exact GF_nodC _
    · exact GF_nodC _
  · exact GF_l2C _

lemma frame_L3 : Circ.Frame (L3 Ro h j CW CD Sc nb wr) GFc := by
  unfold L3 ploadC
  refine frame_map _ _ _ fun u => ?_
  rcases u with u | u
  · simp only [Sum.elim_inl, inpR, Function.comp_apply]
    generalize (eIA (nWg h j CW)).symm u = x
    rcases x with x | x
    · exact GF_mdC _
    · exact GF_nodC _
  · exact GF_l3C _

lemma frame_list {gs : List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)))}
    (h : ∀ g ∈ gs, ∀ w ∈ g.wires, GFc w) : Circ.Frame gs GFc := h

lemma frame_czA : Circ.Frame (czA Ro h j CW CD Sc nb wr (nWg h j CW)) GFc := by
  intro g hg w hw
  simp only [czA, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact GF_l1C _
  · exact GF_nodC _

lemma frame_tailG : Circ.Frame (tailG Ro h j CW CD Sc nb wr (nWg h j CW)) GFc := by
  intro g hg w hw
  simp only [tailG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  · rcases hw with rfl | rfl
    · exact GF_l1C _
    · exact GF_nodC _
  · rcases hw with rfl | rfl
    · exact GF_l1C _
    · exact GF_nodC _
  · subst hw; exact GF_l1C _
  · subst hw; exact GF_l1C _

lemma frame_muG : Circ.Frame (muG Ro h j CW CD Sc nb wr 23 (nWg h j CW)) GFc := by
  intro g hg w hw
  simp only [muG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  · rcases hw with rfl | rfl | rfl
    · exact GF_l2C _
    · exact GF_nodC _
    · exact GF_muC _
  · subst hw; exact GF_nodC _
  · rcases hw with rfl | rfl | rfl
    · exact GF_l2C _
    · exact GF_nodC _
    · exact GF_muC _
  · subst hw; exact GF_nodC _

lemma frame_flipG : Circ.Frame (flipG Ro h j CW CD Sc nb wr 23 (nWg h j CW)) GFc := by
  intro g hg w hw
  simp only [flipG, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact GF_l2C _
  · exact GF_nodC _

lemma frame_signL : Circ.Frame (signL Ro h j CW CD Sc nb wr) GFc := by
  intro g hg w hw
  simp only [signL, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw; exact GF_mdC _

lemma frame_reflL : Circ.Frame (reflL Ro h j CW CD Sc nb wr) GFc := by
  refine (frame_L3.append ?_).append frame_L3.reverse
  intro g hg w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw; exact GF_l3C _

lemma frame_execPre (df : Bool) (t : Fin h → Bool) :
    Circ.Frame (execPre Ro h j CW CD Sc nb wr (nWg h j CW) df t) GFc := by
  unfold execPre preMid childPre
  exact ((frame_coinH.append (frame_prepL t)).append
    (((frame_L1 df).append frame_czA).append ((frame_colL t).append frame_muG)))

lemma frame_execPost (df : Bool) (t : Fin h → Bool) :
    Circ.Frame (execPost Ro h j CW CD Sc nb wr (nWg h j CW) df t) GFc := by
  unfold execPost postMid childPost
  exact ((((frame_muG.reverse.append frame_flipG).append (frame_colL t).reverse).append
    frame_tailG).append (frame_L1 df).reverse).append (frame_prepL t).reverse |>.append frame_coinH

lemma frame_preC (t : Fin h → Bool) (d : Fin 3) : Circ.Frame (preC Ro h j CW CD Sc nb wr t d) GFc := by
  fin_cases d
  · exact frame_execPre false t
  · exact frame_reflL.append (frame_execPre true t)
  · exact frame_reflL.append (frame_execPre false t)

lemma frame_postC (t : Fin h → Bool) (d : Fin 3) : Circ.Frame (postC Ro h j CW CD Sc nb wr t d) GFc := by
  fin_cases d
  · exact frame_execPost false t
  · exact frame_execPost true t
  · exact (frame_execPost false t).append frame_signL

end Frames


/-! ### The wires the gates change -/

section Writes

/-- **The wires the gates of a colour may change**: none of the shared scratch, the resources,
the read-only region and the mode wires of the colour (the gates read the mode wires, never
change them). -/
def GW (v : CWg Ro h j CW CD Sc nb wr n1 n2 n3) : Prop :=
  GF v ∧ ∀ i, v ≠ mdC Ro h j CW CD Sc nb wr n1 n2 n3 i

lemma GW_nodC (x : WN h j CW ⊕ DQ h j CD) : GW (nodC Ro h j CW CD Sc nb wr n1 n2 n3 x) :=
  ⟨GF_nodC x, fun i => by simp [nodC, mdC]⟩

lemma GW_muC (i : Fin 2) : GW (muC Ro h j CW CD Sc nb wr n1 n2 n3 i) :=
  ⟨GF_muC i, fun i => by simp [muC, mdC]⟩

lemma GW_l1C (v : Fin 6 ⊕ Fin n1) : GW (l1C Ro h j CW CD Sc nb wr n1 n2 n3 v) :=
  ⟨GF_l1C v, fun i => by simp [l1C, mdC]⟩

lemma GW_l2C (v : Fin 1 ⊕ Fin n2) : GW (l2C Ro h j CW CD Sc nb wr n1 n2 n3 v) :=
  ⟨GF_l2C v, fun i => by simp [l2C, mdC]⟩

lemma GW_l3C (v : Fin 1 ⊕ Fin n3) : GW (l3C Ro h j CW CD Sc nb wr n1 n2 n3 v) :=
  ⟨GF_l3C v, fun i => by simp [l3C, mdC]⟩

lemma not_GW_rmC (x : Ro ⊕ Fin 2) : ¬GW (rmC Ro h j CW CD Sc nb wr n1 n2 n3 x) := by
  rcases x with i | i
  · exact fun hg => hg.1.2.2 i rfl
  · exact fun hg => hg.2 i rfl

lemma not_GW_resC (d : Fin 3) (b : Fin nb) (k : Fin (wr + wr)) :
    ¬GW (resC Ro h j CW CD Sc nb wr n1 n2 n3 d b k) :=
  fun hg => hg.1.2.1 d b k rfl

end Writes

section WFrames

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW]
  [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ}

local notation "GWc" => GW (Ro := Ro) (h := h) (j := j) (CW := CW) (CD := CD) (Sc := Sc)
  (nb := nb) (wr := wr) (n1 := 23) (n2 := 2 * h) (n3 := nWg h j CW)

lemma frameW_coinH : Circ.Frame (coinH Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) GWc :=
  frame_map _ _ _ fun _ => GW_nodC _

lemma frameW_prepL (t : Fin h → Bool) :
    Circ.Frame (prepL Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) t) GWc :=
  frame_map _ _ _ fun _ => GW_nodC _

lemma frameW_colL (t : Fin h → Bool) :
    Circ.Frame (colL Ro h j CW CD Sc nb wr 23 (nWg h j CW) t) GWc := by
  unfold colL ploadC
  refine frame_map _ _ _ fun u => ?_
  rcases u with u | u
  · simp only [Sum.elim_inl, inpCol, Function.comp_apply]
    generalize (eIQ h).symm u = x
    rcases x with x | (x | x)
    · exact GW_l1C _
    · exact GW_nodC _
    · exact GW_nodC _
  · exact GW_l2C _

lemma frameW_czA : Circ.Frame (czA Ro h j CW CD Sc nb wr (nWg h j CW)) GWc := by
  intro g hg w hw
  simp only [czA, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact GW_l1C _
  · exact GW_nodC _

lemma frameW_tailG : Circ.Frame (tailG Ro h j CW CD Sc nb wr (nWg h j CW)) GWc := by
  intro g hg w hw
  simp only [tailG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  · rcases hw with rfl | rfl
    · exact GW_l1C _
    · exact GW_nodC _
  · rcases hw with rfl | rfl
    · exact GW_l1C _
    · exact GW_nodC _
  · subst hw; exact GW_l1C _
  · subst hw; exact GW_l1C _

lemma frameW_muG : Circ.Frame (muG Ro h j CW CD Sc nb wr 23 (nWg h j CW)) GWc := by
  intro g hg w hw
  simp only [muG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  · rcases hw with rfl | rfl | rfl
    · exact GW_l2C _
    · exact GW_nodC _
    · exact GW_muC _
  · subst hw; exact GW_nodC _
  · rcases hw with rfl | rfl | rfl
    · exact GW_l2C _
    · exact GW_nodC _
    · exact GW_muC _
  · subst hw; exact GW_nodC _

lemma frameW_flipG : Circ.Frame (flipG Ro h j CW CD Sc nb wr 23 (nWg h j CW)) GWc := by
  intro g hg w hw
  simp only [flipG, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact GW_l2C _
  · exact GW_nodC _

lemma pres_app {a b : List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)))}
    (ha : Supply.Pres (Circ.listOp a) GWc) (hb : Supply.Pres (Circ.listOp b) GWc) :
    Supply.Pres (Circ.listOp (a ++ b)) GWc := by
  rw [Circ.listOp_append]
  exact pres_mul' hb ha

lemma presW_L1 (df : Bool) : Supply.Pres (Circ.listOp (L1 Ro h j CW CD Sc nb wr (nWg h j CW) df)) GWc :=
  pres_mono' (pres_ploadC (inpB_l1_injective df) (brQ df)) fun v ⟨o, ho⟩ => by
    rw [← ho]; exact GW_l1C _

lemma presW_L1rev (df : Bool) :
    Supply.Pres (Circ.listOp (L1 Ro h j CW CD Sc nb wr (nWg h j CW) df).reverse) GWc :=
  pres_mono' (pres_ploadC_rev (inpB_l1_injective df) (brQ df)) fun v ⟨o, ho⟩ => by
    rw [← ho]; exact GW_l1C _

lemma presW_L3 : Supply.Pres (Circ.listOp (L3 Ro h j CW CD Sc nb wr)) GWc :=
  pres_mono' (pres_ploadC inpR_l3_injective (andQ (nWg h j CW))) fun v ⟨o, ho⟩ => by
    rw [← ho]; exact GW_l3C _

lemma presW_L3rev : Supply.Pres (Circ.listOp (L3 Ro h j CW CD Sc nb wr).reverse) GWc :=
  pres_mono' (pres_ploadC_rev inpR_l3_injective (andQ (nWg h j CW))) fun v ⟨o, ho⟩ => by
    rw [← ho]; exact GW_l3C _

lemma presW_z (w : CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) :
    Supply.Pres (Circ.listOp [Gate.z w]) GWc := by
  rw [listOp_z]
  exact pres_mono_id _ _

lemma presW_reflL : Supply.Pres (Circ.listOp (reflL Ro h j CW CD Sc nb wr)) GWc := by
  unfold reflL
  exact pres_app (pres_app presW_L3 (presW_z _)) presW_L3rev

lemma presW_signL : Supply.Pres (Circ.listOp (signL Ro h j CW CD Sc nb wr)) GWc := by
  unfold signL
  exact presW_z _

lemma presW_execPre (df : Bool) (t : Fin h → Bool) :
    Supply.Pres (Circ.listOp (execPre Ro h j CW CD Sc nb wr (nWg h j CW) df t)) GWc := by
  unfold execPre preMid childPre
  exact pres_app (pres_app (pres_of_frame frameW_coinH) (pres_of_frame (frameW_prepL t)))
    (pres_app (pres_app (presW_L1 df) (pres_of_frame frameW_czA))
      (pres_app (pres_of_frame (frameW_colL t)) (pres_of_frame frameW_muG)))

lemma presW_execPost (df : Bool) (t : Fin h → Bool) :
    Supply.Pres (Circ.listOp (execPost Ro h j CW CD Sc nb wr (nWg h j CW) df t)) GWc := by
  unfold execPost postMid childPost
  exact pres_app (pres_app (pres_app (pres_app (pres_app (pres_app
    (pres_of_frame frameW_muG.reverse) (pres_of_frame frameW_flipG))
    (pres_of_frame (frameW_colL t).reverse)) (pres_of_frame frameW_tailG)) (presW_L1rev df))
    (pres_of_frame (frameW_prepL t).reverse)) (pres_of_frame frameW_coinH)

/-- **The gates of call `d` before its placed call change no wire of the calls' read-only
region, resources or scratch, and no mode wire of the colour.** -/
lemma presW_preC (t : Fin h → Bool) (d : Fin 3) :
    Supply.Pres (Circ.listOp (preC Ro h j CW CD Sc nb wr t d)) GWc := by
  fin_cases d
  · exact presW_execPre false t
  · exact pres_app presW_reflL (presW_execPre true t)
  · exact pres_app presW_reflL (presW_execPre false t)

/-- The same for the gates after the placed call. -/
lemma presW_postC (t : Fin h → Bool) (d : Fin 3) :
    Supply.Pres (Circ.listOp (postC Ro h j CW CD Sc nb wr t d)) GWc := by
  fin_cases d
  · exact presW_execPost false t
  · exact presW_execPost true t
  · exact pres_app (presW_execPost false t) presW_signL

end WFrames

/-! ### The pending states of the three calls -/

section Slots

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW]
  [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ}

local notation "GFc" => GF (Ro := Ro) (h := h) (j := j) (CW := CW) (CD := CD) (Sc := Sc)
  (nb := nb) (wr := wr) (n1 := 23) (n2 := 2 * h) (n3 := nWg h j CW)

local notation "GWc" => GW (Ro := Ro) (h := h) (j := j) (CW := CW) (CD := CD) (Sc := Sc)
  (nb := nb) (wr := wr) (n1 := 23) (n2 := 2 * h) (n3 := nWg h j CW)

variable (Ro h j CW CD Sc nb wr) in
/-- **The pending states of call `d`, placed at its slot**: the phase states of `F b x` on the
resource registers `(d, b)`, selected by the outer label `x` read through `labO` in the calls'
read-only region, placed by `ro` (`Level.pendAll`, Eq. (158)). -/
noncomputable def pendG {Rc : Type} (ro : Rc ↪ Ro ⊕ Fin 2) {Lo : ℕ} (labO : Fin Lo → Rc)
    (F : Fin nb → Bits (Fin Lo) → Matrix (Fin wr) (Fin wr) (ZMod 2)) (d : Fin 3) :
    Op (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) :=
  pendAll (fun i => rmC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (ro (labO i)))
    (resC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) d) F

/-- The pending states of a call, placed by `callG ro ad d`, are those of slot `d`. -/
lemma liftOp_callG_pendAll {Rc : Type} [Fintype Rc] [DecidableEq Rc] {Li : ℕ}
    (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j) (d : Fin 3) {Lo : ℕ}
    (labO : Fin Lo → Rc) (F : Fin nb → Bits (Fin Lo) → Matrix (Fin wr) (Fin wr) (ZMod 2)) :
    liftOp (callG (CW := CW) (CD := CD) (Sc := Sc) (nb := nb) (wr := wr) (n1 := 23)
        (n2 := 2 * h) (n3 := nWg h j CW) ro ad d)
        (pendAll (CallW.ro ∘ labO) CallW.res F : Op (CallW Rc Li (CW ⊕ CD) nb wr Sc)) =
      pendG Ro h j CW CD Sc nb wr ro labO F d := by
  rw [liftOp_pendAll (callG_injective ro ad d)]
  rfl

lemma not_GF_resC (d : Fin 3) (b : Fin nb) (k : Fin (wr + wr)) :
    ¬GFc (resC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) d b k) :=
  fun hg => hg.2.1 d b k rfl

/-- **The gates of a colour commute with every pending state**: they change none of the wires
the state reads, and their wires are disjoint from its resources. -/
lemma comm_gates_pend {gs : List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)))}
    (hw : Circ.Frame gs GFc) (hp : Supply.Pres (Circ.listOp gs) GWc) {Rc : Type}
    (ro : Rc ↪ Ro ⊕ Fin 2) {Lo : ℕ} (labO : Fin Lo → Rc)
    (F : Fin nb → Bits (Fin Lo) → Matrix (Fin wr) (Fin wr) (ZMod 2)) (d : Fin 3) :
    Commute (Circ.listOp gs) (pendG Ro h j CW CD Sc nb wr ro labO F d) :=
  comm_pendAll hp _ _ F (fun _ => not_GW_rmC _) (fun b k => not_GW_resC d b k)
    (fun b => Parity.listOp_comm_of_disjoint hw (Parity.frame_hReg _)
      (fun _ hv ⟨k, hk⟩ => not_GF_resC d b k (hk ▸ hv)))

lemma qL_ne_rmC (x : CW ⊕ CD) (y : Ro ⊕ Fin 2) :
    qL Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) x ≠
      rmC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) y := by
  rcases x with x | x <;> rcases y with y | y <;> simp [qL, cwC, cdC, nodC, rmC, labC, mdC]

lemma qL_ne_resC (x : CW ⊕ CD) (d : Fin 3) (b : Fin nb) (k : Fin (wr + wr)) :
    qL Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) x ≠
      resC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) d b k := by
  rcases x with x | x <;> simp [qL, cwC, cdC, nodC, resC]

/-- A wire of call `d` is not a resource register of another call. -/
lemma callG_ne_resC {Rc : Type} {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    {d d' : Fin 3} (hdd : d ≠ d') (a : CallW Rc Li (CW ⊕ CD) nb wr Sc) (b : Fin nb)
    (k : Fin (wr + wr)) :
    callG (n1 := 23) (n2 := 2 * h) (n3 := nWg h j CW) ro ad d a ≠
      resC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) d' b k := by
  rcases a with (i | i) | (i | ((x | x) | (⟨b', k'⟩ | s))) <;> simp only [callG]
  · generalize ro i = y
    rcases y with y | y <;> simp [rmC, labC, mdC, resC]
  · generalize ad i = a
    rcases a with v | u <;> simp [adC, adN, nodC, resC]
  · simp [muC, resC]
  · simp [cwC, nodC, resC]
  · simp [cdC, nodC, resC]
  · simp [resC, hdd]
  · simp [scC, resC]

/-- **A placed call commutes with the pending states of the other calls.** -/
lemma comm_call_pend {Rc : Type} [Fintype Rc] [DecidableEq Rc] {Li : ℕ}
    (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)) {d d' : Fin 3} (hdd : d' ≠ d) {Lo : ℕ}
    (labO : Fin Lo → Rc) (F : Fin nb → Bits (Fin Lo) → Matrix (Fin wr) (Fin wr) (ZMod 2)) :
    Commute (liftOp (callG (n1 := 23) (n2 := 2 * h) (n3 := nWg h j CW) ro ad d')
        (callOp U : Op (CallW Rc Li (CW ⊕ CD) nb wr Sc)))
      (pendG Ro h j CW CD Sc nb wr ro labO F d) := by
  have hP : Supply.Pres (callOp U : Op (CallW Rc Li (CW ⊕ CD) nb wr Sc))
      (fun v => ∃ x, CallW.per x = v) := by
    unfold callOp
    exact pres_blk _ _
  have hper : ∀ x, callG (CW := CW) (CD := CD) (Sc := Sc) (nb := nb) (wr := wr) (n1 := 23)
      (n2 := 2 * h) (n3 := nWg h j CW) ro ad d' (CallW.per x) =
      qL Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) x := fun x => congrFun (callG_per ro ad d') x
  refine comm_pendAll (pres_liftOp (callG_injective ro ad d') hP) _ _ F ?_ ?_ ?_
  · rintro i ⟨a, ⟨x, rfl⟩, ha⟩
    rw [hper] at ha
    exact qL_ne_rmC x _ ha
  · rintro b k ⟨a, ⟨x, rfl⟩, ha⟩
    rw [hper] at ha
    exact qL_ne_resC x d b k ha
  · intro b
    exact comm_liftOp_hReg (callG_injective ro ad d') _ _ fun a k => callG_ne_resC ro ad hdd a b k

/-- **The operator of a call commutes with the pending states of the other calls.** -/
lemma comm_sOp_pend (t : Fin h → Bool) {Rc : Type} [Fintype Rc] [DecidableEq Rc] {Li : ℕ}
    (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)) {d d' : Fin 3} (hdd : d' ≠ d) {Lo : ℕ}
    (labO : Fin Lo → Rc) (F : Fin nb → Bits (Fin Lo) → Matrix (Fin wr) (Fin wr) (ZMod 2)) :
    Commute (sOp Ro h j CW CD Sc nb wr t ro ad U d') (pendG Ro h j CW CD Sc nb wr ro labO F d) := by
  unfold sOp
  rw [← liftOp_callG_callOp ro ad d' U]
  exact ((comm_gates_pend (frame_postC t d') (presW_postC t d') ro labO F d).mul_left
    (comm_call_pend ro ad U hdd labO F)).mul_left
      (comm_gates_pend (frame_preC t d') (presW_preC t d') ro labO F d)

end Slots

/-! ### Admissibility -/

section Adm

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW]
  [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ}
  {n1 n2 n3 : ℕ}

/-- **The admissibility of call `d`**: `Good` on the value of the call's read-only region (read
through `ro`), clean resource registers of the call and clean scratch. -/
def AdmD {Rc : Type} (Good : Bits Rc → Prop) (ro : Rc ↪ Ro ⊕ Fin 2) (d : Fin 3)
    (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) : Prop :=
  Good (fun i => z (rmC Ro h j CW CD Sc nb wr n1 n2 n3 (ro i))) ∧
    (∀ b k, z (resC Ro h j CW CD Sc nb wr n1 n2 n3 d b k) = false) ∧
    ∀ s, z (scC Ro h j CW CD Sc nb wr n1 n2 n3 s) = false

/-- The wires the admissibility of call `d` reads: the shared scratch, its resources, the
read-only region and the mode wires of the colour. -/
def AdmW (d : Fin 3) (v : CWg Ro h j CW CD Sc nb wr n1 n2 n3) : Prop :=
  (∃ s, v = scC Ro h j CW CD Sc nb wr n1 n2 n3 s) ∨
    (∃ b k, v = resC Ro h j CW CD Sc nb wr n1 n2 n3 d b k) ∨
    ∃ x, v = rmC Ro h j CW CD Sc nb wr n1 n2 n3 x

lemma indep_adm {Rc : Type} (Good : Bits Rc → Prop) (ro : Rc ↪ Ro ⊕ Fin 2) (d : Fin 3)
    (U : CWg Ro h j CW CD Sc nb wr n1 n2 n3 → Prop) (hU : ∀ v, U v → ¬AdmW d v) :
    Indep U (AdmD Good ro d) := by
  intro z z' hzz
  have hw : ∀ v, AdmW d v → z v = z' v := fun v hv => hzz v (fun hu => hU v hu hv)
  have hl : (fun i => z (rmC Ro h j CW CD Sc nb wr n1 n2 n3 (ro i))) =
      (fun i => z' (rmC Ro h j CW CD Sc nb wr n1 n2 n3 (ro i))) :=
    funext fun i => hw _ (Or.inr (Or.inr ⟨_, rfl⟩))
  have hr : ∀ b k, z (resC Ro h j CW CD Sc nb wr n1 n2 n3 d b k) =
      z' (resC Ro h j CW CD Sc nb wr n1 n2 n3 d b k) :=
    fun b k => hw _ (Or.inr (Or.inl ⟨b, k, rfl⟩))
  have hs : ∀ s, z (scC Ro h j CW CD Sc nb wr n1 n2 n3 s) = z' (scC Ro h j CW CD Sc nb wr n1 n2 n3 s) :=
    fun s => hw _ (Or.inl ⟨s, rfl⟩)
  simp only [AdmD, hl, hr, hs]

lemma not_adm_of_GW (d : Fin 3) (v : CWg Ro h j CW CD Sc nb wr n1 n2 n3) (hv : GW v) :
    ¬AdmW d v := by
  rintro (⟨s, rfl⟩ | ⟨b, k, rfl⟩ | ⟨x, rfl⟩)
  · exact hv.1.1 s rfl
  · exact hv.1.2.1 d b k rfl
  · exact not_GW_rmC x hv

lemma qL_not_adm (d : Fin 3) (v : CWg Ro h j CW CD Sc nb wr n1 n2 n3)
    (hv : ∃ x, qL Ro h j CW CD Sc nb wr n1 n2 n3 x = v) : ¬AdmW d v := by
  obtain ⟨x, rfl⟩ := hv
  rintro (⟨s, hs⟩ | ⟨b, k, hb⟩ | ⟨y, hy⟩)
  · rcases x with x | x <;> simp [qL, cwC, cdC, nodC, scC] at hs
  · rcases x with x | x <;> simp [qL, cwC, cdC, nodC, resC] at hb
  · rcases x with x | x <;> rcases y with y | y <;> simp [qL, cwC, cdC, nodC, rmC, labC, mdC] at hy

/-- An admissible input of call `d` is admissible for the call placed by `callG ro ad d`. -/
lemma adm_callG {Rc : Type} {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (Good : Bits Rc → Prop) (d : Fin 3) (z : Bits (CWg Ro h j CW CD Sc nb wr n1 n2 n3))
    (hz : AdmD Good ro d z) :
    Good ((z ∘ callG ro ad d) ∘ CallW.ro) ∧ (∀ b k, (z ∘ callG ro ad d) (CallW.res b k) = false) ∧
      ∀ s, (z ∘ callG ro ad d) (CallW.sc s) = false :=
  hz

end Adm

section AdmOps

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW]
  [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ}

/-- The operator of a call keeps the admissibility of the other calls. -/
lemma adm_sOp (t : Fin h → Bool) {Rc : Type} {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2)
    (ad : Fin Li ↪ LeafCall.AdG h j) (U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD))
    (Good : Bits Rc → Prop) (d d' : Fin 3) {Kc : Type*}
    {X : Matrix (Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) Kc ℂ}
    (hX : ∀ z k, X z k ≠ 0 → AdmD Good ro d' z) :
    ∀ z k, (sOp Ro h j CW CD Sc nb wr t ro ad U d * X) z k ≠ 0 → AdmD Good ro d' z := by
  unfold sOp
  simp only [Matrix.mul_assoc]
  refine supp_mul_of_pres (presW_postC t d)
    (indep_adm Good ro d' _ fun v hv => not_adm_of_GW d' v hv) ?_
  refine supp_mul_of_pres (pres_blk _ _) (indep_adm Good ro d' _ fun v hv => qL_not_adm d' v hv) ?_
  exact supp_mul_of_pres (presW_preC t d)
    (indep_adm Good ro d' _ fun v hv => not_adm_of_GW d' v hv) hX

/-- A pending state of another call keeps the admissibility of a call. -/
lemma adm_pend {Rc : Type} (Good : Bits Rc → Prop) (ro : Rc ↪ Ro ⊕ Fin 2) {Lo : ℕ}
    (labO : Fin Lo → Rc) (F : Fin nb → Bits (Fin Lo) → Matrix (Fin wr) (Fin wr) (ZMod 2))
    (d d' : Fin 3) (hd : d' ≠ d) {Kc : Type*}
    {X : Matrix (Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) Kc ℂ}
    (hX : ∀ z k, X z k ≠ 0 → AdmD Good ro d' z) :
    ∀ z k, (pendG Ro h j CW CD Sc nb wr ro labO F d * X) z k ≠ 0 → AdmD Good ro d' z := by
  refine supp_mul_of_pres (pres_pendAll _ _ F) (indep_adm Good ro d' _ ?_) hX
  rintro v ⟨b, k, rfl⟩ (⟨s, hs⟩ | ⟨b', k', hb⟩ | ⟨x, hx⟩)
  · simp [resC, scC] at hs
  · simp only [resC, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hb
    exact hd hb.1.symm
  · rcases x with x | x <;> simp [resC, rmC, labC, mdC] at hx

end AdmOps

/-! ### The records of one call -/

section Records

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {Rc : Type} [Fintype Rc]
  [DecidableEq Rc] {Li : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Rk CW] [Fintype CD]
  [DecidableEq CD] {U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)}

/-- **Call `d` of the colour**: its gates before, the call circuit placed by `callG ro ad d`,
its gates after. -/
noncomputable def callD (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U) (t : Fin h → Bool) (d : Fin 3) :
    Circ (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW)) :=
  ((Circ.ofList (preC Ro h j CW CD c.Sc c.nb c.w t d)).seq
    (c.circ.map (callG (n1 := 23) (n2 := 2 * h) (n3 := nWg h j CW) ro ad d))).seq
    (Circ.ofList (postC Ro h j CW CD c.Sc c.nb c.w t d))

/-- **The records of call `d`**: from the pending states of its slot and an admissible input,
call `d` acts on every record as its operator `sOp t ro ad U d` (the gates around the placed
call's operator), with the call's record weights. -/
theorem records_callD (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U) (t : Fin h → Bool) (d : Fin 3) {Kc : Type} [Fintype Kc]
    [DecidableEq Kc] (X : Matrix (Bits (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW))) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → AdmD c.Good ro d z) :
    RecordsAre (callD ro ad c t d) (pendG Ro h j CW CD c.Sc c.nb c.w ro c.labO c.F d * X)
      (sOp Ro h j CW CD c.Sc c.nb c.w t ro ad U d * X) 1 c.γ := by
  have hcomm : Circ.listOp (preC Ro h j CW CD c.Sc c.nb c.w t d) *
      (pendG Ro h j CW CD c.Sc c.nb c.w ro c.labO c.F d * X) =
      pendG Ro h j CW CD c.Sc c.nb c.w ro c.labO c.F d *
        (Circ.listOp (preC Ro h j CW CD c.Sc c.nb c.w t d) * X) := by
    rw [← Matrix.mul_assoc, (comm_gates_pend (frame_preC (Sc := c.Sc) t d)
      (presW_preC (Sc := c.Sc) t d) ro c.labO c.F d).eq, Matrix.mul_assoc]
  have hY : ∀ z k, (Circ.listOp (preC Ro h j CW CD c.Sc c.nb c.w t d) * X) z k ≠ 0 →
      AdmD c.Good ro d z :=
    supp_mul_of_pres (presW_preC (Sc := c.Sc) t d)
      (indep_adm c.Good ro d _ fun v hv => not_adm_of_GW d v hv) hX
  have h1 := RecordsAre.map_of
    (callG_injective (CW := CW) (CD := CD) (Sc := c.Sc) (nb := c.nb) (wr := c.w)
      (n1 := 23) (n2 := 2 * h) (n3 := nWg h j CW) ro ad d) (c := c.circ)
    (fun E hE => c.records E hE) (Circ.listOp (preC Ro h j CW CD c.Sc c.nb c.w t d) * X)
    (fun z k hz => adm_callG ro ad c.Good d z (hY z k hz))
  rw [liftOp_callG_pendAll, liftOp_callG_callOp] at h1
  have h2 := Parity.RecordsAre.seq_ofList (gs := postC Ro h j CW CD c.Sc c.nb c.w t d) h1
  unfold callD
  rw [Circ.seq_assoc]
  refine RecordsAre.ofList_seq ?_
  rw [hcomm]
  refine h2.congr_out ?_
  unfold sOp
  simp only [Matrix.mul_assoc, Matrix.mul_one]

end Records

end CWg

/-! ### The colour circuit and its records -/

section Main

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {Rc : Type} [Fintype Rc]
  [DecidableEq Rc] {Li : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Rk CW] [Fintype CD]
  [DecidableEq CD] {U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)}

/-- **The colour circuit with an abstract call** (Sections 4.2–4.4, Eqs. (59), (65) and (69)): its
three calls in turn, call `d` being the gates of `preC t d`, the call circuit `c.circ` placed by
`callG ro ad d` and the gates of `postC t d`. -/
noncomputable def colourG (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U) (t : Fin h → Bool) :
    Circ (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW)) :=
  ((Circ.stop.seq (CWg.callD ro ad c t 0)).seq (CWg.callD ro ad c t 1)).seq
    (CWg.callD ro ad c t 2)

variable (h j) in
/-- **The pending states of the three calls**, each placed at its slot, in the order of
consumption. -/
noncomputable def threeP (ro : Rc ↪ Ro ⊕ Fin 2) (c : Call Rc Li (CW ⊕ CD) U) :
    Op (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW)) :=
  CWg.pendG Ro h j CW CD c.Sc c.nb c.w ro c.labO c.F 0 *
    (CWg.pendG Ro h j CW CD c.Sc c.nb c.w ro c.labO c.F 1 *
      CWg.pendG Ro h j CW CD c.Sc c.nb c.w ro c.labO c.F 2)

/-- **The record weights of one colour**: those of its three calls. -/
noncomputable def colWG (γ : List ℝ) : List ℝ :=
  (([1].flatMap fun g => γ.map (· * g)).flatMap fun g => γ.map (· * g)).flatMap
    fun g => γ.map (· * g)

/-- The record weights of a colour are admissible when those of the call are. -/
lemma weights_colWG {γ : List ℝ} (hγ : Weights γ 1) : Weights (colWG γ) 1 := by
  have h1 : Weights [(1 : ℝ)] 1 := by simpa using Weights.single (g := (1 : ℝ)) zero_le_one
  have h3 := ((h1.flatMap hγ).flatMap hγ).flatMap hγ
  simpa [colWG] using h3

/-- **The admissible inputs of a colour**: clean computed registers and mode wires of the calls,
and every call admissible (`Good` on the value of its read-only region read through `ro`, clean
resource registers, clean scratch). -/
def AdmG {Sc : Type} [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ} (Good : Bits Rc → Prop)
    (ro : Rc ↪ Ro ⊕ Fin 2) (z : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) :
    Prop :=
  CWg.CleanA z ∧ ∀ d, CWg.AdmD Good ro d z

/-- **One colour with an abstract call consumes the pending states of its three calls and
applies the colour operation.** On every admissible input, the colour circuit acts on every
record as `colTG` of the family `famG ro ad U` (the call's operator of its read-only value, read
through `ro` from the read-only region and the modes of the colour, and of the compact address
of `(p, r)` read through `ad`), selected coherently over the read-only region, the selector and
both modes (direction and enable), with the record weights `colWG c.γ` of three calls: forward,
adjoint and the two disabled modes have the same records and weights. -/
theorem records_colourG (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U) (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) {Kc : Type} [Fintype Kc] [DecidableEq Kc]
    (E : Matrix (Bits (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW))) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → AdmG c.Good ro z) :
    RecordsAre (colourG ro ad c t) (threeP h j ro c * E)
      (colTG Ro h j CW CD c.Sc c.nb c.w (famG ro ad U) t * E) 1 (colWG c.γ) := by
  have hE' : ∀ d, ∀ z k, E z k ≠ 0 → CWg.AdmD c.Good ro d z := fun d z k hz => (hE z k hz).2 d
  have hs : RecordsAre (Circ.stop : Circ (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW)))
      (threeP h j ro c * E)
      (CWg.pendG Ro h j CW CD c.Sc c.nb c.w ro c.labO c.F 0 *
        (CWg.pendG Ro h j CW CD c.Sc c.nb c.w ro c.labO c.F 1 *
          (CWg.pendG Ro h j CW CD c.Sc c.nb c.w ro c.labO c.F 2 * E))) (1 : Matrix Kc Kc ℂ) [1] := by
    rw [RecordsAre.stop_iff]
    simp [threeP, Matrix.mul_assoc]
  have h3 := three_calls1 (fun d => CWg.pendG Ro h j CW CD c.Sc c.nb c.w ro c.labO c.F d) hs
    (CWg.callD ro ad c t) (fun d => CWg.sOp Ro h j CW CD c.Sc c.nb c.w t ro ad U d) (fun _ => c.γ)
    (fun d X => ∀ z k, X z k ≠ 0 → CWg.AdmD c.Good ro d z)
    (fun d X hX => CWg.records_callD ro ad c t d X hX)
    (CWg.comm_sOp_pend t ro ad U (by decide) c.labO c.F)
    (CWg.comm_sOp_pend t ro ad U (by decide) c.labO c.F)
    (CWg.comm_sOp_pend t ro ad U (by decide) c.labO c.F)
    (CWg.adm_pend c.Good ro c.labO c.F 1 0 (by decide)
      (CWg.adm_pend c.Good ro c.labO c.F 2 0 (by decide) (hE' 0)))
    (CWg.adm_pend c.Good ro c.labO c.F 2 1 (by decide) (CWg.adm_sOp t ro ad U c.Good 0 1 (hE' 1)))
    (CWg.adm_sOp t ro ad U c.Good 1 2 (CWg.adm_sOp t ro ad U c.Good 0 2 (hE' 2)))
  refine h3.congr_out ?_
  simp only [Matrix.mul_one]
  exact CWg.colour_eq t ro ad U hU E fun z k hz => (hE z k hz).1

/-- **The colour among other colours and spectators.** Placed on a larger wire set by any
injective `φ`, the colour circuit consumes the placed pending states of its three calls and
applies the placed colour operation, with the same records and weights, for every input whose
rows are admissible on the placed wires; the other wires are arbitrary and untouched. -/
theorem records_colourG_map (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U) (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) {κ : Type} [Fintype κ] [DecidableEq κ]
    {φ : CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW) → κ} (hφ : Function.Injective φ)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits κ) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → AdmG c.Good ro (z ∘ φ)) :
    RecordsAre ((colourG ro ad c t).map φ) (liftOp φ (threeP h j ro c) * E)
      (liftOp φ (colTG Ro h j CW CD c.Sc c.nb c.w (famG ro ad U) t) * E) 1 (colWG c.γ) :=
  RecordsAre.map_of hφ (fun E' hE' => records_colourG ro ad c hU t E' hE') E hE

end Main

end Level

end Graded
