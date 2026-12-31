import GradedSynthesis.Colour.Colour
import GradedSynthesis.Supply.Calls
import GradedSynthesis.Supply.Slots

/-!
# One complete colour consumes its six pending states

The colour circuit `colourC`: three calls, each the gates of `preC t d`, one selected leaf call
placed by `callC d` and the gates of `postC t d`. From the six pending phase states of the colour
(slots `(c, d)`, `c` the load or erase use, `d` the call) on resources that are otherwise clean,
and arbitrary other wires, the circuit acts on every record as the product of the three call
operators (`records_colour`), and on inputs with clean computed registers and mode wires this
is the colour operation `colT` with the leaf family of the table (`records_colour_colT`).
Other pending states (of other colours) and spectators are untouched: they live on wires the
circuit does not touch.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog Node Logical SelLeaf Supply Parity

/-! ### Supports and commutations -/

section Gen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma pres_of_frame {gs : List (Gate ι)} {U : ι → Prop} (hw : Circ.Frame gs U) :
    Supply.Pres (Circ.listOp gs) U := by
  classical
  rw [Parity.listOp_eq_liftOp_of_frame U gs hw]
  intro z z' hz v hv
  rw [liftOp_apply Subtype.val_injective] at hz
  split_ifs at hz with h
  · exact h v (fun ⟨a, ha⟩ => hv (ha ▸ a.2))
  · exact absurd rfl hz

lemma pres_mul' {X Y : Op ι} {U : ι → Prop} (hX : Supply.Pres X U) (hY : Supply.Pres Y U) :
    Supply.Pres (X * Y) U := by
  intro z z' hz v hv
  rw [Matrix.mul_apply] at hz
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have h1 : X z u ≠ 0 := fun h0 => hu (by rw [h0, zero_mul])
  have h2 : Y u z' ≠ 0 := fun h0 => hu (by rw [h0, mul_zero])
  exact (hX z u h1 v hv).trans (hY u z' h2 v hv)

lemma pres_mono' {X : Op ι} {U U' : ι → Prop} (hX : Supply.Pres X U) (h : ∀ v, U v → U' v) :
    Supply.Pres X U' :=
  fun z z' hz v hv => hX z z' hz v (fun hu => hv (h v hu))

lemma pres_mono_id (θ : Bits ι → ℂ) (U : ι → Prop) : Supply.Pres (mono id θ) U := by
  intro z z' hz v _
  rw [mono_apply] at hz
  split_ifs at hz with h
  · rw [h]; rfl
  · exact absurd rfl hz

end Gen

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C] {n1 n2 n3 : ℕ}

/-- The wires an admissible call reads: the shared scratch, its own resources and the label. -/
def AdmW (d : Fin 3) (v : CWr bexp m K L h j C n1 n2 n3) : Prop :=
  (∃ s, v = scC bexp m K L h j C n1 n2 n3 s) ∨ (∃ b β, v = resC bexp m K L h j C n1 n2 n3 d b β) ∨
    ∃ i, v = labC bexp m K L h j C n1 n2 n3 i

/-- **The admissibility of a call reads only its scratch, its resources and the label.** -/
lemma indep_adm (d : Fin 3) {G : Bits (SW bexp m K L (hiA h j bexp) (loA h j bexp) C) → Prop} (hG : ReadsLC G)
    (U : CWr bexp m K L h j C n1 n2 n3 → Prop) (hU : ∀ v, U v → ¬AdmW d v) :
    Indep U (fun z => Good (z ∘ callC d) ∧ G (z ∘ callC d)) := by
  intro z z' hzz
  have hw : ∀ v, AdmW d v → z v = z' v := fun v hv => hzz v (fun hu => hU v hu hv)
  have hs : ∀ s, z (scC bexp m K L h j C n1 n2 n3 s) = z' (scC bexp m K L h j C n1 n2 n3 s) :=
    fun s => hw _ (Or.inl ⟨s, rfl⟩)
  have hr : ∀ b β, z (resC bexp m K L h j C n1 n2 n3 d b β) =
      z' (resC bexp m K L h j C n1 n2 n3 d b β) := fun b β => hw _ (Or.inr (Or.inl ⟨b, β, rfl⟩))
  have hl : ∀ i, z (labC bexp m K L h j C n1 n2 n3 i) = z' (labC bexp m K L h j C n1 n2 n3 i) :=
    fun i => hw _ (Or.inr (Or.inr ⟨i, rfl⟩))
  have hG' : G (z ∘ callC d) = G (z' ∘ callC d) :=
    hG _ _ (fun i => hl i) (fun c => hs _)
  have h1 : ∀ k, (z ∘ callC d) ((W false).dst k) = (z' ∘ callC d) ((W false).dst k) :=
    fun k => hs _
  have h2 : ∀ τ, (z ∘ callC d) (tmpW τ) = (z' ∘ callC d) (tmpW τ) := fun τ => hs _
  have h3 : ∀ t, (z ∘ callC d) ((W false).pa t) = (z' ∘ callC d) ((W false).pa t) := fun t => hs _
  have h4 : ∀ t, (z ∘ callC d) ((W false).pb t) = (z' ∘ callC d) ((W false).pb t) := fun t => hs _
  have h5 : ∀ β, (z ∘ callC d) ((W false).ind β) = (z' ∘ callC d) ((W false).ind β) :=
    fun β => hs _
  have h6 : (z ∘ callC d) ∘ (W false).res = (z' ∘ callC d) ∘ (W false).res :=
    funext fun k => hr false k
  have h7 : (z ∘ callC d) ∘ (W true).res = (z' ∘ callC d) ∘ (W true).res :=
    funext fun k => hr true k
  simp only [Good, XorLk.Wires.Clean, h1, h2, h3, h4, h5, h6, h7, hG']

/-! ### The gates of the colour avoid the calls' admissibility wires -/

lemma frame_map {ι κ : Type*} (gs : List (Gate κ)) (f : κ → ι) (P : ι → Prop) (hP : ∀ x, P (f x)) :
    Circ.Frame (gs.map (Gate.map f)) P := by
  intro g hg w hw
  simp only [List.mem_map] at hg
  obtain ⟨g₀, -, rfl⟩ := hg
  cases g₀ <;> simp only [Gate.map, Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    first
    | (obtain rfl := hw; exact hP _)
    | (rcases hw with rfl | rfl <;> exact hP _)
    | (rcases hw with rfl | rfl | rfl <;> exact hP _)

/-- The wires of the gates: none of the shared scratch, the resources and the label. -/
def GF (v : CWr bexp m K L h j C n1 n2 n3) : Prop :=
  (∀ s, v ≠ scC bexp m K L h j C n1 n2 n3 s) ∧ (∀ d b β, v ≠ resC bexp m K L h j C n1 n2 n3 d b β) ∧
    ∀ i, v ≠ labC bexp m K L h j C n1 n2 n3 i

lemma GF_nodC (x : WN h j (LW m) ⊕ DQ h j (Fin bexp)) : GF (nodC bexp m K L h j C n1 n2 n3 x) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [nodC, scC, resC, labC]

lemma GF_mdC (i : Fin 2) : GF (mdC bexp m K L h j C n1 n2 n3 i) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [mdC, scC, resC, labC]

lemma GF_selC (i : Fin 4) : GF (selC bexp m K L h j C n1 n2 n3 i) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [selC, scC, resC, labC]

lemma GF_muC (i : Fin 2) : GF (muC bexp m K L h j C n1 n2 n3 i) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [muC, scC, resC, labC]

lemma GF_l1C (v : Fin 6 ⊕ Fin n1) : GF (l1C bexp m K L h j C n1 n2 n3 v) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [l1C, scC, resC, labC]

lemma GF_l2C (v : Fin 1 ⊕ Fin n2) : GF (l2C bexp m K L h j C n1 n2 n3 v) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [l2C, scC, resC, labC]

lemma GF_l3C (v : Fin 1 ⊕ Fin n3) : GF (l3C bexp m K L h j C n1 n2 n3 v) := by
  refine ⟨fun s => ?_, fun d b β => ?_, fun i => ?_⟩ <;> simp [l3C, scC, resC, labC]

section Frames

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C]

local notation "GFc" => GF (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
  (n1 := 23) (n2 := 2 * h) (n3 := nW h j m)

lemma frame_coinH : Circ.Frame (coinH bexp m K L h j C 23 (2 * h) (nW h j m)) GFc :=
  frame_map _ _ _ fun _ => GF_nodC _

lemma frame_prepL (t : Fin h → Bool) : Circ.Frame (prepL bexp m K L h j C 23 (2 * h) (nW h j m) t) GFc :=
  frame_map _ _ _ fun _ => GF_nodC _

lemma frame_L1 (df : Bool) : Circ.Frame (L1 bexp m K L h j C (nW h j m) df) GFc := by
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

lemma frame_colL (t : Fin h → Bool) : Circ.Frame (colL bexp m K L h j C 23 (nW h j m) t) GFc := by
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

lemma frame_L3 : Circ.Frame (L3 bexp m K L h j C) GFc := by
  unfold L3 ploadC
  refine frame_map _ _ _ fun u => ?_
  rcases u with u | u
  · simp only [Sum.elim_inl, inpR, Function.comp_apply]
    generalize (eIA (nW h j m)).symm u = x
    rcases x with x | x
    · exact GF_mdC _
    · exact GF_nodC _
  · exact GF_l3C _

lemma frame_list {gs : List (Gate (CWr bexp m K L h j C 23 (2 * h) (nW h j m)))}
    (h : ∀ g ∈ gs, ∀ w ∈ g.wires, GFc w) : Circ.Frame gs GFc := h

lemma frame_czA : Circ.Frame (czA bexp m K L h j C (nW h j m)) GFc := by
  intro g hg w hw
  simp only [czA, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact GF_l1C _
  · exact GF_nodC _

lemma frame_tailG : Circ.Frame (tailG bexp m K L h j C (nW h j m)) GFc := by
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

lemma frame_muG : Circ.Frame (muG bexp m K L h j C 23 (nW h j m)) GFc := by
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

lemma frame_flipG : Circ.Frame (flipG bexp m K L h j C 23 (nW h j m)) GFc := by
  intro g hg w hw
  simp only [flipG, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact GF_l2C _
  · exact GF_nodC _

lemma frame_signL : Circ.Frame (signL bexp m K L h j C) GFc := by
  intro g hg w hw
  simp only [signL, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw; exact GF_mdC _

lemma frame_reflL : Circ.Frame (reflL bexp m K L h j C) GFc := by
  refine (frame_L3.append ?_).append frame_L3.reverse
  intro g hg w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw; exact GF_l3C _

lemma frame_execPre (df : Bool) (t : Fin h → Bool) :
    Circ.Frame (execPre bexp m K L h j C (nW h j m) df t) GFc := by
  unfold execPre preMid childPre
  exact ((frame_coinH.append (frame_prepL t)).append
    (((frame_L1 df).append frame_czA).append ((frame_colL t).append frame_muG)))

lemma frame_execPost (df : Bool) (t : Fin h → Bool) :
    Circ.Frame (execPost bexp m K L h j C (nW h j m) df t) GFc := by
  unfold execPost postMid childPost
  exact ((((frame_muG.reverse.append frame_flipG).append (frame_colL t).reverse).append
    frame_tailG).append (frame_L1 df).reverse).append (frame_prepL t).reverse |>.append frame_coinH

lemma frame_preC (t : Fin h → Bool) (d : Fin 3) : Circ.Frame (preC bexp m K L h j C t d) GFc := by
  fin_cases d
  · exact frame_execPre false t
  · exact frame_reflL.append (frame_execPre true t)
  · exact frame_reflL.append (frame_execPre false t)

lemma frame_postC (t : Fin h → Bool) (d : Fin 3) : Circ.Frame (postC bexp m K L h j C t d) GFc := by
  fin_cases d
  · exact frame_execPost false t
  · exact frame_execPost true t
  · exact (frame_execPost false t).append frame_signL

end Frames

/-! ### The pending states of a colour -/

section Slots

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C]

local notation "GFc" => GF (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
  (n1 := 23) (n2 := 2 * h) (n3 := nW h j m)

variable (bexp m K L h j C)

/-- **The pending state of slot `(c, d)`**: use `c` (`0` load, `1` erase) of call `d`, the label-
selected phase state of the table `f` on the call's resource `c`. -/
noncomputable def pendC (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (cd : Fin 2 × Fin 3) : Op (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) :=
  liftOp (callC cd.2) (pend f (decide (cd.1 = 1)) : Op (SW bexp m K L (hiA h j bexp) (loA h j bexp) C))

variable {bexp m K L h j C}

lemma hReg_map {ι κ : Type*} {n : ℕ} (r : Fin n → κ) (f : κ → ι) :
    (Circ.hReg r).map (Gate.map f) = Circ.hReg (f ∘ r) := by
  simp [Circ.hReg, Circ.hLayer, List.map_ofFn, Function.comp_def, Gate.map]

lemma liftOp_pend (d : Fin 3) (b : Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K)) :
    liftOp (callC (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C) (n1 := 23)
        (n2 := 2 * h) (n3 := nW h j m) d) (pend f b : Op (SW bexp m K L (hiA h j bexp) (loA h j bexp) C)) =
      mono id (fun z => sgn (zquad (XorLk.Wires.lkQ f (z ∘ callC d ∘ (W b).lab))
        (z ∘ callC d ∘ (W b).res))) *
        Circ.listOp (Circ.hReg (callC d ∘ (W b).res)) := by
  unfold pend selQ
  rw [liftOp_mul (callC_injective d), liftOp_mono (callC_injective d),
    ← Circ.listOp_map (callC_injective d), hReg_map]
  congr 1
  congr 1
  funext z
  exact extend_comp_self (callC_injective d) z

lemma resC_not_GF (d : Fin 3) (b : Bool) (β : Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K +
    LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) :
    ¬GFc (callC d ((W b).res β)) := by
  intro hg
  cases b
  · exact hg.2.1 d false β rfl
  · exact hg.2.1 d true β rfl

/-- **The gates of a colour commute with every pending state.** -/
lemma comm_gates_pend {gs : List (Gate (CWr bexp m K L h j C 23 (2 * h) (nW h j m)))}
    (hw : Circ.Frame gs GFc)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (cd : Fin 2 × Fin 3) : Commute (Circ.listOp gs) (pendC bexp m K L h j C f cd) := by
  unfold pendC
  rw [liftOp_pend]
  refine Commute.mul_right ?_ ?_
  · refine (comm_mono_id_of_pres (pres_of_frame hw) ?_).symm
    intro z z' hzz
    have hl : z ∘ callC cd.2 ∘ (W (decide (cd.1 = 1))).lab =
        z' ∘ callC cd.2 ∘ (W (decide (cd.1 = 1))).lab :=
      funext fun i => hzz _ fun hg => hg.2.2 i (by cases decide (cd.1 = 1) <;> rfl)
    have hr : z ∘ callC cd.2 ∘ (W (decide (cd.1 = 1))).res =
        z' ∘ callC cd.2 ∘ (W (decide (cd.1 = 1))).res :=
      funext fun β => hzz _ (resC_not_GF _ _ β)
    simp only [hl, hr]
  · exact Parity.listOp_comm_of_disjoint hw (Parity.frame_hReg _)
      (fun v hv ⟨β, hβ⟩ => resC_not_GF _ _ β (hβ ▸ hv))

lemma callC_ne_res (d d' : Fin 3) (hdd : d ≠ d') (b : Bool) (a : SW bexp m K L (hiA h j bexp) (loA h j bexp) C)
    (β : Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) :
    callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d a ≠ callC d' ((W b).res β) := by
  intro hab
  cases b <;>
  rcases a with (((μ | k | w | x) | τ) | c) | (i | a | a | t | t | β' | k | k) <;>
    simp_all [callC, W, eLk, XorLk.Wires.res, muC, scC, cwC, cdC, labC, adC, nodC, resC]

/-- **A selected call commutes with the pending states of the other calls.** -/
lemma comm_leaf_pend (d : Fin 3)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) (cd : Fin 2 × Fin 3) (hd : d ≠ cd.2) :
    Commute (liftOp (callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d)
        (selOp L (hiA h j bexp) (loA h j bexp) C f V : Op (SW bexp m K L (hiA h j bexp) (loA h j bexp) C)))
      (pendC bexp m K L h j C f cd) := by
  unfold pendC
  rw [liftOp_pend]
  refine Commute.mul_right ?_ ?_
  · refine (comm_mono_id_of_pres (pres_liftOp (callC_injective d) (pres_selOp f V)) ?_).symm
    intro z z' hzz
    have hl : z ∘ callC cd.2 ∘ (W (decide (cd.1 = 1))).lab =
        z' ∘ callC cd.2 ∘ (W (decide (cd.1 = 1))).lab := by
      funext i
      apply hzz
      rintro ⟨a, ⟨x, rfl⟩, ha⟩
      cases hb : decide (cd.1 = 1) <;> rw [hb] at ha <;>
        rcases x with x | x <;> simp [callC, qW, gP, W, eLk, XorLk.Wires.lab, cwC, cdC, labC,
          nodC] at ha
    have hr : z ∘ callC cd.2 ∘ (W (decide (cd.1 = 1))).res =
        z' ∘ callC cd.2 ∘ (W (decide (cd.1 = 1))).res := by
      funext β
      apply hzz
      rintro ⟨a, -, ha⟩
      exact callC_ne_res d cd.2 hd _ a β ha
    simp only [hl, hr]
  · exact comm_liftOp_hReg (callC_injective d) _ _ fun a β => callC_ne_res d cd.2 hd _ a β

/-- A pending state changes only its resource. -/
lemma pres_pend (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (cd : Fin 2 × Fin 3) :
    Supply.Pres (pendC bexp m K L h j C f cd)
      (fun v => ∃ β, callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) cd.2
        ((W (decide (cd.1 = 1))).res β) = v) := by
  unfold pendC
  rw [liftOp_pend]
  refine pres_mul' (pres_mono_id _ _) ?_
  exact pres_mono' (pres_of_frame (Parity.frame_hReg _)) fun v ⟨β, hβ⟩ => ⟨β, hβ⟩

/-- A selected call changes only the child wires. -/
lemma pres_leaf (d : Fin 3)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) :
    Supply.Pres (liftOp (callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d)
        (selOp L (hiA h j bexp) (loA h j bexp) C f V : Op (SW bexp m K L (hiA h j bexp) (loA h j bexp) C)))
      (fun v => ∃ x, qL bexp m K L h j C 23 (2 * h) (nW h j m) x = v) :=
  pres_mono' (pres_liftOp (callC_injective d) (pres_selOp f V)) fun v ⟨a, ⟨x, hx⟩, ha⟩ =>
    ⟨x, by rw [← ha, ← hx]; rcases x with x | x <;> rfl⟩

end Slots

/-! ### The records of one call and of the colour -/

section Records

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}
  {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}

local notation "GFc" => GF (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j) (C := C)
  (n1 := 23) (n2 := 2 * h) (n3 := nW h j m)

section Defs

variable (bexp m K L h j C P)

/-- **Call `d` of the colour**: its gates before, the selected leaf call placed by `callC d`, its
gates after. -/
noncomputable def callD (t : Fin h → Bool)
    (corr₁ corr₂ : Bits (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) →
      List (Gate (SW bexp m K L (hiA h j bexp) (loA h j bexp) C))) (d : Fin 3) :
    Circ (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) :=
  ((Circ.ofList (preC bexp m K L h j C t d)).seq ((call P corr₁ corr₂).map (callC d))).seq
    (Circ.ofList (postC bexp m K L h j C t d))

/-- **The circuit of one colour**: its three calls in turn. -/
noncomputable def colourC (t : Fin h → Bool)
    (corr₁ corr₂ : Bits (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) →
      List (Gate (SW bexp m K L (hiA h j bexp) (loA h j bexp) C))) :
    Circ (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) :=
  ((Circ.stop.seq (callD bexp m K L h j C P t corr₁ corr₂ 0)).seq
    (callD bexp m K L h j C P t corr₁ corr₂ 1)).seq (callD bexp m K L h j C P t corr₁ corr₂ 2)

end Defs

lemma not_adm_of_GF (d : Fin 3) (v : CWr bexp m K L h j C 23 (2 * h) (nW h j m)) (hv : GFc v) :
    ¬AdmW d v := by
  rintro (⟨s, rfl⟩ | ⟨b, β, rfl⟩ | ⟨i, rfl⟩)
  · exact hv.1 s rfl
  · exact hv.2.1 d b β rfl
  · exact hv.2.2 i rfl

/-- **The records of call `d`**: from its two pending states and an admissible input, call `d`
acts on every record as `2^{-2w}` times its operator `sOp t f V d`. -/
theorem records_callD (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    {corr₁ corr₂ : Bits (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) →
      List (Gate (SW bexp m K L (hiA h j bexp) (loA h j bexp) C))}
    {G : Bits (SW bexp m K L (hiA h j bexp) (loA h j bexp) C) → Prop}
    (hc₁ : CorrValid corr₁ (W false).lab (W false).port (XorLk.Wires.lkQ f) G)
    (hc₂ : CorrValid corr₂ (W true).lab (W true).port (XorLk.Wires.lkQ f) G)
    (hG : ReadsLC G) (d : Fin 3) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (X : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → Good (z ∘ callC d) ∧ G (z ∘ callC d)) :
    RecordsAre (callD bexp m K L h j C P t corr₁ corr₂ d)
      (pendC bexp m K L h j C f (0, d) * (pendC bexp m K L h j C f (1, d) * X))
      (sOp bexp m K L h j C t f (fun p => Micro.csemG Lk p) d * X) (1 : Matrix Kc Kc ℂ)
      (teleWeights (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) := by
  have c0 := comm_gates_pend (frame_preC (bexp := bexp) (m := m) (K := K) (L := L) (C := C) t d)
    f (0, d)
  have c1 := comm_gates_pend (frame_preC (bexp := bexp) (m := m) (K := K) (L := L) (C := C) t d)
    f (1, d)
  have hcomm : Circ.listOp (preC bexp m K L h j C t d) * (pendC bexp m K L h j C f (0, d) *
      (pendC bexp m K L h j C f (1, d) * X)) = pendC bexp m K L h j C f (0, d) *
        (pendC bexp m K L h j C f (1, d) * (Circ.listOp (preC bexp m K L h j C t d) * X)) := by
    rw [← Matrix.mul_assoc, c0.eq, Matrix.mul_assoc, ← Matrix.mul_assoc _ (pendC _ _ _ _ _ _ _ f _),
      c1.eq, Matrix.mul_assoc]
  have hY : ∀ z k, (Circ.listOp (preC bexp m K L h j C t d) * X) z k ≠ 0 →
      Good (z ∘ callC d) ∧ G (z ∘ callC d) :=
    supp_mul_of_pres (pres_of_frame (frame_preC t d))
      (indep_adm d hG _ fun v hv => not_adm_of_GF d v hv) hX
  have h1 := records_sel_map hP f hc₁ hc₂ hG (callC_injective (n1 := 23) (n2 := 2 * h)
    (n3 := nW h j m) d) hY
  have h2 := Parity.RecordsAre.seq_ofList (gs := postC bexp m K L h j C t d) h1
  unfold callD
  rw [Circ.seq_assoc]
  refine RecordsAre.ofList_seq ?_
  rw [hcomm]
  refine (h2.congr_in ?_).congr_out ?_
  · rfl
  · rw [liftOp_callC_selOp]
    unfold sOp
    simp only [Matrix.mul_assoc, Matrix.mul_one]

lemma pres_blk {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    (q : Q → ι) (A : Bits ι → Op Q) : Supply.Pres (blk q A) (fun v => ∃ x, q x = v) := by
  intro z z' hz v hv
  rw [blk_apply] at hz
  split_ifs at hz with h
  · exact h v hv
  · exact absurd rfl hz

lemma qL_not_adm (d : Fin 3) (v : CWr bexp m K L h j C 23 (2 * h) (nW h j m))
    (hv : ∃ x, qL bexp m K L h j C 23 (2 * h) (nW h j m) x = v) : ¬AdmW d v := by
  obtain ⟨x, rfl⟩ := hv
  rintro (⟨s, hs⟩ | ⟨b, β, hb⟩ | ⟨i, hi⟩) <;> rcases x with x | x <;>
    simp [qL, cwC, cdC, nodC, scC, resC, labC] at *

/-- An operator of a call keeps the admissibility of the other calls. -/
lemma adm_sOp (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) {G : Bits (SW bexp m K L (hiA h j bexp) (loA h j bexp) C) → Prop}
    (hG : ReadsLC G) (d d' : Fin 3) {Kc : Type*}
    {X : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ}
    (hX : ∀ z k, X z k ≠ 0 → Good (z ∘ callC d') ∧ G (z ∘ callC d')) :
    ∀ z k, (sOp bexp m K L h j C t f V d * X) z k ≠ 0 → Good (z ∘ callC d') ∧ G (z ∘ callC d') := by
  unfold sOp
  simp only [Matrix.mul_assoc]
  refine supp_mul_of_pres (pres_of_frame (frame_postC t d))
    (indep_adm d' hG _ fun v hv => not_adm_of_GF d' v hv) ?_
  refine supp_mul_of_pres (pres_blk _ _) (indep_adm d' hG _ fun v hv => qL_not_adm d' v hv) ?_
  exact supp_mul_of_pres (pres_of_frame (frame_preC t d))
    (indep_adm d' hG _ fun v hv => not_adm_of_GF d' v hv) hX

/-- A pending state of another call keeps the admissibility of a call. -/
lemma adm_pend (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    {G : Bits (SW bexp m K L (hiA h j bexp) (loA h j bexp) C) → Prop} (hG : ReadsLC G) (cd : Fin 2 × Fin 3)
    (d : Fin 3) (hd : d ≠ cd.2) {Kc : Type*}
    {X : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ}
    (hX : ∀ z k, X z k ≠ 0 → Good (z ∘ callC d) ∧ G (z ∘ callC d)) :
    ∀ z k, (pendC bexp m K L h j C f cd * X) z k ≠ 0 → Good (z ∘ callC d) ∧ G (z ∘ callC d) := by
  refine supp_mul_of_pres (pres_pend f cd) (indep_adm d hG _ ?_) hX
  rintro v ⟨β, rfl⟩ (⟨s, hs⟩ | ⟨b, β', hb⟩ | ⟨i, hi⟩)
  · cases hc : decide (cd.1 = 1) <;> rw [hc] at hs <;> exact absurd hs (by simp [callC, W, eLk,
      XorLk.Wires.res, resC, scC])
  · cases hc : decide (cd.1 = 1) <;> rw [hc] at hb <;> simp [callC, W, eLk, XorLk.Wires.res,
      resC] at hb <;> exact hd hb.1.symm
  · cases hc : decide (cd.1 = 1) <;> rw [hc] at hi <;> exact absurd hi (by simp [callC, W, eLk,
      XorLk.Wires.res, resC, labC])

lemma comm_sOp_pend (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) (d : Fin 3) (cd : Fin 2 × Fin 3) (hd : d ≠ cd.2) :
    Commute (sOp bexp m K L h j C t f V d) (pendC bexp m K L h j C f cd) := by
  unfold sOp
  rw [← liftOp_callC_selOp d f V]
  exact ((comm_gates_pend (frame_postC t d) f cd).mul_left (comm_leaf_pend d f V cd hd)).mul_left
    (comm_gates_pend (frame_preC t d) f cd)

/-- **One colour consumes its six pending states.** From the six pending phase states of the
colour on otherwise admissible inputs, the colour circuit acts on every record as the product of
the three call operators; the records are those of the three selected calls. -/
theorem records_colour (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    {corr₁ corr₂ : Bits (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) →
      List (Gate (SW bexp m K L (hiA h j bexp) (loA h j bexp) C))}
    {G : Bits (SW bexp m K L (hiA h j bexp) (loA h j bexp) C) → Prop}
    (hc₁ : CorrValid corr₁ (W false).lab (W false).port (XorLk.Wires.lkQ f) G)
    (hc₂ : CorrValid corr₂ (W true).lab (W true).port (XorLk.Wires.lkQ f) G)
    (hG : ReadsLC G) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (E : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → ∀ d, Good (z ∘ callC d) ∧ G (z ∘ callC d)) :
    RecordsAre (colourC bexp m K L h j C P t corr₁ corr₂)
      (pendC bexp m K L h j C f (0, 0) * (pendC bexp m K L h j C f (1, 0) *
        (pendC bexp m K L h j C f (0, 1) * (pendC bexp m K L h j C f (1, 1) *
          (pendC bexp m K L h j C f (0, 2) * (pendC bexp m K L h j C f (1, 2) * E))))))
      (sOp bexp m K L h j C t f (fun p => Micro.csemG Lk p) 2 *
        (sOp bexp m K L h j C t f (fun p => Micro.csemG Lk p) 1 *
          (sOp bexp m K L h j C t f (fun p => Micro.csemG Lk p) 0 * E)))
      ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * 1)))
      ((([1].flatMap fun g => (teleWeights (LeafCall.wd (hiA h j bexp) (loA h j bexp) K +
          LeafCall.wd (hiA h j bexp) (loA h j bexp) K)).map (· * g)).flatMap fun g =>
          (teleWeights (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)).map
            (· * g)).flatMap fun g =>
          (teleWeights (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)).map
            (· * g)) := by
  have hE' : ∀ d, ∀ z k, E z k ≠ 0 → Good (z ∘ callC d) ∧ G (z ∘ callC d) :=
    fun d z k hz => hE z k hz d
  have hs : RecordsAre (Circ.stop : Circ (CWr bexp m K L h j C 23 (2 * h) (nW h j m)))
      (pendC bexp m K L h j C f (0, 0) * (pendC bexp m K L h j C f (1, 0) *
        (pendC bexp m K L h j C f (0, 1) * (pendC bexp m K L h j C f (1, 1) *
          (pendC bexp m K L h j C f (0, 2) * (pendC bexp m K L h j C f (1, 2) * E))))))
      (pendC bexp m K L h j C f (0, 0) * (pendC bexp m K L h j C f (1, 0) *
        (pendC bexp m K L h j C f (0, 1) * (pendC bexp m K L h j C f (1, 1) *
          (pendC bexp m K L h j C f (0, 2) * (pendC bexp m K L h j C f (1, 2) * E))))))
      (1 : Matrix Kc Kc ℂ) [1] := by
    rw [RecordsAre.stop_iff]; simp
  exact three_calls (pendC bexp m K L h j C f) hs (callD bexp m K L h j C P t corr₁ corr₂)
    (sOp bexp m K L h j C t f (fun p => Micro.csemG Lk p))
    (fun _ => teleWeights (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K))
    (fun d X => ∀ z k, X z k ≠ 0 → Good (z ∘ callC d) ∧ G (z ∘ callC d))
    (fun d X hX => records_callD hP t f hc₁ hc₂ hG d X hX)
    (fun c => comm_sOp_pend t f _ 0 (c, 1) (show (0 : Fin 3) ≠ 1 by decide))
    (fun c => comm_sOp_pend t f _ 0 (c, 2) (show (0 : Fin 3) ≠ 2 by decide))
    (fun c => comm_sOp_pend t f _ 1 (c, 2) (show (1 : Fin 3) ≠ 2 by decide))
    (adm_pend f hG (0, 1) 0 (by decide) (adm_pend f hG (1, 1) 0 (by decide)
      (adm_pend f hG (0, 2) 0 (by decide) (adm_pend f hG (1, 2) 0 (by decide) (hE' 0)))))
    (adm_pend f hG (0, 2) 1 (by decide) (adm_pend f hG (1, 2) 1 (by decide)
      (adm_sOp t f _ hG 0 1 (hE' 1))))
    (adm_sOp t f _ hG 1 2 (adm_sOp t f _ hG 0 2 (hE' 2)))

omit [Fintype C] [DecidableEq C] in
lemma csemG_mem_unitaryGroup' (p : Bits (Fin K)) :
    Micro.csemG Lk p ∈ Matrix.unitaryGroup (Bits (Micro.QL bexp m)) ℂ :=
  liftOp_mem_unitaryGroup Prog.eL.injective (mul_mem (mul_mem Logical.HcG_mem_unitaryGroup
    (selectOp_mem_unitaryGroup' _ fun _ => Prog.MsL_mem_unitaryGroup _))
    Logical.HcG_mem_unitaryGroup)

/-- **The record weights of one colour**: those of its three calls, each `2^{-2w}` on each of
its `2^{4w}` records. They do not depend on the modes. -/
noncomputable def colW (w : ℕ) : List ℝ :=
  (([1].flatMap fun g => (teleWeights w).map (· * g)).flatMap fun g =>
    (teleWeights w).map (· * g)).flatMap fun g => (teleWeights w).map (· * g)

variable (bexp m K L h j C) in
/-- **The six pending states of one colour**, in the order of consumption. -/
noncomputable def sixP (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K)) :
    Op (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) :=
  pendC bexp m K L h j C f (0, 0) * (pendC bexp m K L h j C f (1, 0) *
    (pendC bexp m K L h j C f (0, 1) * (pendC bexp m K L h j C f (1, 1) *
      (pendC bexp m K L h j C f (0, 2) * pendC bexp m K L h j C f (1, 2)))))

/-- The admissible inputs of a colour: clean computed registers and mode wires, and every
placed call admissible (clean scratch and resources other than its slots, and `G`). -/
def AdmC (G : Bits (SW bexp m K L (hiA h j bexp) (loA h j bexp) C) → Prop)
    (z : Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) : Prop :=
  CleanA z ∧ ∀ d, Good (z ∘ callC d) ∧ G (z ∘ callC d)

/-- **One colour consumes its six pending states and applies the colour operation.** On every
admissible input, the colour circuit acts on every record as `colT` with the leaf family of the
table, selected coherently over the label, the selector and both modes (direction and enable):
forward, adjoint and the two disabled modes have the same records and weights. -/
theorem records_colour_colT
    (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    {corr₁ corr₂ : Bits (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) →
      List (Gate (SW bexp m K L (hiA h j bexp) (loA h j bexp) C))}
    {G : Bits (SW bexp m K L (hiA h j bexp) (loA h j bexp) C) → Prop}
    (hc₁ : CorrValid corr₁ (W false).lab (W false).port (XorLk.Wires.lkQ f) G)
    (hc₂ : CorrValid corr₂ (W true).lab (W true).port (XorLk.Wires.lkQ f) G)
    (hG : ReadsLC G) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (E : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → AdmC G z) :
    RecordsAre (colourC bexp m K L h j C P t corr₁ corr₂) (sixP bexp m K L h j C f * E)
      (colT bexp m K L h j C (famU bexp m K L h j f fun p => Micro.csemG Lk p) t * E)
      (1 : Matrix Kc Kc ℂ)
      (colW (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) := by
  refine ((records_colour hP t f hc₁ hc₂ hG E fun z k hz => (hE z k hz).2).congr_in ?_).congr_out ?_
  · simp only [sixP, Matrix.mul_assoc]
  · rw [colour_eq t f _ (fun w => csemG_mem_unitaryGroup' w) E fun z k hz => (hE z k hz).1]
    simp only [Matrix.mul_one]

/-- **The colour among other colours and spectators.** Placed on a larger wire set by any
injective `φ`, the colour circuit consumes its six placed pending states and applies the placed
colour operation, with the same records and weights, for every input whose rows are admissible
on the placed wires; the other wires (other colours' pending states, other data) are arbitrary
and untouched. -/
theorem records_colour_map
    (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    {corr₁ corr₂ : Bits (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) →
      List (Gate (SW bexp m K L (hiA h j bexp) (loA h j bexp) C))}
    {G : Bits (SW bexp m K L (hiA h j bexp) (loA h j bexp) C) → Prop}
    (hc₁ : CorrValid corr₁ (W false).lab (W false).port (XorLk.Wires.lkQ f) G)
    (hc₂ : CorrValid corr₂ (W true).lab (W true).port (XorLk.Wires.lkQ f) G)
    (hG : ReadsLC G) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {φ : CWr bexp m K L h j C 23 (2 * h) (nW h j m) → κ} (hφ : Function.Injective φ)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits κ) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → AdmC G (z ∘ φ)) :
    RecordsAre ((colourC bexp m K L h j C P t corr₁ corr₂).map φ)
      (liftOp φ (sixP bexp m K L h j C f) * E)
      (liftOp φ (colT bexp m K L h j C (famU bexp m K L h j f fun p => Micro.csemG Lk p) t) * E)
      (1 : Matrix Kc Kc ℂ)
      (colW (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) :=
  RecordsAre.map_of hφ (fun E' hE' => records_colour_colT hP t f hc₁ hc₂ hG E' hE') E hE

end Records

end Colour

end Graded
